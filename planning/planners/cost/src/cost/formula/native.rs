//! Compiler input is a solved plan, never a partially filled macro configuration.
//! The stock operations are ordinary library entries, not syntax. A compiler
//! can add intermediate representations without changing the interpreter.
use super::{
    CodegenPlan, ExecutionModel, ExpansionPolicy, GpuRulePlan, LoweringContext, MergePolicy,
    Origin, ParallelPlan, PhysicalPlan, PlanConstraints, PlanningContext, Recursion, Result,
    SerialPlan, Target, device, emit, error, parallel, round,
    schedule::{Decisions, Library, Strategy, TargetContext},
    tuning,
};
use cq_cost_model::record::ExportError;
use cq_schedule::contract::{Observation, Pass};
use std::{
    any::{Any, TypeId},
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    rc::Rc,
};
use syn::parse::{Nothing, ParseStream, Parser};

pub type SerialPlans = BTreeMap<usize, SerialPlan>;
pub use super::device::GpuPlan;

/// A compiler supplies both ends of a typed graph. Only selection and
/// validation see planning facts. The graph gets `Rc<Plan>` and must return
/// a `Program` implementing that exact decision, without retaining it.
///
/// `Contracts.v:checked` also requires a local preservation law. Rust checks
/// acceptance, not that law: the provider must justify its representation
/// and emitter, and must not mutate the shared decision through interior state.
pub trait Provider: 'static {
    type Plan: 'static;
    type Program: 'static;
    const TARGET: Target;
    const GRAPH: &'static str;
    /// Name of this provider's optional top-level function definition.
    const ENTRY: &'static str = "backend";

    /// Joint search must not discard graph-only transformations. Providers
    /// with a distinct physical representation must reconstruct and check it
    /// against the entire recording, not just the logical source.
    fn check_incumbent(recorded: &round::Program, serial: &round::Program) -> Result<()> {
        if recorded != serial {
            return Err(error("recorded Round differs from the reconstructed Round"));
        }
        Ok(())
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<Self::Plan>;
    fn validate(env: &PlanningContext<'_, '_>, plan: &Self::Plan) -> Result<()>;
    fn check(program: &Self::Program, plan: &Self::Plan) -> Result<()>;
    fn emit(
        env: &LoweringContext<'_>,
        plan: Self::Plan,
        program: Self::Program,
    ) -> Result<CodegenPlan>;
}

/// The provider identity matters even when two validators use the same
/// payload type. Neither another validator nor another solution may vouch
/// for a plan passed to a compiled graph.
pub struct Resolved {
    solution: Rc<()>,
    provider: TypeId,
    plan: Rc<dyn Any>,
}

impl Resolved {
    /// Supply a decision directly, subject to the provider's full contract.
    pub fn new<P: Provider>(env: &PlanningContext<'_, '_>, plan: P::Plan) -> Result<Self> {
        Self::resolve::<P>(env, |_| Ok(plan))
    }

    fn resolve<P: Provider>(
        env: &PlanningContext<'_, '_>,
        select: impl FnOnce(&PlanningContext<'_, '_>) -> Result<P::Plan>,
    ) -> Result<Self> {
        if env.input.configuration.target != P::TARGET {
            return Err(error(
                "physical plan does not implement the selected target",
            ));
        }
        let plan = select(env)?;
        P::validate(env, &plan)?;
        Ok(Self {
            solution: Rc::clone(&env.solution),
            provider: TypeId::of::<P>(),
            plan: Rc::new(plan),
        })
    }

    fn require_provider<P: Provider>(&self) -> Result<()> {
        if self.provider != TypeId::of::<P>() {
            return Err(error("physical plan belongs to another compiler provider"));
        }
        Ok(())
    }

    pub fn plan<P: Provider>(&self) -> Result<&P::Plan> {
        self.require_provider::<P>()?;
        Ok(self.plan.downcast_ref().expect("checked provider plan"))
    }

    fn into_shared<P: Provider>(self) -> Result<Rc<P::Plan>> {
        self.require_provider::<P>()?;
        Ok(self.plan.downcast().expect("checked provider plan"))
    }

    pub fn into_plan<P: Provider>(self) -> Result<P::Plan> {
        reclaim(self.into_shared::<P>()?)
    }
}

// Graph.v:closed_graph accounts for moved slots, not Rust aliases hidden
// inside a packet or a pass. Demand the original sole owner before emission.
fn reclaim<A>(plan: Rc<A>) -> Result<A> {
    Rc::try_unwrap(plan).map_err(|_| error("compiler graph retained the selected plan"))
}

pub fn select(env: &PlanningContext<'_, '_>) -> Result<Resolved> {
    (Registration::from(env.input.configuration.target).select)(env)
}

// The checked IR enumerates each owner once. Check membership and reject
// extra entries in the provider's map, without building another index.
fn covers<T>(
    owners: impl Iterator<Item = T>,
    entries: usize,
    mut valid: impl FnMut(T) -> bool,
) -> bool {
    let mut seen = 0;
    for owner in owners {
        if !valid(owner) {
            return false;
        }
        seen += 1;
    }
    seen == entries
}

fn rules<'a>(env: &'a PlanningContext<'_, '_>) -> impl Iterator<Item = (usize, bool)> + Clone + 'a {
    env.report.holes.iter().filter_map(|h| match h.origin {
        Origin::Rule { variant, seed, .. } => Some((variant, seed)),
        _ => None,
    })
}

pub struct Serial;

impl Provider for Serial {
    type Plan = SerialPlans;
    type Program = SerialProgram;
    const TARGET: Target = Target::Cpu;
    const GRAPH: &'static str = "fn(selected) {
    streaming <- find_push_rules(&selected);
    program <- compile_serial(selected, streaming);
    return program;
}";

    fn select(env: &PlanningContext<'_, '_>) -> Result<SerialPlans> {
        tuning::serial(env)
    }

    fn validate(env: &PlanningContext<'_, '_>, variants: &SerialPlans) -> Result<()> {
        if !covers(rules(env), variants.len(), |(v, _)| {
            variants.contains_key(&v)
        }) {
            return Err(error("serial plan does not cover the rule variants"));
        }
        env.constraints().check_serial(variants)
    }

    fn check(program: &SerialProgram, plan: &SerialPlans) -> Result<()> {
        program.check(plan)
    }

    fn emit(
        env: &LoweringContext<'_>,
        plan: SerialPlans,
        program: SerialProgram,
    ) -> Result<CodegenPlan> {
        emit::serial(env, plan, program)
    }
}

pub struct Parallel;

impl Provider for Parallel {
    type Plan = ParallelPlan;
    type Program = ParallelProgram;
    const TARGET: Target = Target::CpuPar;
    const GRAPH: &'static str = "fn(selected) {
    budgets <- chunks_per_worker(&selected);
    program <- partition_scans(selected, budgets);
    return program;
}";

    fn check_incumbent(recorded: &round::Program, serial: &round::Program) -> Result<()> {
        parallel::check_incumbent(recorded, serial)
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<ParallelPlan> {
        parallel::select(env)
    }

    fn validate(env: &PlanningContext<'_, '_>, policy: &ParallelPlan) -> Result<()> {
        let scans = env
            .planned
            .context
            .strata
            .iter()
            .flat_map(|s| s.seeds.iter().chain(&s.steps))
            .filter(|r| r.scan.is_some());
        if policy.grain == 0
            || !covers(scans, policy.variants.len(), |r| {
                policy.variants.get(&r.variant).is_some_and(|s| {
                    s.grain_size > 0
                        && (1..=cq_datalog_partition::MAX_CHUNKS_PER_WORKER)
                            .contains(&s.chunks_per_worker)
                })
            })
        {
            return Err(error("invalid or incomplete parallel scan policy"));
        }
        env.constraints().check_parallel(Some(policy))
    }

    fn check(program: &ParallelProgram, plan: &ParallelPlan) -> Result<()> {
        program.check(plan)
    }

    fn emit(
        env: &LoweringContext<'_>,
        plan: ParallelPlan,
        program: ParallelProgram,
    ) -> Result<CodegenPlan> {
        emit::parallel(env, plan, program)
    }
}

pub struct Gpu;

impl Provider for Gpu {
    type Plan = GpuPlan;
    type Program = GpuProgram;
    const TARGET: Target = Target::Gpu;
    const GRAPH: &'static str = "fn(selected) {
    pools <- plan_expansion(&selected);
    program <- compile_gpu(selected, pools);
    return program;
}";

    #[cfg(feature = "device-replay")]
    fn check_incumbent(recorded: &round::Program, serial: &round::Program) -> Result<()> {
        device::check_incumbent(recorded, serial)
    }

    #[cfg(not(feature = "device-replay"))]
    fn check_incumbent(_: &round::Program, _: &round::Program) -> Result<()> {
        Err(error("GPU incumbent checking requires the device-replay feature"))
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<GpuPlan> {
        device::select(env)
    }

    fn validate(env: &PlanningContext<'_, '_>, device: &GpuPlan) -> Result<()> {
        let rules = rules(env);
        if !rules
            .clone()
            .map(|(v, _)| v)
            .eq(device.order.iter().copied())
            || device.scheduling.len() != device.order.len()
        {
            return Err(error("inconsistent device variant coverage"));
        }
        let mut adaptive = BTreeSet::new();
        for (v, seed) in rules {
            let s = device
                .scheduling
                .get(&v)
                .ok_or_else(|| error(format!("missing device variant {v}")))?;
            let resume_passes = matches!(s.expansion_pool, ExpansionPolicy::ResumePasses(_));
            if seed != s.recursion.is_none()
                || (seed && s.reserve_previous_output)
                || matches!(s.expansion_pool, ExpansionPolicy::ResumePasses(0 | 1))
                || (resume_passes && !s.distribute_roots)
                || (s.factor_root
                    && round::seminaive::factored_root(
                        &env.planned.storage.seminaive.variants[v],
                    )
                    .is_none())
            {
                return Err(error(format!("invalid device policy for variant {v}")));
            }
            if matches!(
                s.recursion,
                Some(Recursion::Adaptive | Recursion::CycleMembers)
            ) {
                adaptive.insert(v);
            }
            if (s.recursion == Some(Recursion::Sweep) && !device.sweep)
                || (s.recursion.is_some_and(|r| r != Recursion::Rounds) && expansion_scheduled(s))
            {
                return Err(error(format!("incompatible recursion for variant {v}")));
            }
        }
        if (device.sweep && !adaptive.is_empty())
            || device.adaptive.len() != adaptive.len()
            || !device.adaptive.iter().all(|v| adaptive.remove(v))
        {
            return Err(error("inconsistent adaptive recursion set"));
        }
        if device.sweep || !device.adaptive.is_empty() {
            device.check_recursion(env.planned)?;
        }
        let source = &env.recorded.storage.seminaive.strata.source;
        let owners = source.declarations.iter().filter(|decl| {
            decl.value.is_none()
                && !source.views.iter().any(|v| {
                    v.name == decl.name && v.predicates.is_empty() && v.repeats().is_empty()
                })
        });
        if !covers(owners, device.maintenance.len(), |decl| {
            device
                .maintenance
                .get(&cq_syntax::symbol_name(&decl.name))
                .is_some_and(|m| m.ratio >= 2)
        }) {
            return Err(error("invalid or incomplete device maintenance policy"));
        }
        env.constraints()
            .check_device(&device.scheduling, &device.maintenance, device.driver())
    }

    fn check(program: &GpuProgram, plan: &GpuPlan) -> Result<()> {
        program.check(plan)
    }

    fn emit(env: &LoweringContext<'_>, plan: GpuPlan, program: GpuProgram) -> Result<CodegenPlan> {
        emit::device(env, plan, program)
    }
}

fn expansion_scheduled(s: &GpuRulePlan) -> bool {
    s.factor_root || s.split_levels || matches!(s.expansion_pool, ExpansionPolicy::ResumePasses(_))
}

impl GpuPlan {
    pub(super) fn driver(&self) -> Option<bool> {
        self.adaptive.is_empty().then_some(self.sweep)
    }

    // The printer has one global sweep switch. Adaptive propagation and
    // diagonal closure share an ID packet, but require different proofs.
    fn check_recursion(&self, planned: &round::Program) -> Result<()> {
        for (i, stratum) in planned.context.strata.iter().enumerate() {
            for step in &stratum.steps {
                let v = step.variant;
                let s = &self.scheduling[&v];
                if expansion_scheduled(s) {
                    continue;
                }
                let valid = match s.recursion {
                    Some(Recursion::CycleMembers) => round::cycle::recognize(planned, i)
                        .is_some_and(|cycle| {
                            cycle.variant == v
                                && !expansion_scheduled(&self.scheduling[&stratum.seeds[0].variant])
                        }),
                    Some(Recursion::Rounds) if !self.sweep => true,
                    _ => {
                        let propagation = round::propagation::recognize(planned, i).filter(|p| {
                            p.variant == v && p.guards.iter().filter(|g| g.positive).count() <= 1
                        });
                        if self.sweep {
                            propagation.is_some() == (s.recursion == Some(Recursion::Sweep))
                        } else {
                            propagation.is_some_and(|p| p.guarded_input(planned))
                        }
                    }
                };
                if !valid {
                    return Err(error(format!(
                        "recursive driver cannot implement variant {v}"
                    )));
                }
            }
        }
        Ok(())
    }
}

// The same obligations apply to native selections and to the final policy
// after trusted application-specific assembly edits. A custom emitter owns
// the proof that its invocation queues realize the policies it reports.
impl PlanConstraints {
    fn check_serial(&self, plans: &SerialPlans) -> Result<()> {
        for (&v, pin) in &self.variants {
            if pin
                .execution_model
                .is_some_and(|p| plans.get(&v).map(|s| s.execution_model) != Some(p))
            {
                return Err(error(format!(
                    "variant {v}: execution_model constraint not satisfied"
                )));
            }
        }
        Ok(())
    }

    fn check_parallel(&self, policy: Option<&ParallelPlan>) -> Result<()> {
        for (&v, pin) in &self.variants {
            let scan = policy.and_then(|p| p.variants.get(&v));
            if pin
                .grain_size
                .is_some_and(|p| scan.map(|s| s.grain_size) != Some(p))
                || pin
                    .sequential_threshold
                    .is_some_and(|p| scan.map(|s| s.sequential_threshold) != Some(p))
                || pin
                    .chunks_per_worker
                    .is_some_and(|p| scan.map(|s| s.chunks_per_worker) != Some(p))
            {
                return Err(error(format!(
                    "variant {v}: scan constraints not satisfied"
                )));
            }
        }
        Ok(())
    }

    fn check_device(
        &self,
        scheduling: &BTreeMap<usize, GpuRulePlan>,
        maintenance: &BTreeMap<String, MergePolicy>,
        sweep: Option<bool>,
    ) -> Result<()> {
        if self.sweep.is_some() && self.sweep != sweep {
            return Err(error("recursion constraint not satisfied"));
        }
        for (name, &ratio) in &self.ratios {
            if maintenance.get(name).map(|p| p.ratio) != Some(ratio) {
                return Err(error(format!(
                    "size_ratio constraint not satisfied for {name}"
                )));
            }
        }
        for (&v, pin) in &self.variants {
            let rule = scheduling.get(&v);
            if pin
                .factor_root
                .is_some_and(|p| rule.map(|s| s.factor_root) != Some(p))
                || pin
                    .split_levels
                    .is_some_and(|p| rule.map(|s| s.split_levels) != Some(p))
                || pin
                    .distribute_roots
                    .is_some_and(|p| rule.map(|s| s.distribute_roots) != Some(p))
                || pin
                    .reserve_previous_output
                    .is_some_and(|p| rule.map(|s| s.reserve_previous_output) != Some(p))
                || pin
                    .expansion_pool
                    .is_some_and(|p| rule.map(|s| s.expansion_pool) != Some(p))
            {
                return Err(error(format!(
                    "variant {v}: device constraints not satisfied"
                )));
            }
        }
        Ok(())
    }
}

impl CodegenPlan {
    // Elaboration.v:solve_exact describes the intersection upstream. Check
    // membership again after all edits; unpinned coordinates impose no test.
    pub(super) fn check_constraints(&self, tuning: &PlanConstraints) -> Result<()> {
        tuning.check_serial(&self.serial)?;
        tuning.check_parallel(self.parallel.as_ref())?;
        tuning.check_device(&self.scheduling, &self.maintenance, self.sweep)
    }
}

/// Backend graph outputs contain only invocation packets, never replacement
/// decisions. All packets are checked against the input, even for a graph
/// which uses none of the standard library operations.
pub struct SerialProgram {
    pub push: Vec<usize>,
}
pub struct ParallelProgram {
    pub budgets: Vec<cq_datalog_partition::ChunkBudget>,
}
#[derive(Default)]
pub struct ExpansionPlan {
    pub factors: Vec<usize>,
    pub splits: Vec<usize>,
    pub shares: Vec<usize>,
    pub resume_passes: Vec<(usize, u32)>,
}
pub struct GpuProgram {
    pub expansion: ExpansionPlan,
    pub overrides: Vec<usize>,
}

fn pushes(plan: &SerialPlans) -> impl Iterator<Item = usize> + '_ {
    plan.iter()
        .filter_map(|(&v, s)| (s.execution_model == ExecutionModel::Push).then_some(v))
}

fn overrides(plan: &GpuPlan) -> impl Iterator<Item = usize> + '_ {
    plan.scheduling
        .iter()
        .filter_map(|(&v, s)| (!s.reserve_previous_output || !s.distribute_roots).then_some(v))
}

impl GpuPlan {
    fn expansion(&self) -> Result<ExpansionPlan> {
        let mut e = ExpansionPlan::default();
        for &v in &self.order {
            let s = self
                .scheduling
                .get(&v)
                .ok_or_else(|| error(format!("missing device variant {v}")))?;
            if s.factor_root {
                e.factors.push(v);
            }
            if s.split_levels {
                e.splits.push(v);
            }
            match s.expansion_pool {
                ExpansionPolicy::Shared => e.shares.push(v),
                ExpansionPolicy::ResumePasses(n) => e.resume_passes.push((v, n)),
                ExpansionPolicy::Private => (),
            }
        }
        Ok(e)
    }
}

impl SerialProgram {
    fn check(&self, selected: &SerialPlans) -> Result<()> {
        if !self.push.iter().copied().eq(pushes(selected)) {
            return Err(error("serial fork disagrees with selected delivery"));
        }
        Ok(())
    }
}

impl ParallelProgram {
    fn check(&self, selected: &ParallelPlan) -> Result<()> {
        if !self
            .budgets
            .iter()
            .map(|b| (b.variant, b.per_worker))
            .eq(selected
                .variants
                .iter()
                .map(|(&v, s)| (v, s.chunks_per_worker)))
        {
            return Err(error("partition owner or scan policy mismatch"));
        }
        Ok(())
    }
}

impl GpuProgram {
    fn check(&self, selected: &GpuPlan) -> Result<()> {
        let mut factors = self.expansion.factors.iter();
        let mut splits = self.expansion.splits.iter();
        let mut shares = self.expansion.shares.iter();
        let mut resume_passes = self.expansion.resume_passes.iter();
        for &v in &selected.order {
            let s = selected
                .scheduling
                .get(&v)
                .ok_or_else(|| error(format!("missing device variant {v}")))?;
            if (s.factor_root && factors.next() != Some(&v))
                || (s.split_levels && splits.next() != Some(&v))
                || match s.expansion_pool {
                    ExpansionPolicy::Shared => shares.next() != Some(&v),
                    ExpansionPolicy::ResumePasses(n) => resume_passes.next() != Some(&(v, n)),
                    ExpansionPolicy::Private => false,
                }
            {
                return Err(error(format!("device expansion mismatch for variant {v}")));
            }
        }
        if factors.len() + splits.len() + shares.len() + resume_passes.len() != 0
            || !self.overrides.iter().copied().eq(overrides(selected))
        {
            return Err(error(
                "device graph disagrees with selected expansion or overrides",
            ));
        }
        Ok(())
    }
}

type View<A, B> = Observation<Rc<A>, B, TargetContext, ExportError>;
type Link<A, B, C> = Pass<(Rc<A>, B), C, TargetContext, ExportError>;

fn require(goal: &TargetContext, target: Target) -> Result<()> {
    if goal.target != target {
        return Err(error("operation does not implement the selected target"));
    }
    Ok(())
}

// Graph.v:observe_join_fusion — each stock graph observes its input, then
// consumes the owner and observation together. A failed observation cannot
// be treated as an empty queue. Each checked pass supplies its own witness.
pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.analysis("find_push_rules", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::Cpu)?;
            Ok(View::<SerialPlans, Vec<usize>>::checked(
                |_, plan| Ok(pushes(plan).collect()),
                |_, plan, ids| {
                    if !ids.iter().copied().eq(pushes(plan)) {
                        return Err(error("streaming queue without a push terminal"));
                    }
                    Ok(())
                },
            ))
        })
    })?;
    lib.binary_pass("compile_serial", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::Cpu)?;
            Ok(Link::<SerialPlans, Vec<usize>, SerialProgram>::checked(
                |_, (plan, _)| Ok(Rc::clone(plan)),
                |(_, push), _| Ok(SerialProgram { push }),
                |_, selected, program| program.check(selected),
            ))
        })
    })?;
    lib.analysis("chunks_per_worker", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::CpuPar)?;
            Ok(
                View::<ParallelPlan, Vec<cq_datalog_partition::ChunkBudget>>::checked(
                    |_, plan| Ok(plan.budgets().collect()),
                    |_, _, budgets| {
                        if budgets.iter().any(|b| {
                            !(1..=cq_datalog_partition::MAX_CHUNKS_PER_WORKER)
                                .contains(&b.per_worker)
                        }) {
                            return Err(error("invalid chunk budget"));
                        }
                        Ok(())
                    },
                ),
            )
        })
    })?;
    lib.binary_pass("partition_scans", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::CpuPar)?;
            Ok(Link::<
                ParallelPlan,
                Vec<cq_datalog_partition::ChunkBudget>,
                ParallelProgram,
            >::checked(
                |_, (plan, _)| Ok(Rc::clone(plan)),
                |(_, budgets), _| Ok(ParallelProgram { budgets }),
                |_, selected, program| program.check(selected),
            ))
        })
    })?;
    lib.analysis("plan_expansion", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::Gpu)?;
            Ok(View::<GpuPlan, ExpansionPlan>::checked(
                |_, plan| plan.expansion(),
                |_, plan, e| {
                    for &(v, n) in &e.resume_passes {
                        if n < 2 || !plan.scheduling[&v].distribute_roots {
                            return Err(error(format!("invalid resume_passes for variant {v}")));
                        }
                    }
                    Ok(())
                },
            ))
        })
    })?;
    lib.binary_pass("compile_gpu", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::Gpu)?;
            Ok(Link::<GpuPlan, ExpansionPlan, GpuProgram>::checked(
                |_, (plan, _)| Ok(Rc::clone(plan)),
                |(selected, expansion), _| {
                    Ok(GpuProgram {
                        expansion,
                        overrides: overrides(&selected).collect(),
                    })
                },
                |_, selected, program| program.check(selected),
            ))
        })
    })?;
    Ok(lib)
}

type Select = fn(&PlanningContext<'_, '_>) -> Result<Resolved>;
type Lower = dyn Fn(&LoweringContext<'_>, Resolved) -> Result<CodegenPlan>;

/// A vocabulary can link any provider without exposing its private IRs.
#[derive(Clone, Copy)]
pub struct Registration {
    target: Target,
    check_incumbent: fn(&round::Program, &round::Program) -> Result<()>,
    graph: &'static str,
    entry: &'static str,
    select: Select,
    compile: fn(&Library, &str) -> Result<Box<Lower>>,
}

pub fn register<P: Provider>() -> Registration {
    Registration {
        target: P::TARGET,
        check_incumbent: P::check_incumbent,
        graph: P::GRAPH,
        entry: P::ENTRY,
        select: |env| Resolved::resolve::<P>(env, P::select),
        compile: |lib, source| {
            // Elaboration.v:elaborate checks nominal connectivity, not a
            // semantic law. Fix both ports before erasing the graph's type.
            let graph = lib.compile_graph::<Rc<P::Plan>, P::Program, _>(
                TargetContext { target: P::TARGET },
                source,
            )?;
            Ok(Box::new(
                move |env: &LoweringContext<'_>, selected: Resolved| {
                    let plan = selected.into_shared::<P>()?;
                    let program = graph(Rc::clone(&plan))?;
                    // Contracts.v:guard_exact — reject or forward the very same
                    // residual, even if every edge accepted. identical_emission
                    // separately requires equal residuals and a shared emitter.
                    P::check(&program, &plan)?;
                    P::emit(env, reclaim(plan)?, program)
                },
            ))
        },
    }
}

// Only the stock library assigns default providers to export targets.
impl From<Target> for Registration {
    fn from(target: Target) -> Self {
        match target {
            Target::Cpu => register::<Serial>(),
            Target::CpuPar => register::<Parallel>(),
            Target::Gpu => register::<Gpu>(),
        }
    }
}

pub fn graph(provider: impl Into<Registration>) -> &'static str {
    provider.into().graph
}

/// A compiled graph can be reused across candidates of the same target.
pub struct Compiler {
    provider: Registration,
    lower: Box<Lower>,
}

impl Compiler {
    pub fn new(provider: impl Into<Registration>, lib: &Library, source: &str) -> Result<Self> {
        let provider = provider.into();
        Ok(Self {
            provider,
            lower: (provider.compile)(lib, source)?,
        })
    }

    pub fn standard(target: Target) -> Result<Self> {
        let provider = Registration::from(target);
        Self::new(provider, &library()?, provider.graph)
    }

    pub fn check_incumbent(&self, input: &super::PlannerInput) -> Result<()> {
        if input.configuration.target != self.provider.target {
            return Err(error("graph export belongs to another target"));
        }
        crate::cost::advice::check_incumbent(input, self.provider.check_incumbent)
    }

    pub fn select(&self, env: &PlanningContext<'_, '_>) -> Result<Resolved> {
        (self.provider.select)(env)
    }

    pub fn lower(&self, env: &LoweringContext<'_>, selected: Resolved) -> Result<CodegenPlan> {
        if !Rc::ptr_eq(env.solution, &selected.solution) {
            return Err(error("physical plan belongs to another solved program"));
        }
        (self.lower)(env, selected)
    }

    pub fn compose(&self, env: &PlanningContext<'_, '_>) -> Result<CodegenPlan> {
        env.compose(self.provider.select, |cx, plan| self.lower(cx, plan))
    }
}

/// An optional whole-program graph is outside the search: elaborate it once,
/// then bind each candidate's constraints against the original export.
pub fn parse(target: Target, source: &str) -> Result<(Compiler, Strategy)> {
    parse_with(target, source, &Library::standard()?, &library()?)
}

/// Link application-supplied vocabularies without extending the parser.
/// The rule and whole-program scopes have independent operation tables.
pub fn parse_with(
    provider: impl Into<Registration>,
    source: &str,
    rules: &Library,
    operations: &Library,
) -> Result<(Compiler, Strategy)> {
    let provider = provider.into();
    let entry = syn::parse_str::<syn::Ident>(provider.entry)?;
    let (backend, strategy) = (|p: ParseStream| {
        let backend = if p.peek(syn::Ident)
            && p.peek2(syn::token::Paren)
            && p.peek3(syn::token::Brace)
            && p.fork().parse::<syn::Ident>()? == entry
        {
            p.parse::<syn::Ident>()?;
            let input;
            syn::parenthesized!(input in p);
            let arg = input.parse::<syn::Ident>()?;
            if !input.is_empty() {
                return Err(input.error("expected one backend input"));
            }
            let body;
            syn::braced!(body in p);
            let nodes = body.parse::<proc_macro2::TokenStream>()?;
            Some(quote::quote!(fn(#arg) { #nodes }).to_string())
        } else {
            None
        };
        Ok((backend, rules.block(p, 0, &[])?))
    })
    .parse_str(source)?;
    let compiler = Compiler::new(
        provider,
        operations,
        backend.as_deref().unwrap_or(provider.graph),
    )?;
    Ok((compiler, strategy))
}

pub mod printer;

/// Query plans use source relations. Pass graphs are compiler definitions,
/// not part of a rule's execution plan.
pub fn schedule(input: &super::PlannerInput, plan: &PhysicalPlan) -> Result<String> {
    printer::Printer::standard().render(input, plan)
}
