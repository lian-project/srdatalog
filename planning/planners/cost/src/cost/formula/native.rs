//! Compiler input is a solved plan, never a partially filled macro configuration.
//! The stock operations are ordinary library entries, not syntax. A compiler
//! can add intermediate representations without changing the interpreter.
use crate::export::CheckInput;

use super::{
    CodegenPlan, ExecutionModel, ExpansionPolicy, GpuRulePlan, LoweringContext, MergePolicy,
    Origin, ParallelPlan, PhysicalPlan, PlanConstraints, PlanningContext, Recursion, Result,
    SerialPlan, Target, device, emit, error, parallel, round,
    schedule::{Decisions, Library, OrderPolicy, Schedule, Strategy, TargetContext},
    tuning,
};
use cq_cost_model::record::{ExportError, PlannerInput};
use cq_schedule::{contract::{Observation, Pass}, symbolic::{Completed, Scope, Search}};
use cq_schedule_graph::{Backend, CheckedProgram};
use std::{
    any::{Any, TypeId},
    borrow::Borrow,
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    rc::Rc,
};
use syn::parse::{Nothing, ParseStream, Parser};

pub type SerialPlans = BTreeMap<usize, SerialPlan>;
pub use super::device::GpuPlan;

/// Validated graph export. Reconstructing the authored Round is one
/// implementation of the replay obligation, not a law of all providers.
pub struct Incumbent<'a>(&'a PlannerInput);

impl<'a> Incumbent<'a> {
    pub fn input(&self) -> &'a PlannerInput { self.0 }

    pub fn reconstruct(
        self,
        compare: impl FnOnce(&round::Program, &round::Program) -> Result<()>,
    ) -> Result<()> {
        crate::cost::advice::check_incumbent(self.0, compare)
    }
}

/// A compiler supplies both ends of a typed graph. Only selection and
/// validation see planning facts. The graph gets `Rc<Plan>` and must return
/// a `Program` implementing that exact decision, without retaining it.
///
/// `Contracts.v:checked` also requires a local preservation law. Rust checks
/// acceptance, not that law: the provider must justify its representation
/// and emitter, and must not mutate the shared decision through interior state.
pub trait Provider: for<'a> Backend<Context<'a> = LoweringContext<'a>, Error = ExportError> {
    /// Check compatibility before any input-dependent proposal or selection.
    fn check_input(input: &PlannerInput) -> Result<()>;
    /// Name of this provider's optional top-level function definition.
    const ENTRY: &'static str = "backend";

    /// Joint search must not discard graph-only transformations. Providers
    /// with a distinct physical representation must reconstruct and check it
    /// against the entire recording, not just the logical source.
    fn check_incumbent(record: Incumbent<'_>) -> Result<()>;

    fn select(env: &PlanningContext<'_, '_>) -> Result<Self::Plan>;
    /// The optional macro front end asks the provider for named families.
    /// The ordinal is a secondary preference, not a cross-machine time.
    /// Private objectives and packets can use `PlanSearch` directly.
    fn alternatives<'s>(
        _env: &'s PlanningContext<'_, '_>, _sites: &'s Exploration,
    ) -> Result<Search<'s, (Self::Plan, usize), ExportError>> {
        Err(error("this provider has no registered physical families"))
    }
    fn validate(env: &PlanningContext<'_, '_>, plan: &Self::Plan) -> Result<()>;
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
        P::check_input(env.input)?;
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
        Rc::try_unwrap(self.into_shared::<P>()?).map_err(|_| error("selected plan is shared"))
    }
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

/// Only the three built-in macro providers require an exact recording target.
fn recording(input: &PlannerInput, target: Target) -> Result<()> {
    if input.configuration.target != target {
        return Err(error("physical plan does not implement the selected target"));
    }
    Ok(())
}

/// Requested coordinates are provider names, not grammar productions.
/// Each reached solver validates its own namespace, independently of pins.
#[derive(Default)]
pub struct Exploration(BTreeSet<String>);

impl Exploration {
    pub fn request(&mut self, name: String) -> Result<()> {
        if name.is_empty() || name.contains('=') || !self.0.insert(name.clone()) {
            return Err(error(format!("empty, invalid or duplicate physical site `{name}`")));
        }
        Ok(())
    }

    pub fn is_empty(&self) -> bool { self.0.is_empty() }

    pub fn site(&self, name: String) -> Option<String> {
        self.0.contains(&name).then_some(name)
    }

    pub fn validate(&self, mut accepts: impl FnMut(&str) -> bool) -> Result<()> {
        for name in &self.0 {
            if !accepts(name) {
                return Err(error(format!("unknown physical site `{name}`")));
            }
        }
        Ok(())
    }
}

fn coordinate(site: &str, prefix: &str) -> Option<usize> {
    let suffix = site.strip_prefix(prefix)?;
    let id: usize = suffix.parse().ok()?;
    (suffix == id.to_string()).then_some(id)
}

pub struct Serial;

impl Provider for Serial {
    fn check_input(input: &PlannerInput) -> Result<()> {
        recording(input, Self::GOAL.target)
    }

    fn check_incumbent(record: Incumbent<'_>) -> Result<()> {
        record.reconstruct(|recorded, serial| {
            if recorded != serial {
                return Err(error("recorded Round differs from the reconstructed Round"));
            }
            Ok(())
        })
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<SerialPlans> {
        tuning::serial(env)
    }

    fn alternatives<'s>(
        env: &'s PlanningContext<'_, '_>, sites: &'s Exploration,
    ) -> Result<Search<'s, (SerialPlans, usize), ExportError>> {
        let local = Self::select(env)?;
        sites.validate(|s| coordinate(s, "delivery:").is_some_and(|v| local.contains_key(&v)))?;
        Ok(tuning::serial_plans(env, |v| sites.site(format!("delivery:{v}")))?.then(move |plan| {
            let distance = plan.iter().filter(|(v, row)| {
                local[v].execution_model != row.execution_model
            }).count();
            Ok((plan, distance))
        }))
    }

    fn validate(env: &PlanningContext<'_, '_>, variants: &SerialPlans) -> Result<()> {
        if !covers(rules(env), variants.len(), |(v, _)| {
            variants.contains_key(&v)
        }) {
            return Err(error("serial plan does not cover the rule variants"));
        }
        env.constraints().check_plan(variants)
    }
}

impl Backend for Serial {
    type Error = ExportError;
    type Context<'a> = LoweringContext<'a>;
    type Plan = SerialPlans;
    type Program = SerialProgram;
    type Goal = TargetContext;
    type Output = CodegenPlan;
    const GOAL: TargetContext = TargetContext { target: Target::Cpu };
    const GRAPH: &'static str = "fn(selected) {
    streaming <- find_push_rules(&selected);
    program <- compile_serial(selected, streaming);
    return program;
}";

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
    fn check_input(input: &PlannerInput) -> Result<()> {
        recording(input, Self::GOAL.target)
    }

    fn check_incumbent(record: Incumbent<'_>) -> Result<()> {
        record.reconstruct(parallel::check_incumbent)
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<ParallelPlan> {
        parallel::select(env)
    }

    fn alternatives<'s>(
        env: &'s PlanningContext<'_, '_>, sites: &'s Exploration,
    ) -> Result<Search<'s, (ParallelPlan, usize), ExportError>> {
        let local = Self::select(env)?;
        sites.validate(|s| coordinate(s, "scan:").is_some_and(|v| local.variants.contains_key(&v)))?;
        Ok(parallel::plans(env, |v| sites.site(format!("scan:{v}")))?.then(move |plan| {
            let distance = plan.variants.iter().filter(|(v, row)| {
                let old = &local.variants[v];
                old.grain_size != row.grain_size || old.chunks_per_worker != row.chunks_per_worker
                    || old.sequential_threshold != row.sequential_threshold
            }).count();
            Ok((plan, distance))
        }))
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
        env.constraints().check_plan(policy)
    }
}

impl Backend for Parallel {
    type Error = ExportError;
    type Context<'a> = LoweringContext<'a>;
    type Plan = ParallelPlan;
    type Program = ParallelProgram;
    type Goal = TargetContext;
    type Output = CodegenPlan;
    const GOAL: TargetContext = TargetContext { target: Target::CpuPar };
    const GRAPH: &'static str = "fn(selected) {
    budgets <- chunks_per_worker(&selected);
    program <- partition_scans(selected, budgets);
    return program;
}";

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
    fn alternatives<'s>(
        env: &'s PlanningContext<'_, '_>, sites: &'s Exploration,
    ) -> Result<Search<'s, (GpuPlan, usize), ExportError>> {
        use device::DeviceChoice;
        let local = Self::select(env)?;
        sites.validate(|s| {
            coordinate(s, "expansion:").is_some_and(|v| local.scheduling.contains_key(&v))
                || s.strip_prefix("maintenance:").is_some_and(|k| local.maintenance.contains_key(k))
                || coordinate(s, "cycle:").is_some_and(|v| {
                    (0..env.planned.context.strata.len()).any(|i| {
                        round::cycle::recognize(env.planned, i).is_some_and(|c| c.variant == v)
                    })
                })
        })?;
        let plans = device::plans(env, |choice| sites.site(match choice {
            DeviceChoice::Rule(v) => format!("expansion:{v}"),
            DeviceChoice::Cycle(v) => format!("cycle:{v}"),
            DeviceChoice::Maintenance(k) => format!("maintenance:{k}"),
        }))?;
        Ok(plans.then(move |plan| {
            let rules = plan.scheduling.iter().filter(|(v, row)| {
                let old = &local.scheduling[v];
                old.factor_root != row.factor_root || old.split_levels != row.split_levels
                    || old.expansion_pool != row.expansion_pool || old.recursion != row.recursion
                    || old.distribute_roots != row.distribute_roots
                    || old.reserve_previous_output != row.reserve_previous_output
            }).count();
            let owners = plan.maintenance.iter().filter(|(k, row)| {
                local.maintenance[*k].ratio != row.ratio
            }).count();
            Ok((plan, rules + owners))
        }))
    }

    fn check_input(input: &PlannerInput) -> Result<()> {
        recording(input, Self::GOAL.target)
    }

    #[cfg(feature = "device-replay")]
    fn check_incumbent(record: Incumbent<'_>) -> Result<()> {
        record.reconstruct(device::check_incumbent)
    }

    #[cfg(not(feature = "device-replay"))]
    fn check_incumbent(_: Incumbent<'_>) -> Result<()> {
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
                    && round::seminaive::factorized_delta(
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
            if (s.recursion == Some(Recursion::BitvectorClosure) && !device.sweep)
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
        env.constraints().check_plan(&device.scheduling)?;
        env.constraints().check_device(&device.maintenance, device.driver())
    }
}

impl Backend for Gpu {
    type Error = ExportError;
    type Context<'a> = LoweringContext<'a>;
    type Plan = GpuPlan;
    type Program = GpuProgram;
    type Goal = TargetContext;
    type Output = CodegenPlan;
    const GOAL: TargetContext = TargetContext { target: Target::Gpu };
    const GRAPH: &'static str = "fn(selected) {
    pools <- plan_expansion(&selected);
    program <- compile_gpu(selected, pools);
    return program;
}";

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

    // The printer has one global bit-vector closure switch. Adaptive propagation and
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
                            propagation.is_some() == (s.recursion == Some(Recursion::BitvectorClosure))
                        } else {
                            propagation.is_some_and(|p| p.guarded_input(planned) || p.functional(planned))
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
    fn check_device(
        &self,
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
        Ok(())
    }
}

impl CodegenPlan {
    // Elaboration.v:solve_exact describes the intersection upstream. Check
    // membership again after all edits; unpinned coordinates impose no test.
    pub(super) fn check_constraints(&self, tuning: &PlanConstraints) -> Result<()> {
        tuning.check_rules(self)?;
        tuning.check_device(&self.maintenance, self.sweep)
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
    pub fn expansion(&self) -> Result<ExpansionPlan> {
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
    pub fn check(&self, selected: &SerialPlans) -> Result<()> {
        if !self.push.iter().copied().eq(pushes(selected)) {
            return Err(error("serial fork disagrees with selected delivery"));
        }
        Ok(())
    }
}

impl ParallelProgram {
    pub fn check(&self, selected: &ParallelPlan) -> Result<()> {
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
    pub fn check(&self, selected: &GpuPlan) -> Result<()> {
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
    let mut lib = serial_operations()?;
    lib.install("", parallel_operations()?)?;
    lib.install("", device_operations()?)?;
    Ok(lib)
}

pub fn serial_operations() -> Result<Library> {
    let mut lib = Library::default();
    // Graph.observe_join_fusion: compute the same ordered queue in one
    // pass, without a separate observation slot in the compiler graph.
    lib.pass("assemble_serial", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|goal: &TargetContext, _: &mut Decisions| {
            require(goal, Target::Cpu)?;
            Ok(Pass::<Rc<SerialPlans>, SerialProgram, TargetContext, ExportError>::checked(
                |_, plan| Ok(Rc::clone(plan)),
                |plan, _| Ok(SerialProgram { push: pushes(&plan).collect() }),
                |_, plan, packet| packet.check(plan),
            ))
        })
    })?;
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
    Ok(lib)
}

pub fn parallel_operations() -> Result<Library> {
    let mut lib = Library::default();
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
    Ok(lib)
}

pub fn device_operations() -> Result<Library> {
    let mut lib = Library::default();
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
type Families = for<'s> fn(&'s PlanningContext<'_, '_>, &'s Exploration)
    -> Result<Search<'s, (Resolved, usize), ExportError>>;
type Lower<O> = dyn Fn(&LoweringContext<'_>, Resolved) -> Result<O>;
// Erase a checked packet only after pairing it with its own consuming
// emitter. Neither a raw plan nor an unchecked packet can be substituted.
type Emit<O> = Box<dyn FnOnce(&LoweringContext<'_>) -> Result<O>>;
type Explore<O> = dyn Fn(Resolved) -> Result<Search<'static, Emit<O>, ExportError>>;

enum Implementation<O> {
    Fixed(Box<Lower<O>>),
    Search(BackendSearch<O>),
}

pub(crate) struct BackendSearch<O> {
    sites: Exploration,
    families: Families,
    explore: Box<Explore<O>>,
}

/// Erase private graph ports, but never the public result type.
pub struct Registration<O> {
    check_input: fn(&PlannerInput) -> Result<()>,
    check_incumbent: fn(Incumbent<'_>) -> Result<()>,
    graph: &'static str,
    entry: &'static str,
    select: Select,
    families: Families,
    compile: fn(&Library, &str) -> Result<Box<Lower<O>>>,
    search: fn(&Library, &str) -> Result<Box<Explore<O>>>,
}

// Registration contains only function pointers and names, even for linear O.
impl<O> Copy for Registration<O> {}
impl<O> Clone for Registration<O> {
    fn clone(&self) -> Self { *self }
}

impl<O> Registration<O> {
    fn check_record(&self, input: &PlannerInput) -> Result<()> {
        input.check()?;
        (self.check_input)(input)?;
        (self.check_incumbent)(Incumbent(input))
    }
}

pub fn register<P: Provider>() -> Registration<P::Output> {
    Registration {
        check_input: P::check_input,
        check_incumbent: P::check_incumbent,
        graph: P::GRAPH,
        entry: P::ENTRY,
        select: |env| Resolved::resolve::<P>(env, P::select),
        families: |env, sites| {
            if sites.is_empty() {
                return Ok(Search::pure((Resolved::resolve::<P>(env, P::select)?, 0)));
            }
            P::check_input(env.input)?;
            Ok(P::alternatives(env, sites)?.then(|(plan, rank)| {
                Ok((Resolved::new::<P>(env, plan)?, rank))
            }))
        },
        search: |lib, source| {
            let explore = lib.search_backend::<P>(source)?;
            Ok(Box::new(move |plan| {
                Ok(explore(plan.into_shared::<P>()?).then(|packet| {
                    let emit: Emit<P::Output> = Box::new(move |cx| packet.emit(cx));
                    Ok(emit)
                }))
            }))
        },
        compile: |lib, source| {
            // Elaboration.v:elaborate checks nominal connectivity, not a
            // semantic law. Fix both ports before erasing the graph's type.
            let lower = lib.compile_backend::<P>(source)?;
            Ok(Box::new(move |env: &LoweringContext<'_>, selected: Resolved| {
                lower(env, selected.into_shared::<P>()?)
            }))
        },
    }
}

// Only the stock library assigns default providers to export targets.
impl From<Target> for Registration<CodegenPlan> {
    fn from(target: Target) -> Self {
        match target {
            Target::Cpu => register::<Serial>(),
            Target::CpuPar => register::<Parallel>(),
            Target::Gpu => register::<Gpu>(),
        }
    }
}

pub fn graph<O>(provider: impl Into<Registration<O>>) -> &'static str {
    provider.into().graph
}

/// A compiled graph can be reused across compatible recordings.
pub struct Compiler<O> {
    provider: Registration<O>,
    implementation: Implementation<O>,
}

impl Compiler<CodegenPlan> {
    pub fn standard(target: Target) -> Result<Self> {
        let provider = Registration::from(target);
        Self::new(provider, &library()?, provider.graph)
    }
}

impl<O> Compiler<O> {
    pub fn new(provider: impl Into<Registration<O>>, lib: &Library, source: &str) -> Result<Self> {
        let provider = provider.into();
        Ok(Self {
            provider,
            implementation: Implementation::Fixed((provider.compile)(lib, source)?),
        })
    }

    pub fn check_incumbent(&self, input: &PlannerInput) -> Result<()> {
        self.provider.check_record(input)
    }

    pub fn select(&self, env: &PlanningContext<'_, '_>) -> Result<Resolved> {
        (self.provider.select)(env)
    }

    pub fn lower(&self, env: &LoweringContext<'_>, selected: Resolved) -> Result<O> {
        if !Rc::ptr_eq(env.solution, &selected.solution) {
            return Err(error("physical plan belongs to another solved program"));
        }
        match &self.implementation {
            Implementation::Fixed(lower) => lower(env, selected),
            Implementation::Search(_) => Err(error("backend choices require a search or replay")),
        }
    }

    pub(crate) fn alternatives(&self) -> Option<&BackendSearch<O>> {
        match &self.implementation {
            Implementation::Fixed(_) => None,
            Implementation::Search(search) => Some(search),
        }
    }

    pub fn compose(&self, env: &PlanningContext<'_, '_>) -> Result<O> {
        env.compose(self.provider.select, |cx, plan| self.lower(cx, plan))
    }
}

struct Frame<I, T> {
    input: I,
    solution: super::Solution,
    checks: T,
}

impl<I: Borrow<PlannerInput>, T> Frame<I, T> {
    fn lowering(&self) -> LoweringContext<'_> {
        let input = self.input.borrow();
        LoweringContext {
            source: &input.source,
            target: input.configuration.target,
            recorded: &self.solution.recorded,
            planned: &self.solution.compiled.1,
            orders: &self.solution.compiled.0,
            solution: &self.solution.identity,
        }
    }

    fn take(frame: Rc<Self>) -> Result<Self> {
        Rc::try_unwrap(frame).map_err(|_| error("backend alternatives are still live"))
    }
}

/// Unlike a typed provider, the macro adapter edits the emitted assembly.
/// Keep those edits and output checks with the solved input until selection.
pub(crate) struct MacroCandidate<I> {
    frame: Rc<Frame<I, Rc<Schedule>>>,
    emit: Emit<CodegenPlan>,
    preference: usize,
}

impl<I: Borrow<PlannerInput>> MacroCandidate<I> {
    pub(crate) fn score(&self) -> (&cq_cost_model::AdviceReport, usize) {
        (&self.frame.solution.report, self.preference)
    }

    pub(crate) fn finish(self) -> Result<super::MacroProgram> {
        let frame = Frame::take(self.frame)?;
        let assembly = (self.emit)(&frame.lowering())?;
        let variants = frame.solution.compiled.1.storage.seminaive.variants.len();
        frame.checks.finish_macro(frame.input.borrow(), frame.solution.report, variants, assembly)
    }
}

impl BackendSearch<CodegenPlan> {
    pub(crate) fn plans<'a, I: Borrow<PlannerInput> + Clone + 'a>(
        &'a self,
        input: I,
        evidence: &'a cq_evidence::DatasetEvidence,
        profile: Option<&'a super::Profile>,
        space: super::Space,
        rules: &'a Library,
        manual: Strategy,
    ) -> Result<Search<'a, MacroCandidate<I>, ExportError>> {
        // Borrow a single recording or share an owned export by Rc. Bind
        // once per term, not once per graph leaf. The only way to construct
        // the frame and packet is from this same call to the solver.
        let terms = crate::selection::candidates(
            input.clone(), evidence, profile, space, rules, manual, move |record, term| {
                term.check_input::<CodegenPlan>(record)?;
                let input = input.clone();
                Ok(Search::scoped(move |scope| {
                    let term = Rc::new(term);
                    let inputs = super::Inputs::Linked(&term);
                    let policy = term.request::<super::schedule::OrderSearch>().and_then(|s| s.policy());
                    let problem = match super::problem(input.borrow(), evidence, profile, space, &inputs) {
                        Ok(problem) => problem,
                        Err(e) => return scope.run(Search::lift(Err(e))),
                    };
                    let mut history = None;
                    let solver = match problem.prepare(&mut history) {
                        Ok(solver) => solver,
                        Err(e) => return scope.run(Search::lift(Err(e))),
                    };
                    solve_scoped(&solver, policy, scope, |solution, proposals, scope| {
                        let frame = Rc::new(Frame { input: input.clone(), solution, checks: Rc::clone(&term) });
                        let env = frame.solution.context(frame.input.borrow(),
                            super::Inputs::Linked(&frame.checks), proposals);
                        let plans = match (self.families)(&env, &self.sites) {
                            Ok(tree) => tree,
                            Err(e) => return scope.run(Search::invalid(e.0)),
                        };
                        scope.run(plans.bind(|(plan, preference)| {
                            let frame = Rc::clone(&frame);
                            match (self.explore)(plan) {
                                Ok(packets) => packets.then(move |emit| Ok(MacroCandidate {
                                    frame: Rc::clone(&frame), emit, preference,
                                })),
                                Err(e) => Search::lift(Err(e)),
                            }
                        }))
                    })
                }))
            },
        )?;
        Ok(terms.bind(|packets| packets))
    }
}

// The solver lends proposals only to its success continuation. Transfer
// the scope exactly once, either there or on setup error. Both the typed
// and macro front ends thus share one valuation across physical choices.
fn solve_scoped<'s, T>(
    solver: &super::Solver<'_>, policy: Option<&dyn OrderPolicy>,
    scope: Scope<'s, T, ExportError>,
    run: impl FnOnce(super::Solution, &super::Proposals<'_>, Scope<'s, T, ExportError>)
        -> Completed<'s, ExportError>,
) -> Completed<'s, ExportError> {
    let mut pending = Some(scope);
    match super::solve_using(solver, policy, |solution, proposals| {
        Ok(run(solution, proposals, pending.take().unwrap()))
    }) {
        Ok(done) => done,
        Err(e) => pending.unwrap().run(Search::lift(Err(e))),
    }
}

// Preserve the entire application recording while lending just the
// relational projection to the Datalog solver. No Clone bound on R.
struct Recording<R>(Rc<R>);

impl<R: Borrow<PlannerInput>> Borrow<PlannerInput> for Recording<R> {
    fn borrow(&self) -> &PlannerInput { self.0.as_ref().borrow() }
}

impl<R> Clone for Recording<R> {
    fn clone(&self) -> Self { Self(Rc::clone(&self.0)) }
}

type CheckedFrame<R> = Rc<Frame<Recording<R>, Rc<Schedule>>>;

/// A complete, priced-as-one candidate. Its recorded and planned programs
/// cannot be swapped for another solution when the winner is emitted.
pub struct Candidate<P: Provider, R = PlannerInput> {
    frame: CheckedFrame<R>,
    packet: CheckedProgram<P>,
}

impl<P: Provider, R: Borrow<PlannerInput>> Candidate<P, R> {
    pub fn recording(&self) -> &R { &self.frame.input.0 }

    pub fn report(&self) -> &cq_cost_model::AdviceReport {
        &self.frame.solution.report
    }

    pub fn plan(&self) -> &P::Plan {
        self.packet.plan()
    }

    pub fn program(&self) -> &P::Program {
        self.packet.program()
    }

    /// Return the original recording, solver evidence and checked output to
    /// the application's report encoder. Never serialize a stock projection
    /// in place of the identity of a richer input.
    pub fn emit_with<O>(
        self, encode: impl FnOnce(R, cq_cost_model::AdviceReport, P::Output) -> Result<O>,
    ) -> Result<O> {
        let frame = Frame::take(self.frame)?;
        let output = self.packet.emit(&frame.lowering())?;
        frame.checks.check_output(&output)?;
        let record = Rc::try_unwrap(frame.input.0)
            .map_err(|_| error("recording is still shared after selection"))?;
        encode(record, frame.solution.report, output)
    }
}

impl<P: Provider> Candidate<P> {
    pub fn emit(self) -> Result<(cq_cost_model::AdviceReport, P::Output)> {
        self.emit_with(|_, report, output| Ok((report, output)))
    }
}

impl<P: Provider<Output = CodegenPlan>> Candidate<P> {
    /// Encode the complete macro ABI, including variant routes which do
    /// not live in `CodegenPlan::program` until residualization. The typed
    /// search already applied its edits before validating the physical plan.
    pub fn emit_macro(self) -> Result<PhysicalPlan> {
        use cq_schedule::policy::Residualize;
        let variants = self.frame.solution.compiled.1.storage.seminaive.variants.len();
        let checks = Rc::clone(&self.frame.checks);
        self.emit_with(|record, report, code| {
            super::macro_plan(report, code, variants, checks.request(), Some(&record.input_hash))?
                .residualize()
        })
    }
}

type Plans<'a, R, A> = dyn for<'s> Fn(&'s R, &'s PlanningContext<'_, '_>)
    -> Result<Search<'s, A, ExportError>> + 'a;

/// A linked backend with a replaceable physical plan generator. The generator
/// sees the solved order, not pins on later graph choices or the price.
pub struct PlanSearch<'a, P: Provider, R = PlannerInput> {
    plans: Box<Plans<'a, R, P::Plan>>,
    validate: Option<fn(&R, &P::Plan) -> Result<()>>,
    compile: Box<dyn Fn(Rc<P::Plan>) -> Search<'static, CheckedProgram<P>, ExportError>>,
}

impl<'a, P: Provider> PlanSearch<'a, P> {
    /// Without an explicit generator retain the provider's local selection.
    pub fn new(operations: &Library, graph: &str) -> Result<Self> {
        Ok(Self {
            plans: Box::new(|_, env| Ok(Search::lift(P::select(env)))),
            validate: None,
            compile: Box::new(operations.search_backend::<P>(graph)?),
        })
    }

    /// A family can borrow the model. Only the selected solution, checked
    /// physical decision and implementing packet escape the search.
    pub fn with_plans(
        mut self,
        generate: impl for<'s> Fn(&'s PlanningContext<'_, '_>)
            -> Result<Search<'s, P::Plan, ExportError>> + 'a,
    ) -> Self {
        self.plans = Box::new(move |_, env| generate(env));
        self
    }
}

impl<'a, P: Provider, R: Borrow<PlannerInput> + 'a> PlanSearch<'a, P, R> {
    /// The decoder must check the private wire format before yielding R.
    /// `Borrow` supplies a stable checked Datalog projection; this adapter
    /// retains R, including any private facts not present in that projection.
    /// Check private plan invariants *after* schedule edits, before lowering.
    pub fn from_records(
        operations: &Library,
        graph: &str,
        generate: impl for<'s> Fn(&'s R, &'s PlanningContext<'_, '_>)
            -> Result<Search<'s, P::Plan, ExportError>> + 'a,
        validate: fn(&R, &P::Plan) -> Result<()>,
    ) -> Result<Self> {
        Ok(Self {
            plans: Box::new(generate), validate: Some(validate),
            compile: Box::new(operations.search_backend::<P>(graph)?),
        })
    }

    pub fn search<'b>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        self.search_by(inputs, evidence, profile, space, rules, manual, |solver, input, term, scope| {
            let policy = term.request::<super::schedule::OrderSearch>().and_then(|s| s.policy());
            self.physical(solver, input, term, policy, scope)
        })
    }

    /// Generate policies before selecting any order. Policies share initial
    /// evidence but not exclusions or prices; revaluation reruns only the
    /// reached policy. Two owners of the same policy slot are a conflict.
    pub fn search_orders<'b, A: OrderPolicy>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
        generate: impl for<'s> Fn(&'s cq_cost_model::Model<'_>, &'s Schedule)
            -> Result<Search<'s, A, ExportError>> + 'b,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        self.search_by(inputs, evidence, profile, space, rules, manual, move |solver, input, term, scope| {
            if term.request::<super::schedule::OrderSearch>().is_some() {
                return scope.run(Search::lift(Err(error("conflicting order policies"))));
            }
            let policies = match generate(&solver.initial.model, term) {
                Ok(tree) => tree,
                Err(e) => return scope.run(Search::invalid(e.0)),
            };
            // PolicySearch.shared_exact: never feed a policy its sibling's
            // exclusions, charges or valuation.
            scope.run(policies.bind(|policy| match policy.validate(input.borrow()) {
                Err(e) => Search::lift(Err(e)),
                Ok(()) => Search::scoped(move |branch| {
                    self.physical(solver, input, term, Some(&policy), branch)
                }),
            }))
        })
    }

    fn search_by<'b>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
        resolve: impl for<'s> Fn(
            &super::Solver<'_>, &Recording<R>, &Rc<Schedule>, Scope<'s, Candidate<P, R>, ExportError>,
        ) -> Completed<'s, ExportError> + 'b,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        let manual = manual.reusable();
        let provider = register::<P>();
        let resolve = Rc::new(resolve);
        inputs.bind(move |input| {
            if let Err(e) = provider.check_record(input.borrow()) {
                return Search::invalid(e.0);
            }
            let input = Recording(Rc::new(input));
            let resolve = Rc::clone(&resolve);
            let terms = crate::selection::candidates(
                input.clone(), evidence, profile, space, rules, manual(),
                move |record, term| {
                    term.check_input::<P::Plan>(record)?;
                    let input = input.clone();
                    let resolve = Rc::clone(&resolve);
                    Ok(Search::scoped(move |scope| {
                        let term = Rc::new(term);
                        let inputs = super::Inputs::Linked(&term);
                        let problem = match super::problem(input.borrow(), evidence, profile, space, &inputs) {
                            Ok(p) => p,
                            Err(e) => return scope.run(Search::lift(Err(e))),
                        };
                        let mut synthesized = None;
                        match problem.prepare(&mut synthesized) {
                            Err(e) => scope.run(Search::lift(Err(e))),
                            Ok(solver) => resolve(&solver, &input, &term, scope),
                        }
                    }))
                },
            );
            match terms {
                Ok(terms) => terms.bind(|plans| plans),
                Err(e) => Search::invalid(e.0),
            }
        })
    }

    fn physical<'s>(
        &self,
        solver: &super::Solver<'_>,
        input: &Recording<R>,
        term: &Rc<Schedule>,
        policy: Option<&dyn OrderPolicy>,
        scope: Scope<'s, Candidate<P, R>, ExportError>,
    ) -> Completed<'s, ExportError> {
        solve_scoped(solver, policy, scope, |solution, proposals, scope| {
            let frame = Rc::new(Frame {
                input: input.clone(), solution, checks: Rc::clone(term),
            });
            let env = frame.solution.context(input.borrow(), super::Inputs::Linked(term), proposals);
            let plans = match (self.plans)(&input.0, &env) {
                Ok(plans) => plans,
                Err(e) => Search::invalid(e.0),
            };
            // Backend.alternatives_exact: edits and validation apply to
            // every reached physical plan, before branching on the graph.
            let checked = plans.then(|mut plan| {
                term.apply(input.borrow(), &mut plan)?;
                P::validate(&env, &plan)?;
                if let Some(validate) = self.validate {
                    validate(&input.0, &plan)?;
                }
                Ok(Rc::new(plan))
            });
            let candidates = checked.bind(|plan| (self.compile)(plan)
                .then(|packet| Ok(Candidate { frame: Rc::clone(&frame), packet })));
            scope.run(candidates)
        })
    }
}

/// Link a fixed function or a producer of whole-program alternatives.
pub fn parse(target: Target, source: &str) -> Result<(Compiler<CodegenPlan>, Strategy)> {
    parse_with(target, source, &Library::standard()?, &library()?)
}

/// Link application-supplied vocabularies without extending the parser.
/// The rule and whole-program scopes have independent operation tables.
pub fn parse_with<O>(
    provider: impl Into<Registration<O>>,
    source: &str,
    rules: &Library,
    operations: &Library,
) -> Result<(Compiler<O>, Strategy)> {
    parse_exploring(provider, source, rules, operations, Exploration::default())
}

/// Physical decisions use the same continuation as a graph strategy, even
/// when the author supplied only one graph or omitted the default graph.
pub fn parse_exploring<O>(
    provider: impl Into<Registration<O>>,
    source: &str,
    rules: &Library,
    operations: &Library,
    sites: Exploration,
) -> Result<(Compiler<O>, Strategy)> {
    let provider = provider.into();
    let entry = syn::parse_str::<syn::Ident>(provider.entry)?;
    let (backend, strategy) = (|p: ParseStream| {
        let backend = if p.peek(syn::Ident)
            && p.peek2(syn::token::Brace)
            && p.fork().parse::<syn::Ident>()? == entry
        {
            p.parse::<syn::Ident>()?;
            let body;
            syn::braced!(body in p);
            let graph = body.parse::<proc_macro2::TokenStream>()?;
            Some((true, graph.to_string()))
        } else if p.peek(syn::Ident)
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
            Some((false, quote::quote!(fn(#arg) { #nodes }).to_string()))
        } else {
            None
        };
        Ok((backend, rules.block(p, 0, &[])?))
    })
    .parse_str(source)?;
    let (branching, graph) = backend.as_ref().map_or((false, provider.graph),
        |(branching, graph)| (*branching, graph.as_str()));
    let compiler = if branching || !sites.is_empty() {
        Compiler {
            provider,
            implementation: Implementation::Search(BackendSearch {
                families: provider.families, sites,
                explore: (provider.search)(operations, graph)?,
            }),
        }
    } else {
        Compiler::new(provider, operations, graph)?
    };
    Ok((compiler, strategy))
}

pub mod printer;

/// Query plans use source relations. Pass graphs are compiler definitions,
/// not part of a rule's execution plan.
pub fn schedule(input: &super::PlannerInput, plan: &PhysicalPlan) -> Result<String> {
    printer::Printer::standard().render(input, plan)
}
