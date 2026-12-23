//! Built-in macro providers, graph operations and target defaults.
use super::{
    Compiler, Exploration, Incumbent, Package, Provider, Registration, Resolved, printer, register,
};
use super::super::{
    CodegenPlan, Column, ExecutionModel, ExpansionPolicy, GpuRulePlan, LoweringContext, MergePolicy, PlanReport,
    HostRates, Origin, ParallelPlan, PhysicalPlan, PlanDetails, PlanningContext, Recursion, Result,
    SerialPlan, Target, device, emit, error, parallel, round,
    schedule::{Decisions, Library, Request, Requests, Strategy, TargetContext, packages},
    tuning,
};
use cq_cost_model::record::{ExportError, PlannerInput};
use cq_schedule::{contract::{Observation, Pass}, symbolic::Search};
use cq_schedule_graph::Backend;
use std::{collections::{BTreeMap, BTreeSet}, rc::Rc};
use syn::parse::Nothing;

pub type SerialPlans = BTreeMap<usize, SerialPlan>;
pub use super::super::device::GpuPlan;

/// Public stock report schema. The driver is needed for post-edit checks,
/// not an additional wire field: its policy is reported per rule.
#[derive(Default)]
pub struct StockReport {
    pub scheduling: BTreeMap<usize, GpuRulePlan>,
    pub maintenance: BTreeMap<String, MergePolicy>,
    pub parallel: Option<ParallelPlan>,
    pub serial: SerialPlans,
    pub sweep: Option<bool>,
}

/// Whole-program inputs for the stock providers. A price is not an output
/// obligation; a requested maintenance ratio or recursion driver is.
#[derive(Clone, Default)]
pub struct StockConstraints {
    pub host_rates: Option<HostRates>,
    pub ratios: BTreeMap<String, usize>,
    pub sweep: Option<bool>,
}

impl PlanReport for StockConstraints {
    const COLUMNS: &'static [Column<Self>] = &[
        ("host_rates", |s| &s.host_rates),
        ("ratios", |s| &s.ratios),
        ("sweep", |s| &s.sweep),
    ];
}

impl PlanReport for StockReport {
    const COLUMNS: &'static [Column<Self>] = &[
        ("scheduling", |s| &s.scheduling),
        ("maintenance", |s| &s.maintenance),
        ("parallel", |s| &s.parallel),
        ("serial", |s| &s.serial),
    ];

    fn tuning(requests: &Requests) -> Result<PlanDetails> {
        PlanDetails::new(requests.get::<StockConstraints>().cloned().unwrap_or_default())
    }
}

impl PhysicalPlan {
    pub fn stock(&self) -> Result<&StockReport> {
        self.details.get().ok_or_else(|| error("expected stock planning decisions"))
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
                        round::cycle::recognize(env.planned, i).is_some_and(|c| c.paths.step.variant == v)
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
                || (!s.factor_root && env.planned.storage.seminaive.variants[v].rejoin_payload)
                || (s.factor_root && !round::seminaive::can_factor_delta(&env.planned.storage.seminaive.variants[v]))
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
                || (s.recursion.is_some_and(|r| r != Recursion::Rounds) && s.expansion().scheduled())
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
        if let Some(pins) = env.request::<StockConstraints>() {
            pins.check_device(&device.maintenance, device.driver())?;
        }
        Ok(())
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

impl GpuPlan {
    pub(in super::super) fn driver(&self) -> Option<bool> {
        self.adaptive.is_empty().then_some(self.sweep)
    }
}

// The same obligations apply to native selections and to the final policy
// after trusted application-specific assembly edits. A custom emitter owns
// the proof that its invocation queues realize the policies it reports.
impl Request for StockConstraints {
    type Output = CodegenPlan;

    fn validate(&self, input: &PlannerInput) -> Result<()> {
        let target = input.configuration.target;
        if (target != Target::Cpu && self.host_rates.is_some())
            || (target != Target::Gpu && self.requires_output()) {
            return Err(error("tuning does not apply to this target"));
        }
        Ok(())
    }

    fn requires_output(&self) -> bool {
        self.sweep.is_some() || !self.ratios.is_empty()
    }

    fn check(&self, output: &CodegenPlan) -> Result<()> {
        let report = output.details.get::<StockReport>()
            .ok_or_else(|| error("missing device decisions"))?;
        self.check_device(&report.maintenance, report.sweep)
    }
}

impl StockConstraints {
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
    let mut lib = Library::default();
    for package in all() {
        lib.install("", (package.operations)()?)?;
    }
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

// Only the stock composition assigns default packages to wire targets.
impl From<Target> for Package {
    fn from(target: Target) -> Self {
        match target {
            Target::Cpu => Self {
                provider: register::<Serial>(), rules: packages::serial,
                operations: serial_operations, print: printer::serial,
            },
            Target::CpuPar => Self {
                provider: register::<Parallel>(), rules: packages::parallel,
                operations: parallel_operations, print: printer::parallel,
            },
            Target::Gpu => Self {
                provider: register::<Gpu>(), rules: packages::device,
                operations: device_operations, print: printer::device,
            },
        }
    }
}

pub(super) fn all() -> impl Iterator<Item = Package> {
    [Target::Cpu, Target::CpuPar, Target::Gpu].into_iter().map(Package::from)
}

impl Library {
    /// The union for tooling and applications that deliberately link all targets.
    pub fn standard() -> Result<Self> {
        let mut lib = packages::core()?;
        for package in all() {
            lib.install("", (package.rules)()?)?;
        }
        Ok(lib)
    }
}

impl From<Target> for Registration<CodegenPlan> {
    fn from(target: Target) -> Self {
        Package::from(target).provider
    }
}

impl Compiler<CodegenPlan> {
    pub fn standard(target: Target) -> Result<Self> {
        let package = Package::from(target);
        Self::new(package.provider, &(package.operations)()?, package.provider.graph)
    }
}

/// Link a fixed function or a producer of whole-program alternatives.
pub fn parse(target: Target, source: &str) -> Result<(Compiler<CodegenPlan>, Strategy)> {
    let (_, compiler, strategy) = Package::from(target).link(source, Exploration::default())?;
    Ok((compiler, strategy))
}

/// Query plans use source relations. Pass graphs are compiler definitions,
/// not part of a rule's execution plan.
pub fn schedule(input: &PlannerInput, plan: &PhysicalPlan) -> Result<String> {
    Package::from(input.configuration.target).schedule(input, plan)
}
