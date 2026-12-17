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
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    rc::Rc,
};
use syn::parse::{Nothing, ParseStream, Parser};

pub type SerialPlans = BTreeMap<usize, SerialPlan>;
pub use super::device::GpuPlan;

/// Native physical decisions. A provider can supply these directly without
/// running any stock selector, or use a private type with `PlanningContext::compose`.
pub enum Plan {
    Serial(SerialPlans),
    Parallel(ParallelPlan),
    Gpu(GpuPlan),
}

/// A checked decision for exactly one solved program. Graphs only get a
/// shared view of its payload; they cannot replace the plan in the report.
pub struct Resolved {
    solution: Rc<()>,
    plan: Plan,
}

pub fn select(env: &PlanningContext<'_, '_>) -> Result<Resolved> {
    let plan = match env.input.configuration.target {
        Target::Cpu => Plan::Serial(tuning::serial(env)?),
        Target::CpuPar => Plan::Parallel(parallel::select(env)?),
        Target::Gpu => Plan::Gpu(device::select(env)?),
    };
    Resolved::new(env, plan)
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

impl Resolved {
    pub fn new(env: &PlanningContext<'_, '_>, plan: Plan) -> Result<Self> {
        let rules = env.report.holes.iter().filter_map(|h| match h.origin {
            Origin::Rule { variant, seed, .. } => Some((variant, seed)),
            _ => None,
        });
        match (&plan, env.input.configuration.target) {
            (Plan::Serial(variants), Target::Cpu) => {
                if !covers(rules, variants.len(), |(v, _)| variants.contains_key(&v)) {
                    return Err(error("serial plan does not cover the rule variants"));
                }
                env.tuning.check_serial(variants)?;
            }
            (Plan::Parallel(policy), Target::CpuPar) => {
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
                env.tuning.check_parallel(Some(policy))?;
            }
            (Plan::Gpu(device), Target::Gpu) => {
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
                    let frontier = matches!(s.expansion_pool, ExpansionPolicy::Frontier(_));
                    if seed != s.recursion.is_none()
                        || (seed && s.reserve_previous_output)
                        || matches!(s.expansion_pool, ExpansionPolicy::Frontier(0 | 1))
                        || (frontier && !s.distribute_roots)
                        || (s.factor_root
                            && round::incremental::factored_root(
                                &env.planned.storage.incremental.variants[v],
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
                        || (s.recursion.is_some_and(|r| r != Recursion::Rounds)
                            && expansion_scheduled(s))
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
                let source = &env.recorded.storage.incremental.strata.source;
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
                env.tuning.check_device(
                    &device.scheduling,
                    &device.maintenance,
                    device.driver(),
                )?;
            }
            _ => {
                return Err(error(
                    "physical plan does not implement the selected target",
                ));
            }
        }
        Ok(Self {
            solution: Rc::clone(&env.solution),
            plan,
        })
    }

    pub fn plan(&self) -> &Plan {
        &self.plan
    }
    pub fn into_plan(self) -> Plan {
        self.plan
    }
}

fn expansion_scheduled(s: &GpuRulePlan) -> bool {
    s.factor_root || s.split_levels || matches!(s.expansion_pool, ExpansionPolicy::Frontier(_))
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
    pub(super) fn check_constraints(&self, target: Target, tuning: &PlanConstraints) -> Result<()> {
        match target {
            Target::Cpu => tuning.check_serial(&self.serial),
            Target::CpuPar => tuning.check_parallel(self.parallel.as_ref()),
            Target::Gpu => tuning.check_device(&self.scheduling, &self.maintenance, self.sweep),
        }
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
    pub frontiers: Vec<(usize, u32)>,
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
                ExpansionPolicy::Frontier(n) => e.frontiers.push((v, n)),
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
        let mut frontiers = self.expansion.frontiers.iter();
        for &v in &selected.order {
            let s = selected
                .scheduling
                .get(&v)
                .ok_or_else(|| error(format!("missing device variant {v}")))?;
            if (s.factor_root && factors.next() != Some(&v))
                || (s.split_levels && splits.next() != Some(&v))
                || match s.expansion_pool {
                    ExpansionPolicy::Shared => shares.next() != Some(&v),
                    ExpansionPolicy::Frontier(n) => frontiers.next() != Some(&(v, n)),
                    ExpansionPolicy::Private => false,
                }
            {
                return Err(error(format!("device expansion mismatch for variant {v}")));
            }
        }
        if factors.len() + splits.len() + shares.len() + frontiers.len() != 0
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
                    for &(v, n) in &e.frontiers {
                        if n < 2 || !plan.scheduling[&v].distribute_roots {
                            return Err(error(format!("invalid frontier for variant {v}")));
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

pub fn graph(target: Target) -> &'static str {
    match target {
        Target::Cpu => {
            "fn(selected) {\n    streaming <- find_push_rules(&selected);\n    program <- compile_serial(selected, streaming);\n    return program;\n}"
        }
        Target::CpuPar => {
            "fn(selected) {\n    budgets <- chunks_per_worker(&selected);\n    program <- partition_scans(selected, budgets);\n    return program;\n}"
        }
        Target::Gpu => {
            "fn(selected) {\n    pools <- plan_expansion(&selected);\n    program <- compile_gpu(selected, pools);\n    return program;\n}"
        }
    }
}

type Graph<A, B> = Box<dyn Fn(Rc<A>) -> Result<B>>;

enum Backend {
    Serial(Graph<SerialPlans, SerialProgram>),
    Parallel(Graph<ParallelPlan, ParallelProgram>),
    Gpu(Graph<GpuPlan, GpuProgram>),
}

// Keep the original decision throughout execution. Even a custom graph
// that changes representations must return exactly its selected packets.
fn run<A, B>(
    graph: &Graph<A, B>,
    selected: A,
    check: fn(&B, &A) -> Result<()>,
    emit: impl FnOnce(A, B) -> Result<CodegenPlan>,
) -> Result<CodegenPlan> {
    let selected = Rc::new(selected);
    let program = graph(Rc::clone(&selected))?;
    check(&program, &selected)?;
    let selected =
        Rc::try_unwrap(selected).map_err(|_| error("compiler graph retained the selected plan"))?;
    emit(selected, program)
}

/// A compiled graph can be reused across candidates of the same target.
pub struct Compiler(Backend);

impl Compiler {
    pub fn new(target: Target, lib: &Library, source: &str) -> Result<Self> {
        let backend = match target {
            Target::Cpu => Backend::Serial(Box::new(
                lib.compile_graph::<Rc<SerialPlans>, SerialProgram, _>(
                    TargetContext { target },
                    source,
                )?,
            )),
            Target::CpuPar => Backend::Parallel(Box::new(
                lib.compile_graph::<Rc<ParallelPlan>, ParallelProgram, _>(
                    TargetContext { target },
                    source,
                )?,
            )),
            Target::Gpu => Backend::Gpu(Box::new(
                lib.compile_graph::<Rc<GpuPlan>, GpuProgram, _>(TargetContext { target }, source)?,
            )),
        };
        Ok(Self(backend))
    }

    pub fn standard(target: Target) -> Result<Self> {
        Self::new(target, &library()?, graph(target))
    }

    pub fn lower(&self, env: &LoweringContext<'_>, selected: Resolved) -> Result<CodegenPlan> {
        if !Rc::ptr_eq(env.solution, &selected.solution) {
            return Err(error("physical plan belongs to another solved program"));
        }
        match (&self.0, selected.plan) {
            (Backend::Serial(graph), Plan::Serial(plan)) => {
                run(graph, plan, SerialProgram::check, |p, b| {
                    emit::serial(env, p, b)
                })
            }
            (Backend::Parallel(graph), Plan::Parallel(plan)) => {
                run(graph, plan, ParallelProgram::check, |p, b| {
                    emit::parallel(env, p, b)
                })
            }
            (Backend::Gpu(graph), Plan::Gpu(plan)) => {
                run(graph, plan, GpuProgram::check, |p, b| {
                    emit::device(env, p, b)
                })
            }
            _ => Err(error("compiler target does not match export")),
        }
    }
}

mod kw {
    syn::custom_keyword!(backend);
}

/// An optional whole-program graph is outside the search: elaborate it once,
/// then bind each candidate's constraints against the original export.
pub fn parse(target: Target, source: &str) -> Result<(Compiler, Strategy)> {
    parse_with(target, source, &Library::standard()?, &library()?)
}

/// Link application-supplied vocabularies without extending the parser.
/// The rule and whole-program scopes have independent operation tables.
pub fn parse_with(
    target: Target,
    source: &str,
    rules: &Library,
    operations: &Library,
) -> Result<(Compiler, Strategy)> {
    let (backend, strategy) = (|p: ParseStream| {
        let backend = if p.peek(kw::backend) {
            p.parse::<kw::backend>()?;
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
        target,
        operations,
        backend.as_deref().unwrap_or_else(|| graph(target)),
    )?;
    Ok((compiler, strategy))
}

/// Query plans use source relations. Pass graphs are compiler definitions,
/// not part of a rule's execution plan.
pub fn schedule(input: &super::PlannerInput, plan: &PhysicalPlan) -> Result<String> {
    if input.input_hash != plan.report.input_hash {
        return Err(error("cannot print a plan for another input"));
    }
    let relations = super::schedule::Relations::new(input)?;
    let mut out = String::new();
    if let Some(rates) = plan.tuning.host_rates {
        writeln!(out, "execution_costs(pull({}, {}), push({}, {}));",
            rates.pull.startup, rates.pull.per_work, rates.push.startup, rates.push.per_work).unwrap();
    }
    if let Some(sweep) = plan.tuning.sweep {
        writeln!(
            out,
            "recursion({});",
            if sweep { "sweep" } else { "rounds" }
        )
        .unwrap();
    }
    for (relation, policy) in &plan.maintenance {
        writeln!(out, "size_ratio({relation}, {});", policy.ratio).unwrap();
    }
    // A rule can have several delta versions, and planning order need not
    // keep them together. Group by source rule, never by head relation.
    let mut rules = BTreeMap::new();
    for h in &plan.report.holes {
        let Origin::Rule {
            source_rule,
            source_label,
            original_delta,
            variant,
            ..
        } = &h.origin
        else {
            continue;
        };
        let (_, versions) = rules
            .entry(*source_rule)
            .or_insert_with(|| (source_label.as_deref(), Vec::new()));
        versions.push((
            *original_delta,
            *variant,
            &h.candidates[h.selected].plan.order,
        ));
    }
    for (rule, (label, versions)) in rules {
        let mut body = String::new();
        for (delta, variant, order) in versions {
            let mut statements = Vec::new();
            if plan.tuning.valuations.contains_key(&variant) {
                statements.push("original(valuation);".to_string());
            } else if order.len() > 1 {
                let names = order
                    .iter()
                    .map(|&i| relations.display(variant, i))
                    .collect::<Result<Vec<_>>>()?;
                statements.push(format!("join_order({});", names.join(", ")));
            }
            if let Some(s) = plan.serial.get(&variant) {
                let model = match s.execution_model {
                    ExecutionModel::Push => "push",
                    ExecutionModel::Pull => "pull",
                };
                statements.push(format!("execution_model({model});"));
            }
            if let Some(s) = plan
                .parallel
                .as_ref()
                .and_then(|p| p.variants.get(&variant))
            {
                statements.push(format!("grain_size({});", s.grain_size));
                statements.push(format!("sequential_threshold({});", s.sequential_threshold));
                statements.push(format!("chunks_per_worker({});", s.chunks_per_worker));
            }
            if let Some(s) = plan.scheduling.get(&variant) {
                statements.push(format!("factor_root({});", s.factor_root));
                statements.push(format!("split_levels({});", s.split_levels));
                statements.push(format!("distribute_roots({});", s.distribute_roots));
                statements.push(format!(
                    "reserve_previous_output({});",
                    s.reserve_previous_output
                ));
                statements.push(match s.expansion_pool {
                    ExpansionPolicy::Shared => "expansion_pool(shared);".into(),
                    ExpansionPolicy::Private => "expansion_pool(private);".into(),
                    ExpansionPolicy::Frontier(n) => format!("frontier_passes({n});"),
                });
            }
            if statements.is_empty() {
                continue;
            }
            if let Some(at) = delta {
                writeln!(body, "    delta({}) {{", relations.display(variant, at)?).unwrap();
                for statement in statements {
                    writeln!(body, "        {statement}").unwrap();
                }
                body.push_str("    }\n");
            } else {
                for statement in statements {
                    writeln!(body, "    {statement}").unwrap();
                }
            }
        }
        if body.is_empty() {
            continue;
        }
        if !out.is_empty() {
            out.push('\n');
        }
        if let Some(name) = label.filter(|s| syn::parse_str::<syn::Ident>(s).is_ok()) {
            writeln!(out, "rule({name}) {{").unwrap();
        } else {
            writeln!(out, "rule({rule}) {{").unwrap();
        }
        out.push_str(&body);
        out.push_str("}\n");
    }
    Ok(out)
}
