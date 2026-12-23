//! Offline residualization. The model supplies facts and checked winners;
//! only a trusted Rust composition supplies invocations. No extension registry,
//! file access or cost calculation is needed during expansion.
use super::{Analysis, Recording, Session, Solver, error, round};
use cq_cost_model::{
    AdviceReport, Proposals, Space,
    estimate::Profile,
    record::{CheckedIr, DatasetIdentity, Origin, PlannerInput, Result, SourceForm, Target},
};
use cq_datalog_configuration::DatalogConfiguration;
use cq_evidence::DatasetEvidence;
use cq_pipeline::Configuration;
use cq_schedule::policy::Residualize;
use quote::{ToTokens, quote};
use serde::Serialize;
use std::{collections::BTreeMap, rc::Rc};

#[cfg(feature = "stock")]
pub mod device;
pub mod emit;
pub mod native;
pub mod feedback;
#[cfg(feature = "stock")]
pub mod parallel;
mod report;
pub use report::{Column, PlanDetails, PlanReport, Tuning};
pub mod schedule;
pub mod tuning;
#[cfg(feature = "stock")]
pub use device::{MergePolicy, Recursion, GpuRulePlan};
#[cfg(feature = "stock")]
pub use parallel::{ParallelPlan, ParallelScan, Scan, ScanSettings, check_certificate};
#[cfg(feature = "stock")]
pub use tuning::{ExecutionModel, HostRates, ExpansionPolicy, Price, SerialPlan};
pub use tuning::PlanConstraints;
pub use schedule::RuleConstraints;

#[derive(Serialize)]
pub struct PhysicalPlan {
    pub report: AdviceReport,
    /// Replayable named program, without source or an evidence attachment.
    pub pipeline: String,
    pub pipeline_hash: String,
    pub tuning: Tuning,
    #[serde(flatten)]
    pub details: PlanDetails,
}

/// One environment for the whole fork. `recorded` owns the target ABI;
/// `planned` owns the new demand and order witnesses, not yet device layouts.
pub struct PlanningContext<'a, 'm> {
    pub input: &'a PlannerInput,
    pub report: &'a AdviceReport,
    pub proposals: &'a Proposals<'m>,
    pub recorded: &'a round::Program,
    pub planned: &'a round::Program,
    pub orders: &'a [cq_datalog_seminaive::RulePlan],
    inputs: Inputs<'a>,
    // One identity per solution, not per export: two constraint sets can
    // produce different orders and physical obligations for the same input.
    solution: Rc<()>,
}

/// The compiler sees only the source, the recorded ABI and the solved
/// logical program. Evidence, costs and search constraints stay upstream.
pub struct LoweringContext<'a> {
    source: &'a str,
    target: Target,
    recorded: &'a round::Program,
    planned: &'a round::Program,
    orders: &'a [cq_datalog_seminaive::RulePlan],
    solution: &'a Rc<()>,
}

impl<'a> LoweringContext<'a> {
    pub fn source(&self) -> &'a str { self.source }
    pub fn target(&self) -> Target { self.target }
    pub fn recorded(&self) -> &'a round::Program { self.recorded }
    pub fn planned(&self) -> &'a round::Program { self.planned }
    pub fn orders(&self) -> &'a [cq_datalog_seminaive::RulePlan] { self.orders }
}

/// A composition crate may replace the entire program or individual queues.
/// Routes are complete CQ programs indexed by Seminaive variant, never by
/// the changing position of a rule among key and view holes.
#[derive(Default)]
pub struct MacroAssembly {
    /// Providers may retain the original outer packets until validation.
    /// Only an edit to this configuration needs to make a private copy.
    pub program: Rc<DatalogConfiguration>,
    pub routes: BTreeMap<usize, Configuration>,
}

/// Only the assembly is an edit port. Neither the provider's witness nor
/// its final check can be replaced by a schedule operation.
pub struct CodegenPlan {
    pub assembly: MacroAssembly,
    details: PlanDetails,
    check: Box<dyn FnOnce(&PlanDetails, &MacroAssembly, usize) -> Result<()>>,
}

impl CodegenPlan {
    pub fn details(&self) -> &PlanDetails { &self.details }
}

/// The projection for the existing `datalog!` ABI, not a required stage
/// of the scheduling language. Only checked routes reach this boundary.
pub struct MacroProgram {
    pub report: AdviceReport,
    tuning: Tuning,
    pipeline: String,
    details: PlanDetails,
}

impl Residualize for MacroProgram {
    type Output = PhysicalPlan;
    type Error = cq_cost_model::record::ExportError;

    fn residualize(self) -> Result<PhysicalPlan> {
        Ok(PhysicalPlan {
            report: self.report,
            pipeline_hash: cq_cost_model::record::sha256(&self.pipeline),
            tuning: self.tuning,
            pipeline: self.pipeline,
            details: self.details,
        })
    }
}

impl MacroAssembly {
    pub fn program_mut(&mut self) -> &mut DatalogConfiguration {
        Rc::make_mut(&mut self.program)
    }

    /// Bind the selected decision and its postcondition together. A checker
    /// can retain private evidence not needed by the printer or JSON report.
    pub fn bind<T: PlanReport>(
        self, report: T, check: impl FnOnce(&T, &Self, usize) -> Result<()> + 'static,
    ) -> Result<CodegenPlan> {
        Ok(CodegenPlan {
            assembly: self,
            details: PlanDetails::new(report)?,
            check: Box::new(move |details, output, variants| {
                check(details.get::<T>().expect("bound report type"), output, variants)
            }),
        })
    }

    /// Copy the fallback only on the first edit to this particular branch.
    pub fn rule_pipeline(&mut self, variant: usize) -> &mut Configuration {
        self.routes
            .entry(variant)
            .or_insert_with(|| self.program.cq.clone().unwrap_or_default())
    }

    /// An override replaces the whole fallback, not just its nonempty fields.
    pub fn queue(&self, variant: usize) -> Option<&Configuration> {
        self.routes.get(&variant).or(self.program.cq.as_ref())
    }

    fn encode(self, variants: usize) -> Result<String> {
        let mut program = Rc::unwrap_or_clone(self.program);
        if !self.routes.is_empty() {
            let mut entries = Vec::with_capacity(self.routes.len());
            let terminals = program.terminals.clone().unwrap_or_default();
            let fallback =
                cq_datalog_fork::resolve_cq(program.cq.clone().unwrap_or_default())?;
            let abi = terminals.interface(&fallback)?;
            for (variant, route) in self.routes {
                if variant >= variants {
                    return Err(error(format!("unknown route variant {variant}")));
                }
                if !terminals.interface(&cq_datalog_fork::resolve_cq(route.clone())?)?.shares_storage(abi) {
                    return Err(error(format!(
                        "variant {variant} changes the fork terminal ABI"
                    )));
                }
                let at = syn::Index::from(variant);
                entries.push(quote!(#at => #route));
            }
            // Both consumers must see exactly the same role indices and paths.
            let packet = quote!(routes = [#(#entries),*];);
            let mut defaults = DatalogConfiguration::defaults();
            for (owner, default) in [
                (&mut program.storage, &mut defaults.storage),
                (&mut program.fork, &mut defaults.fork),
            ] {
                owner
                    .get_or_insert_with(|| default.take().unwrap())
                    .arguments
                    .extend(packet.clone());
            }
        }
        // Outcomes.assess: a malformed invocation must abort even when
        // another candidate is cheaper. Check the actual wire spelling.
        let pipeline = program.to_token_stream().to_string();
        syn::parse_str::<DatalogConfiguration>(&pipeline)?.resolve_entry(false)?;
        Ok(pipeline)
    }
}

// The low-level numeric API lends one request. A linked schedule can
// instead supply any number of independently checked request types.
#[derive(Clone, Copy)]
enum Inputs<'a> {
    Single(&'a dyn std::any::Any),
    Linked(&'a schedule::Schedule),
}

impl Inputs<'_> {
    fn request<T: schedule::Request>(&self) -> Option<&T> {
        match self {
            Self::Single(value) => value.downcast_ref(),
            Self::Linked(policy) => policy.request(),
        }
    }

    fn constraints(&self) -> &PlanConstraints {
        static EMPTY: std::sync::LazyLock<PlanConstraints> =
            std::sync::LazyLock::new(PlanConstraints::default);
        self.request().unwrap_or(&EMPTY)
    }
}

impl PlanningContext<'_, '_> {
    pub fn request<T: schedule::Request>(&self) -> Option<&T> {
        self.inputs.request()
    }

    pub fn constraints(&self) -> &PlanConstraints {
        self.inputs.constraints()
    }

    /// Open an input-dependent decision in an existing compiler operation.
    /// The incumbent and stock candidates precede extensions, so an equal
    /// or missing quote cannot perturb an existing plan.
    pub fn alternatives<D: schedule::Domain, I: Iterator<Item = D::Value>>(
        &self, key: &D::Key, options: cq_schedule::policy::Alternatives<D::Value, I>,
    ) -> Result<cq_schedule::policy::Alternatives<D::Value, impl Iterator<Item = D::Value> + use<D, I>>> {
        let more = match self.inputs {
            Inputs::Linked(policy) => policy.offered::<D>(self.input, key)?,
            Inputs::Single(_) => Vec::new(),
        };
        Ok(options.extend(more))
    }

    pub fn lowering(&self) -> LoweringContext<'_> {
        LoweringContext {
            source: &self.input.source,
            target: self.input.configuration.target,
            recorded: self.recorded,
            planned: self.planned,
            orders: self.orders,
            solution: &self.solution,
        }
    }

    /// A trusted provider may use a private decision type. Only the selector
    /// receives the planning environment; the lowerer consumes its result.
    pub fn compose<A, O>(
        &self,
        select: impl FnOnce(&Self) -> Result<A>,
        lower: impl FnOnce(&LoweringContext<'_>, A) -> Result<O>,
    ) -> Result<O> {
        lower(&self.lowering(), select(self)?)
    }

    #[cfg(feature = "stock")]
    pub fn standard(&self) -> Result<CodegenPlan> {
        native::Compiler::standard(self.input.configuration.target)?.compose(self)
    }
}

/// Supply a Rust function from a separate composition crate. The result is
/// data (the selected macro program), never executable text from the profile.
pub fn plan_with(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
) -> Result<PhysicalPlan> {
    plan_constrained(input, evidence, profile, space, &PlanConstraints::default(), compose)
}

/// Constraints restrict the search; they cannot change the input program,
/// introduce new evidence or manufacture a physical witness.
pub fn plan_constrained(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    tuning: &PlanConstraints,
    compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
) -> Result<PhysicalPlan> {
    let (report, (assembly, variants)) = with_solution(
        input, evidence, profile, space, tuning, |env| {
            Ok((compose(env)?, env.planned.storage.seminaive.variants.len()))
        },
    )?;
    schedule::Request::check(tuning, &assembly)?;
    macro_plan(report, assembly, variants, tuning.clone(), &schedule::Requests::default())?.residualize()
}

// Only this residualizer targets the named Datalog macro packet.
fn macro_plan(
    report: AdviceReport,
    assembly: CodegenPlan,
    variants: usize,
    constraints: PlanConstraints,
    requests: &schedule::Requests,
) -> Result<MacroProgram> {
    let CodegenPlan { assembly, details, check } = assembly;
    // ProviderV1.Backend.selected_output: agreement is required even when
    // no user constraint observes this decision. No edits after this point.
    check(&details, &assembly, variants)?;
    let tuning = Tuning::new(constraints, &details, requests)?;
    let pipeline = assembly.encode(variants)?;
    Ok(MacroProgram { report, pipeline, tuning, details })
}

/// Stock and external residualizers consume exactly one checked solution.
/// The report remains owned by the planner, not supplied by the backend.
pub fn with_solution<A>(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    tuning: &PlanConstraints,
    lower: impl FnOnce(&PlanningContext<'_, '_>) -> Result<A>,
) -> Result<(AdviceReport, A)> {
    let analysis = Analysis::new(Recording::new(input), evidence, profile, space);
    let (solution, output) = solve_with(&analysis.session(), Inputs::Single(tuning), lower)?;
    Ok((solution.report, output))
}

// Keep exactly the solved witness needed for deferred emission. No model,
// cost proposals, re-solving, or copy of either Round crosses this boundary.
struct Solution {
    report: AdviceReport,
    recorded: Rc<round::Program>,
    compiled: Rc<super::advice::Compiled>,
    identity: Rc<()>,
}

fn solve_with<A>(
    session: &Session<'_>,
    inputs: Inputs<'_>,
    lower: impl FnOnce(&PlanningContext<'_, '_>) -> Result<A>,
) -> Result<(Solution, A)> {
    let solver = solver(session, &inputs)?;
    let policy = inputs.request::<schedule::OrderSearch>().and_then(|search| search.policy());
    solve_using(&solver, policy, |solution, proposals| {
        let artifact = lower(&solution.context(session.input(), inputs, proposals))?;
        Ok((solution, artifact))
    })
}

fn solver<'a>(session: &'a Session<'_>, inputs: &'a Inputs<'_>) -> Result<Solver<'a>> {
    let input = session.input();
    if !matches!(
        input.checked_ir,
        CheckedIr::Datalog {
            source_form: SourceForm::Authored,
            ..
        }
    ) {
        return Err(error(
            "a Datalog formula requires a record with its authored Source",
        ));
    }
    if !matches!(input.identity.dataset, DatasetIdentity::Bound { .. }) {
        return Err(error("a formula requires dataset-bound evidence"));
    }
    session.solver(inputs.constraints().validate(input)?)
}

impl Solution {
    fn context<'s, 'm>(
        &'s self,
        input: &'s PlannerInput,
        inputs: Inputs<'s>,
        proposals: &'s Proposals<'m>,
    ) -> PlanningContext<'s, 'm> {
        PlanningContext {
            input, inputs, proposals,
            report: &self.report,
            recorded: &self.recorded,
            planned: &self.compiled.planned,
            orders: &self.compiled.orders,
            solution: Rc::clone(&self.identity),
        }
    }
}

// The owned witness can survive selection; the model and evidence used
// to generate its physical alternatives cannot escape the callback.
fn solve_using<A>(
    solver: &Solver<'_>,
    policy: Option<&dyn super::OrderPolicy>,
    finish: impl FnOnce(Solution, &Proposals<'_>) -> Result<A>,
) -> Result<A> {
    solver.solve(policy, |report, proposals, recorded, compiled| {
        let (Some(recorded), Some(compiled)) = (recorded, compiled) else {
            return Err(error("missing production Datalog compilation"));
        };
        finish(Solution {
            report, recorded: Rc::clone(recorded), compiled, identity: Rc::new(()),
        }, proposals)
    })
}

#[cfg(feature = "stock")]
pub fn plan(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
) -> Result<PhysicalPlan> {
    schedule::Schedule::default().plan(input, evidence, profile, space)
}

#[cfg(feature = "stock")]
pub fn gpu(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
) -> Result<PhysicalPlan> {
    if input.configuration.target != Target::Gpu {
        return Err(error("GPU formula requires a consumed GPU record"));
    }
    plan(input, evidence, profile, Space::default())
}
