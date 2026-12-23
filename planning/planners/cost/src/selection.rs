//! Offline selection. A receipt records only decisions and the identities of
//! the selected input and residual. Neither is a trusted intermediate value.
use crate::cost::formula::{CodegenPlan, MacroProgram, PhysicalPlan, PlanningContext, native, schedule};
use crate::cost::{Analysis, Recording, Session};
use cq_cost_model::{
    Space, bounds,
    estimate::Profile,
    record::{ExportError, PlannerInput},
};
use cq_evidence::DatasetEvidence;
use cq_schedule::{
    policy::{self, Residualize},
    symbolic::{Bindings, Expression, Search},
};
use serde::{Deserialize, Serialize};
use std::{borrow::Borrow, rc::Rc};

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

pub const DEFAULT_MAX_PLANS: usize = 64;

pub enum Mode {
    Search { limit: usize },
    /// Stop at the limit without constructing an overflow witness.
    Anytime { limit: usize },
    Replay(Selection),
}

#[derive(Default)]
pub struct Pins(Bindings);

impl Pins {
    pub fn bind(&mut self, value: &str) -> Result<()> {
        let (site, arm) = value.split_once('=').ok_or("--bind requires SITE=ARM")?;
        bind(&mut self.0, site.into(), arm.into())
    }

    pub fn validate(&self, schedule: bool) -> Result<()> {
        if !schedule && !self.0.is_empty() {
            return Err("selection options require --schedule".into());
        }
        Ok(())
    }

    pub fn into_bindings(self) -> Bindings {
        self.0
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Selection {
    input_hash: String,
    pipeline_hash: String,
    // A list keeps duplicate keys visible to validation on import.
    bindings: Vec<(String, String)>,
    /// Set only when this invocation stopped at the budget. Not a replay input.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cutoff_after: Option<usize>,
}

fn bind(pins: &mut Bindings, key: String, arm: String) -> Result<()> {
    if key.is_empty() || arm.is_empty() || pins.contains_key(&key) {
        return Err(format!("empty or duplicate selection for `{key}`").into());
    }
    pins.insert(key, arm);
    Ok(())
}

impl Mode {
    /// The application supplies a deterministic identity for the winning
    /// input and emitted artifact. In a dependent search the input itself
    /// may only become known after replaying the first part of the path.
    /// Emission constructs a value; publish it only after this call succeeds.
    pub fn select<T, C: Ord, R, E: std::error::Error + 'static>(
        self,
        plans: impl policy::PlanSpace<T, E>,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
        emit: impl FnOnce(T) -> Result<R, E>,
        identify: impl FnOnce(&R) -> (&str, &str),
    ) -> Result<(R, Selection)> {
        let mode = match self {
            Self::Anytime { limit } => {
                let progress = policy::anytime(plans, limit, eligible, price, emit)?;
                let Some((bindings, result)) = progress.incumbent else {
                    if progress.complete {
                        return Err(policy::PlanError::<E>::Empty.into());
                    }
                    return Err(format!("search stopped after {limit} plans without an eligible incumbent").into());
                };
                let (input, residual) = identify(&result);
                let selection = Selection {
                    input_hash: input.to_owned(),
                    pipeline_hash: residual.to_owned(),
                    bindings: bindings.into_iter().collect(),
                    cutoff_after: (!progress.complete).then_some(limit),
                };
                return Ok((result, selection));
            }
            Self::Replay(saved) => {
                let mut bindings = Bindings::new();
                for (key, arm) in saved.bindings {
                    bind(&mut bindings, key, arm)?;
                }
                policy::Mode::Replay(policy::Receipt {
                    bindings,
                    input: saved.input_hash,
                    residual: saved.pipeline_hash,
                })
            }
            Self::Search { limit } => policy::Mode::Search { limit },
        };
        let (receipt, result) = match policy::plan_with_receipt(plans, mode, eligible, price, emit, identify) {
            Err(e @ policy::PlanError::Limit(_)) => {
                return Err(format!("{e}; use --bind or raise --max-plans").into());
            }
            Err(policy::PlanError::InputMismatch) => return Err("selection belongs to another input".into()),
            Err(policy::PlanError::ResidualMismatch) => {
                return Err("replayed selection changed the residual pipeline".into());
            }
            other => other?,
        };
        let selection = Selection {
            input_hash: receipt.input,
            pipeline_hash: receipt.residual,
            bindings: receipt.bindings.into_iter().collect(),
            cutoff_after: None,
        };
        Ok((result, selection))
    }

    fn check_input(&self, input: &PlannerInput) -> Result<()> {
        if matches!(self, Self::Replay(saved) if saved.input_hash != input.input_hash) {
            return Err("selection belongs to another input".into());
        }
        Ok(())
    }
}

// Preserve static preflight when no family depends on a solved query.
fn fixed<'a, A: 'a>(
    input: impl Borrow<PlannerInput> + 'a,
    evidence: &DatasetEvidence,
    library: &schedule::Library,
    manual: schedule::Strategy,
    check: impl Fn(&PlannerInput, schedule::Schedule) -> Result<A, ExportError> + 'a,
) -> Result<Expression<'a, A, ExportError>, ExportError> {
    let terms: Expression<'a, _, _> = library.proposals(input.borrow(), evidence, manual)?;
    Ok(terms.then(move |program| {
        let input = input.borrow();
        check(input, schedule::check(input, &program)?)
    }))
}

/// Bind input proposals and solution-dependent refinements to one export.
/// Use the same evidence, profile and valuation space for the final solve.
/// Only checked leaves reach `check`; the discovery solve is not a candidate.
pub fn candidates<'a, A: 'a>(
    input: impl Borrow<PlannerInput> + 'a,
    evidence: &'a DatasetEvidence,
    profile: Option<&'a Profile>,
    space: Space,
    library: &'a schedule::Library,
    manual: schedule::Strategy,
    check: impl Fn(&PlannerInput, schedule::Schedule) -> Result<A, ExportError> + 'a,
) -> Result<Search<'a, A, ExportError>, ExportError> {
    if !library.has_refinements() {
        return Ok(fixed(input, evidence, library, manual, check)?.into());
    }
    let prefix = library.proposals(input.borrow(), evidence, manual)?;
    Ok(Search::scoped(move |scope| {
        let record = input.borrow();
        let analysis = Analysis::new(Recording::new(record), evidence, profile, space);
        scope.run(linked(&analysis.session(), library, prefix, |term| check(record, term)))
    }))
}

/// All discovery and final solves in this traversal borrow the same
/// preparation. The scope ends before another export can be visited.
pub(crate) fn in_session<'a, A: 'a>(
    session: &'a Session<'_>,
    library: &'a schedule::Library,
    manual: schedule::Strategy,
    check: impl Fn(schedule::Schedule) -> Result<A, ExportError> + 'a,
) -> Result<Search<'a, A, ExportError>, ExportError> {
    let prefix = library.proposals(session.input(), session.evidence(), manual)?;
    Ok(linked(session, library, prefix, check))
}

fn linked<'a, A: 'a>(
    session: &'a Session<'_>,
    library: &'a schedule::Library,
    prefix: schedule::Strategy,
    check: impl Fn(schedule::Schedule) -> Result<A, ExportError> + 'a,
) -> Search<'a, A, ExportError> {
    let record = session.input();
    if !library.has_refinements() {
        return prefix.then(move |program| check(schedule::check(record, &program)?)).into();
    }
    let check = Rc::new(check);
    prefix.bind(move |program| {
        // Refinement.refined_exact: solver errors are outcomes at this
        // prefix. Invalid family declarations are structural errors, not
        // a missing alternative that a later pin can exclude.
        let (base, parent) = match schedule::Parent::check(record, &program) {
            Ok(pair) => pair,
            Err(e) => return Search::lift(Err(e)),
        };
        match library.refinements(session, &parent) {
            Err(e) => Search::lift(Err(e)),
            Ok(None) => Search::lift(check(parent)),
            Ok(Some(children)) => {
                let check = Rc::clone(&check);
                children.then(move |child| check(base.refine(record, &child)?))
            }
        }
    })
}

/// Dependent composition: validate each reached export before linking its
/// local alternatives. Only a complete candidate can be priced. A failed
/// link has no domain, so it cannot be hidden by a pin on a later site.
pub fn exports<'a, O: 'a, A: 'a>(
    inputs: Search<'a, PlannerInput, ExportError>,
    compiler: &'a native::Compiler<O>,
    evidence: &'a DatasetEvidence,
    profile: Option<&'a Profile>,
    space: Space,
    library: &'a schedule::Library,
    manual: schedule::Strategy,
    check: impl Fn(&PlannerInput, schedule::Schedule, &native::Compiler<O>) -> Result<A, ExportError>
        + Copy + 'a,
) -> Search<'a, A, ExportError> {
    let manual = manual.reusable();
    inputs.bind(move |input| {
        let manual = manual();
        Search::scoped(move |scope| {
            let record = Recording::new(&input);
            if let Err(e) = compiler.check_record(&record) {
                return scope.run(Search::invalid(e.0));
            }
            let analysis = Analysis::new(record, evidence, profile, space);
            let session = analysis.session();
            scope.run(match in_session(&session, library, manual, |term| check(&input, term, compiler)) {
                Ok(plans) => plans,
                Err(e) => Search::invalid(e.0),
            })
        })
    })
}

fn identity(plan: &PhysicalPlan) -> (&str, &str) {
    (&plan.report.input_hash, &plan.pipeline_hash)
}

/// The CLI and composition crates use this same selection boundary. The
/// caller supplies the objective: a new physical implementation does not
/// acquire a calibrated cost simply by being linked.
pub struct Planner<'a> {
    pub input: &'a PlannerInput,
    pub evidence: &'a DatasetEvidence,
    pub profile: Option<&'a Profile>,
    pub space: Space,
}

impl Planner<'_> {
    /// `eligible` is an application constraint on a checked physical plan.
    /// It runs again on replay; a saved pipeline hash is not evidence that
    /// the plan still fits the current resource budget.
    pub fn select<C: Ord>(
        &self,
        library: &schedule::Library,
        manual: schedule::Strategy,
        pins: Pins,
        mode: Mode,
        compose: impl Fn(&PlanningContext<'_, '_>) -> Result<CodegenPlan, ExportError>,
        eligible: impl Fn(&PhysicalPlan) -> Result<bool, ExportError>,
        price: impl FnMut(&PhysicalPlan) -> Result<C, ExportError>,
    ) -> Result<(PhysicalPlan, Selection)> {
        mode.check_input(self.input)?;
        // A caller pricing the serialized result needs it for every candidate.
        let analysis = Analysis::new(Recording::new(self.input), self.evidence, self.profile, self.space);
        let session = analysis.session();
        let prepare = |term: schedule::Schedule| term.prepare_in(&session, &compose)?.residualize();
        if library.has_refinements() {
            let plans = in_session(&session, library, manual, prepare)?;
            return mode.select(plans.constrain(pins.0), eligible, price, Ok, identity);
        }
        let plans = fixed(self.input, self.evidence, library, manual, |_, term| prepare(term))?;
        mode.select(plans.constrain(pins.0)?, eligible, price, Ok, identity)
    }
}

/// An application can link its own vocabulary and compiler with
/// `native::parse_with` while retaining the same cross-export interpreter.
pub struct MacroPlanner<'a> {
    pub evidence: &'a DatasetEvidence,
    pub profile: Option<&'a Profile>,
    pub space: Space,
    pub library: schedule::Library,
    pub compiler: native::Compiler<CodegenPlan>,
}

enum ExportPlan {
    Backend(native::MacroCandidate<Rc<PlannerInput>>),
    Fixed(MacroProgram),
}

impl<'a> MacroPlanner<'a> {
    pub fn link(
        provider: impl Into<native::Registration<CodegenPlan>>,
        evidence: &'a DatasetEvidence,
        profile: Option<&'a Profile>,
        space: Space,
        source: &str,
        sites: native::Exploration,
    ) -> Result<(Self, schedule::Strategy)> {
        let library = schedule::Library::standard()?;
        let (compiler, strategy) = native::parse_exploring(provider, source, &library, &native::library()?, sites)?;
        Ok((Self { evidence, profile, space, library, compiler }, strategy))
    }

    fn prepare(&self, session: &Session<'_>, term: schedule::Schedule) -> Result<MacroProgram, ExportError> {
        term.prepare_in(session, |env| self.compiler.compose(env))
    }

    /// Run an installed application library on a single checked recording.
    pub fn plan(
        &self,
        input: &PlannerInput,
        manual: schedule::Strategy,
        pins: Pins,
        mode: Mode,
    ) -> Result<(PhysicalPlan, Selection)> {
        mode.check_input(input)?;
        let analysis = Analysis::new(Recording::new(input), self.evidence, self.profile, self.space);
        let session = analysis.session();
        if let Some(backend) = self.compiler.alternatives() {
            let plans = backend.plans(input, &session, &self.library, manual)?;
            return self.select(plans.constrain(pins.0), mode,
                native::MacroCandidate::score, native::MacroCandidate::finish);
        }
        if self.library.has_refinements() {
            let plans = in_session(&session, &self.library, manual, |term| self.prepare(&session, term))?;
            return self.select(plans.constrain(pins.0), mode, |p| (&p.report, 0), Ok);
        }
        let plans = fixed(input, self.evidence, &self.library, manual, |_, term| self.prepare(&session, term))?;
        self.select(plans.constrain(pins.0)?, mode, |p| (&p.report, 0), Ok)
    }

    /// One invocation of the provider's replay guard per export, before
    /// that export's proposals are linked. Bind never ranks a prefix.
    pub fn plan_exports(
        &self,
        inputs: Search<'_, PlannerInput, ExportError>,
        manual: schedule::Strategy,
        pins: Pins,
        mode: Mode,
    ) -> Result<(PhysicalPlan, Selection)> {
        let ((plan, _), receipt) = self.plan_with_input(inputs, manual, pins, mode)?;
        Ok((plan, receipt))
    }

    /// Keep the winning recording with its program. In particular, a graph
    /// may change the source itself. Never re-run discovery or publish that
    /// pipeline against a different source. Share one recording per export.
    pub fn plan_with_input(
        &self,
        inputs: Search<'_, PlannerInput, ExportError>,
        manual: schedule::Strategy,
        pins: Pins,
        mode: Mode,
    ) -> Result<((PhysicalPlan, Rc<PlannerInput>), Selection)> {
        self.plan_with_facts(inputs, |_| Ok(self.evidence), manual, pins, mode)
    }

    /// Run-scoped evidence belongs to a particular program, not the entire
    /// equivalence group. Keep the dataset and price scale fixed, and use
    /// each recording's checked facts for both solving and final scoring.
    pub fn plan_with_facts<'e>(
        &self,
        inputs: Search<'_, PlannerInput, ExportError>,
        facts: impl Fn(&PlannerInput) -> Result<&'e DatasetEvidence, ExportError>,
        manual: schedule::Strategy,
        pins: Pins,
        mode: Mode,
    ) -> Result<((PhysicalPlan, Rc<PlannerInput>), Selection)> {
        let manual = manual.reusable();
        let (facts, manual) = (&facts, &manual);
        let plans = inputs.bind(move |input| Search::scoped(move |scope| {
            let input = Rc::new(input);
            let record = Recording::new(&input);
            if let Err(e) = self.compiler.check_record(&record) {
                return scope.run(Search::invalid(e.0));
            }
            let evidence = match facts(&input) {
                Ok(evidence) => evidence,
                Err(e) => return scope.run(Search::invalid(e.0)),
            };
            if !std::ptr::eq(evidence, self.evidence)
                && (evidence.dataset != self.evidence.dataset || evidence.targets != self.evidence.targets)
            {
                return scope.run(Search::invalid("recordings must share a dataset and target costs"));
            }
            let analysis = Analysis::new(record, evidence, self.profile, self.space);
            let session = analysis.session();
            let plans = if let Some(backend) = self.compiler.alternatives() {
                backend.plans(Rc::clone(&input), &session, &self.library, manual())
                    .map(|plans| plans.then(|p| Ok(ExportPlan::Backend(p))))
            } else {
                in_session(&session, &self.library, manual(),
                    |term| self.prepare(&session, term).map(ExportPlan::Fixed))
            };
            scope.run(match plans {
                Ok(plans) => plans.then(|plan| Ok((plan, Rc::clone(&input), evidence))),
                Err(e) => Search::invalid(e.0),
            })
        }));
        mode.select(plans.constrain(pins.0), |_| Ok(true),
            |(plan, _, evidence)| Self::price(evidence, match plan {
                ExportPlan::Backend(p) => p.score(),
                ExportPlan::Fixed(p) => (&p.report, 0),
            }),
            |(plan, input, _)| {
                let program = match plan {
                    ExportPlan::Backend(p) => p.finish()?,
                    ExportPlan::Fixed(p) => p,
                };
                Ok((program.residualize()?, input))
            },
            |(plan, _)| identity(plan),
        )
    }

    fn price(evidence: &DatasetEvidence, (report, preference): (&cq_cost_model::AdviceReport, usize))
        -> Result<impl Ord + use<>, ExportError>
    {
        let bound = report.whole_run.as_ref()
            .map(|cost| bounds::upper(cost, evidence)).transpose()?.flatten();
        let score = bound.map(|q| q.exact().map_err(|e| ExportError(e.to_string()))).transpose()?;
        Ok((score.is_none(), score, preference))
    }

    fn select<T>(
        &self,
        plans: impl policy::PlanSpace<T, ExportError>,
        mode: Mode,
        score: fn(&T) -> (&cq_cost_model::AdviceReport, usize),
        finish: fn(T) -> Result<MacroProgram, ExportError>,
    ) -> Result<(PhysicalPlan, Selection)> {
        mode.select(
            plans,
            |_| Ok(true),
            |f| Self::price(self.evidence, score(f)),
            |winner| finish(winner)?.residualize(),
            identity,
        )
    }
}

pub fn plan(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    source: &str,
    pins: Pins,
    mode: Mode,
) -> Result<(PhysicalPlan, Selection)> {
    let (planner, manual) = MacroPlanner::link(input.configuration.target, evidence, profile, space, source, Default::default())?;
    planner.plan(input, manual, pins, mode)
}

/// Compose compiler alternatives with the linked rule planner. An
/// export is an intermediate value, not a point at which to pick a winner.
/// The macro must be able to reconstruct the graph's incumbent before any
/// rule decisions change it. Private backends can instead bind `candidates`.
pub fn plan_exports(
    provider: impl Into<native::Registration<CodegenPlan>>,
    inputs: Search<'_, PlannerInput, ExportError>,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    source: &str,
    pins: Pins,
    mode: Mode,
) -> Result<(PhysicalPlan, Selection)> {
    let (planner, manual) = MacroPlanner::link(provider, evidence, profile, space, source, Default::default())?;
    planner.plan_exports(inputs, manual, pins, mode)
}
