//! Offline selection. A receipt records only decisions and the identities of
//! the selected input and residual. Neither is a trusted intermediate value.
use crate::cost::formula::{CodegenPlan, MacroProgram, PhysicalPlan, PlanningContext, native, schedule};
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
use std::borrow::Borrow;

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

pub const DEFAULT_MAX_PLANS: usize = 64;

pub enum Mode {
    Search { limit: usize },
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
        // Outcomes.restricted_path and checked_replay: pins are inclusion,
        // receipts are exact. Neither path accepts a caller-supplied artifact.
        let (mode, expected) = match self {
            Self::Replay(saved) => {
                let mut bindings = Bindings::new();
                for (key, arm) in saved.bindings {
                    bind(&mut bindings, key, arm)?;
                }
                (policy::Mode::Replay(bindings), Some((saved.input_hash, saved.pipeline_hash)))
            }
            Self::Search { limit } => (policy::Mode::Search { limit }, None),
        };
        let (bindings, result) = match policy::plan(plans, mode, eligible, price, emit) {
            Err(e @ policy::PlanError::Limit(_)) => {
                return Err(format!("{e}; use --bind or raise --max-plans").into());
            }
            other => other?,
        };
        let (input, output) = identify(&result);
        let (input_hash, pipeline_hash) = match expected {
            Some((i, p)) if i == input && p == output => (i, p),
            Some((i, _)) if i != input => return Err("selection belongs to another input".into()),
            Some(_) => return Err("replayed selection changed the residual pipeline".into()),
            None => (input.to_owned(), output.to_owned()),
        };
        let receipt = Selection {
            input_hash,
            pipeline_hash,
            bindings: bindings.into_iter().collect(),
        };
        Ok((result, receipt))
    }

    fn check_input(&self, input: &PlannerInput) -> Result<()> {
        if matches!(self, Self::Replay(saved) if saved.input_hash != input.input_hash) {
            return Err("selection belongs to another input".into());
        }
        Ok(())
    }
}

/// Link a schedule to one export. Pass a borrowed export for a static product
/// or move it into a dependent continuation. Each reached term is checked
/// against that same export; the application chooses the result type.
pub fn candidates<'a, A: 'a>(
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
        let plans = candidates(self.input, self.evidence, library, manual, |input, term| {
            term.plan_with(input, self.evidence, self.profile, self.space, &compose)
        })?;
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
    pub compiler: native::Compiler,
}

impl<'a> MacroPlanner<'a> {
    fn link(
        provider: impl Into<native::Registration>,
        evidence: &'a DatasetEvidence,
        profile: Option<&'a Profile>,
        space: Space,
        source: &str,
    ) -> Result<(Self, schedule::Strategy)> {
        let library = schedule::Library::standard()?;
        let (compiler, strategy) = native::parse_with(provider, source, &library, &native::library()?)?;
        Ok((Self { evidence, profile, space, library, compiler }, strategy))
    }

    fn prepare<'b>(
        &'b self,
        input: impl Borrow<PlannerInput> + 'b,
        manual: schedule::Strategy,
    ) -> Result<Expression<'b, MacroProgram, ExportError>, ExportError> {
        candidates(input, self.evidence, &self.library, manual, |input, term| {
            term.prepare_with(input, self.evidence, self.profile, self.space, |env| self.compiler.compose(env))
        })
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
        let manual = manual.reusable();
        let plans = inputs.bind(|input| {
            // An unknown domain is a link failure, not a leaf that a pin
            // on an as-yet undiscovered key can hide.
            if let Err(e) = self.compiler.check_incumbent(&input) {
                return Search::invalid(e.0);
            }
            match self.prepare(input, manual()) {
                Ok(expression) => expression.into(),
                Err(e) => Search::invalid(e.0),
            }
        });
        self.select(plans.constrain(pins.0), mode)
    }

    fn select(
        &self,
        plans: impl policy::PlanSpace<MacroProgram, ExportError>,
        mode: Mode,
    ) -> Result<(PhysicalPlan, Selection)> {
        mode.select(
            plans,
            |_| Ok(true),
            |f| {
                let bound = f.report.whole_run.as_ref()
                    .map(|cost| bounds::upper(cost, self.evidence)).transpose()?.flatten();
                let score = bound.map(|q| q.exact().map_err(|e| ExportError(e.to_string()))).transpose()?;
                Ok((score.is_none(), score))
            },
            Residualize::residualize,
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
    mode.check_input(input)?;
    let (planner, manual) = MacroPlanner::link(input.configuration.target, evidence, profile, space, source)?;
    let plans = planner.prepare(input, manual)?.constrain(pins.0)?;
    planner.select(plans, mode)
}

/// Compose compiler alternatives with the linked rule planner. An
/// export is an intermediate value, not a point at which to pick a winner.
/// The macro must be able to reconstruct the graph's incumbent before any
/// rule decisions change it. Private backends can instead bind `candidates`.
pub fn plan_exports(
    provider: impl Into<native::Registration>,
    inputs: Search<'_, PlannerInput, ExportError>,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    source: &str,
    pins: Pins,
    mode: Mode,
) -> Result<(PhysicalPlan, Selection)> {
    let (planner, manual) = MacroPlanner::link(provider, evidence, profile, space, source)?;
    planner.plan_exports(inputs, manual, pins, mode)
}
