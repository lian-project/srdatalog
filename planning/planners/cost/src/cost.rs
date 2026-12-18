//! Check compiler records and adopt cost-model proposals through production.
use cq_cost_model::{AdviceReport, Decision, IndexDemand, Listing, Model, Space, bounds};
use cq_cost_model::estimate::{Profile, Synthesized};
use std::rc::Rc;
use cq_cost_model::record::{CheckedIr, ExportError, PlannerInput, Result};
use cq_evidence::DatasetEvidence;
use cq_lang_datalog_round as round;
use crate::export::CheckInput;

pub mod advice;
pub mod estimate;
pub mod formula;
pub mod inferred;
pub mod invariant_bridges;
mod orders;
pub mod shared_filters;

fn error(message: impl Into<String>) -> ExportError { ExportError(message.into()) }

pub(crate) fn dataset<'a>(input: &'a PlannerInput, evidence: &'a DatasetEvidence) -> Result<bounds::Dataset<'a>> {
    bounds::Dataset::with_attachment(input, evidence, || {
        let source: round::incremental::source::Program = syn::parse_str(&input.source)?;
        let attachment = source.declared_evidence.ok_or_else(|| error("bound input has no evidence attachment"))?;
        Ok(std::sync::Arc::unwrap_or_clone(attachment.document))
    })
}

/// Only immutable facts and the checked recording may cross policy branches.
/// Proposals, demands, exclusions and production witnesses belong to a solve.
struct Prepared<'a> {
    model: Model<'a>,
    recorded: Option<Rc<round::Program>>,
}

fn prepare<'a>(
    input: &'a PlannerInput, evidence: &'a DatasetEvidence, target: &'a str,
    space: Space, profile: Option<&'a Profile>, synthesized: &'a mut Option<Synthesized>,
) -> Result<Prepared<'a>> {
    input.check()?;
    let dataset = dataset(input, evidence)?;
    let recorded = match &input.checked_ir {
        CheckedIr::Datalog { .. } => Some(Rc::new(advice::recorded(input)?)),
        CheckedIr::Cq {} => None,
    };
    *synthesized = profile.map(|profile| {
        let program = recorded.as_ref().ok_or_else(|| error("derived-relation estimates need a recorded Datalog Round"))?;
        cq_cost_model::estimate::synthesize(input, evidence, profile, estimate::project(program, evidence)?)
    }).transpose()?;
    let mut model = Model::new(dataset, target, space, profile.zip(synthesized.as_ref()))?;
    if let Some(program) = &recorded {
        let source = &program.storage.incremental.strata.source;
        if source.declared_evidence.is_some() {
            let measured = synthesized.as_ref().map_or(evidence, |extended| &extended.evidence);
            model.infer_rows(|| Ok((inferred::project(source)?, inferred::bound(source, measured)?)), |at| {
                let owner = program.context.owner(at);
                program.context.strata.iter().any(|s| !s.steps.is_empty() && s.members.contains(&owner))
            })?;
        }
    }
    Ok(Prepared { model, recorded })
}

/// Rank each hole's valuations by their estimated work, found by a search
/// over the declared [`Space`], and certify the ones the decision weighs.
/// The single greedy stratum order and every reused demand are recorded;
/// neither a printer nor runtime re-optimizes.
pub fn analyze(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
) -> Result<AdviceReport> {
    analyze_with(input, evidence, target, Space::default())
}

/// [`analyze`] over a declared space of valuations.
pub fn analyze_with(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
) -> Result<AdviceReport> {
    analyze_inner(input, evidence, target, space, None)
}

/// [`analyze_with`], reading derived relations the evidence does not bind
/// through facts synthesized from a profile. Decisions that rest on an
/// estimate are marked [`cq_cost_model::Basis::Predicted`].
pub fn analyze_predicted(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: &Profile,
) -> Result<AdviceReport> {
    analyze_inner(input, evidence, target, space, Some(profile))
}

/// The [`Listing`] of every hole, in hole order.
pub fn listed(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: Option<&Profile>,
) -> Result<Vec<Listing>> {
    prepare(input, evidence, target, space, profile, &mut None)?.model.listed()
}

fn analyze_inner(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: Option<&Profile>,
) -> Result<AdviceReport> {
    let problem = Problem { input, evidence, target, space, profile, requirements: Default::default() };
    problem.prepare(&mut None)?.solve(None, |report, _, _, _| Ok(report))
}

struct Problem<'a> {
    input: &'a PlannerInput,
    evidence: &'a DatasetEvidence,
    target: &'a str,
    space: Space,
    profile: Option<&'a Profile>,
    requirements: orders::Requirements<'a>,
}

struct Solver<'a> {
    problem: &'a Problem<'a>,
    initial: Prepared<'a>,
}

impl Problem<'_> {
    fn prepare<'a>(&'a self, synthesized: &'a mut Option<Synthesized>) -> Result<Solver<'a>> {
        let initial = prepare(self.input, self.evidence, self.target, self.space, self.profile, synthesized)?;
        Ok(Solver { problem: self, initial })
    }
}

impl Solver<'_> {
    /// Keep the winning valuation, its physical witness and the production
    /// compilation together. Never re-run the optimizer to recover a lost choice.
    fn solve<T>(
        &self,
        policy: Option<&dyn formula::schedule::OrderPolicy>,
        finish: impl FnOnce(AdviceReport, &cq_cost_model::Proposals<'_>, Option<&Rc<round::Program>>, Option<advice::Compiled>) -> Result<T>,
    ) -> Result<T> {
        let problem = self.problem;
        let input = problem.input;
        let mut search = problem.requirements.search();
        let mut finish = Some(finish);
        let mut attempt = |prepared: &Prepared<'_>| {
            let model = &prepared.model;
            let recorded = prepared.recorded.as_ref();
            // Rebuild recommendations on revaluation, not on repricing.
            // Eligibility, pins, adoption and actual layouts stay here.
            let mut proposals = match policy {
                Some(policy) => {
                    let selected = policy.proposals(model)?;
                    if selected.excluded.len() != input.holes.len() || selected.excluded.iter().any(|e|
                        e.keep_order || e.rejected.is_some() || e.partial.is_some() || !e.indexes.is_empty())
                    {
                        return Err(error("order policy cannot supply compiler exclusions"));
                    }
                    selected
                }
                None => model.proposals()?,
            };
            let (mut report, compiled) = loop {
                search.restrict(&mut proposals);
                let mut report = proposals.propose()?;
                if let Some(program) = recorded {
                    match search.check(input, program, &mut report)? {
                        orders::Step::Accepted => (),
                        orders::Step::Reprice => continue,
                        orders::Step::Revalue(next) => return Ok(Err(next)),
                    }
                }
                advice::record_admission_constraints(input, recorded.map(Rc::as_ref), &mut report)?;
            let Some(program) = recorded else { break (report, None) };
            let changed: Vec<usize> = (0..report.holes.len()).filter(|&at| report.holes[at].decision == Decision::Changed).collect();
            let compiled = match advice::compile_report(input, program, &report) {
                Ok(Ok(compiled)) => compiled,
                outcome => {
                    // Attribute the rejection to the holes production rejects alone.
                    let alone = advice::each_alone(input, &changed, |program, &at|
                        advice::provisioned(program, &input.holes[at], &report.holes[at].candidates[report.holes[at].selected].plan))?;
                    let mut attributed = false;
                    for (&at, alone) in changed.iter().zip(alone) {
                        if let Err(reason) = alone {
                            search.reject(at, &reason)?;
                            proposals.excluded[at].rejected = Some(reason);
                            attributed = true;
                        }
                    }
                    if !attributed {
                        return Err(match outcome { Err(failure) => failure, Ok(Err(rejection)) => error(rejection), Ok(Ok(_)) => unreachable!() });
                    }
                    continue;
                }
            };
            let actual = advice::provisions(&compiled.1);
            let mut gap = false;
            for &at in &changed {
                let plan = &report.holes[at].candidates[report.holes[at].selected].plan;
                let missing: Vec<IndexDemand> = plan.demands.iter().filter(|demand| !actual.contains(*demand)).cloned().collect();
                let Some(first) = missing.first() else { continue };
                search.reject(at, &format!("missing index {first:?}"))?;
                gap = true;
                // Step advice keeps the written atom permutation, from which
                // Storage derives layouts: a gap there rules out partial reads.
                if plan.is_atom_order() { proposals.excluded[at].indexes.extend(missing); } else { proposals.excluded[at].partial = Some(first.clone()); }
            }
                if !gap { break (report, Some(compiled)); }
            };
            let (text, validation) = advice::render(input, &report, compiled.as_ref())?;
            report.advice = text;
            report.validation = validation;
            let finish = finish.take().expect("only the accepted solution is lowered");
            Ok(Ok(finish(report, &proposals, recorded, compiled)?))
        };
        let mut result = attempt(&self.initial)?;
        loop {
            match result {
                Ok(solution) => return Ok(solution),
                Err(next) => {
                    // Only a changed valuation invalidates the prepared facts.
                    result = attempt(&prepare(&next, problem.evidence, problem.target,
                        problem.space, problem.profile, &mut None)?)?;
                }
            }
        }
    }
}
