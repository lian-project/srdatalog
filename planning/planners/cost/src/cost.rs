//! Check compiler records and adopt cost-model proposals through production.
use cq_cost_model::{AdviceReport, Decision, IndexDemand, Listing, Model, Space, bounds};
use cq_cost_model::estimate::Profile;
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

/// Supply the model with source-derived facts and keep the checked Round
/// available to the adopter. A CQ-only record needs neither.
fn with_model<T>(input: &PlannerInput, evidence: &DatasetEvidence, target: &str,
    space: Space, profile: Option<&Profile>, consume: impl FnOnce(&Model<'_>, Option<&round::Program>) -> Result<T>) -> Result<T> {
    input.check()?;
    let dataset = dataset(input, evidence)?;
    let recorded = match &input.checked_ir {
        CheckedIr::Datalog { .. } => Some(advice::recorded(input)?),
        CheckedIr::Cq {} => None,
    };
    let synthesized = profile.map(|profile| {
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
    consume(&model, recorded.as_ref())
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
    with_model(input, evidence, target, space, profile, |model, _| model.listed())
}

fn analyze_inner(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: Option<&Profile>,
) -> Result<AdviceReport> {
    solve(input, evidence, target, space, profile, &Default::default(), None, |report, _, _, _| Ok(report))
}

/// Keep the winning valuation, its physical witness and the production
/// compilation together. Never re-run the optimizer to recover a lost choice.
fn solve<T>(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: Option<&Profile>,
    requirements: &orders::Requirements<'_>,
    policy: Option<&dyn formula::schedule::OrderPolicy>,
    finish: impl FnOnce(AdviceReport, &cq_cost_model::Proposals<'_>, Option<&round::Program>, Option<&advice::Compiled>) -> Result<T>,
) -> Result<T> {
    let mut search = requirements.search();
    let mut valuation = None;
    let mut finish = Some(finish);
    loop {
        let result = with_model(valuation.as_ref().unwrap_or(input), evidence, target, space, profile, |model, recorded| {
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
                advice::record_admission_constraints(input, recorded, &mut report)?;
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
            Ok(Ok(finish(report, &proposals, recorded, compiled.as_ref())?))
        })?;
        match result {
            Ok(solution) => return Ok(solution),
            Err(next) => valuation = Some(next),
        }
    }
}
