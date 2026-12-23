//! Check compiler records and adopt cost-model proposals through production.
use cq_cost_model::{AdviceReport, Decision, IndexDemand, Listing, Model, Space, bounds};
use cq_cost_model::estimate::{Profile, Synthesized};
use std::{cell::OnceCell, rc::Rc};
use cq_cost_model::record::{ExportError, PlannerInput, Result, Target};
use cq_evidence::DatasetEvidence;
use cq_lang_datalog_round as round;

pub mod advice;
pub mod estimate;
#[cfg(feature = "providers")]
pub mod formula;
pub mod inferred;
pub mod invariant_bridges;
mod orders;
pub mod shared_filters;

fn error(message: impl Into<String>) -> ExportError { ExportError(message.into()) }

pub(crate) fn dataset<'a>(input: &'a PlannerInput, evidence: &'a DatasetEvidence) -> Result<bounds::Dataset<'a>> {
    bounds::Dataset::with_attachment(input, evidence, || {
        let source: round::seminaive::source::Program = syn::parse_str(&input.source)?;
        let attachment = source.declared_evidence.ok_or_else(|| error("bound input has no evidence attachment"))?;
        Ok(std::sync::Arc::unwrap_or_clone(attachment.document))
    })
}

/// The validated witness and its compilation memo belong to this borrow,
/// never to an input_hash lookup. A revaluation creates another Recording.
pub(crate) struct Recording<'a> {
    input: &'a PlannerInput,
    checked: OnceCell<Result<Option<advice::Production>>>,
}

impl<'a> Recording<'a> {
    pub(crate) fn new(input: &'a PlannerInput) -> Self {
        Self { input, checked: OnceCell::new() }
    }

    fn input(&self) -> &'a PlannerInput { self.input }

    fn validate(&self) -> Result<Option<&advice::Production>> {
        self.checked.get_or_init(|| crate::export::validate(self.input).map(|p| p.map(advice::Production::new)))
            .as_ref().map(Option::as_ref).map_err(Clone::clone)
    }
}

/// Proposals, demands, exclusions and solution identities belong to a solve.
struct Prepared<'a> {
    model: Model<'a>,
    production: Option<&'a advice::Production>,
}

/// The model borrows its synthesized statistics. Keep their storage in
/// the enclosing scope, separate from the cell containing the model.
pub(crate) struct Analysis<'a> {
    record: Recording<'a>,
    evidence: &'a DatasetEvidence,
    target: &'a str,
    space: Space,
    profile: Option<&'a Profile>,
    history: OnceCell<Result<Synthesized>>,
}

impl<'a> Analysis<'a> {
    pub(crate) fn new(record: Recording<'a>, evidence: &'a DatasetEvidence, profile: Option<&'a Profile>, space: Space) -> Self {
        let target = match record.input().configuration.target {
            Target::Gpu => "gpu",
            Target::Cpu => "cpu",
            Target::CpuPar => "cpu-par",
        };
        Self { record, evidence, target, space, profile, history: OnceCell::new() }
    }

    pub(crate) fn session(&self) -> Session<'_> {
        Session { analysis: self, initial: OnceCell::new() }
    }

    fn prepare(&self) -> Result<Prepared<'_>> {
        let input = self.record.input();
        let production = self.record.validate()?;
        let recorded = production.map(|p| &p.original);
        let evidence = self.evidence;
        let dataset = dataset(input, evidence)?;
        let synthesized = self.profile.map(|profile| {
            self.history.get_or_init(|| {
                let program = recorded.ok_or_else(|| error("derived-relation estimates need a recorded Datalog Round"))?;
                cq_cost_model::estimate::synthesize(input, evidence, profile, estimate::project(program, evidence)?)
            }).as_ref().map_err(Clone::clone)
        }).transpose()?;
        let mut model = Model::new(dataset, self.target, self.space, self.profile.zip(synthesized))?;
        if let Some(program) = recorded {
            let source = &program.storage.seminaive.strata.source;
            if source.declared_evidence.is_some() {
                let measured = synthesized.map_or(evidence, |extended| &extended.evidence);
                model.infer_rows(|| Ok((inferred::project(source)?, inferred::bound(source, measured)?)), |at| {
                    let owner = program.context.owner(at);
                    program.context.strata.iter().any(|s| !s.steps.is_empty() && s.members.contains(&owner))
                })?;
            }
        }
        Ok(Prepared { model, production })
    }
}

/// Preparation.substitution: one immutable question per export. Demand the
/// answer only at a solve, after preflight, pins and per-term validation.
pub(crate) struct Session<'a> {
    analysis: &'a Analysis<'a>,
    initial: OnceCell<Result<Prepared<'a>>>,
}

impl Session<'_> {
    #[cfg(feature = "providers")]
    pub(crate) fn input(&self) -> &PlannerInput { self.analysis.record.input() }
    #[cfg(feature = "providers")]
    pub(crate) fn evidence(&self) -> &DatasetEvidence { self.analysis.evidence }

    fn solver<'s>(&'s self, mut requirements: orders::Requirements<'s>) -> Result<Solver<'s>> {
        let initial = self.initial.get_or_init(|| self.analysis.prepare()).as_ref().map_err(Clone::clone)?;
        if let Some(production) = initial.production {
            requirements.preserve_splits(&production.original);
        }
        Ok(Solver { analysis: self.analysis, initial, requirements })
    }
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
    Analysis { target, ..Analysis::new(Recording::new(input), evidence, profile, space) }.prepare()?.model.listed()
}

/// A composition crate supplies the analysis. Every invocation receives the
/// current model, even when a manual order caused a fresh valuation.
pub trait OrderPolicy: 'static {
    fn validate(&self, input: &PlannerInput) -> Result<()>;
    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<cq_cost_model::Proposals<'m>>;
}

/// Solver inputs independent of any physical backend or schedule syntax.
/// Keys are rule variants, not hole indices.
#[derive(Default)]
pub struct OrderRequest<'a> {
    pub policy: Option<&'a dyn OrderPolicy>,
    pub join_orders: std::collections::BTreeMap<usize, Vec<usize>>,
    pub valuations: std::collections::BTreeMap<usize, String>,
}

impl OrderRequest<'_> {
    /// Validate pins and policy against this recording before ranking.
    pub fn analyze(
        &self, input: &PlannerInput, evidence: &DatasetEvidence, target: &str,
        space: Space, profile: Option<&Profile>,
    ) -> Result<AdviceReport> {
        let requirements = orders::Requirements::resolve(input, &self.join_orders, &self.valuations)?;
        if let Some(policy) = self.policy { policy.validate(input)?; }
        let analysis = Analysis { target, ..Analysis::new(Recording::new(input), evidence, profile, space) };
        analysis.session().solver(requirements)?.solve(self.policy, |report, _, _, _| Ok(report))
    }
}

fn analyze_inner(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    target: &str,
    space: Space,
    profile: Option<&Profile>,
) -> Result<AdviceReport> {
    OrderRequest::default().analyze(input, evidence, target, space, profile)
}

struct Solver<'a> {
    analysis: &'a Analysis<'a>,
    initial: &'a Prepared<'a>,
    requirements: orders::Requirements<'a>,
}

impl Solver<'_> {
    /// Keep the winning valuation, its physical witness and the production
    /// compilation together. Never re-run the optimizer to recover a lost choice.
    fn solve<T>(
        &self,
        policy: Option<&dyn OrderPolicy>,
        finish: impl FnOnce(AdviceReport, &cq_cost_model::Proposals<'_>, Option<&Rc<round::Program>>, Option<Rc<advice::Compiled>>) -> Result<T>,
    ) -> Result<T> {
        let input = self.analysis.record.input();
        let mut search = self.requirements.search();
        let mut finish = Some(finish);
        let mut attempt = |prepared: &Prepared<'_>| {
            let model = &prepared.model;
            let recorded = prepared.production.map(|p| &p.original);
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
            let Some(production) = prepared.production else { break (report, None) };
            let changed: Vec<usize> = (0..report.holes.len()).filter(|&at| report.holes[at].decision == Decision::Changed).collect();
            let compiled = match production.compile_report(input, &report) {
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
            let actual = compiled.provisions();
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
                if !gap {
                    if let Some(next) = search.check_replay(input, &production.original, &compiled.planned, &report)? {
                        return Ok(Err(next));
                    }
                    break (report, Some(compiled));
                }
            };
            let (text, validation) = advice::render(input, &report, compiled.as_deref())?;
            report.advice = text;
            report.validation = validation;
            let finish = finish.take().expect("only the accepted solution is lowered");
            Ok(Ok(finish(report, &proposals, recorded, compiled)?))
        };
        let mut result = attempt(self.initial)?;
        loop {
            match result {
                Ok(solution) => return Ok(solution),
                Err(next) => {
                    // Bypass the slot: changed VO, same evidence and pricing
                    // context. Never replace a sibling's original model.
                    let analysis = Analysis {
                        target: self.analysis.target,
                        ..Analysis::new(Recording::new(&next), self.analysis.evidence,
                            self.analysis.profile, self.analysis.space)
                    };
                    result = attempt(&analysis.prepare()?)?;
                }
            }
        }
    }
}
