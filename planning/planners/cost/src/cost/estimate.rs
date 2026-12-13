//! Derive profile inputs from the recorded Round without rerunning the compiler.
use cq_cost_model::estimate::{self, Analysis, Example, Observed, Profile, Synthesized};
use cq_cost_model::record::{CheckedIr, ExportError, PlannerInput, Result};
use cq_evidence::DatasetEvidence;
use cq_lang_datalog_round as round;
use cq_syntax::symbol_name;
use crate::export::CheckInput;
use super::inferred;

fn analysis(input: &PlannerInput, evidence: &DatasetEvidence) -> Result<Analysis> {
    let CheckedIr::Datalog { round: recorded, .. } = &input.checked_ir else { return Err(ExportError("derived-relation estimates need a recorded Datalog Round".into())); };
    let program: round::Program = syn::parse_str(recorded)?;
    project(&program, evidence)
}

pub(super) fn project(program: &round::Program, evidence: &DatasetEvidence) -> Result<Analysis> {
    let source = &program.storage.incremental.strata.source;
    let bound = source.declared_evidence.iter().flat_map(|attachment| &attachment.bindings)
        .map(|binding| symbol_name(&binding.relation)).collect();
    let inferred = inferred::project(source)?;
    let views = source.views.iter().filter_map(|view| {
        Some((inferred.index(&symbol_name(&view.name))?, (inferred.index(&symbol_name(&view.base))?, view.columns())))
    }).collect();
    Ok(Analysis { inferred, facts: inferred::bound(source, evidence)?, bound, views })
}

/// Pair a completed run with the structural bounds of its dataset.
pub fn example(input: &PlannerInput, evidence: &DatasetEvidence, observed: &Observed) -> Result<Example> {
    input.check()?;
    super::dataset(input, evidence)?;
    estimate::example(input, evidence, observed, analysis(input, evidence)?)
}

/// Extend the evidence using the recorded program's derived relations.
pub fn synthesize(input: &PlannerInput, evidence: &DatasetEvidence, profile: &Profile) -> Result<Synthesized> {
    estimate::synthesize(input, evidence, profile, analysis(input, evidence)?)
}
