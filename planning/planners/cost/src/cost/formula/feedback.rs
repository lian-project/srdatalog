//! Compare complete residuals, never a collage of locally fastest operators.
//! The run log can name candidates by digest but cannot supply Rust code.
use super::{DatalogConfiguration, PlannerInput, Result, Target, error, round};
use cq_datalog_configuration::passes;
use crate::export::CheckInput;
use cq_cost_model::record::{CheckedIr, DatasetIdentity, SourceForm, check_hash, sha256};
use cq_stage::route::Choice;
use quote::{ToTokens, quote};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// One campaign: same program, input, build, hardware, worker count, warmup
/// and timing boundary. Only completed, oracle-checked observations qualify.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Campaign {
    pub input_hash: String,
    pub context_hash: String,
    pub oracle_hash: String,
    pub runs: Vec<Run>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Run {
    pub input_hash: String,
    pub pipeline_hash: String,
    pub context_hash: String,
    pub answer_hash: String,
    pub samples_ns: Vec<u64>,
}

#[derive(Serialize)]
pub struct Comparison {
    pub target: Target,
    pub input_hash: String,
    pub context_hash: String,
    pub oracle_hash: String,
    pub candidates: Vec<Observation>,
    pub selected: usize,
}

#[derive(Serialize)]
pub struct Observation {
    pub pipeline_hash: String,
    pub samples: usize,
    pub median_ns: Option<f64>,
    /// Relative to the fastest measured candidate; 1 is best.
    pub slowdown: Option<f64>,
}

#[derive(Serialize)]
pub struct Selection {
    pub report: Comparison,
    pub pipeline: String,
    pub pipeline_hash: String,
}

/// First path is the trusted incumbent. Inputs are explicitly supplied
/// compiler programs, not paths from the run log. Measure their exact bytes.
pub fn select(input: &PlannerInput, paths: &[String], campaign: Campaign) -> Result<Selection> {
    input.check()?;
    if !matches!(input.checked_ir, CheckedIr::Datalog { source_form: SourceForm::Authored, .. })
        || !matches!(input.identity.dataset, DatasetIdentity::Bound { .. })
        || campaign.input_hash != input.input_hash {
        return Err(error("feedback requires this dataset-bound authored Datalog input"));
    }
    check_hash(&campaign.context_hash)?;
    check_hash(&campaign.oracle_hash)?;
    let mut source: round::incremental::source::Program = syn::parse_str(&input.source)?;
    source.declared_evidence = None;
    let guard = passes::shared_filter_hash(&source);
    let expected = quote!(source_hash(#guard));
    let mut history = BTreeMap::new();
    for run in campaign.runs {
        if run.input_hash != input.input_hash || run.context_hash != campaign.context_hash
            || run.answer_hash != campaign.oracle_hash {
            return Err(error("run input, context or answer does not match the campaign"));
        }
        let mut samples = run.samples_ns;
        if samples.is_empty() || samples.contains(&0) { return Err(error("expected positive elapsed samples")); }
        let n = samples.len();
        let (lo, hi, _) = samples.select_nth_unstable(n / 2);
        // Twice the median allows exact comparisons for even samples and u64::MAX.
        let left = if n % 2 == 0 { *lo.iter().max().unwrap() } else { *hi };
        let twice = u128::from(left) + u128::from(*hi);
        if history.insert(run.pipeline_hash, (n, twice)).is_some() {
            return Err(error("duplicate timing series for one pipeline"));
        }
    }
    let fastest = history.values().map(|&(_, twice)| twice).min();
    let mut candidates = Vec::with_capacity(paths.len());
    let mut seen = BTreeSet::new();
    let mut best: Option<Choice<(usize, DatalogConfiguration), u128>> = None;
    for (at, path) in paths.iter().enumerate() {
        let pipeline_hash = sha256(path);
        if !seen.insert(pipeline_hash.clone()) {
            return Err(error("duplicate candidate pipeline"));
        }
        let mut config: DatalogConfiguration = syn::parse_str(path)?;
        let stage = config.stratify.get_or_insert_with(|| syn::parse_quote!(::cq_datalog::passes::stratify));
        if stage.path != syn::parse_quote!(::cq_datalog::passes::stratify)
            || (!stage.arguments.is_empty() && stage.arguments.to_string() != expected.to_string()) {
            return Err(error(format!("candidate {at}: incompatible source guard or stratification")));
        }
        stage.arguments = expected.clone();
        config.clone().resolve_entry(false)?;
        let cq = cq_datalog_fork::resolve_cq(config.cq.clone().unwrap_or_default())?;
        let batch = config.terminals.clone().unwrap_or_default().interface(&cq)? == round::HoleInterface::Batch;
        // Host parallelism is an attested property of the run's input,
        // not a macro spelling: extensions may provide their own workers.
        if batch != (input.configuration.target == Target::Gpu) {
            return Err(error(format!("candidate {at}: incompatible target storage")));
        }
        let measurement = history.remove(&pipeline_hash);
        let cost = measurement.map(|(_, twice)| twice);
        candidates.push(Observation {
            pipeline_hash,
            samples: measurement.map_or(0, |(n, _)| n),
            median_ns: cost.map(|x| x as f64 / 2.),
            slowdown: cost.zip(fastest).map(|(x, min)| x as f64 / min as f64),
        });
        let offered = Choice::new((at, config), cost);
        best = Some(match best { None => offered, Some(old) => old.or(offered) });
    }
    if !history.is_empty() { return Err(error("timing series names a pipeline outside the comparison")); }
    let (selected, config) = best.ok_or_else(|| error("missing incumbent pipeline"))?.plan;
    let pipeline = config.to_token_stream().to_string();
    Ok(Selection {
        report: Comparison {
            target: input.configuration.target,
            input_hash: campaign.input_hash,
            context_hash: campaign.context_hash,
            oracle_hash: campaign.oracle_hash,
            candidates, selected,
        },
        pipeline_hash: sha256(&pipeline), pipeline,
    })
}
