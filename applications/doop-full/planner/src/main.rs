//! Read the ordinary generated device Source on stdin. Only compiler-owned
//! pipeline tokens go to stdout; no external directive text is evaluated.
use cq_cost::{cost::formula, export::CheckInput, selection};
use cq_cost_model::estimate::Profile;
use cq_cost_model::record::{self, CheckedIr, DatasetIdentity, SourceForm, Target};
use cq_lang_datalog_round::{
    self as round,
    incremental::{DriverPolicy, source},
};
use std::{env, fs, io};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [plans, evidence, expected, options @ ..] = args.as_slice() else {
        return Err("expected plans, evidence and pinned input hash".into());
    };
    let mut profile = None;
    let mut tuning = None;
    let mut schedule = None;
    let mut pins = selection::Pins::default();
    for pair in options.chunks(2) {
        let [flag, path] = pair else { return Err("missing planner option value".into()) };
        match flag.as_str() {
            "--profile" if profile.is_none() => profile = Some(path),
            "--tuning" if tuning.is_none() => tuning = Some(path),
            "--schedule" if schedule.is_none() => schedule = Some(path),
            "--bind" => pins.bind(path)?,
            _ => return Err(format!("unknown or duplicate option {flag}").into()),
        }
    }
    pins.validate(schedule.is_some(), tuning.is_some())?;
    let input = record::from_stored(&fs::read_to_string(plans)?)?;
    if &input.input_hash != expected {
        return Err("planner input differs from pinned input hash".into());
    }
    input.check()?;
    if input.configuration.target != Target::Gpu {
        return Err("full DOOP requires consumed GPU records, not CPU orders".into());
    }
    let CheckedIr::Datalog {
        round,
        source_form: SourceForm::Authored,
    } = &input.checked_ir
    else {
        return Err("expected an authored Datalog GPU record".into());
    };
    let supplied: round::Program = syn::parse_str(round)?;
    let inc = &supplied.storage.incremental;
    if inc.driver != DriverPolicy::DeltaFirst {
        return Err("expected a delta-first seed program".into());
    }
    if !matches!(input.identity.dataset, DatasetIdentity::Bound { .. }) {
        return Err("expected a dataset-bound GPU record".into());
    }
    let mut recorded: source::Program = syn::parse_str(&input.source)?;
    recorded.declared_evidence = None;
    let generated: source::Program = syn::parse_str(&io::read_to_string(io::stdin())?)?;
    if recorded != generated {
        return Err("advice belongs to a different generated device program".into());
    }
    let facts = cq_evidence::parse_bytes(&fs::read(evidence)?)?;
    let profile: Option<Profile> = match profile {
        Some(path) => Some(serde_json::from_slice(&fs::read(path)?)?),
        None => None,
    };
    let formula = if let Some(path) = schedule {
        let source = fs::read_to_string(path)?;
        let mode = selection::Mode::Search { limit: selection::DEFAULT_MAX_PLANS };
        selection::plan(&input, &facts, profile.as_ref(), Default::default(), &source, pins, mode)?.0
    } else {
        let tuning = match tuning {
            Some(path) => serde_json::from_slice(&fs::read(path)?)?,
            None => formula::PlanConstraints::default(),
        };
        formula::plan_constrained(&input, &facts, profile.as_ref(), Default::default(), &tuning, |env| env.standard())?
    };
    let report = formula.report;
    eprintln!(
        "GPU advice: input={} dataset={} evidence={}",
        report.input_hash, report.dataset_hash, report.evidence_hash
    );
    println!("{}", formula.pipeline);
    Ok(())
}
