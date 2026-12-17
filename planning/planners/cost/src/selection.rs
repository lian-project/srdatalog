//! The search sees checked formulas. Only the compiler's existing pipeline
//! projection is published to the consumer; names stay in an offline receipt.
use super::Result;
use cq_cost::cost::formula::{PhysicalPlan, native, schedule};
use cq_cost_model::{
    Space, bounds,
    estimate::Profile,
    record::{ExportError, PlannerInput},
};
use cq_evidence::DatasetEvidence;
use cq_schedule::symbolic::Bindings;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Selection {
    input_hash: String,
    pipeline_hash: String,
    // A list keeps duplicate keys visible to validation on import.
    bindings: Vec<(String, String)>,
}

pub fn bind(pins: &mut Bindings, key: String, arm: String) -> Result<()> {
    if key.is_empty() || arm.is_empty() || pins.contains_key(&key) {
        return Err(format!("empty or duplicate selection for `{key}`").into());
    }
    pins.insert(key, arm);
    Ok(())
}

pub fn plan(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    flags: &BTreeMap<String, String>,
    pins: Bindings,
) -> Result<(PhysicalPlan, Selection)> {
    let source = std::fs::read_to_string(&flags["--schedule"])?;
    let (compiler, strategy) = native::parse(input.configuration.target, &source)?;
    let plans = strategy
        .then(|program| schedule::check(input, &program))
        .then(|policy| policy.plan_with(input, evidence, profile, space, |env| {
            compiler.lower(&env.lowering(), native::select(env)?)
        }))
        .constrain(pins)?;
    let (bindings, result) = if let Some(path) = flags.get("--replay-selection") {
        let saved: Selection = serde_json::from_slice(&std::fs::read(path)?)?;
        if saved.input_hash != input.input_hash {
            return Err("selection belongs to another input".into());
        }
        let mut bindings = Bindings::new();
        for (key, arm) in saved.bindings {
            bind(&mut bindings, key, arm)?;
        }
        let result = plans.replay(&bindings)?;
        if saved.pipeline_hash != result.pipeline_hash {
            return Err("replayed selection changed the residual pipeline".into());
        }
        (bindings, result)
    } else {
        // Bound the Cartesian product before doing any expensive compilation.
        // Never call a truncated search exhaustive.
        let limit = flags
            .get("--max-plans")
            .map_or(Ok(64), |n| n.parse::<usize>())?;
        if plans.candidates().nth(limit).is_some() {
            return Err(format!("more than {limit} plans; use --bind or raise --max-plans").into());
        }
        let mut candidates = plans.candidates();
        let first = candidates.next().ok_or("empty strategy")?;
        if let Some(second) = candidates.next() {
            let proposals = [first, second].into_iter().chain(candidates);
            plans.select(proposals, |f| {
                let bound = f
                    .report
                    .whole_run
                    .as_ref()
                    .map(|cost| bounds::upper(cost, evidence))
                    .transpose()?
                    .flatten();
                let score = bound
                    .map(|q| q.exact().map_err(|e| ExportError(e.to_string())))
                    .transpose()?;
                Ok((score.is_none(), score))
            })?
        } else {
            let result = plans.replay(&first)?;
            (first, result)
        }
    };
    let receipt = Selection {
        input_hash: input.input_hash.clone(),
        pipeline_hash: result.pipeline_hash.clone(),
        bindings: bindings.into_iter().collect(),
    };
    Ok((result, receipt))
}
