//! The search sees checked formulas. Only the compiler's existing pipeline
//! projection is published to the consumer; names stay in an offline receipt.
use crate::cost::formula::{PhysicalPlan, native, schedule};
use cq_cost_model::{
    Space, bounds,
    estimate::Profile,
    record::{ExportError, PlannerInput},
};
use cq_evidence::DatasetEvidence;
use cq_schedule::symbolic::Bindings;
use serde::{Deserialize, Serialize};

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

    pub fn validate(&self, schedule: bool, tuning: bool) -> Result<()> {
        if schedule && tuning {
            return Err("choose either --schedule or --tuning".into());
        }
        if !schedule && !self.0.is_empty() {
            return Err("selection options require --schedule".into());
        }
        Ok(())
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

pub fn plan(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    source: &str,
    pins: Pins,
    mode: Mode,
) -> Result<(PhysicalPlan, Selection)> {
    let (compiler, strategy) = native::parse(input.configuration.target, source)?;
    let plans = strategy
        .then(|program| schedule::check(input, &program))
        .then(|policy| {
            policy.plan_with(input, evidence, profile, space, |env| {
                compiler.lower(&env.lowering(), native::select(env)?)
            })
        })
        .constrain(pins.0)?;
    let (bindings, result) = match mode {
        Mode::Replay(saved) => {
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
        }
        Mode::Search { limit } => {
            // Bound the Cartesian product before doing any expensive compilation.
            // Never call a truncated search exhaustive.
            if plans.candidates().nth(limit).is_some() {
                return Err(
                    format!("more than {limit} plans; use --bind or raise --max-plans").into(),
                );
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
        }
    };
    let receipt = Selection {
        input_hash: input.input_hash.clone(),
        pipeline_hash: result.pipeline_hash.clone(),
        bindings: bindings.into_iter().collect(),
    };
    Ok((result, receipt))
}
