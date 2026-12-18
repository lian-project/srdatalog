//! A restriction on an identified search, not an extra program annotation.
//! Prices never authorize a new compiler path. A pinned decision removes
//! alternatives; unrelated decisions retain their normal cost comparisons.
use super::{CodegenPlan, PlanningContext, Origin, PlannerInput, Result, Target, error, round};
use cq_schedule::policy::{Alternatives, Work};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionModel { Pull, Push }

/// The producer has exactly one expansion protocol, not three independent flags.
/// `ResumePasses(n)`: n launches of one dispatch, each resuming the expansions the previous one saved.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ExpansionPolicy { Private, Shared, ResumePasses(u32) }

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct RuleConstraints {
    #[serde(rename = "delivery")]
    pub execution_model: Option<ExecutionModel>,
    #[serde(rename = "grain")]
    pub grain_size: Option<usize>,
    #[serde(rename = "chunks", skip_serializing_if = "Option::is_none")]
    pub chunks_per_worker: Option<usize>,
    #[serde(rename = "inline_below")]
    pub sequential_threshold: Option<usize>,
    #[serde(rename = "pool")]
    pub expansion_pool: Option<ExpansionPolicy>,
    #[serde(rename = "split")]
    pub split_levels: Option<bool>,
    #[serde(rename = "factor")]
    pub factor_root: Option<bool>,
    #[serde(rename = "spread")]
    pub distribute_roots: Option<bool>,
    #[serde(rename = "reserve_previous")]
    pub reserve_previous_output: Option<bool>,
}

impl RuleConstraints {
    /// Meet of partial assignments. An absent field is the unrestricted
    /// domain; two different singleton domains have empty intersection.
    pub(super) fn meet(mut self, other: Self, variant: usize) -> Result<Self> {
        macro_rules! combine {
            ($($field:ident),*) => {$(
                if let Some(value) = other.$field {
                    if self.$field.replace(value).is_some_and(|old| old != value) {
                        return Err(error(format!("variant {variant}: conflicting {} constraints", stringify!($field))));
                    }
                }
            )*};
        }
        combine!(execution_model, grain_size, chunks_per_worker, sequential_threshold, expansion_pool,
            split_levels, factor_root, distribute_roots, reserve_previous_output);
        Ok(self)
    }
}

fn matching<'a>(input: &'a PlannerInput, mut includes: impl FnMut(&Origin) -> bool + 'a)
    -> impl Iterator<Item = (usize, &'a Origin)> {
    input.holes.iter().filter_map(move |hole| match &hole.origin {
        origin @ Origin::Rule { variant, .. } if includes(origin) => Some((*variant, origin)),
        _ => None,
    })
}

impl CodegenPlan {
    /// Transform a family of full queues. No key or view hole is an
    /// Seminaive variant. Queue transformations compose in program order.
    pub fn on_rules(
        &mut self,
        env: &PlanningContext<'_, '_>,
        includes: impl FnMut(&Origin) -> bool,
        mut change: impl FnMut(&Origin, &mut cq_pipeline::Configuration),
    ) -> Result<()> {
        let mut rules = matching(env.input, includes).peekable();
        if rules.peek().is_none() { return Err(error("route selection matches no rule variant")); }
        for (variant, origin) in rules { change(origin, self.rule_pipeline(variant)); }
        Ok(())
    }
}

/// Both alternatives use the same time unit and the same work estimator.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Price { pub startup: u64, pub per_work: u64 }

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct HostRates { pub pull: Price, pub push: Price }

#[derive(Clone, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PlanConstraints {
    /// Includes the target, dataset and complete recorded compilation. A
    /// numerical variant index has no meaning outside that identity.
    pub input_hash: Option<String>,
    pub host_rates: Option<HostRates>,
    #[serde(default)]
    pub variants: BTreeMap<usize, RuleConstraints>,
    /// First reads of reorderable positive atoms, keyed by Seminaive version.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub join_orders: BTreeMap<usize, Vec<usize>>,
    /// Equality with the complete input valuation, including partial reads.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub valuations: BTreeMap<usize, String>,
    #[serde(default)]
    pub ratios: BTreeMap<String, usize>,
    /// None plans guarded propagation; false pins rounds and true requests
    /// immediate sweep on legal, otherwise unscheduled linear steps.
    pub sweep: Option<bool>,
}

impl PlanConstraints {
    pub(super) fn unrestricted(&self) -> bool {
        self.variants.is_empty() && self.join_orders.is_empty() && self.valuations.is_empty()
            && self.ratios.is_empty() && self.sweep.is_none()
            && self.host_rates.is_none() && self.input_hash.is_none()
    }

    /// Conjoin a policy over a set of rule versions. Validate the entire
    /// intersection before mutating any entry, including on late conflicts.
    pub fn restrict(
        &mut self, input: &PlannerInput,
        includes: impl FnMut(&Origin) -> bool, constraint: RuleConstraints,
    ) -> Result<()> {
        if self.input_hash.as_ref().is_some_and(|h| *h != input.input_hash) {
            return Err(error("tuning belongs to another input"));
        }
        let updates = matching(input, includes).map(|(variant, _)| {
            let old = self.variants.get(&variant).copied().unwrap_or_default();
            Ok((variant, old.meet(constraint, variant)?))
        }).collect::<Result<Vec<_>>>()?;
        if updates.is_empty() { return Err(error("tuning matches no rule variant")); }
        self.input_hash.get_or_insert_with(|| input.input_hash.clone());
        self.variants.extend(updates);
        Ok(())
    }

    pub(super) fn validate(&self, input: &PlannerInput) -> Result<crate::cost::orders::Requirements<'_>> {
        let target = input.configuration.target;
        let device = self.sweep.is_some() || !self.ratios.is_empty();
        if self.input_hash.as_ref().is_some_and(|h| *h != input.input_hash)
            || (self.input_hash.is_none() && !self.unrestricted()) {
            return Err(error("tuning requires the matching input_hash"));
        }
        if (target != Target::Cpu && self.host_rates.is_some()) || (target != Target::Gpu && device) {
            return Err(error("tuning does not apply to this target"));
        }
        let mut found = 0;
        for hole in &input.holes {
            let Origin::Rule { variant, seed, .. } = hole.origin else { continue };
            let Some(pin) = self.variants.get(&variant) else { continue };
            found += 1;
            let gpu = pin.expansion_pool.is_some() || pin.split_levels.is_some() || pin.distribute_roots.is_some()
                || pin.factor_root.is_some() || pin.reserve_previous_output.is_some();
            if (gpu && target != Target::Gpu)
                || (pin.execution_model.is_some() && target != Target::Cpu)
                || ((pin.sequential_threshold.is_some() || pin.grain_size.is_some() || pin.chunks_per_worker.is_some()) && target != Target::CpuPar) {
                return Err(error(format!("variant {variant}: tuning does not apply to this target")));
            }
            if matches!(pin.expansion_pool, Some(ExpansionPolicy::ResumePasses(0 | 1))) {
                return Err(error(format!("variant {variant}: `resume_passes` needs at least two passes")));
            }
            if seed && pin.reserve_previous_output == Some(true) {
                return Err(error(format!("variant {variant}: seed has no previous publication")));
            }
        }
        if found != self.variants.len() {
            return Err(error("constraints name an unknown rule version"));
        }
        crate::cost::orders::Requirements::resolve(input, &self.join_orders, &self.valuations)
    }
}

impl ExecutionModel {
    pub(super) fn recorded(program: &round::Program, at: usize) -> Result<Self> {
        match program.holes.get(at).ok_or_else(|| error("missing serial rule"))?.interface {
            round::HoleInterface::Push => Ok(Self::Push),
            round::HoleInterface::Pull => Ok(Self::Pull),
            round::HoleInterface::Batch => Err(error("batch terminal on a serial host")),
        }
    }
}

#[derive(Serialize)]
pub struct SerialPlan {
    #[serde(rename = "delivery")]
    pub execution_model: ExecutionModel,
    pub pull_cost: Option<u64>,
    pub push_cost: Option<u64>,
    pub basis: &'static str,
}

pub(super) fn serial(env: &PlanningContext<'_, '_>) -> Result<BTreeMap<usize, SerialPlan>> {
    let mut selected = BTreeMap::new();
    let request = env.constraints();
    for h in &env.report.holes {
        let Origin::Rule { variant, .. } = h.origin else { continue };
        let incumbent = ExecutionModel::recorded(env.recorded, h.hole)?;
        let evaluation = if request.host_rates.is_some() {
            env.proposals.evaluation_work(h)?.filter(|n| n.is_finite() && *n < u64::MAX as f64)
        } else { None };
        let price = |delivery| {
            let rates = request.host_rates?;
            let rate = match delivery { ExecutionModel::Pull => rates.pull, ExecutionModel::Push => rates.push };
            // No comparison between per-changing-row and whole-run costs.
            if h.basis == cq_cost_model::Basis::PerRow { return None; }
            let work = evaluation?.ceil() as u64;
            let starts = if h.origin.changing() {
                let n = env.proposals.realization(h)?.order.cascade.as_ref()?.rounds;
                if !n.is_finite() || n <= 0.0 { return None; }
                n.ceil() as u64
            } else { 1 };
            // Each invocation pays both costs. Shared builds are already
            // charged by the relational model, not by either delivery mode.
            Work::<std::convert::Infallible>::local(rate.startup.checked_mul(starts)?)
                .combine(Work::local(rate.per_work.checked_mul(work)?))
                .quote(|never| match *never {})
        };
        let pull_cost = price(ExecutionModel::Pull);
        let push_cost = price(ExecutionModel::Push);
        let pin = request.variants.get(&variant).and_then(|v| v.execution_model);
        let models = [ExecutionModel::Pull, ExecutionModel::Push];
        let candidates = Alternatives::new(incumbent).extend(
            models.into_iter().filter(|&m| m != incumbent)
        );
        let delivery = env.alternatives::<super::schedule::packages::QueryExecution, _>(&variant, candidates)?
            .pin(pin)
            .select(|model| match model {
                ExecutionModel::Pull => pull_cost,
                ExecutionModel::Push => push_cost,
            }).value;
        let basis = if pin.is_some() { "pinned" } else if pull_cost.is_some() && push_cost.is_some() {
            "host rates × estimated work and starts"
        } else { "recorded: need host rates and comparable invocation/work estimates" };
        selected.insert(variant, SerialPlan { execution_model: delivery, pull_cost, push_cost, basis });
    }
    Ok(selected)
}
