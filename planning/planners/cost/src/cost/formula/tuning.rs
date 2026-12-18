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

use super::schedule::{RuleConstraints, packages::QueryExecution};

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

#[derive(Clone, Default, Serialize)]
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
            let old = self.variants.get(&variant).cloned().unwrap_or_default();
            Ok((variant, old.meet(&constraint)?))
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
            let Origin::Rule { variant, .. } = hole.origin else { continue };
            let Some(pin) = self.variants.get(&variant) else { continue };
            found += 1;
            pin.validate(target, &hole.origin)?;
        }
        if found != self.variants.len() {
            return Err(error("constraints name an unknown rule version"));
        }
        crate::cost::orders::Requirements::resolve(input, &self.join_orders, &self.valuations)
    }
}

impl ExecutionModel {
    /// Read the incumbent by Round hole, not by Seminaive variant.
    pub fn recorded(program: &round::Program, at: usize) -> Result<Self> {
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

/// Comparable whole-run quotes, independent of any delivery pin.
#[derive(Clone, Copy, Default)]
pub struct SerialPrices {
    pub pull: Option<u64>,
    pub push: Option<u64>,
}

impl SerialPrices {
    pub fn quote(self, model: ExecutionModel) -> Option<u64> {
        match model { ExecutionModel::Pull => self.pull, ExecutionModel::Push => self.push }
    }
}

/// Price both terminals against one adopted order. Per-changing-row work
/// alone cannot establish the cost of a complete run.
pub fn serial_prices(
    env: &PlanningContext<'_, '_>, h: &cq_cost_model::HoleAdvice,
) -> Result<SerialPrices> {
    let Some(rates) = env.constraints().host_rates else { return Ok(SerialPrices::default()) };
    let Some(work) = env.proposals.evaluation_work(h)?
        .filter(|n| h.basis != cq_cost_model::Basis::PerRow && n.is_finite() && *n < u64::MAX as f64)
    else { return Ok(SerialPrices::default()) };
    let work = work.ceil() as u64;
    let starts = if h.origin.changing() {
        let Some(cascade) = env.proposals.realization(h).and_then(|d| d.order.cascade.as_ref())
            .filter(|c| c.rounds.is_finite() && c.rounds > 0.0)
        else { return Ok(SerialPrices::default()) };
        cascade.rounds.ceil() as u64
    } else { 1 };
    // Shared builds are charged by the relational model, not by delivery.
    let price = |rate: Price| {
        Work::<std::convert::Infallible>::local(rate.startup.checked_mul(starts)?)
            .combine(Work::local(rate.per_work.checked_mul(work)?))
            .quote(|never| match *never {})
    };
    Ok(SerialPrices { pull: price(rates.pull), push: price(rates.push) })
}

/// Select serial terminals without constructing a compiler graph or queues.
pub fn serial(env: &PlanningContext<'_, '_>) -> Result<BTreeMap<usize, SerialPlan>> {
    let mut selected = BTreeMap::new();
    let request = env.constraints();
    for h in &env.report.holes {
        let Origin::Rule { variant, .. } = h.origin else { continue };
        let incumbent = ExecutionModel::recorded(env.recorded, h.hole)?;
        let prices = serial_prices(env, h)?;
        let SerialPrices { pull: pull_cost, push: push_cost } = prices;
        let pin = request.variants.get(&variant).and_then(|v| v.get::<QueryExecution>()).copied();
        let models = [ExecutionModel::Pull, ExecutionModel::Push];
        let candidates = Alternatives::new(incumbent).extend(
            models.into_iter().filter(|&m| m != incumbent)
        );
        let delivery = env.alternatives::<QueryExecution, _>(&variant, candidates)?
            .pin(pin)
            .select(|&model| prices.quote(model)).value;
        let basis = if pin.is_some() { "pinned" } else if pull_cost.is_some() && push_cost.is_some() {
            "host rates × estimated work and starts"
        } else { "recorded: need host rates and comparable invocation/work estimates" };
        selected.insert(variant, SerialPlan { execution_model: delivery, pull_cost, push_cost, basis });
    }
    Ok(selected)
}
