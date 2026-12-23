use super::{Origin, PlanningContext, Result, error};
use super::super::{round, schedule::packages::QueryExecution};
use cq_cost_model::record::ExportError;
use cq_schedule::{policy::{Alternatives, Work}, symbolic::{Expression, Search}};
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

/// Both alternatives use the same time unit and the same work estimator.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Price { pub startup: u64, pub per_work: u64 }

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct HostRates { pub pull: Price, pub push: Price }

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
    let Some(rates) = env.request::<super::super::native::StockConstraints>().and_then(|p| p.host_rates)
        else { return Ok(SerialPrices::default()) };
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

#[derive(Clone, Copy)]
struct Delivery {
    prices: SerialPrices,
    pinned: bool,
}

impl Delivery {
    fn plan(self, execution_model: ExecutionModel, exposed: bool) -> SerialPlan {
        let SerialPrices { pull: pull_cost, push: push_cost } = self.prices;
        let basis = if self.pinned { "pinned" } else if exposed {
            "whole-plan selection"
        } else if pull_cost.is_some() && push_cost.is_some() {
            "host rates × estimated work and starts"
        } else { "recorded: need host rates and comparable invocation/work estimates" };
        SerialPlan { execution_model, pull_cost, push_cost, basis }
    }
}

// Both interpreters observe the same recording, provider offers and pins.
// Local ranking keeps the incumbent first; named search has no local winner.
fn deliveries(env: &PlanningContext<'_, '_>) -> impl Iterator<Item = Result<(
    usize, Delivery, Alternatives<ExecutionModel, impl Iterator<Item = ExecutionModel>>,
)>> {
    env.report.holes.iter().filter_map(|h| match h.origin {
        Origin::Rule { variant, .. } => Some((variant, h)),
        _ => None,
    }).map(move |(variant, h)| {
        let incumbent = ExecutionModel::recorded(env.recorded, h.hole)?;
        let prices = serial_prices(env, h)?;
        let pin = env.constraints().variants.get(&variant).and_then(|v| v.get::<QueryExecution>()).copied();
        let models = [ExecutionModel::Pull, ExecutionModel::Push];
        let candidates = Alternatives::new(incumbent).extend(
            models.into_iter().filter(move |&m| m != incumbent)
        );
        let choices = env.alternatives::<QueryExecution, _>(&variant, candidates)?.pin(pin);
        Ok((variant, Delivery { prices, pinned: pin.is_some() }, choices))
    })
}

/// Select serial terminals without constructing a compiler graph or queues.
pub fn serial(env: &PlanningContext<'_, '_>) -> Result<BTreeMap<usize, SerialPlan>> {
    deliveries(env).map(|row| {
        let (variant, delivery, choices) = row?;
        let best = choices.select(|&model| delivery.prices.quote(model));
        Ok((variant, delivery.plan(best.value, false)))
    }).collect()
}

/// Expose the requested variants to whole-plan selection. Leave all other
/// decisions local. Each active site names the model itself, not its rank.
pub fn serial_plans<'s>(
    env: &'s PlanningContext<'_, '_>, mut site: impl FnMut(usize) -> Option<String>,
) -> Result<Search<'s, BTreeMap<usize, SerialPlan>, ExportError>> {
    let mut rows = Vec::new();
    for row in deliveries(env) {
        let (variant, delivery, choices) = row?;
        let key = site(variant);
        let exposed = key.is_some();
        let models = match key {
            Some(name) => choices.named(name, ToString::to_string).map_err(error)?,
            None => {
                let best = choices.select(|&model| delivery.prices.quote(model));
                Expression::generate(move || Ok(best.value))
            }
        };
        rows.push(models.then(move |model| Ok((variant, delivery.plan(model, exposed)))));
    }
    Ok(Expression::sequence(rows).then(|rows| Ok(rows.into_iter().collect())).into())
}
