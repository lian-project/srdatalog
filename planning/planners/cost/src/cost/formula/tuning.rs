//! A restriction on an identified search, not an extra program annotation.
//! Prices never authorize a new compiler path. A pinned decision removes
//! alternatives; unrelated decisions retain their normal cost comparisons.
use super::{Assembly, Environment, Origin, PlannerInput, Result, Target, error, round};
use cq_stage::route::Choice;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Delivery { Pull, Push }

/// The producer has exactly one expansion protocol, not three independent flags.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Pool { Private, Shared, Frontier(u32) }

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Variant {
    pub keep_order: bool,
    pub delivery: Option<Delivery>,
    pub grain: Option<usize>,
    pub inline_below: Option<usize>,
    pub pool: Option<Pool>,
    pub split: Option<bool>,
    pub factor: Option<bool>,
    pub spread: Option<bool>,
    pub reserve_previous: Option<bool>,
}

impl Variant {
    /// Meet of partial assignments. An absent field is the unrestricted
    /// domain; two different singleton domains have empty intersection.
    fn meet(mut self, other: Self, variant: usize) -> Result<Self> {
        self.keep_order |= other.keep_order;
        macro_rules! combine {
            ($($field:ident),*) => {$(
                if let Some(value) = other.$field {
                    if self.$field.replace(value).is_some_and(|old| old != value) {
                        return Err(error(format!("variant {variant}: conflicting {} constraints", stringify!($field))));
                    }
                }
            )*};
        }
        combine!(delivery, grain, inline_below, pool, split, factor, spread, reserve_previous);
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

impl Assembly {
    /// Transform a family of full queues. No key or view hole is an
    /// Incremental variant. Queue transformations compose in program order.
    pub fn on_rules(
        &mut self,
        env: &Environment<'_, '_>,
        includes: impl FnMut(&Origin) -> bool,
        mut change: impl FnMut(&Origin, &mut cq_pipeline::Configuration),
    ) -> Result<()> {
        let mut rules = matching(env.input, includes).peekable();
        if rules.peek().is_none() { return Err(error("route selection matches no rule variant")); }
        for (variant, origin) in rules { change(origin, self.branch(variant)); }
        Ok(())
    }
}

/// Both alternatives use the same time unit and the same work estimator.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Price { pub startup: u64, pub per_work: u64 }

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HostRates { pub pull: Price, pub push: Price }

#[derive(Clone, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Tuning {
    /// Includes the target, dataset and complete recorded compilation. A
    /// numerical variant index has no meaning outside that identity.
    pub input_hash: Option<String>,
    pub host_rates: Option<HostRates>,
    #[serde(default)]
    pub variants: BTreeMap<usize, Variant>,
    #[serde(default)]
    pub ratios: BTreeMap<String, usize>,
    /// None plans guarded propagation; false pins rounds and true requests
    /// immediate sweep on legal, otherwise unscheduled linear steps.
    pub sweep: Option<bool>,
}

impl Tuning {
    /// Conjoin a policy over a set of rule versions. Validate the entire
    /// intersection before mutating any entry, including on late conflicts.
    pub fn restrict(
        &mut self, input: &PlannerInput,
        includes: impl FnMut(&Origin) -> bool, constraint: Variant,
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

    pub(super) fn order_pins(&self, input: &PlannerInput) -> Result<Vec<usize>> {
        let target = input.configuration.target;
        let device = self.sweep.is_some() || !self.ratios.is_empty();
        if self.input_hash.as_ref().is_some_and(|h| *h != input.input_hash)
            || (self.input_hash.is_none() && (device || self.host_rates.is_some() || !self.variants.is_empty())) {
            return Err(error("tuning requires the matching input_hash"));
        }
        if (target != Target::Cpu && self.host_rates.is_some()) || (target != Target::Gpu && device) {
            return Err(error("tuning does not apply to this target"));
        }
        let mut pins = Vec::new();
        let mut found = 0;
        for (at, hole) in input.holes.iter().enumerate() {
            let Origin::Rule { variant, seed, .. } = hole.origin else { continue };
            let Some(pin) = self.variants.get(&variant) else { continue };
            found += 1;
            if pin.keep_order { pins.push(at); }
            let gpu = pin.pool.is_some() || pin.split.is_some() || pin.spread.is_some()
                || pin.factor.is_some() || pin.reserve_previous.is_some();
            if (gpu && target != Target::Gpu)
                || (pin.delivery.is_some() && target != Target::Cpu)
                || ((pin.inline_below.is_some() || pin.grain.is_some()) && target != Target::CpuPar) {
                return Err(error(format!("variant {variant}: tuning does not apply to this target")));
            }
            if matches!(pin.pool, Some(Pool::Frontier(0 | 1))) {
                return Err(error(format!("variant {variant}: a frontier needs at least two passes")));
            }
            if seed && pin.reserve_previous == Some(true) {
                return Err(error(format!("variant {variant}: seed has no previous publication")));
            }
        }
        if found != self.variants.len() { return Err(error("tuning names an unknown variant")); }
        Ok(pins)
    }
}

#[derive(Serialize)]
pub struct Serial {
    pub delivery: Delivery,
    pub pull_cost: Option<u64>,
    pub push_cost: Option<u64>,
    pub basis: &'static str,
}

pub(super) fn serial(env: &Environment<'_, '_>, assembly: &mut Assembly) -> Result<()> {
    use round::storage::provider::Hasher;
    let storage = &env.recorded.storage;
    if storage.layouts.iter().chain(&storage.delta_layouts).any(|l| l.hasher == Hasher::Keyed)
        || storage.negations.iter().any(|k| k.hasher == Hasher::Keyed) {
        assembly.program.storage_rewrites = Some(vec![syn::parse_quote!(::cq_datalog_hasher::hasher(keyed))]);
    }
    for h in &env.report.holes {
        let Origin::Rule { variant, .. } = h.origin else { continue };
        let incumbent = match env.recorded.holes[h.hole].interface {
            round::HoleInterface::Push => Delivery::Push,
            round::HoleInterface::Pull => Delivery::Pull,
            round::HoleInterface::Batch => return Err(error("batch terminal on a serial host")),
        };
        let evaluation = if env.tuning.host_rates.is_some() {
            env.proposals.evaluation_work(h)?.filter(|n| n.is_finite() && *n < u64::MAX as f64)
        } else { None };
        let price = |delivery| {
            let rates = env.tuning.host_rates?;
            let rate = match delivery { Delivery::Pull => rates.pull, Delivery::Push => rates.push };
            // No comparison between per-changing-row and whole-run costs.
            if h.basis == cq_cost_model::Basis::PerRow { return None; }
            let work = evaluation?.ceil() as u64;
            let starts = if h.origin.changing() {
                let n = env.proposals.realization(h)?.order.cascade.as_ref()?.rounds;
                if !n.is_finite() || n <= 0.0 { return None; }
                n.ceil() as u64
            } else { 1 };
            rate.startup.checked_mul(starts)?.checked_add(rate.per_work.checked_mul(work)?)
        };
        let pull_cost = price(Delivery::Pull);
        let push_cost = price(Delivery::Push);
        let pull = Choice::new(Delivery::Pull, pull_cost);
        let push = Choice::new(Delivery::Push, push_cost);
        let best = match incumbent { Delivery::Pull => pull.or(push), Delivery::Push => push.or(pull) };
        let pin = env.tuning.variants.get(&variant).and_then(|v| v.delivery);
        let delivery = pin.unwrap_or(best.plan);
        if delivery == Delivery::Push {
            let queue = assembly.branch(variant);
            queue.sequence = None;
            queue.grade = None;
            queue.print_input = Some(cq_pipeline::PrintInput::Structures);
            queue.print = Some(syn::parse_quote!(::cq_datalog::passes::print_push));
        }
        let basis = if pin.is_some() { "pinned" } else if pull_cost.is_some() && push_cost.is_some() {
            "host rates × estimated work and starts"
        } else { "recorded: need host rates and comparable invocation/work estimates" };
        assembly.serial.insert(variant, Serial { delivery, pull_cost, push_cost, basis });
    }
    Ok(())
}
