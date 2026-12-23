//! A restriction on an identified search, not an extra program annotation.
//! Prices never authorize a new compiler path. A pinned decision removes
//! alternatives; unrelated decisions retain their normal cost comparisons.
use super::{MacroAssembly, PlanningContext, Origin, PlannerInput, Result, error, schedule::RuleConstraints};
use serde::Serialize;
use std::collections::BTreeMap;

#[cfg(feature = "stock")]
mod stock;
#[cfg(feature = "stock")]
pub use stock::*;

fn matching<'a>(input: &'a PlannerInput, mut includes: impl FnMut(&Origin) -> bool + 'a)
    -> impl Iterator<Item = (usize, &'a Origin)> {
    input.holes.iter().filter_map(move |hole| match &hole.origin {
        origin @ Origin::Rule { variant, .. } if includes(origin) => Some((*variant, origin)),
        _ => None,
    })
}

impl MacroAssembly {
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

#[derive(Clone, Default, Serialize)]
pub struct PlanConstraints {
    /// Includes the target, dataset and complete recorded compilation. A
    /// numerical variant index has no meaning outside that identity.
    pub input_hash: Option<String>,
    #[serde(default)]
    pub variants: BTreeMap<usize, RuleConstraints>,
    /// First reads of reorderable positive atoms, keyed by Seminaive version.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub join_orders: BTreeMap<usize, Vec<usize>>,
    /// Equality with the complete input valuation, including partial reads.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub valuations: BTreeMap<usize, String>,
}

impl PlanConstraints {
    pub(super) fn unrestricted(&self) -> bool {
        self.input_hash.is_none() && self.variants.is_empty()
            && self.join_orders.is_empty() && self.valuations.is_empty()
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
        if self.input_hash.as_ref().is_some_and(|h| *h != input.input_hash)
            || (self.input_hash.is_none() && !self.unrestricted()) {
            return Err(error("tuning requires the matching input_hash"));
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
