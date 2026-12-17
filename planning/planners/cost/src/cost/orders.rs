//! First reads and complete valuations are different observations of a checked
//! rule. Neither the decision to search nor its shortlist defines equality.
use super::{error, round};
use cq_cost_model::{
    AdviceReport, Decision, Proposals,
    record::{Hole, Origin, PlannerInput, Result},
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn first_reads(hole: &Hole) -> Result<Vec<usize>> {
    let mut reads = hole
        .occurrences
        .iter()
        .map(|o| {
            let [position] = o.source_path.as_slice() else {
                return Err(error("expected a rule occurrence"));
            };
            let first = o
                .vo_steps
                .iter()
                .min()
                .ok_or_else(|| error("missing valuation read"))?;
            Ok((first, *position))
        })
        .collect::<Result<Vec<_>>>()?;
    reads.sort_unstable();
    Ok(reads.into_iter().map(|(_, position)| position).collect())
}

/// Resolve external version keys once. `orders` need only agree on the first
/// reads; `valuations` must retain the recorded read phases as well.
#[derive(Default)]
pub(super) struct Requirements<'a> {
    orders: BTreeMap<usize, &'a [usize]>,
    valuations: BTreeSet<usize>,
}

impl<'a> Requirements<'a> {
    pub(super) fn resolve(
        input: &PlannerInput,
        orders: &'a BTreeMap<usize, Vec<usize>>,
        valuations: &BTreeMap<usize, String>,
    ) -> Result<Self> {
        let mut result = Self::default();
        if orders.is_empty() && valuations.is_empty() {
            return Ok(result);
        }
        for (at, hole) in input.holes.iter().enumerate() {
            let Origin::Rule { variant, .. } = hole.origin else {
                continue;
            };
            if let Some(hash) = valuations.get(&variant) {
                if *hash != hole.vo_hash {
                    return Err(error(format!(
                        "variant {variant}: valuation differs from input"
                    )));
                }
                result.valuations.insert(at);
            }
            if let Some(requested) = orders.get(&variant) {
                if requested.len() != hole.occurrences.len()
                    || requested.iter().enumerate().any(|(i, p)| {
                        requested[..i].contains(p)
                            || !hole.occurrences.iter().any(|o| o.source_path == [*p])
                    })
                {
                    return Err(error(format!(
                        "variant {variant}: join_order must cover each positive occurrence exactly once"
                    )));
                }
                if valuations.contains_key(&variant) && first_reads(hole)? != *requested {
                    return Err(error(format!(
                        "variant {variant}: join_order conflicts with the input valuation"
                    )));
                }
                result.orders.insert(at, requested);
            }
        }
        if result.orders.len() != orders.len() || result.valuations.len() != valuations.len() {
            return Err(error("constraints name an unknown rule version"));
        }
        Ok(result)
    }

    pub(super) fn search(&self) -> Search<'_> {
        Search {
            required: self,
            fixed: self.valuations.clone(),
            explicit: BTreeMap::new(),
        }
    }
}

/// The model prices the checked input valuation in the same shared-index
/// environment as its proposals. Supply a new checked valuation only when a
/// required projection is missing. Each refinement fixes another coordinate.
pub(super) struct Search<'a> {
    required: &'a Requirements<'a>,
    fixed: BTreeSet<usize>,
    explicit: BTreeMap<usize, &'a [usize]>,
}

pub(super) enum Step {
    Accepted,
    Reprice,
    Revalue(PlannerInput),
}

impl Search<'_> {
    pub(super) fn restrict(&self, proposals: &mut Proposals<'_>) {
        for &at in &self.fixed {
            proposals.excluded[at].keep_order = true;
        }
    }

    pub(super) fn check(
        &mut self,
        input: &PlannerInput,
        recorded: &round::Program,
        report: &mut AdviceReport,
    ) -> Result<Step> {
        let mut revalue = false;
        let mut reprice = false;
        for (&at, &order) in &self.required.orders {
            let h = &report.holes[at];
            if h.candidates[h.selected].plan.order == order {
                continue;
            }
            if !self.fixed.insert(at) {
                return Err(error(format!(
                    "hole {at}: checked valuation does not realize join_order {order:?}"
                )));
            }
            if first_reads(&input.holes[at])? == order {
                reprice = true;
            } else {
                self.explicit.insert(at, order);
                revalue = true;
            }
        }
        if revalue {
            return Ok(Step::Revalue(crate::export::with_orders(
                input,
                recorded,
                &self.explicit,
            )?));
        }
        if reprice {
            return Ok(Step::Reprice);
        }
        for &at in &self.required.valuations {
            let h = &report.holes[at];
            if !h.candidates[h.selected].plan.current {
                return Err(error(format!(
                    "hole {at}: selected plan changed the input valuation"
                )));
            }
        }
        // `current` is relative to the model's valuation. Adoption and the
        // published report are relative to the user's original export. Only
        // the checked VO changed, never the goal, source, or hole identities.
        if !self.explicit.is_empty() {
            report.identity = input.identity.clone();
            report.input_hash.clone_from(&input.input_hash);
            for &at in self.explicit.keys() {
                let h = &mut report.holes[at];
                let mut selected = h.candidates.swap_remove(h.selected);
                selected.plan.current = false;
                h.candidates.clear();
                h.candidates.push(selected);
                h.selected = 0;
                h.decision = Decision::Changed;
                h.reason = "explicit join order checked by VO-Order".into();
            }
        }
        Ok(Step::Accepted)
    }

    pub(super) fn reject(&self, at: usize, reason: &str) -> Result<()> {
        if self.explicit.contains_key(&at) {
            return Err(error(format!(
                "hole {at}: cannot implement required join order: {reason}"
            )));
        }
        Ok(())
    }
}
