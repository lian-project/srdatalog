//! First reads and complete valuations are different observations of a checked
//! rule. Neither the decision to search nor its shortlist defines equality.
use super::{error, round};
use cq_cost_model::{
    AdviceReport, Decision, Proposals,
    record::{Hole, Origin, PlannerInput, Result},
};
use quote::ToTokens;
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
    // Project in execution order, never sorted source order. A payload
    // re-read is observable in the valuation, not a second join selector.
    let mut order = Vec::with_capacity(reads.len());
    for (_, position) in reads {
        if !order.contains(&position) {
            order.push(position);
        }
    }
    Ok(order)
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
                let recorded = first_reads(hole)?;
                if requested.len() != recorded.len()
                    || requested.iter().enumerate().any(|(i, p)| {
                        requested[..i].contains(p) || !recorded.contains(p)
                    })
                {
                    return Err(error(format!(
                        "variant {variant}: join_order must cover each positive occurrence exactly once"
                    )));
                }
                if valuations.contains_key(&variant) && recorded != *requested {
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

    /// A source order cannot specify where to restore the payload. A
    /// split therefore imposes the same obligation as an exact user pin,
    /// both during selection and after compilation.
    pub(super) fn preserve_splits(&mut self, program: &round::Program) {
        let variants = &program.storage.seminaive.variants;
        self.valuations.extend(program.context.strata.iter().flat_map(|s| &s.steps)
            .filter(|rule| variants[rule.variant].rejoin_payload)
            .map(|rule| rule.hole));
    }

    pub(super) fn search(&self) -> Search<'_> {
        Search {
            required: self,
            fixed: self.valuations.clone(),
            explicit: BTreeMap::new(),
            replayed: BTreeMap::new(),
        }
    }
}

impl Search<'_> {
    /// The search checks the model's candidate. Independently check what
    /// Plan-Prefix implements, including on a production memo hit. Hole IDs
    /// are local to a Round; variants identify rules across compilations.
    pub(super) fn check_replay(
        &mut self,
        input: &PlannerInput,
        recorded: &round::Program,
        planned: &round::Program,
        report: &AdviceReport,
    ) -> Result<Option<PlannerInput>> {
        let Requirements { orders, valuations } = self.required;
        if orders.is_empty() && valuations.is_empty() {
            return Ok(None);
        }
        let mut refine = false;
        let mut holes = vec![None; planned.storage.seminaive.variants.len()];
        for rule in planned.context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps)) {
            holes[rule.variant] = Some(&planned.holes[rule.hole]);
        }
        for &at in valuations.iter().chain(orders.keys().filter(|i| !valuations.contains(i))) {
            let Origin::Rule { variant, .. } = input.holes[at].origin else { unreachable!() };
            let hole = holes[variant].ok_or_else(|| error("replay lost a constrained variant"))?;
            let version = &planned.storage.seminaive.variants[variant];
            let (normal, actual) = super::advice::replay_valuation(hole)?;
            if valuations.contains(&at) {
                // The recorded target may rename a partitioned scan. Check
                // the original annotation in its own namespace and the new
                // steps modulo only the aliases of corresponding reads.
                let expected = &input.holes[at].checked_vo;
                if version != &recorded.storage.seminaive.variants[variant]
                    || !same_valuation(&recorded.holes[at], expected, actual)?
                {
                    return Err(error(format!("hole {at}: cannot replay the recorded valuation")));
                }
                continue; // resolve checked the projection of the exact pin.
            }
            let order = orders[&at];
            let planning = hole.planning.as_ref().ok_or_else(|| error("missing rule planning facts"))?;
            // OccurrenceTransport: zip surviving reads, not body offsets.
            let mut entries = planning.order.iter();
            let mut owners = vec![None; normal.query.body.len()];
            for (i, item) in normal.query.body.iter().enumerate() {
                if matches!(item, round::cq::BodyItem::Positive { .. }) {
                    let &entry = entries.next().ok_or_else(|| error("unmapped normalized read"))?;
                    owners[i] = Some(version.source_occurrence(entry));
                }
            }
            if entries.next().is_some() {
                return Err(error(format!("hole {at}: unmapped source read")));
            }
            let matches = accepts(order, &owners, &actual)?;
            // An imported incumbent is a checked VO, not a directive.
            // Refine a retained order at most once. Never reinterpret a
            // failed explicit directive or weaken a valuation pin.
            if report.holes[at].decision == Decision::Changed || self.replayed.contains_key(&at) {
                if !matches {
                    return Err(error(format!("hole {at}: replay differs from join_order {order:?}")));
                }
                continue;
            }
            if !matches {
                self.explicit.insert(at, order);
            } else {
                // Same projection does not imply the same cost. Reprice
                // the emitted phases in the recorded target's namespace.
                let expected = &input.holes[at].checked_vo;
                if actual.to_token_stream().to_string() == *expected {
                    continue;
                }
                let (_, target) = super::advice::replay_valuation(&recorded.holes[at])?;
                let text = target.to_token_stream().to_string();
                if text == *expected {
                    continue;
                }
                self.replayed.insert(at, text);
            }
            self.fixed.insert(at);
            refine = true;
        }
        refine.then(|| self.revalue(input, recorded)).transpose()
    }

    fn revalue(&self, input: &PlannerInput, recorded: &round::Program) -> Result<PlannerInput> {
        crate::export::with_valuations(input, recorded, &self.explicit, &self.replayed)
    }
}

/// OccurrenceTransport.replay_first: repeated reads of an owner consume
/// no selector. A proper prefix is not a complete order.
fn accepts(order: &[usize], owners: &[Option<usize>], actual: &cq_lang_vo::Program) -> Result<bool> {
    let mut seen = 0;
    for step in &actual.valuation.steps {
        let cq_lang_vo::Step::Atom(atom, _) = step else { continue };
        let id = owners[atom.clause()].ok_or_else(|| error("missing read owner"))?;
        if order[..seen].contains(&id) {
            continue;
        }
        if order.get(seen) != Some(&id) {
            return Ok(false);
        }
        seen += 1;
    }
    Ok(seen == order.len())
}

fn same_valuation(
    recorded: &round::Hole,
    expected: &str,
    mut actual: cq_lang_vo::Program,
) -> Result<bool> {
    use cq_lang_vo::{Reduction, Step};
    if actual.to_token_stream().to_string() == expected {
        return Ok(true);
    }
    let (_, target) = super::advice::replay_valuation(recorded)?;
    if target.to_token_stream().to_string() != expected {
        return Ok(false);
    }
    // WF-VO checks every read against its normalized clause. Given the
    // same variant, compare those paths, not the spelling of a scan. The
    // ordering attachment describes upstream storage, not an extra step.
    for (new, old) in actual.valuation.steps.iter_mut().zip(&target.valuation.steps) {
        match (new, old) {
            (Step::Atom(a, _), Step::Atom(b, _)) => a.relation = b.relation.clone(),
            (Step::Restrict(a, _), Step::Restrict(b, _)) => a.relation = b.relation.clone(),
            (Step::Reduce(a, _), Step::Reduce(b, _)) => {
                a.relation = b.relation.clone();
                let (Reduction::With(_, a), Reduction::With(_, b)) = (&mut a.reduction, &b.reduction);
                a.relation = b.relation.clone();
            }
            _ => {}
        }
    }
    Ok(actual.valuation.steps == target.valuation.steps)
}

/// The model prices the checked input valuation in the same shared-index
/// environment as its proposals. Supply a new checked valuation only when a
/// required projection is missing. Each refinement fixes another coordinate.
pub(super) struct Search<'a> {
    required: &'a Requirements<'a>,
    fixed: BTreeSet<usize>,
    explicit: BTreeMap<usize, &'a [usize]>,
    replayed: BTreeMap<usize, String>,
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
            return Ok(Step::Revalue(self.revalue(input, recorded)?));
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
        if !self.explicit.is_empty() || !self.replayed.is_empty() {
            report.identity = input.identity.clone();
            report.input_hash.clone_from(&input.input_hash);
            for &at in self.replayed.keys() {
                let h = &mut report.holes[at];
                h.candidates[h.selected].plan.current = false;
                h.reason = "retained join order priced with the compiler's replayed valuation".into();
            }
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
