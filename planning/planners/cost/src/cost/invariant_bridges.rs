//! Optional DeltaFirst refinement: use a component-invariant relation to
//! restrict a second changing lookup. This is not always cheaper: a bridge
//! may have many witnesses, so the choice belongs to the planner.
use super::advice::{prefix, selector};
use cq_cost_model::record::Result;
use cq_datalog_seminaive::RulePlan;
use cq_lang_datalog_round::{cq::BodyItem, seminaive::strata};
use cq_syntax::symbol_name;
use std::collections::BTreeSet;
use std::ops::Range;

/// Produce only the version-specific overrides to `driver(delta_first)`.
/// Compose the selected plans with `passes::seminaive_packet` before
/// Storage, so demand and layout selection see the same order as Fork.
pub fn advise(program: &strata::Program) -> Result<Vec<RulePlan>> {
    let analysis = strata::contract::check(program)?;
    let source = &program.source;
    let erased = source.specialized().then(|| strata::views::erase(program)).transpose()?;
    let mut plans = Vec::new();
    for (rule, changing) in analysis.changing_positions.iter().enumerate() {
        if changing.len() < 2 || source.invariants.iter().any(|entry| entry.rule == rule) {
            continue;
        }
        let query = &source.rules[rule];
        let range = prefix(query);
        let count = changing.iter().filter(|i| range.contains(i)).count();
        if count < 2 || count == range.len() {
            continue;
        }
        let names: Vec<BTreeSet<String>> = range.clone().map(|i| {
            let BodyItem::Positive { atom } = &query.body[i] else { unreachable!("positive prefix") };
            atom.variables().map(symbol_name).collect()
        }).collect();
        let authored = erased.as_ref().map(|st| &st.source.rules[rule]);
        for &delta in changing.iter().filter(|i| range.contains(i)) {
            let Some(order) = bridge_order(range.clone(), &names, changing, delta) else { continue };
            plans.push(RulePlan {
                rule: source.labels[rule].clone().map(syn::Member::Named)
                    .unwrap_or_else(|| syn::Member::Unnamed(syn::Index::from(rule))),
                delta: Some(selector(query, authored, delta)?),
                order: order.into_iter().map(|i| selector(query, authored, i)).collect::<Result<_>>()?,
                min_driven: Vec::new(),
                difference: None,
            });
        }
    }
    Ok(plans)
}

fn bridge_order(
    range: Range<usize>, names: &[BTreeSet<String>], changing: &[usize], delta: usize,
) -> Option<Vec<usize>> {
    let first = range.start;
    let vars = |i: usize| &names[i - first];
    let mut order = Vec::with_capacity(range.len());
    order.push(delta);
    let mut bound = vars(delta).clone();
    let mut remaining: Vec<_> = range.filter(|&i| i != delta).collect();
    let mut changed = false;
    while remaining.len() > 1 {
        // Source order breaks ties between incomparable maximal keys. After
        // a promotion we must recompute the suffix with the new bindings.
        let keys: Vec<_> = remaining.iter()
            .map(|&i| vars(i).intersection(&bound).collect::<BTreeSet<_>>()).collect();
        let maximal = || keys.iter().enumerate().filter(|(_, key)| {
            !keys.iter().any(|other| key.len() < other.len() && key.is_subset(other))
        });
        let (at, key) = maximal().next().expect("nonempty set of candidates");
        let winner = remaining[at];
        // A(x,y,...), R(x,z,...), E(y,z,...): expose z before R, but
        // don't turn R into a filter or join through an unrelated root.
        let bridge = if !key.is_empty() && changing.contains(&winner) {
            maximal().find_map(|(index, other)| {
                let i = remaining[index];
                (!changing.contains(&i) && other != key
                    && vars(winner).difference(&bound).any(|v| vars(i).contains(v))
                    && vars(winner).difference(&bound).any(|v| !vars(i).contains(v))
                    && order.iter().any(|&root| changing.contains(&root)
                        && key.iter().chain(other).all(|v| vars(root).contains(*v))))
                    .then_some(index)
            })
        } else {
            None
        };
        changed |= bridge.is_some();
        let next = remaining.remove(bridge.unwrap_or(at));
        order.push(next);
        bound.extend(vars(next).iter().cloned());
    }
    order.extend(remaining);
    changed.then_some(order)
}
