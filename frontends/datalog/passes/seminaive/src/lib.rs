//! Generate covering semi-naive delta rules (Bancilhon, 1986; Abiteboul, Hull & Vianu, 1995, ch. 13).
use cq_datalog_support::{Fresh, ensure};
mod advice;
/// ADM-InPlan advice carried by [`RulePlan::difference`].
pub use cq_lang_datalog_seminaive::Difference;
use cq_lang_datalog_seminaive::{AdviceStep, Delta, Program, Variant, contract, has_delta};
use cq_lang_datalog_strata as strata;
/// CQ `plan(order(...))` atom selectors, shared by rule plan advice.
pub use cq_order::OrderAtom;
use cq_syntax::symbol_name;
use std::collections::{BTreeMap, BTreeSet};
use strata::source::{BodyItem, Query};
/// Authored scan-driver policy, retained in Seminaive and CQ/VO facts.
pub use cq_lang_datalog_seminaive::DriverPolicy;
/// Authored CQ step order, Physical sites and admission placement for a
/// rule (by label or zero-based Source ordinal) or one version.
///
/// The selectors and ordering meaning are CQ `plan(order(...))` advice:
/// `Relation` or `Relation@clause` names a positive atom by its source-body
/// clause, named atoms run first in the given order, and unnamed atoms keep
/// written priority after them. `delta` selects the semi-naive version whose
/// changing occurrence is that atom; without it the advice targets every
/// version of the rule. A version-specific plan overrides a rule-wide plan.
/// An empty `order` (difference-only advice) keeps the driver-policy order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RulePlan {
    pub rule: syn::Member,
    pub delta: Option<OrderAtom>,
    pub order: Vec<OrderAtom>,
    /// Exact occurrence sets; each must name an admissible intersection after CQ lowering.
    pub min_driven: Vec<Vec<OrderAtom>>,
    /// `difference(at_merge)` or `difference(at(level k))` (ADM-InPlan advice).
    pub difference: Option<Difference>,
}
pub fn compile(source: &strata::Program) -> syn::Result<Program> {
    compile_with_driver(source, DriverPolicy::WrittenOrder)
}

pub fn compile_with_driver(
    source: &strata::Program,
    driver_policy: DriverPolicy,
) -> syn::Result<Program> {
    compile_with_advice(source, driver_policy, &[])
}

/// Advised versions use their plan; every other version uses `driver_policy`.
pub fn compile_with_advice(
    source: &strata::Program,
    driver_policy: DriverPolicy,
    plans: &[RulePlan],
) -> syn::Result<Program> {
    let analysis = strata::contract::check(source)?;
    let plans = resolve_plans(source, &analysis, plans)?;
    let mut fresh = Fresh::new(source);
    let mut deltas = Vec::new();
    let mut names = BTreeMap::new();
    for declaration in source
        .source
        .declarations
        .iter()
        .filter(|d| has_delta(&source.source, d))
    {
        let name = fresh.id("delta");
        names.insert(symbol_name(&declaration.name), name.clone());
        deltas.push(Delta {
            relation: declaration.name.clone(),
            name,
        });
    }
    let mut variants = Vec::new();
    for (rule, query) in source.source.rules.iter().enumerate() {
        let positions = &analysis.changing_positions[rule];
        let identity: Vec<_> = (0..query.body.len()).collect();
        if positions.is_empty() {
            let plan = plans.get(&(rule, None));
            let authored = plan.filter(|plan| plan.order.is_some());
            let order = authored
                .and_then(|plan| plan.order.clone())
                .unwrap_or_else(|| identity.clone());
            variants.push(Variant {
                rule,
                delta: None,
                query: permuted(query.clone(), &order),
                authored: authored.is_some(),
                steps: authored.map_or_else(Vec::new, |plan| plan.steps.clone()),
                min_driven: authored.map_or_else(Vec::new, |plan| plan.min_driven.clone()),
                difference: plan.and_then(|plan| plan.difference),
                factorize_delta: false,
                rejoin_payload: false,
                order,
            });
        }
        for &position in positions {
            let mut query = query.clone();
            let BodyItem::Positive { atom } = &mut query.body[position] else {
                unreachable!("checked changing position")
            };
            atom.relation = names[&symbol_name(&atom.relation)].clone();
            let plan = plans
                .get(&(rule, Some(position)))
                .or_else(|| plans.get(&(rule, None)));
            let authored = plan.filter(|plan| plan.order.is_some());
            let order = match authored.and_then(|plan| plan.order.clone()) {
                Some(order) => order,
                None => match driver_policy {
                    DriverPolicy::WrittenOrder => identity.clone(),
                    DriverPolicy::DeltaFirst => delta_first_order(&query, position),
                },
            };
            let query = permuted(query, &order);
            variants.push(Variant {
                rule,
                delta: Some(position),
                order,
                authored: authored.is_some(),
                steps: authored.map_or_else(Vec::new, |plan| plan.steps.clone()),
                min_driven: authored.map_or_else(Vec::new, |plan| plan.min_driven.clone()),
                difference: plan.and_then(|plan| plan.difference),
                factorize_delta: false,
                rejoin_payload: false,
                query,
            });
        }
    }
    let target = Program {
        strata: source.clone(),
        variants,
        deltas,
        driver: driver_policy,
    };
    check(source, &target)?;
    Ok(target)
}

fn permuted(mut query: Query, order: &[usize]) -> Query {
    let mut body: Vec<_> = query.body.into_iter().collect();
    let mut current: Vec<_> = (0..order.len()).collect();
    for (target, &wanted) in order.iter().enumerate() {
        let source = current
            .iter()
            .position(|&position| position == wanted)
            .expect("complete order");
        body.swap(target, source);
        current.swap(target, source);
    }
    query.body = body.into_iter().collect();
    query
}

/// Conservative producer policy; the contract also admits dependency-safe crossings.
fn positive_prefix(query: &Query) -> std::ops::Range<usize> {
    let length = query.body.len();
    let first = query
        .body
        .iter()
        .position(|item| matches!(item, BodyItem::Positive { .. }))
        .unwrap_or(length);
    let end = first
        + query
            .body
            .iter()
            .skip(first)
            .take_while(|item| matches!(item, BodyItem::Positive { .. }))
            .count();
    first..end
}

#[cfg(test)]
mod crossing_tests;

struct Crossing {
    names: BTreeMap<String, usize>,
    rules: Vec<cq_dependencies::horn::Rule>,
    atoms: Vec<usize>,
}

/// Formal rule DL-OrderCrossing: the body permutation of an order naming a
/// positive atom written after the rule's first check or binding.
///
/// The named atoms come first in the given order and the others keep
/// written priority after them. A check or binding depends on what the
/// written body binds before it (D-Guard, D-Bind, D-For), and an atom on
/// every `let`/`for` name it reads; each check or binding moves to the first
/// point where those are bound, so it reads the same variables as written
/// and the permuted body has the same answers. `Err` says what the order
/// cannot satisfy.
fn crossing(query: &Query, named: &[usize]) -> Result<Vec<usize>, String> {
    let Crossing { names, rules, atoms } = dependencies(query, named)?;
    let order = cq_dependencies::horn::saturate(names.len(), &rules, &[], &atoms)
        .map_err(|blocked| {
            let BodyItem::Positive { atom } = &query.body[blocked.rule] else {
                unreachable!("only positive reads are drivers")
            };
            let (missing, _) = names.iter().find(|&(_, &id)| id == blocked.premise).unwrap();
            format!("reads `{}` before `{missing}` is bound", atom.relation)
        })?
        .trace;
    if order.len() != rules.len() {
        return Err("leaves a check or binding without its inputs".into());
    }
    Ok(order)
}

fn dependencies(query: &Query, named: &[usize]) -> Result<Crossing, String> {
    use cq_syntax::rust;
    let mut written = BTreeSet::new();
    let mut introduced = BTreeSet::new();
    let mut facts = Vec::with_capacity(query.body.len());
    for item in &query.body {
        let (binds, needs): (BTreeSet<String>, BTreeSet<String>) = match item {
            BodyItem::Positive { atom } => {
                // CQ-Atom: bare columns bind simultaneously. Only external
                // logical uses of computed arguments constrain this read.
                let binds: BTreeSet<_> = atom.variables().map(symbol_name).collect();
                let mut needs = BTreeSet::new();
                for arg in &atom.args {
                    if rust::variable(arg).is_none() && !matches!(arg, syn::Expr::Infer(_) | syn::Expr::Lit(_)) {
                        // known_uses is diagnostic only: a macro can hide
                        // any input in the written environment.
                        needs.extend(
                            rust::free_variables(arg)
                                .dependencies(&written)
                                .into_iter()
                                .filter(|x| !binds.contains(x)),
                        );
                    }
                }
                (binds, needs)
            }
            BodyItem::Constraint(constraint) => {
                (BTreeSet::new(), constraint.variables().map(symbol_name).collect())
            }
            BodyItem::Equality(equality) => {
                (BTreeSet::new(), equality.variables().map(symbol_name).collect())
            }
            BodyItem::Negation(negation) => (
                BTreeSet::new(),
                negation.atom.variables().map(symbol_name).filter(|name| written.contains(name)).collect(),
            ),
            _ => {
                let step = item.rust_step().ok_or("cannot cross a block or an aggregate")?;
                let binds: BTreeSet<_> = step.bindings.iter().map(symbol_name).collect();
                introduced.extend(binds.iter().cloned());
                (binds, step.free_variables.dependencies(&written))
            }
        };
        written.extend(binds.iter().cloned());
        facts.push((binds, needs));
    }
    for (item, (binds, needs)) in query.body.iter().zip(&mut facts) {
        match item {
            BodyItem::Positive { .. } => needs.extend(binds.intersection(&introduced).cloned()),
            // A variable a negation leaves free as written stays free only
            // while no atom binds it before the negation.
            BodyItem::Negation(negation) => {
                if let Some(late) = negation
                    .atom
                    .variables()
                    .map(symbol_name)
                    .find(|name| !needs.contains(name) && written.contains(name))
                {
                    return Err(format!("cannot cross a negation reading `{late}`, bound after it"));
                }
            }
            _ => (),
        }
    }
    // A whole body item is one implication, not one edge per variable.
    // Keep premise order for the existing first-missing-name diagnostic.
    let mut names = BTreeMap::new();
    let mut ids = |set: BTreeSet<String>| {
        set.into_iter()
            .map(|name| {
                let next = names.len();
                *names.entry(name).or_insert(next)
            })
            .collect()
    };
    let rules = facts
        .into_iter()
        .map(|(binds, needs)| cq_dependencies::horn::Rule {
            premises: ids(needs),
            conclusions: ids(binds),
        })
        .collect();
    let mut atoms = named.to_vec();
    atoms.extend(query.body.iter().enumerate().filter_map(|(i, item)| {
        (matches!(item, BodyItem::Positive { .. }) && !named.contains(&i)).then_some(i)
    }));
    Ok(Crossing { names, rules, atoms })
}

struct ResolvedPlan {
    /// `None` for difference-only advice: the version keeps its driver order.
    order: Option<Vec<usize>>,
    steps: Vec<AdviceStep>,
    min_driven: Vec<Vec<usize>>,
    difference: Option<Difference>,
}

/// Resolve advice to source-occurrence certificates keyed by `(rule, delta
/// position)`. Seminaive checks erasure; CQ checks the eventual step plan.
fn resolve_plans(
    source: &strata::Program,
    analysis: &strata::Analysis,
    plans: &[RulePlan],
) -> syn::Result<BTreeMap<(usize, Option<usize>), ResolvedPlan>> {
    // Advice names authored relations and clauses: resolve selectors on the
    // bodies with DL-Specialize erased, then map each selected clause to its
    // specialized clause (dropped and hoisted `where` clauses are not atoms).
    let erased;
    let rules = if !source.source.specialized() {
        &source.source.rules
    } else {
        erased = strata::views::erase(source)?;
        &erased.source.rules
    };
    let mut resolved = BTreeMap::new();
    for plan in plans {
        let rule = match &plan.rule {
            syn::Member::Named(name) => source.source.labels.iter()
                .position(|label| label.as_ref() == Some(name))
                .ok_or_else(|| syn::Error::new_spanned(name, "plan advice names no labelled rule"))?,
            syn::Member::Unnamed(index) if (index.index as usize) < rules.len() => index.index as usize,
            syn::Member::Unnamed(index) => return Err(syn::Error::new_spanned(index, "unknown source rule ordinal")),
        };
        ensure(
            source
                .source
                .invariants
                .iter()
                .all(|entry| entry.rule != rule),
            &plan.rule,
            "plan advice cannot order a rule rewritten by invariant hoisting",
        )?;
        let query = &source.source.rules[rule];
        let clauses = strata::source::views::clause_map(&rules[rule], query);
        let resolve = |selector: &OrderAtom| -> syn::Result<usize> {
            let position = selector.resolve_in(&rules[rule].body)?;
            clauses[position].ok_or_else(|| {
                syn::Error::new_spanned(&selector.relation, "advice selects a clause removed by DL-Specialize")
            })
        };
        let changing = &analysis.changing_positions[rule];
        let delta = match &plan.delta {
            Some(selector) => {
                ensure(
                    selector.columns.is_none(),
                    &selector.relation,
                    "delta advice selects a whole occurrence, not subatom columns",
                )?;
                let position = resolve(selector)?;
                ensure(
                    changing.contains(&position),
                    &selector.relation,
                    "delta advice must select a changing occurrence of this rule",
                )?;
                Some(position)
            }
            None => None,
        };
        ensure(
            !plan.order.is_empty() || plan.difference.is_some(),
            &plan.rule,
            "plan advice needs order(...) or difference(...)",
        )?;
        ensure(
            !plan.order.is_empty() || plan.min_driven.is_empty(),
            &plan.rule,
            "min_driven(...) requires order(...) advice",
        )?;
        let prefix = positive_prefix(query);
        let mut order = Vec::with_capacity(query.body.len());
        let explicit_steps = plan.order.iter().any(|selector| selector.columns.is_some());
        let mut steps = Vec::new();
        for selector in &plan.order {
            // Whole-occurrence advice retains its established permutation.
            // Step advice stays attached to original positions until CQ lowering.
            let position = resolve(selector)?;
            ensure(
                matches!(query.body[position], BodyItem::Positive { .. }),
                &selector.relation,
                "plan order can only name positive atoms of the rule",
            )?;
            ensure(
                !explicit_steps || prefix.contains(&position),
                &selector.relation,
                "step advice can only name atoms of the rule's first contiguous positive prefix",
            )?;
            if !explicit_steps {
                ensure(
                    !order.contains(&position),
                    &selector.relation,
                    "duplicate atom occurrence in order advice",
                )?;
                order.push(position);
            }
            steps.push(AdviceStep {
                occurrence: position,
                columns: selector.columns.clone(),
            });
        }
        let complete = if order.iter().all(|position| prefix.contains(position)) {
            let mut complete: Vec<_> = (0..prefix.start).collect();
            complete.extend(&order);
            complete.extend(prefix.clone().filter(|position| !order.contains(position)));
            complete.extend(prefix.end..query.body.len());
            complete
        } else {
            crossing(query, &order).map_err(|reason| {
                syn::Error::new_spanned(&plan.rule, format!("plan order {reason}"))
            })?
        };
        if !explicit_steps {
            steps.clear();
        }
        let min_driven = plan
            .min_driven
            .iter()
            .map(|site| {
                ensure(
                    site.len() >= 2,
                    &plan.rule,
                    "min_driven requires at least two occurrences",
                )?;
                let mut positions = Vec::new();
                for selector in site {
                    ensure(
                        selector.columns.is_none(),
                        &selector.relation,
                        "min_driven selects whole occurrences",
                    )?;
                    let position = resolve(selector)?;
                    ensure(
                        prefix.contains(&position),
                        &selector.relation,
                        "min_driven requires positive prefix occurrences",
                    )?;
                    ensure(
                        !positions.contains(&position),
                        &selector.relation,
                        "duplicate min-driven occurrence",
                    )?;
                    positions.push(position);
                }
                Ok(positions)
            })
            .collect::<syn::Result<Vec<_>>>()?;
        ensure(
            resolved
                .insert(
                    (rule, delta),
                    ResolvedPlan {
                        order: (!plan.order.is_empty()).then_some(complete),
                        steps,
                        min_driven,
                        difference: plan.difference,
                    },
                )
                .is_none(),
            &plan.rule,
            "duplicate plan advice for this rule version",
        )?;
    }
    Ok(resolved)
}

/// Delta first, then connected occurrences in source order, except that an
/// occurrence whose bound variables are a strict subset of another candidate's
/// waits for it: the candidate binding a superset is restricted by every
/// equality the dominated one tests plus at least one more, so it introduces
/// its new variables under strictly more bound columns (e.g. a last-definition
/// lookup on `(From, Reg)` before a register-only operand lookup on `Reg`).
/// Incomparable maximal keys retain source priority, including when one
/// occurrence is invariant over the current component.
fn delta_first_order(query: &Query, delta: usize) -> Vec<usize> {
    let mut order: Vec<_> = (0..query.body.len()).collect();
    let prefix = positive_prefix(query);
    if !prefix.contains(&delta) {
        return order;
    }
    let first = prefix.start;
    order.swap(first, delta);
    if prefix.len() <= 2 {
        return order;
    }
    let names: Vec<BTreeSet<String>> = prefix.clone().map(|i| {
        let BodyItem::Positive { atom } = &query.body[i] else {
            unreachable!("positive prefix")
        };
        atom.variables().map(symbol_name).collect()
    }).collect();
    let vars = |i: usize| &names[i - first];
    let mut bound = vars(delta).clone();
    for position in first + 1..prefix.end - 1 {
        let shared: Vec<_> = order[position..prefix.end].iter().map(|&i| {
            (i, vars(i).intersection(&bound).collect::<BTreeSet<_>>())
        }).collect();
        let (offset, &(next, _)) = shared.iter().enumerate()
            .filter(|(_, (_, key))| {
                !shared.iter().any(|(_, other)| key.len() < other.len() && key.is_subset(other))
            })
            .min_by_key(|(_, (i, _))| *i)
            .expect("a subset-maximal candidate exists");
        order.swap(position, position + offset);
        bound.extend(vars(next).iter().cloned());
    }
    order
}
/// Independently check cover, erasure, fresh schemas, and the embedded Strata source.
/// Formal rule DL-OccurrenceOrder: independently validate the supplied occurrence permutation.
pub fn check(source: &strata::Program, target: &Program) -> syn::Result<()> {
    contract::check(target)?;
    ensure(
        source == &target.strata,
        target,
        "seminaive changed strata",
    )
}
