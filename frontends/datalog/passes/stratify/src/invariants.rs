//! Opt-in loop-invariant materialization with a structural cardinality bound.
//!
//! Each selected helper factors one frozen positive atom of a recursive rule,
//! with its closed selection constants and the bound frozen negations it owns.
//! Its result has at most as many tuples as that atom. A rule may get one
//! helper per frozen positive atom, but frozen joins (including ddisasm rule 77)
//! are never materialized: connectedness alone does not bound their fanout.
//! The side must follow and share a key with a changing occurrence and must
//! filter (a constant column or a negation); opaque Rust clauses are not moved.
//! A negation bound by several selected atoms belongs to the first of them.
use crate::ensure;
use cq_lang_datalog_source::invariants::{constant, locally_bound, rule_variables};
use cq_lang_datalog_source::{BodyItem, Invariant};
use cq_lang_datalog_strata::{Program, contract};
use cq_syntax::{rust, symbol_name};
use quote::{ToTokens, quote};
use std::collections::BTreeSet;

pub fn compile(source: &Program) -> syn::Result<Program> {
    let analysis = contract::check(source)?;
    ensure(
        source.source.invariants.is_empty(),
        source,
        "invariant materialization requires fresh strata before seminaive",
    )?;
    ensure(
        !source.source.specialized(),
        source,
        "invariant materialization precedes DL-Specialize",
    )?;
    let mut target = source.clone();
    for (rule, query) in source.source.rules.iter().enumerate() {
        let head = analysis.positions[&symbol_name(&query.head.relation)];
        if analysis.changing_positions[rule].is_empty() || !analysis.graph.reach[head][head] {
            continue;
        }
        if query
            .body
            .iter()
            .any(|item| !matches!(item, BodyItem::Positive { .. } | BodyItem::Negation(_)))
        {
            continue;
        }
        // A coarser authored partition may iterate acyclic dependencies together.
        // Do not certify those inputs as genuinely recursive source occurrences.
        if analysis.changing_positions[rule].iter().any(|&position| {
            let BodyItem::Positive { atom } = &query.body[position] else {
                unreachable!()
            };
            let input = analysis.positions[&symbol_name(&atom.relation)];
            input != head && !analysis.graph.reach[input][head]
        }) {
            continue;
        }
        let component = analysis.component[head];
        let frozen = |id: &syn::Ident| {
            let i = analysis.positions[&symbol_name(id)];
            analysis.component[i].is_none() || analysis.component[i] < component
        };
        let rule_vars = rule_variables(query);
        let first_change = *analysis.changing_positions[rule].iter().min().unwrap();
        // (position of the frozen atom, owned body positions, helper)
        let mut factors: Vec<(usize, Vec<usize>, syn::Ident)> = Vec::new();
        let mut owned = BTreeSet::new();
        let mut prior = BTreeSet::new();
        for (position, item) in query.body.iter().enumerate() {
            let BodyItem::Positive { atom } = item else {
                continue;
            };
            let keyed_prior = prior.clone();
            prior.extend(atom.variables().map(symbol_name));
            if !frozen(&atom.relation) || position < first_change {
                continue;
            }
            let vars: Vec<_> = atom.variables().collect();
            let names: BTreeSet<_> = vars.iter().map(|v| symbol_name(v)).collect();
            if vars.is_empty()
                || vars.len() != names.len()
                || !locally_bound(atom, &names, &rule_vars)
                || !names.iter().any(|v| keyed_prior.contains(v))
            {
                continue;
            }
            let mut positions = vec![position];
            for (i, item) in query.body.iter().enumerate() {
                if let BodyItem::Negation(n) = item
                    && !owned.contains(&i)
                    && frozen(&n.atom.relation)
                    && locally_bound(&n.atom, &names, &rule_vars)
                {
                    positions.push(i);
                }
            }
            if positions.len() == 1 && !atom.args.iter().any(|arg| constant(arg, &rule_vars)) {
                continue;
            }
            owned.extend(positions.iter().copied());
            let helper = fresh_helper(&target);
            let input =
                &source.source.declarations[analysis.positions[&symbol_name(&atom.relation)]];
            let columns: Vec<_> = atom
                .args
                .iter()
                .zip(input.columns.iter())
                .filter_map(|(arg, col)| {
                    rust::variable(arg).map(|v| {
                        let mut column = col.clone();
                        column.name = v.clone();
                        column
                    })
                })
                .collect();
            target
                .source
                .declarations
                .push(syn::parse2(quote!(relation #helper(#(#columns),*);))?);
            let body: Vec<_> = positions.iter().map(|&i| &query.body[i]).collect();
            target
                .source
                .rules
                .push(syn::parse2(quote!(#helper(#(#vars),*) :- #(#body),*;))?);
            target.source.labels.push(None);
            let consumer = target
                .components
                .iter()
                .position(|members| members.contains(&query.head.relation))
                .unwrap();
            target.components.insert(consumer, vec![helper.clone()]);
            target
                .source
                .models
                .insert(symbol_name(&helper), syn::parse_quote!(set));
            target.source.invariants.push(Invariant {
                rule,
                helper: helper.clone(),
                source: query.clone(),
            });
            factors.push((position, positions, helper));
        }
        if factors.is_empty() {
            continue;
        }
        target.source.rules[rule].body = query
            .body
            .iter()
            .enumerate()
            .filter_map(|(i, item)| {
                match factors
                    .iter()
                    .find(|(_, positions, _)| positions.contains(&i))
                {
                    Some((first, _, helper)) if *first == i => {
                        let BodyItem::Positive { atom } = item else {
                            unreachable!("a factor starts at its positive atom")
                        };
                        let vars = atom.variables();
                        Some(syn::parse2(quote!(#helper(#(#vars),*))))
                    }
                    Some(_) => None,
                    None => Some(Ok(item.clone())),
                }
            })
            .collect::<syn::Result<_>>()?;
    }
    check(source, &target)?;
    Ok(target)
}

/// Reject names appearing anywhere, including Rust expressions and schemas.
fn fresh_helper(target: &Program) -> syn::Ident {
    let text = target.to_token_stream().to_string();
    (0..)
        .map(|n| {
            syn::Ident::new(
                &format!("__cq_datalog_invariant_{n}"),
                proc_macro2::Span::mixed_site(),
            )
        })
        .find(|id| {
            !text
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|word| id == word)
        })
        .unwrap()
}

/// Independent certificate checking, not compiler replay.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    contract::check(source)?;
    contract::check(target)?;
    ensure(
        source.source.invariants.is_empty() || source.source.invariants == target.source.invariants,
        target,
        "invariant scheduling changed existing certificates",
    )?;
    ensure(
        cq_lang_datalog_strata::invariants::erase(source)?
            == cq_lang_datalog_strata::invariants::erase(target)?,
        target,
        "invariant scheduling changed source rules, declarations or strata",
    )
}
