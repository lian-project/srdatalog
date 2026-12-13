//! Optional factoring before SCC selection. For two or more consumers of
//! `R(k,p), E(k,constant,_)`, introduce `H(k,p) :- R(k,p), E(k,constant,_)`.
//! Only R grows; E is an input. H is a set of at most |R| rows. Inlining H
//! recovers the original positive conjunction, including all bindings. Every
//! fixed point extends uniquely with H, and projection preserves the least
//! fixed point. H may arrive a round later, so stratify and derive the entire
//! semi-naive cover *after* factoring. No host/device validity flags are needed.
use crate::{compile as stratify, source, strata};
use cq_datalog_support::{Fresh, columns, ensure, equalities, filters};
use cq_syntax::{Atom, rust, symbol_name};
use source::{BodyItem, Program, views};
use std::collections::BTreeSet;

/// Column positions, not variable spellings, identify a shared semijoin.
/// Unlisted input columns are wildcards; repeated filter keys stay repeated.
#[derive(PartialEq, Eq)]
struct Pattern {
    base: usize,
    projected: Vec<usize>,
    filter: usize,
    keys: Vec<(usize, usize)>,
    constants: Vec<(usize, syn::Expr)>,
}

struct Site {
    rule: usize,
    base: usize,
    filter: usize,
}

fn candidate(p: &Program, analysis: &source::Analysis, rule: usize) -> Option<(Pattern, Site)> {
    let query = &p.rules[rule];
    let head = analysis.positions[&symbol_name(&query.head.relation)];
    if !analysis.graph.reach[head][head] {
        return None;
    }
    // Don't move bindings across Rust, negation, blocks or aggregates.
    let prefix: Vec<_> = query
        .body
        .iter()
        .map_while(|item| match item {
            BodyItem::Positive { atom } => {
                Some((analysis.positions[&symbol_name(&atom.relation)], atom))
            }
            _ => None,
        })
        .collect();
    let changing = |i: usize| analysis.graph.reach[i][head];
    if prefix.iter().filter(|(i, _)| changing(*i)).count() < 2 {
        return None;
    }
    let mut selected = None;
    let locals = views::rule_variables(query);
    for (f, &(filter, predicate)) in prefix.iter().enumerate() {
        if p.declarations[filter].value.is_none() {
            continue;
        }
        let constants = filters(predicate);
        if constants.is_empty() || constants.iter().any(|(_, e)| !views::closed(e, &locals)) {
            continue;
        }
        let keys: BTreeSet<_> = predicate.variables().map(symbol_name).collect();
        if keys.is_empty() {
            continue;
        }
        for (b, &(base, input)) in prefix.iter().enumerate() {
            if !changing(base) || !equalities(input).is_empty() || !filters(input).is_empty() {
                continue;
            }
            let vars: BTreeSet<_> = input.variables().map(symbol_name).collect();
            if !keys.is_subset(&vars) {
                continue;
            }
            // Prefer a leaf, not a bridge: every binding shared with another
            // positive occurrence in this prefix must be a filter key.
            if prefix.iter().enumerate().any(|(i, (_, other))| {
                i != b
                    && i != f
                    && other
                        .variables()
                        .map(symbol_name)
                        .any(|v| vars.contains(&v) && !keys.contains(&v))
            }) {
                continue;
            }
            // Without a cost signal don't choose between competing anchors.
            if selected.is_some() {
                return None;
            }
            let bindings = predicate
                .args
                .iter()
                .enumerate()
                .filter_map(|(i, arg)| {
                    let v = rust::variable(arg)?;
                    let column = input
                        .args
                        .iter()
                        .position(|a| rust::variable(a) == Some(v))?;
                    Some((i, column))
                })
                .collect::<Vec<_>>();
            if bindings.len() != predicate.variables().count() {
                return None;
            }
            let pattern = Pattern {
                base,
                projected: columns(input),
                filter,
                keys: bindings,
                constants: constants.clone(),
            };
            selected = Some((
                pattern,
                Site {
                    rule,
                    base: b,
                    filter: f,
                },
            ));
        }
    }
    selected
}

fn project(input: &Atom, name: &syn::Ident, columns: &[usize]) -> Atom {
    let mut atom = input.clone();
    atom.relation = name.clone();
    atom.args = columns.iter().map(|&i| input.args[i].clone()).collect();
    atom
}

/// Independently verify a Source → Source translation, without rerunning
/// candidate selection. Unfold each private call with its *own* arguments.
/// The only ordering freedom is where the removed positive predicate stood
/// in the original positive prefix. Even unreferenced metadata must survive.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    let analysis = source::contract::check(source)?;
    if source == target {
        return Ok(());
    }
    source::contract::check(target)?;
    let nr = source.rules.len();
    let nd = source.declarations.len();
    ensure(
        !source.specialized()
            && source.invariants.is_empty()
            && source.observer.is_none()
            && target.rules.len() > nr
            && target.declarations.len() > nd
            && target.rules.len() - nr == target.declarations.len() - nd,
        target,
        "expected one private declaration per shared filter",
    )?;
    let mut erased = target.clone();
    let mut restored = BTreeSet::new();
    for (decl, helper) in target.declarations[nd..].iter().zip(&target.rules[nr..]) {
        let mut body = helper.body.iter();
        let (
            Some(BodyItem::Positive { atom: base }),
            Some(BodyItem::Positive { atom: filter }),
            None,
        ) = (body.next(), body.next(), body.next())
        else {
            return Err(syn::Error::new_spanned(
                helper,
                "expected a two-atom semijoin",
            ));
        };
        let original = |atom: &Atom| {
            analysis
                .positions
                .get(&symbol_name(&atom.relation))
                .map(|&i| &source.declarations[i])
                .ok_or_else(|| syn::Error::new_spanned(atom, "nested shared filter"))
        };
        let input = original(base)?;
        let projection = columns(base);
        let mut schema = input.clone();
        schema.name = decl.name.clone();
        schema.hosts.clear();
        schema.columns = projection
            .iter()
            .map(|&i| input.columns[i].clone())
            .collect();
        let locals = views::rule_variables(helper);
        let names: Vec<_> = base.variables().map(symbol_name).collect();
        let expected = project(base, &decl.name, &projection);
        ensure(
            input.value.is_none()
                && original(filter)?.value.is_some()
                && !analysis.positions.contains_key(&symbol_name(&decl.name))
                && decl == &schema
                && !names.is_empty()
                && equalities(base).is_empty()
                && filters(base).is_empty()
                && filter.variables().all(|v| names.contains(&symbol_name(v)))
                && filters(filter)
                    .iter()
                    .all(|(_, e)| views::closed(e, &locals))
                && helper == &syn::parse_quote!(#expected :- #base, #filter;),
            helper,
            "invalid private semijoin definition or projection",
        )?;
        let mut uses = 0;
        for (i, query) in target.rules[..nr].iter().enumerate() {
            let Some((pos, call)) =
                query
                    .body
                    .iter()
                    .enumerate()
                    .find_map(|(j, item)| match item {
                        BodyItem::Positive { atom } if atom.relation == decl.name => {
                            Some((j, atom))
                        }
                        _ => None,
                    })
            else {
                continue;
            };
            let old = &source.rules[i];
            let locals = views::rule_variables(old);
            ensure(
                restored.insert(i)
                    && call.variables().count() == names.len()
                    && filters(filter)
                        .iter()
                        .all(|(_, e)| views::closed(e, &locals)),
                query,
                "ambiguous or capturing shared-filter call",
            )?;
            let inline = |atom: &Atom| {
                let mut result = atom.clone();
                result.args = atom
                    .args
                    .iter()
                    .map(|arg| {
                        let Some(var) = rust::variable(arg) else {
                            return arg.clone();
                        };
                        // Every body variable is a projected base column, checked above.
                        let name = symbol_name(var);
                        let column = names.iter().position(|v| *v == name).unwrap();
                        call.args[column].clone()
                    })
                    .collect();
                BodyItem::Positive { atom: result }
            };
            let predicate = inline(filter);
            let mut expanded = query.clone();
            expanded.body[pos] = inline(base);
            let prefix = old
                .body
                .iter()
                .take_while(|i| matches!(i, BodyItem::Positive { .. }))
                .count();
            ensure(
                pos + 1 < prefix
                    && old.body.iter().take(prefix).enumerate().any(|(j, item)| {
                        *item == predicate
                            && old
                                .body
                                .iter()
                                .enumerate()
                                .filter_map(|(k, term)| (j != k).then_some(term))
                                .eq(expanded.body.iter())
                    }),
                query,
                "unfolding shared filter did not restore original body",
            )?;
            erased.rules[i].body = old.body.clone();
            uses += 1;
        }
        ensure(
            uses >= 2,
            helper,
            "expected at least two shared-filter consumers",
        )?;
        erased.models.remove(&symbol_name(&decl.name));
    }
    ensure(
        target.labels[nr..].iter().all(Option::is_none),
        target,
        "labelled private helper",
    )?;
    erased.labels.truncate(nr);
    erased.rules.truncate(nr);
    erased.declarations.truncate(nd);
    ensure(
        &erased == source,
        target,
        "shared filter changed unrelated source",
    )
}

/// Produce the checked all-groups alternative. Profitability is an offline
/// planner decision, never a condition of this translation or its checker.
pub fn compile(source: &Program) -> syn::Result<strata::Program> {
    if source.specialized() || !source.invariants.is_empty() || source.observer.is_some() {
        return stratify(source);
    }
    let analysis = source::contract::check(source)?;
    let mut groups: Vec<(Pattern, Vec<Site>)> = Vec::new();
    for i in 0..source.rules.len() {
        let Some((pattern, site)) = candidate(source, &analysis, i) else {
            continue;
        };
        if let Some((_, sites)) = groups.iter_mut().find(|(p, _)| *p == pattern) {
            sites.push(site);
        } else {
            groups.push((pattern, vec![site]));
        }
    }
    groups.retain(|(_, sites)| sites.len() >= 2);
    if groups.is_empty() {
        return stratify(source);
    }
    let mut target = source.clone();
    let mut fresh = Fresh::new(source);
    for (pattern, sites) in groups {
        let name = fresh.id("semijoin");
        let input = &source.declarations[pattern.base];
        let mut decl = input.clone();
        decl.name = name.clone();
        decl.hosts.clear();
        decl.columns = pattern
            .projected
            .iter()
            .map(|&i| input.columns[i].clone())
            .collect();
        target.declarations.push(decl);
        target
            .models
            .insert(symbol_name(&name), syn::parse_quote!(set));
        for (n, site) in sites.iter().enumerate() {
            let query = &source.rules[site.rule];
            let BodyItem::Positive { atom } = &query.body[site.base] else {
                unreachable!()
            };
            let read = project(atom, &name, &pattern.projected);
            if n == 0 {
                let base = &query.body[site.base];
                let filter = &query.body[site.filter];
                target
                    .rules
                    .push(syn::parse_quote!(#read :- #base, #filter;));
                target.labels.push(None);
            }
            let body = &mut target.rules[site.rule].body;
            body[site.base] = BodyItem::Positive { atom: read };
            *body = std::mem::take(body)
                .into_iter()
                .enumerate()
                .filter_map(|(i, item)| (i != site.filter).then_some(item))
                .collect();
        }
    }
    check(source, &target)?;
    stratify(&target)
}
