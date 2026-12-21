//! Eliminate one equation from a recursive component, not from its interface.
//! `Elimination.elimination_iff` applies with X = all other component facts,
//! Y = facts of the selected predicate. Its rules stay intact for reconstruction.
use crate::projection;
use crate::source::{self, BodyItem, Graph, Program, Query, views};
use cq_datalog_support::{Fresh, collect_names, ensure};
use cq_syntax::{Atom, EqualityValue, rust, symbol_name};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::{Expr, Ident};

fn call<'a>(item: &'a BodyItem, name: &str) -> Option<&'a Atom> {
    match item {
        BodyItem::Positive { atom } if symbol_name(&atom.relation) == name => Some(atom),
        _ => None,
    }
}

// Substitution is for conjunctions of row predicates, not grouped answers.
// A macro in the continuation can hide a use of a name we are introducing
// or removing. Token-level freshening cannot establish its free variables.
fn relational(rule: &Query) -> syn::Result<()> {
    ensure(
        rule.group.is_none() && rule.captures.items.is_empty(),
        rule,
        "unfolding requires ungrouped relational clauses without captures",
    )?;
    for arg in &rule.head.args {
        ensure(
            source::group::aggregate(arg)?.is_none() && !rust::free_variables(arg).opaque,
            arg,
            "unfolding requires nonaggregate heads with visible free variables",
        )?;
    }
    let visible = |atom: &Atom| {
        atom.args
            .iter()
            .all(|arg| !rust::free_variables(arg).opaque)
    };
    for item in &rule.body {
        let transparent = match item {
            BodyItem::Positive { atom } => visible(atom),
            BodyItem::Negation(n) => visible(&n.atom),
            BodyItem::Constraint(predicate) => predicate
                .parameters()
                .all(|arg| !rust::free_variables(arg).opaque),
            BodyItem::Equality(_) => true,
            _ => false,
        };
        ensure(
            transparent,
            item,
            "unfolding requires transparent relational clauses",
        )?;
    }
    Ok(())
}

// A closed output such as k.t can be forwarded to a projection, but is not a
// binder. Substituting it for a join key would silently drop an equality test.
fn forward(
    head: &mut Atom,
    rule: &Query,
    position: usize,
    actual: &Ident,
    value: &Expr,
) -> syn::Result<()> {
    let mut used = BTreeSet::new();
    for (i, item) in rule.body.iter().enumerate() {
        if i != position {
            collect_names(item.to_token_stream(), &mut used);
        }
    }
    let name = symbol_name(actual);
    ensure(
        !used.contains(&name),
        actual,
        "closed output is used by another clause",
    )?;
    for arg in &mut head.args {
        if projection(arg).is_some_and(|id| symbol_name(id) == name) {
            *arg = value.clone();
        } else {
            let free = rust::free_variables(arg);
            ensure(
                !free.opaque && !free.names.contains(&name),
                &*arg,
                "closed output requires a direct projection",
            )?;
        }
    }
    Ok(())
}

struct Definition {
    rule: Query,
    locals: BTreeSet<String>,
}

// Substitution.unfold_occurrence: one fresh existential per producer-local
// variable per occurrence. Keep repeated arguments correlated,
// including those appearing in lower-stratum negation and comparisons.
fn instantiate(
    rule: &Query,
    position: usize,
    atom: &Atom,
    definition: &Definition,
    caller: &BTreeSet<String>,
    head: &mut Atom,
    fresh: &mut Fresh,
) -> syn::Result<Vec<BodyItem>> {
    let locals = &definition.locals;
    let definition = &definition.rule;
    let mut names = BTreeMap::new();
    let mut actuals = BTreeSet::new();
    let mut projected = BTreeSet::new();
    for (term, arg) in definition.head.args.iter().zip(&atom.args) {
        let actual = rust::variable(arg);
        ensure(
            match actual {
                Some(id) => actuals.insert(symbol_name(id)),
                None => matches!(rust::unparen(arg), Expr::Infer(_)),
            },
            arg,
            "unfolding requires distinct variables or wildcards at the call",
        )?;
        if let Some(id) = projection(term).filter(|id| locals.contains(&symbol_name(id))) {
            let name = symbol_name(id);
            ensure(
                projected.insert(name.clone()),
                term,
                "repeated output variable in unfolded definition",
            )?;
            if let Some(actual) = actual {
                names.insert(name, actual.clone());
            }
        } else {
            ensure(
                views::closed(term, locals) && views::closed(term, caller),
                term,
                "unfolded head requires projections or capture-free constants",
            )?;
            if let Some(actual) = actual {
                forward(head, rule, position, actual, term)?;
            }
        }
    }
    for name in locals {
        names
            .entry(name.clone())
            .or_insert_with(|| fresh.id("unfold"));
    }
    // All prior existential names are globally fresh, so no producer
    // parameter can mention them. Check the two original scopes only.
    let closed = |arg: &Expr| {
        let free = rust::free_variables(arg);
        !free.opaque && free.names.is_disjoint(locals) && free.names.is_disjoint(caller)
    };
    let rename = |id: &mut Ident| -> syn::Result<()> {
        *id = names
            .get(&symbol_name(id))
            .ok_or_else(|| syn::Error::new_spanned(&*id, "unmapped unfolded variable"))?
            .clone();
        Ok(())
    };
    let mut body = Vec::with_capacity(definition.body.len());
    for item in &definition.body {
        let mut renamed = item.clone();
        let atom = match &mut renamed {
            BodyItem::Positive { atom } => atom,
            BodyItem::Negation(n) => &mut n.atom,
            BodyItem::Equality(eq) => {
                rename(&mut eq.left)?;
                if let EqualityValue::Variable(right) = &mut eq.right {
                    rename(right)?;
                }
                body.push(renamed);
                continue;
            }
            BodyItem::Constraint(predicate) => {
                ensure(
                    predicate.parameters().all(closed),
                    item,
                    "unfolding would capture a predicate parameter",
                )?;
                *predicate = views::rename(predicate, &names)
                    .ok_or_else(|| syn::Error::new_spanned(item, "unmapped predicate variable"))?;
                body.push(renamed);
                continue;
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    item,
                    "unfolding requires relational clauses",
                ));
            }
        };
        for arg in &mut atom.args {
            if let Expr::Path(path) = arg {
                if path.qself.is_none() && path.path.get_ident().is_some() {
                    rename(&mut path.path.segments[0].ident)?;
                    continue;
                }
            }
            ensure(
                closed(arg),
                &*arg,
                "unfolding would capture an atom parameter",
            )?;
        }
        body.push(renamed);
    }
    Ok(body)
}

/// Standalone entry: unlike a stage runner, the caller owes no checks.
pub fn compile(source: &Program, relation: &Ident) -> syn::Result<Program> {
    let graph = source::contract::check(source)?.graph;
    let target = expand(source.clone(), &graph, relation, None)?;
    eliminated(&source::contract::check(&target)?.graph, relation)?;
    Ok(target)
}

/// Stage callback. Both runners check the input and final output. Between
/// them the schema, models, evidence and outputs are invariant. Only new
/// rules need scope/type checking; a labelled rule can never split. Each new
/// dependency shortcuts an old path, so no frozen IDB can become recursive.
/// Rebuild the signed graph after every step, including the last.
pub fn rewrite(source: &Program, arguments: proc_macro2::TokenStream) -> syn::Result<Program> {
    use syn::{Token, parse::Parser, punctuated::Punctuated};
    let equations = Punctuated::<Ident, Token![,]>::parse_separated_nonempty.parse2(arguments)?;
    let mut checker =
        (equations.len() > 1).then(|| source::QueryChecker::new(source, &source.declarations));
    let mut graph = Graph::new(source)?;
    let mut target = source.clone();
    let mut steps = equations.iter().peekable();
    while let Some(relation) = steps.next() {
        let intermediate = if steps.peek().is_some() {
            checker.as_mut()
        } else {
            None
        };
        target = expand(target, &graph, relation, intermediate)?;
        graph = Graph::new(&target)?;
        eliminated(&graph, relation)?;
    }
    Ok(target)
}

fn eliminated(graph: &Graph, relation: &Ident) -> syn::Result<()> {
    let y = graph.index(relation)?;
    ensure(
        !graph.reach[y][y],
        relation,
        "unfolded equation still depends on itself",
    )
}

/// Formal rule DL-Unfold: replace calls only within the original SCC.
fn expand(
    source: Program,
    graph: &Graph,
    relation: &Ident,
    mut intermediate: Option<&mut source::QueryChecker<'_>>,
) -> syn::Result<Program> {
    ensure(
        source.observer.is_none(),
        relation,
        "unfolding changes observed rounds",
    )?;
    ensure(
        !source.specialized() && source.invariants.is_empty(),
        relation,
        "unfold before specialization and invariant selection",
    )?;
    let y = graph.index(relation)?;
    ensure(
        graph.reach[y][y],
        relation,
        "unfolding requires a recursive component",
    )?;
    ensure(
        !graph.edges.iter().any(|&(h, b, _)| h == y && b == y),
        relation,
        "cannot unfold a self-dependent equation",
    )?;
    let name = &graph.names[y];
    let definitions: Vec<_> = source
        .rules
        .iter()
        .filter(|q| symbol_name(&q.head.relation) == *name)
        .map(|q| {
            relational(q)?;
            Ok(Definition {
                rule: q.clone(),
                locals: views::rule_variables(q),
            })
        })
        .collect::<syn::Result<_>>()?;
    // Keep only the definitions available for substitution. Move all
    // unaffected rules, declarations and evidence through the whole list.
    let mut fresh = Fresh::new(&source);
    let mut target = source;
    let mut rules = Vec::with_capacity(target.rules.len());
    let mut labels = Vec::with_capacity(target.labels.len());
    std::mem::swap(&mut rules, &mut target.rules);
    std::mem::swap(&mut labels, &mut target.labels);
    for (rule, label) in rules.into_iter().zip(labels) {
        if !rule.body.iter().any(|i| call(i, name).is_some())
            || !graph.reach[y][graph.index(&rule.head.relation)?]
        {
            target.rules.push(rule);
            target.labels.push(label);
            continue;
        }
        ensure(
            label.is_none() || definitions.len() == 1,
            &rule,
            "unfolding would split a labelled rule",
        )?;
        relational(&rule)?;
        let caller = views::rule_variables(&rule);
        // Unfolding.product: independent disjunction per occurrence, never
        // zip alternatives or remove repeated conjunctions. A self-edge was
        // excluded, so every substitution strictly reduces the call count.
        let mut pending = vec![(rule, 0)];
        while let Some((q, start)) = pending.pop() {
            let Some((i, atom)) = q
                .body
                .iter()
                .enumerate()
                .skip(start)
                .find_map(|(i, item)| call(item, name).map(|a| (i, a)))
            else {
                if let Some(checker) = intermediate.as_deref_mut() {
                    checker.check(&q)?;
                }
                target.rules.push(q);
                target.labels.push(label.clone());
                continue;
            };
            for definition in definitions.iter().rev() {
                let mut head = q.head.clone();
                let replacement =
                    instantiate(&q, i, atom, definition, &caller, &mut head, &mut fresh)?;
                let next = i + replacement.len();
                let body = q
                    .body
                    .iter()
                    .take(i)
                    .cloned()
                    .chain(replacement)
                    .chain(q.body.iter().skip(i + 1).cloned())
                    .collect();
                pending.push((
                    Query {
                        head,
                        body,
                        group: None,
                        captures: q.captures.clone(),
                        colon_token: q.colon_token,
                        minus_token: q.minus_token,
                        semi_token: q.semi_token,
                    },
                    next,
                ));
            }
        }
    }
    Ok(target)
}
