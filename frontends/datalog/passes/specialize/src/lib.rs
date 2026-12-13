//! Formal rules DL-Specialize and DL-Reflexive.
//!
//! A positive top-level body atom `R(a₁…aₙ)` reads the derived view `R_P`,
//! defined by the explicit `view R_P = R(a₁…aₙ) where p…;`, at the atom's
//! column positions (wildcards stay columns), when its pattern filters: a
//! closed constant, an atom-local repeated variable, or a hoisted predicate.
//!
//! Predicates are hoisted only in rules with step variants (the rule reads a
//! member of its head's component), the only rules evaluated per round; a
//! rule with seed variants only runs once and keeps its predicates. A
//! predicate is hoisted only when each of its target atoms is read as a
//! non-delta occurrence by some step variant (the rule has a changing
//! occurrence other than the target): a target that is the rule's only
//! changing occurrence is always the delta scan of the step version, where the
//! predicate is a per-row test on fresh rows and a view would only add
//! maintenance. In such a rule, DL-Reflexive first drops `x <= x`,
//! `x >= x` and `x == x`; then every written H-Local predicate
//! ([`cq_lang_cq::hypergraph::local_predicates`], the single source of truth
//! with CQ planning) with nonempty targets and closed parameters joins the
//! pattern of each of its target atoms, renamed to the view's argument names,
//! and its `where` clause leaves the rule. A rule changed by either step
//! records its unspecialized rule as a specialization. Constant and repeat
//! specialization applies to every rule.
//!
//! Identical (base, slots, predicates) patterns share one view, named
//! `__cq_view_<R>_<n>` fresh in the source. Negated atoms, heads and atoms of
//! distinct variables and `_` without predicates are unchanged. A view is no
//! component member and has no rules: `component[R_P] = component[R]`, so an
//! `R_P` occurrence is changing exactly when the replaced R occurrence was.
//! The pass runs after `stratify` (and after invariant hoisting, if any); its
//! checker re-derives every rule from the unspecialized strata.
use cq_datalog_support::{Fresh, ensure};
use cq_lang_datalog_strata::{Analysis, Program, contract, source};
use cq_syntax::{Constraint, RelationDecl, symbol_name};
use proc_macro2::Span;
use source::views::{self, Slot, Specialization, View};
use source::{BodyItem, Query};
use std::collections::{BTreeMap, BTreeSet};
use syn::{Expr, Ident};

/// The specialization facts of one source rule (both directions share them).
struct Derivation {
    /// The body after DL-Reflexive.
    body: cq_syntax::CommaList<BodyItem>,
    /// Hoisted predicates: (clause in `body`, predicate, target clauses).
    hoisted: Vec<(usize, Constraint, BTreeSet<usize>)>,
    rule_variables: BTreeSet<String>,
}

impl Derivation {
    /// `changing`: the rule's changing body positions (`Analysis::changing_positions`).
    fn of(rule: &Query, changing: &[usize]) -> Self {
        let recursive = !changing.is_empty();
        let rule_variables = views::rule_variables(rule);
        // Changing positions renumbered past the clauses DL-Reflexive drops.
        let mut kept_changing = BTreeSet::new();
        let mut body = cq_syntax::CommaList::new();
        for (position, item) in rule.body.iter().enumerate() {
            if recursive && views::reflexive(item) {
                continue;
            }
            if changing.contains(&position) {
                kept_changing.insert(body.len());
            }
            body.push(item.clone());
        }
        // A target is read through a lookup by some step version iff another
        // occurrence of the rule is changing (that version's delta).
        let looked_up = |target: &usize| kept_changing.iter().any(|delta| delta != target);
        let hoisted = if recursive {
            views::hoisted(&body, &rule_variables)
                .into_iter()
                .filter(|local| local.targets.iter().all(looked_up))
                .map(|local| (local.clause, local.predicate, local.targets))
                .collect()
        } else {
            Vec::new()
        };
        Self {
            body,
            hoisted,
            rule_variables,
        }
    }
    /// Whether the rule changes beyond its view reads.
    fn changed(&self, rule: &Query) -> bool {
        self.body.len() != rule.body.len() || !self.hoisted.is_empty()
    }
    /// The hoisted predicates targeting clause `clause`, in body order.
    fn predicates(&self, clause: usize) -> Vec<&Constraint> {
        self.hoisted
            .iter()
            .filter(|(_, _, targets)| targets.contains(&clause))
            .map(|(_, predicate, _)| predicate)
            .collect()
    }
    fn removed(&self, clause: usize) -> bool {
        self.hoisted.iter().any(|(hoisted, _, _)| *hoisted == clause)
    }
}

/// Rule `index`'s changing body positions; nonempty iff it has step variants
/// (`changing_positions` is aligned with the rules).
fn changing(analysis: &Analysis, index: usize) -> &[usize] {
    &analysis.changing_positions[index]
}

/// Rename each predicate variable to the view argument at its first
/// occurrence in `atom`; `None` if a view argument there is no variable.
fn rename_to(atom: &cq_syntax::Atom, view_args: &cq_syntax::CommaList<Expr>, predicate: &Constraint) -> Option<Constraint> {
    let mut names = BTreeMap::new();
    for (argument, view_argument) in atom.args.iter().zip(view_args) {
        if let (Some(variable), Some(name)) = (
            cq_syntax::rust::variable(argument),
            cq_syntax::rust::variable(view_argument),
        ) {
            names.entry(symbol_name(variable)).or_insert_with(|| name.clone());
        }
    }
    views::rename(predicate, &names)
}

pub fn compile(source: &Program) -> syn::Result<Program> {
    let analysis = contract::check(source)?;
    ensure(
        !source.source.specialized(),
        source,
        "DL-Specialize runs once, on unspecialized strata",
    )?;
    let mut target = source.clone();
    let mut fresh = Fresh::new(source);
    let mut counters = BTreeMap::new();
    let mut created: Vec<(View, &RelationDecl)> = Vec::new();
    for (index, rule) in target.source.rules.iter_mut().enumerate() {
        let derivation = Derivation::of(rule, changing(&analysis, index));
        let mut body = cq_syntax::CommaList::new();
        for (clause, item) in derivation.body.iter().enumerate() {
            if derivation.removed(clause) {
                continue;
            }
            let BodyItem::Positive { atom } = item else {
                body.push(item.clone());
                continue;
            };
            let slots = views::pattern(atom, &derivation.rule_variables);
            let predicates = derivation.predicates(clause);
            if !views::filters(&slots) && predicates.is_empty() {
                body.push(item.clone());
                continue;
            }
            let base = symbol_name(&atom.relation);
            let declaration = source
                .source
                .declarations
                .iter()
                .find(|declaration| symbol_name(&declaration.name) == base)
                .expect("checked atom relation");
            let args = view_arguments(declaration, &slots, &predicates);
            let predicates: Vec<_> = predicates
                .into_iter()
                .map(|predicate| {
                    rename_to(atom, &args, predicate)
                        .expect("hoisted predicate variables are atom columns named by the view")
                })
                .collect();
            let shared = created.iter().find(|(view, _)| {
                symbol_name(&view.base) == base && view.args == args && view.predicates == predicates
            });
            let name = match shared {
                Some((view, _)) => view.name.clone(),
                None => {
                    let name = fresh_view(&mut fresh, &mut counters, &base);
                    created.push((
                        View {
                            name: name.clone(),
                            base: declaration.name.clone(),
                            args,
                            predicates,
                        },
                        declaration,
                    ));
                    name
                }
            };
            let mut read = atom.clone();
            read.args = views::project(&slots, &atom.args);
            read.relation = name;
            body.push(BodyItem::Positive { atom: read });
        }
        if derivation.changed(rule) {
            target.source.specializations.push(Specialization {
                rule: index,
                source: rule.clone(),
            });
        }
        rule.body = body;
    }
    for (view, base) in &created {
        let mut declaration = (*base).clone();
        declaration.name = view.name.clone();
        declaration.columns = view
            .columns()
            .into_iter()
            .map(|position| base.columns[position].clone())
            .collect();
        declaration.value = None;
        declaration.hosts.clear();
        target.source.declarations.push(declaration);
        target
            .source
            .models
            .insert(symbol_name(&view.name), syn::parse_quote!(set));
    }
    target.source.views = created.into_iter().map(|(view, _)| view).collect();
    check(source, &target)?;
    Ok(target)
}

/// `__cq_view_<R>_<n>`, reserved against every source token.
fn fresh_view(fresh: &mut Fresh, counters: &mut BTreeMap<String, usize>, base: &str) -> Ident {
    let next = counters.entry(base.to_owned()).or_insert(0);
    loop {
        let id = Ident::new(&format!("__cq_view_{base}_{next}"), Span::mixed_site());
        *next += 1;
        if fresh.reserve(&id) {
            return id;
        }
    }
}

/// The view's own arguments: each column is the base column's name (renamed
/// away from the free names of the constants and predicate parameters), a
/// repeat repeats its first column, and a constant keeps the atom's expression.
fn view_arguments(
    base: &RelationDecl,
    slots: &[Slot],
    predicates: &[&Constraint],
) -> cq_syntax::CommaList<Expr> {
    let mut reserved: BTreeSet<String> = slots
        .iter()
        .filter_map(|slot| match slot {
            Slot::Constant(constant) => Some(cq_syntax::rust::free_variables(constant).names),
            _ => None,
        })
        .flatten()
        .collect();
    for predicate in predicates {
        for parameter in predicate.parameters() {
            reserved.extend(cq_syntax::rust::free_variables(parameter).names);
        }
    }
    let variable = |position: usize| -> Expr {
        let column = &base.columns[position].name;
        let mut name = symbol_name(column);
        if !reserved.contains(&name) {
            return syn::parse_quote!(#column);
        }
        while reserved.contains(&name) {
            name = format!("__cq_{name}");
        }
        let id = Ident::new(&name, column.span());
        syn::parse_quote!(#id)
    };
    slots
        .iter()
        .enumerate()
        .map(|(position, slot)| match slot {
            Slot::Column => variable(position),
            Slot::Constant(constant) => constant.clone(),
            Slot::Repeat(first) => variable(*first),
        })
        .collect()
}

/// Independent DL-Specialize and DL-Reflexive check: erasing the
/// specialization restores the source exactly, and every source rule is
/// re-derived. In a rule with step variants the reflexive clauses are
/// gone and every hoisted H-Local predicate has left the body; the remaining
/// clauses keep their order, non-atoms unchanged. A positive atom whose slots
/// filter or which is a hoisted predicate's target reads a view of its base
/// with its slots and exactly those predicates (in body order, renamed to the
/// view's arguments) through exactly its column arguments; any other atom is
/// unchanged. A specialization is recorded exactly for each changed rule.
/// Views are fresh, shared per (base, pattern), all used, and take their
/// base's component.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    let analysis = contract::check(source)?;
    let target_analysis = contract::check(target)?;
    ensure(
        !source.source.specialized(),
        source,
        "DL-Specialize starts from unspecialized strata",
    )?;
    ensure(
        cq_lang_datalog_strata::views::erase(target)? == *source,
        target,
        "DL-Specialize changed the program beyond its views, their reads and specialized rules",
    )?;
    let mut fresh = Fresh::new(source);
    let mut patterns = Vec::new();
    for view in &target.source.views {
        ensure(
            fresh.reserve(&view.name),
            &view.name,
            "view name is not fresh in the source",
        )?;
        let pattern = (symbol_name(&view.base), view.slots(), &view.predicates);
        ensure(
            !patterns.contains(&pattern),
            &view.name,
            "identical view patterns must share one view",
        )?;
        patterns.push(pattern);
        let component =
            |id: &Ident| target_analysis.component[target_analysis.positions[&symbol_name(id)]];
        ensure(
            component(&view.name) == component(&view.base),
            &view.name,
            "a view takes its base's component",
        )?;
    }
    let mut used = BTreeSet::new();
    let mut specializations = target.source.specializations.iter().peekable();
    for (index, (before, after)) in source.source.rules.iter().zip(&target.source.rules).enumerate() {
        let derivation = Derivation::of(before, changing(&analysis, index));
        let recorded = specializations.next_if(|entry| entry.rule == index);
        ensure(
            match recorded {
                Some(entry) => derivation.changed(before) && entry.source == *before,
                None => !derivation.changed(before),
            },
            after,
            "a specialization records exactly each rule changed beyond its view reads, with its source",
        )?;
        let kept: Vec<_> = derivation
            .body
            .iter()
            .enumerate()
            .filter(|(clause, _)| !derivation.removed(*clause))
            .collect();
        ensure(
            kept.len() == after.body.len(),
            after,
            "DL-Specialize must remove exactly the reflexive and hoisted clauses",
        )?;
        for ((clause, original), item) in kept.into_iter().zip(after.body.iter()) {
            let BodyItem::Positive { atom } = original else {
                ensure(
                    item == original,
                    item,
                    "DL-Specialize changed a clause other than a positive atom",
                )?;
                continue;
            };
            let BodyItem::Positive { atom: read } = item else {
                return Err(syn::Error::new_spanned(item, "DL-Specialize changed a positive atom's kind"));
            };
            let slots = views::pattern(atom, &derivation.rule_variables);
            let predicates = derivation.predicates(clause);
            let filtering = views::filters(&slots) || !predicates.is_empty();
            match target.source.view(&read.relation) {
                None => ensure(
                    !filtering && read == atom,
                    read,
                    "DL-Specialize left a filtering atom unspecialized",
                )?,
                Some(view) => {
                    ensure(
                        filtering
                            && symbol_name(&view.base) == symbol_name(&atom.relation)
                            && view.slots() == slots
                            && view.predicates.len() == predicates.len()
                            && view
                                .predicates
                                .iter()
                                .zip(&predicates)
                                .all(|(recorded, predicate)| Some(recorded) == rename_to(atom, &view.args, predicate).as_ref()),
                        read,
                        "view read does not match its atom's base, slots and hoisted predicates",
                    )?;
                    ensure(
                        read.args == views::project(&slots, &atom.args),
                        read,
                        "view read must pass exactly the atom's column arguments",
                    )?;
                    used.insert(symbol_name(&view.name));
                }
            }
        }
    }
    ensure(
        specializations.next().is_none(),
        target,
        "a specialization names no rule",
    )?;
    ensure(
        used.len() == target.source.views.len(),
        target,
        "every view must replace an atom",
    )
}
