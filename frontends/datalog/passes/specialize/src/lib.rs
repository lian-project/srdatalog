//! Formal rules DL-Specialize and DL-Reflexive.
//!
//! A selected positive top-level body atom `R(a₁…aₙ)` reads the derived view `R_P`,
//! defined by the explicit `view R_P = R(a₁…aₙ) where p…;`, at the atom's
//! column positions (wildcards stay columns), when its pattern filters: a
//! closed constant, an atom-local repeated variable, or a hoisted predicate.
//!
//! Pattern projection and each H-Local predicate assignment are independent.
//! A predicate can move to any covering positive atom, including a seed or a
//! delta scan. It leaves the rule iff a selected view enforces it. The stock
//! policy projects every pattern, but only moves a predicate if every target
//! has a non-delta use in a step variant. This is not a legality condition.
//! DL-Reflexive still runs on step rules, independently of the selection.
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

/// One conjunction of slot tests, or one incident edge of H-Local.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Filter {
    Pattern,
    Predicate(usize),
}

/// Zero-based positions in the input Strata, before even reflexive drops.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Site {
    pub rule: usize,
    pub clause: usize,
    pub filter: Filter,
}

pub type Selection = BTreeSet<Site>;

// Keep original clause indices throughout. A reflexive comparison binds no
// name and is not an atom, so dropping it changes no other H-Local edge.
fn local_predicates<'a>(
    rule: &'a Query,
    variables: &BTreeSet<String>,
    recursive: bool,
) -> impl Iterator<Item = (usize, Constraint, BTreeSet<usize>)> + 'a {
    views::hoisted(&rule.body, variables)
        .into_iter()
        .filter(move |p| !recursive || !views::reflexive(&rule.body[p.clause]))
        .map(|p| (p.clause, p.predicate, p.targets))
}

/// Stock cost heuristic: avoid a view solely for a one-shot or delta scan.
/// This supplies a proposal, never a premise for admitting a placement.
fn default_placement(changing: &[usize], targets: &BTreeSet<usize>) -> bool {
    match changing {
        [] => false,
        [only] => !targets.contains(only),
        _ => true,
    }
}

struct Derivation<'a> {
    index: usize,
    recursive: bool,
    selection: Option<&'a Selection>,
    /// Selected predicate edges grouped by source conjunct, in body order.
    hoisted: Vec<(usize, Constraint, BTreeSet<usize>)>,
    rule_variables: BTreeSet<String>,
}

impl<'a> Derivation<'a> {
    fn of(rule: &Query, changing: &[usize], index: usize, selection: Option<&'a Selection>) -> Self {
        let recursive = !changing.is_empty();
        let rule_variables = views::rule_variables(rule);
        let hoisted = if recursive || selection.is_some() {
            local_predicates(rule, &rule_variables, recursive)
                .filter_map(|(predicate, test, mut targets)| {
                    // SelectiveViews.v: intersect with the checked incidence
                    // relation before using an assignment as a witness.
                    if let Some(sites) = selection {
                        targets.retain(|&clause| sites.contains(&Site {
                            rule: index, clause, filter: Filter::Predicate(predicate),
                        }));
                    } else if !default_placement(changing, &targets) {
                        return None;
                    }
                    (!targets.is_empty()).then_some((predicate, test, targets))
                })
                .collect()
        } else {
            Vec::new()
        };
        Self { index, recursive, selection, hoisted, rule_variables }
    }

    fn changed(&self, rule: &Query) -> bool {
        !self.hoisted.is_empty() || (self.recursive && rule.body.iter().any(views::reflexive))
    }

    fn predicates(&self, clause: usize) -> Vec<&Constraint> {
        self.hoisted.iter()
            .filter(|(_, _, targets)| targets.contains(&clause))
            .map(|(_, predicate, _)| predicate)
            .collect()
    }

    fn removed(&self, clause: usize, item: &BodyItem) -> bool {
        (self.recursive && views::reflexive(item))
            || self.hoisted.iter().any(|(hoisted, _, _)| *hoisted == clause)
    }

    /// A predicate-only view retains the full tuple. Its consumer still
    /// applies constants and repeated-variable equalities at the read.
    fn slots(&self, clause: usize, atom: &cq_syntax::Atom, has_predicates: bool) -> Option<Vec<Slot>> {
        if self.selection.is_some_and(|sites| !sites.contains(&Site {
            rule: self.index, clause, filter: Filter::Pattern,
        })) {
            return has_predicates.then(|| vec![Slot::Column; atom.args.len()]);
        }
        let slots = views::pattern(atom, &self.rule_variables);
        (has_predicates || views::filters(&slots)).then_some(slots)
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

fn analyze(source: &Program) -> syn::Result<Analysis> {
    ensure(
        !source.source.specialized(),
        source,
        "DL-Specialize runs once, on unspecialized strata",
    )?;
    contract::check(source)
}

/// Enumerate the complete domain and annotate (never filter) it with the
/// stock proposal. The proposal and an explicit selection use the same IDs.
pub fn visit_filters(source: &Program, mut visit: impl FnMut(Site, bool)) -> syn::Result<()> {
    let analysis = analyze(source)?;
    for (index, rule) in source.source.rules.iter().enumerate() {
        let variables = views::rule_variables(rule);
        for (clause, item) in rule.body.iter().enumerate() {
            if let BodyItem::Positive { atom } = item
                && views::filters(&views::pattern(atom, &variables))
            {
                visit(Site { rule: index, clause, filter: Filter::Pattern }, true);
            }
        }
        let changes = changing(&analysis, index);
        for (predicate, _, targets) in local_predicates(rule, &variables, !changes.is_empty()) {
            let proposed = default_placement(changes, &targets);
            for clause in targets {
                visit(Site { rule: index, clause, filter: Filter::Predicate(predicate) }, proposed);
            }
        }
    }
    Ok(())
}

/// Discover legal assignments without constructing any view or layout.
pub fn eligible(source: &Program) -> syn::Result<Selection> {
    let mut sites = Selection::new();
    visit_filters(source, |site, _| { sites.insert(site); })?;
    Ok(sites)
}

/// Stock policy: all filtering patterns and the default predicate placements.
pub fn compile(source: &Program) -> syn::Result<Program> {
    materialize(source, None)
}

/// An explicit empty set leaves every filter inline. DL-Reflexive is independent.
pub fn compile_selected(source: &Program, sites: &Selection) -> syn::Result<Program> {
    materialize(source, Some(sites))
}

/// Recover a witness from a recorded result, not merely from its erasure.
/// Equal written predicates can have indistinguishable witnesses. Choose one
/// in source order and require the producer to reproduce the entire record.
pub fn recover_selection(source: &Program, target: &Program) -> syn::Result<Selection> {
    let analysis = analyze(source)?;
    let mut sites = Selection::new();
    for (rule, (before, after)) in source.source.rules.iter().zip(&target.source.rules).enumerate() {
        let positives = after.body.iter().filter_map(|item| match item {
            BodyItem::Positive { atom } => Some(atom),
            _ => None,
        });
        let atoms = before.body.iter().enumerate().filter_map(|(clause, item)| match item {
            BodyItem::Positive { atom } => Some((clause, atom)),
            _ => None,
        });
        // Positive atoms never disappear or change order. A predicate-only
        // read retains ALL columns, even if its base atom has a pattern.
        let recursive = !changing(&analysis, rule).is_empty();
        let mut locals = None;
        let mut reads = Vec::new();
        for ((clause, atom), read) in atoms.zip(positives) {
            let Some(view) = target.source.view(&read.relation) else { continue };
            if views::filters(&view.slots()) {
                sites.insert(Site { rule, clause, filter: Filter::Pattern });
            }
            if view.predicates.is_empty() { continue; }
            let locals = locals.get_or_insert_with(|| {
                local_predicates(before, &views::rule_variables(before), recursive).collect::<Vec<_>>()
            });
            let incident: Vec<_> = locals.iter()
                .filter(|(_, _, targets)| targets.contains(&clause))
                .filter_map(|(position, test, _)| Some((*position, rename_to(atom, &view.args, test)?)))
                .collect();
            // A match must leave room for the entire remaining subsequence.
            // This also forces n copies of the same test in n source slots.
            let start = reads.len();
            let mut end = incident.len();
            for recorded in view.predicates.iter().rev() {
                let positions: Vec<_> = incident[..end].iter()
                    .filter_map(|(position, test)| (test == recorded).then_some(*position))
                    .collect();
                let Some(&last) = positions.last() else {
                    return Err(syn::Error::new_spanned(read, "recorded view predicate has no matching source clause"));
                };
                end = incident[..end].partition_point(|(position, _)| *position < last);
                reads.push((clause, positions));
            }
            reads[start..].reverse();
        }
        if reads.iter().all(|(_, positions)| positions.len() == 1) {
            sites.extend(reads.into_iter().map(|(clause, positions)| Site {
                rule, clause, filter: Filter::Predicate(positions[0]),
            }));
        } else {
            let mut alignment = Alignment {
                rule, before, after,
                removed: before.body.iter().map(|item| recursive && views::reflexive(item)).collect(),
            };
            let remaining = alignment.removed.iter().filter(|&&removed| !removed).count();
            ensure(
                remaining.checked_sub(after.body.len()).is_some_and(|missing|
                    alignment.assign(&reads, 0, missing, &mut sites)),
                after,
                "recorded view predicates do not cover exactly the removed clauses",
            )?;
        }
    }
    ensure(
        materialize_analyzed(source, &analysis, Some(&sites))? == *target,
        target,
        "recovered DL-Specialize assignments do not reproduce the recorded strata",
    )?;
    Ok(sites)
}

// Align the ordered predicates of each recorded read, not subsets of eligible
// edges. Only repeated equal tests have a choice of source positions. Different
// reads may share a position, but the residual must omit their union exactly.
struct Alignment<'a> {
    rule: usize,
    before: &'a Query,
    after: &'a Query,
    removed: Vec<bool>,
}

impl Alignment<'_> {
    fn retains_residual(&self) -> bool {
        let mut available = self.before.body.iter().zip(&self.removed)
            .filter_map(|(item, removed)| (!removed).then_some(item));
        self.after.body.iter().all(|kept| available.any(|item| match kept {
            BodyItem::Positive { .. } => matches!(item, BodyItem::Positive { .. }),
            _ => item == kept,
        }))
    }

    fn assign(&mut self, reads: &[(usize, Vec<usize>)], first: usize, missing: usize, sites: &mut Selection) -> bool {
        if missing > reads.len() { return false; }
        let Some(((clause, positions), rest)) = reads.split_first() else {
            return self.retains_residual();
        };
        // Prefer covering another occurrence before reusing an earlier one.
        for reuse in [false, true] {
            for &position in positions {
                if position < first || self.removed[position] != reuse || (!reuse && missing == 0) {
                    continue;
                }
                self.removed[position] = true;
                let next = if rest.first().is_some_and(|(next, _)| next == clause) { position + 1 } else { 0 };
                if (reuse || positions.len() == 1 || self.retains_residual())
                    && self.assign(rest, next, missing - usize::from(!reuse), sites)
                {
                    sites.insert(Site { rule: self.rule, clause: *clause, filter: Filter::Predicate(position) });
                    return true;
                }
                self.removed[position] = reuse;
            }
        }
        false
    }
}

fn materialize(source: &Program, selection: Option<&Selection>) -> syn::Result<Program> {
    materialize_analyzed(source, &analyze(source)?, selection)
}

fn materialize_analyzed(source: &Program, analysis: &Analysis, selection: Option<&Selection>) -> syn::Result<Program> {
    let mut target = source.clone();
    let mut fresh = Fresh::new(source);
    let mut counters = BTreeMap::new();
    let mut created: Vec<(View, &RelationDecl)> = Vec::new();
    for (index, rule) in target.source.rules.iter_mut().enumerate() {
        let derivation = Derivation::of(rule, changing(analysis, index), index, selection);
        let mut body = cq_syntax::CommaList::new();
        for (clause, item) in rule.body.iter().enumerate() {
            if derivation.removed(clause, item) {
                continue;
            }
            let BodyItem::Positive { atom } = item else {
                body.push(item.clone());
                continue;
            };
            let predicates = derivation.predicates(clause);
            let Some(slots) = derivation.slots(clause, atom, !predicates.is_empty()) else {
                body.push(item.clone());
                continue;
            };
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
    verify(source, &target, analysis, selection)?;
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

/// Verify exactly the requested filter assignments, not just any erasable program.
pub fn check_selected(source: &Program, target: &Program, sites: &Selection) -> syn::Result<()> {
    verify(source, target, &analyze(source)?, Some(sites))
}

/// Check the default policy, including which predicates remain inline.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    verify(source, target, &analyze(source)?, None)
}

fn verify(source: &Program, target: &Program, analysis: &Analysis, selection: Option<&Selection>) -> syn::Result<()> {
    let target_analysis = contract::check(target)?;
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
    let mut assignments = 0;
    let mut specializations = target.source.specializations.iter().peekable();
    for (index, (before, after)) in source.source.rules.iter().zip(&target.source.rules).enumerate() {
        let derivation = Derivation::of(before, changing(analysis, index), index, selection);
        let recorded = specializations.next_if(|entry| entry.rule == index);
        ensure(
            match recorded {
                Some(entry) => derivation.changed(before) && entry.source == *before,
                None => !derivation.changed(before),
            },
            after,
            "a specialization records exactly each rule changed beyond its view reads, with its source",
        )?;
        let mut remaining = after.body.iter();
        for (clause, original) in before.body.iter().enumerate() {
            if derivation.removed(clause, original) {
                continue;
            }
            let item = remaining.next().ok_or_else(|| syn::Error::new_spanned(
                after, "DL-Specialize dropped an uncovered clause",
            ))?;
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
            let predicates = derivation.predicates(clause);
            match derivation.slots(clause, atom, !predicates.is_empty()) {
                None => ensure(read == atom, read, "DL-Specialize changed an inline atom")?,
                Some(slots) => {
                    let view = target.source.view(&read.relation).ok_or_else(||
                        syn::Error::new_spanned(read, "DL-Specialize missing selected view"))?;
                    ensure(
                        symbol_name(&view.base) == symbol_name(&atom.relation)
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
                    assignments += usize::from(views::filters(&slots)) + predicates.len();
                }
            }
        }
        ensure(remaining.next().is_none(), after, "DL-Specialize kept an extra clause")?;
    }
    // Each counted assignment is a distinct selected edge or pattern.
    // Cardinality equality rejects stale or non-covering requests even if
    // the same atom also has valid filters.
    ensure(
        selection.is_none_or(|sites| sites.len() == assignments),
        target,
        "selection names an unknown or ineligible filter occurrence",
    )?;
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
