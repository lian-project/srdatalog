//! Share ordered positive subqueries before stratification. A private IDB
//! projects the union of the bindings needed by its callers. Its equation is
//! positive and mentions only original relations: every original fixed point
//! extends uniquely, even when the new equation belongs to a recursive SCC.
use crate::projection;
use crate::source::{self, BodyItem, Program, Query};
use cq_datalog_support::{Fresh, ensure};
use cq_syntax::{Atom, RelationDecl, rust, symbol_name};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use syn::{Expr, Ident};

fn eligible(source: &Program) -> bool {
    source.observer.is_none() && !source.specialized() && source.invariants.is_empty()
}

struct Variable {
    name: Ident,
    relation: usize,
    column: usize,
    first: usize,
    // A head use is just past the end of the body.
    last: usize,
}

struct Literal {
    relation: usize,
    args: Vec<Option<usize>>,
}

struct Rule {
    body: Vec<Literal>,
    vars: Vec<Variable>,
    head: Vec<usize>,
}

// Resolve against the *original* declarations, even for a new definition.
// Rule-wide numbers are not subquery slots: a variable bound before a range
// can be the last one encountered inside it.
fn positive(source: &Program, positions: &BTreeMap<String, usize>, q: &Query) -> Option<Rule> {
    if q.body.len() < 2 || q.group.is_some() || !q.captures.items.is_empty() {
        return None;
    }
    let mut ids = BTreeMap::new();
    let mut vars = Vec::new();
    let mut body = Vec::with_capacity(q.body.len());
    for (i, item) in q.body.iter().enumerate() {
        let BodyItem::Positive { atom } = item else {
            return None;
        };
        let relation = *positions.get(&symbol_name(&atom.relation))?;
        let mut args = Vec::with_capacity(atom.args.len());
        for (column, term) in atom.args.iter().enumerate() {
            if matches!(rust::unparen(term), Expr::Infer(_)) {
                args.push(None);
                continue;
            }
            let name = rust::variable(term)?;
            let id = *ids.entry(symbol_name(name)).or_insert_with(|| {
                let id = vars.len();
                vars.push(Variable {
                    name: name.clone(),
                    relation,
                    column,
                    first: i,
                    last: i,
                });
                id
            });
            let v = &mut vars[id];
            if (v.relation, v.column) != (relation, column) {
                let a = &source.declarations[v.relation].columns[v.column];
                let b = &source.declarations[relation].columns[column];
                if a.ty != b.ty || a.logical_type_id != b.logical_type_id || a.domain != b.domain {
                    return None;
                }
            }
            v.last = i;
            args.push(Some(id));
        }
        body.push(Literal { relation, args });
    }
    let mut head = Vec::with_capacity(q.head.args.len());
    for term in &q.head.args {
        let id = *ids.get(&symbol_name(projection(term)?))?;
        vars[id].last = body.len();
        head.push(id);
    }
    Some(Rule { body, vars, head })
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Occurrence {
    rule: usize,
    start: usize,
    end: usize,
    live: bool,
}

#[derive(Hash, PartialEq, Eq)]
enum Symbol {
    Relation(usize),
    Argument(Option<usize>),
}

// Intern a trie of suffixes. Extending an interval costs one transition per
// symbol of its new atom, without copying or renormalizing the prefix. A node
// reached at an atom boundary identifies the entire ordered conjunction.
fn index(rules: &[Option<Rule>]) -> Vec<Vec<Occurrence>> {
    let mut transitions = HashMap::new();
    let mut step = |from, symbol| {
        let next = transitions.len() + 1;
        *transitions.entry((from, symbol)).or_insert(next)
    };
    let mut postings: HashMap<usize, Vec<Occurrence>> = HashMap::new();
    for (rule, parsed) in rules.iter().enumerate() {
        let Some(q) = parsed else { continue };
        let mut slots = vec![None; q.vars.len()];
        for start in 0..q.body.len() - 1 {
            slots.fill(None);
            let mut next = 0;
            let mut node = 0;
            let mut before = false;
            let mut last = 0;
            for (i, atom) in q.body.iter().enumerate().skip(start) {
                node = step(node, Symbol::Relation(atom.relation));
                for arg in &atom.args {
                    let slot = arg.map(|id| {
                        *slots[id].get_or_insert_with(|| {
                            before |= q.vars[id].first < start;
                            last = last.max(q.vars[id].last);
                            next += 1;
                            next - 1
                        })
                    });
                    node = step(node, Symbol::Argument(slot));
                }
                if i > start {
                    postings.entry(node).or_default().push(Occurrence {
                        rule,
                        start,
                        end: i + 1,
                        live: before || last > i,
                    });
                }
            }
        }
    }
    let mut groups: Vec<_> = postings
        .into_values()
        .filter(|sites| sites[0].rule != sites.last().unwrap().rule)
        .collect();
    groups.sort_unstable_by_key(|sites| {
        let s = sites[0];
        (s.rule, s.start, s.end)
    });
    groups
}

struct Catalog {
    source: Program,
    positions: BTreeMap<String, usize>,
    rules: Vec<Option<Rule>>,
    groups: Vec<Vec<Occurrence>>,
}

#[derive(Clone, Copy)]
struct Pick {
    group: usize,
    site: Occurrence,
}

/// A persistent prefix of inline/materialize decisions, not a product of plans.
pub struct Factors {
    catalog: Rc<Catalog>,
    next: usize,
    // Disjoint original intervals, indexed by (rule, start).
    picked: Rc<BTreeMap<(usize, usize), Pick>>,
}

impl Factors {
    pub fn discover(source: Program) -> syn::Result<Self> {
        let positions = source::contract::check(&source)?.positions;
        let rules = if eligible(&source) {
            source
                .rules
                .iter()
                .map(|q| positive(&source, &positions, q))
                .collect()
        } else {
            Vec::new()
        };
        let groups = index(&rules);
        Ok(Self {
            catalog: Rc::new(Catalog {
                source,
                positions,
                rules,
                groups,
            }),
            next: 0,
            picked: Rc::new(BTreeMap::new()),
        }
        .advance())
    }

    pub fn source(&self) -> &Program {
        &self.catalog.source
    }

    // Previously selected intervals are disjoint. Only the predecessor
    // of the exclusive end can overlap. Do not discard overlaps *within*
    // this group: a caller may prefer its second occurrence to its first.
    fn available(&self) -> impl Iterator<Item = Occurrence> + '_ {
        self.catalog.groups[self.next].iter().copied().filter(|s| {
            let conflict = self.picked.range(..(s.rule, s.end)).next_back();
            !conflict.is_some_and(|(_, p)| p.site.rule == s.rule && p.site.end > s.start)
        })
    }

    fn advance(mut self) -> Self {
        while self.next < self.catalog.groups.len() {
            // Ordinary IDBs cannot represent zero-column propositions.
            let mut first = None;
            let mut live = false;
            let viable = self.available().any(|s| {
                live |= s.live;
                *first.get_or_insert(s.rule) != s.rule && live
            });
            if viable {
                break;
            }
            self.next += 1;
        }
        self
    }

    /// The first available occurrence; indices and half-open ranges are zero based.
    pub fn site(&self) -> Option<String> {
        self.catalog.groups.get(self.next)?;
        self.available().next().map(|s| self.label(s))
    }

    fn label(&self, s: Occurrence) -> String {
        let label = self.source().labels[s.rule]
            .as_ref()
            .map(symbol_name)
            .unwrap_or_else(|| s.rule.to_string());
        format!("{label}@{}..{}", s.start, s.end)
    }

    /// All legal caller sets, without constructing their powerset.
    pub fn choices(self) -> FactorDomain {
        FactorDomain(Rc::new(self), Branch::Root)
    }

    pub fn choose(&self, materialize: bool) -> syn::Result<Self> {
        ensure(
            self.next < self.catalog.groups.len(),
            &self.source().name,
            "factor selection already complete",
        )?;
        Ok(if materialize {
            self.select(greedy(&self.available().collect::<Vec<_>>()))
        } else {
            self.select([])
        })
    }

    fn select(&self, sites: impl IntoIterator<Item = Occurrence>) -> Self {
        let mut picked = Rc::clone(&self.picked);
        for site in sites {
            let pick = Pick {
                group: self.next,
                site,
            };
            Rc::make_mut(&mut picked).insert((site.rule, site.start), pick);
        }
        Self {
            catalog: Rc::clone(&self.catalog),
            next: self.next + 1,
            picked,
        }
        .advance()
    }

    /// Build the proposed extension. Pass the result to `validate` before use.
    pub fn propose(&self) -> syn::Result<Program> {
        ensure(
            self.next == self.catalog.groups.len(),
            &self.source().name,
            "incomplete factor selection",
        )?;
        let source = self.source();
        if self.picked.is_empty() {
            return Ok(source.clone());
        }
        let mut groups: BTreeMap<usize, Vec<Occurrence>> = BTreeMap::new();
        for pick in self.picked.values() {
            groups.entry(pick.group).or_default().push(pick.site);
        }
        let mut target = source.clone();
        let mut fresh = Fresh::new(source);
        let mut calls: BTreeMap<usize, Vec<(Occurrence, Atom)>> = BTreeMap::new();
        for sites in groups.into_values() {
            let name = fresh.id("factor");
            let mut live = BTreeSet::new();
            let mut bindings = Vec::with_capacity(sites.len());
            for s in &sites {
                let q = self.catalog.rules[s.rule].as_ref().unwrap();
                let mut seen = BTreeSet::new();
                let mut slots = Vec::new();
                for atom in &q.body[s.start..s.end] {
                    for (column, arg) in atom.args.iter().enumerate() {
                        let Some(id) = *arg else { continue };
                        if seen.insert(id) {
                            let v = &q.vars[id];
                            if v.first < s.start || v.last >= s.end {
                                live.insert(slots.len());
                            }
                            // The column contract comes from the first binding
                            // *inside* the factor, not from an earlier caller atom.
                            slots.push((&v.name, (atom.relation, column)));
                        }
                    }
                }
                bindings.push(slots);
            }
            let first = sites[0];
            let body = source.rules[first.rule]
                .body
                .iter()
                .take(first.end)
                .skip(first.start);
            let head = read(&name, live.iter().map(|&i| bindings[0][i].0));
            let columns = live.iter().map(|&i| bindings[0][i].1);
            target.declarations.push(schema(source, &name, columns));
            target.rules.push(syn::parse_quote!(#head :- #(#body),*;));
            target.labels.push(None);
            target
                .models
                .insert(symbol_name(&name), syn::parse_quote!(set));
            for (site, vars) in sites.into_iter().zip(bindings) {
                let atom = read(&name, live.iter().map(|&i| vars[i].0));
                calls.entry(site.rule).or_default().push((site, atom));
            }
        }
        for (rule, mut replacements) in calls {
            replacements.sort_unstable_by_key(|(site, _)| site.start);
            let body = &mut target.rules[rule].body;
            let mut original = std::mem::take(body).into_iter();
            let mut cursor = 0;
            for (site, atom) in replacements {
                body.extend(original.by_ref().take(site.start - cursor));
                original.nth(site.end - site.start - 1);
                body.push(BodyItem::Positive { atom });
                cursor = site.end;
            }
            body.extend(original);
        }
        Ok(target)
    }

    /// Check expansion independently, then compare the recovered calls
    /// with the selected intervals. Equivalence alone does not check replay.
    pub fn validate(&self, target: &Program) -> syn::Result<()> {
        ensure(
            self.next == self.catalog.groups.len(),
            &self.source().name,
            "incomplete factor selection",
        )?;
        if self.picked.is_empty() {
            return ensure(
                target == self.source(),
                target,
                "inline choice changed the source",
            );
        }
        check_changed(
            self.source(),
            target,
            &self.catalog.positions,
            Some(&self.picked),
        )
    }
}

impl Occurrence {
    fn precedes(self, other: Self) -> bool {
        self.rule < other.rule || (self.rule == other.rule && self.end <= other.start)
    }
}

// The short label denotes exactly one set, not a second path to that set.
// If leftmost selection hides every live use, reserve the first live one.
fn greedy(sites: &[Occurrence]) -> Vec<Occurrence> {
    let mut result = Vec::new();
    let mut fill = |required: Option<Occurrence>| {
        result.clear();
        for &s in sites {
            if required.is_some_and(|r| s != r && !s.precedes(r) && !r.precedes(s)) {
                continue;
            }
            if result
                .last()
                .is_none_or(|prev: &Occurrence| prev.precedes(s))
            {
                result.push(s);
            }
        }
        result.iter().any(|s| s.live)
    };
    if !fill(None) {
        fill(sites.iter().copied().find(|s| s.live));
    }
    result
}

struct Group {
    sites: Vec<Occurrence>,
    default: Vec<Occurrence>,
    last_live: Occurrence,
}

// Siblings share the preceding calls; no source or selection map is
// cloned while spelling a label.
struct Calls {
    site: Occurrence,
    previous: Option<Rc<Calls>>,
    live: bool,
    multiple: bool,
}

impl Calls {
    fn reverse(&self) -> impl Iterator<Item = Occurrence> + '_ {
        std::iter::successors(Some(self), |call| call.previous.as_deref()).map(|c| c.site)
    }
}

enum Branch {
    Root,
    Inline,
    Default,
    Subsets,
    More(Rc<Group>, Rc<Calls>),
    End(Rc<Calls>),
}

/// Cursor for a single factor decision. Complete descriptions use
/// increasing source intervals, so permutations never duplicate a plan.
pub struct FactorDomain(Rc<Factors>, Branch);

impl FactorDomain {
    pub fn expand(self) -> std::ops::ControlFlow<Factors, Vec<(String, Self)>> {
        use std::ops::ControlFlow::{Break, Continue};
        let Self(space, branch) = self;
        let child = |label: &str, branch| (label.to_owned(), Self(Rc::clone(&space), branch));
        let (group, previous) = match branch {
            Branch::Root => {
                if space.next == space.catalog.groups.len() {
                    return Continue(Vec::new());
                }
                let mut children = vec![
                    child("inline", Branch::Inline),
                    child("materialize", Branch::Default),
                ];
                if space.available().nth(2).is_some() {
                    children.push(child("materialize(", Branch::Subsets));
                }
                return Continue(children);
            }
            Branch::Inline => return Break(space.select([])),
            Branch::Default => return Break(space.choose(true).expect("active factor")),
            Branch::End(calls) => return Break(space.select(calls.reverse())),
            Branch::Subsets => {
                let sites: Vec<_> = space.available().collect();
                let last_live = *sites.iter().rfind(|s| s.live).expect("active factor");
                let default = greedy(&sites);
                (
                    Rc::new(Group {
                        sites,
                        default,
                        last_live,
                    }),
                    None,
                )
            }
            Branch::More(group, calls) => (group, Some(calls)),
        };
        let mut children = Vec::new();
        if let Some(calls) = &previous {
            if calls.multiple
                && calls.live
                && !calls.reverse().eq(group.default.iter().rev().copied())
            {
                children.push(child(")", Branch::End(Rc::clone(calls))));
            }
        }
        let last_rule = group.sites.last().unwrap().rule;
        for &site in &group.sites {
            if previous.as_ref().is_some_and(|p| !p.site.precedes(site)) {
                continue;
            }
            let multiple = previous
                .as_ref()
                .is_some_and(|p| p.multiple || p.site.rule != site.rule);
            let live = site.live || previous.as_ref().is_some_and(|p| p.live);
            // An extension must still be able to supply each missing
            // property. Equal-length intervals are ordered by both ends.
            if (!multiple && site.rule == last_rule) || (!live && !site.precedes(group.last_live)) {
                continue;
            }
            let calls = Rc::new(Calls {
                site,
                previous: previous.clone(),
                live,
                multiple,
            });
            let mut label = space.label(site);
            if previous.is_some() {
                label.insert(0, ',');
            }
            children.push((
                label,
                Self(Rc::clone(&space), Branch::More(Rc::clone(&group), calls)),
            ));
        }
        Continue(children)
    }
}

fn read<'a>(name: &Ident, args: impl Iterator<Item = &'a Ident>) -> Atom {
    syn::parse_quote!(#name(#(#args),*))
}

fn schema(
    source: &Program,
    name: &Ident,
    columns: impl Iterator<Item = (usize, usize)>,
) -> RelationDecl {
    let mut decl: RelationDecl = syn::parse_quote!(relation #name(););
    decl.columns = columns
        .enumerate()
        .map(|(i, (relation, column))| {
            let mut col = source.declarations[relation].columns[column].clone();
            col.name = quote::format_ident!("c{i}");
            col
        })
        .collect();
    decl
}

struct Definition {
    rule: Rule,
    needed: Vec<bool>,
    callers: BTreeSet<usize>,
}

impl Definition {
    // Recover an alpha-bijection separately at every call, never identifying
    // two distinct formals, even if both are existential. Unprojected names
    // must be local to this expansion; projected ones must be the caller's
    // actual variables, not fresh names that happen to have the same type.
    fn expands(&mut self, call: &Atom, old: &Rule, start: usize, caller: usize) -> bool {
        let def = &self.rule;
        let end = start + def.body.len();
        let Some(original) = old.body.get(start..end) else {
            return false;
        };
        let mut actuals = vec![None; def.vars.len()];
        let mut seen = BTreeSet::new();
        for (formal, actual) in def.body.iter().zip(original) {
            if formal.relation != actual.relation {
                return false;
            }
            for (&x, &y) in formal.args.iter().zip(&actual.args) {
                match (x, y) {
                    (None, None) => {}
                    (Some(x), Some(y)) => match actuals[x] {
                        Some(id) if id == y => {}
                        None if seen.insert(y) => actuals[x] = Some(y),
                        _ => return false,
                    },
                    _ => return false,
                }
            }
        }
        for (id, actual) in actuals.into_iter().enumerate() {
            let v = &old.vars[actual.unwrap()];
            let live = v.first < start || v.last >= end;
            match def.head.binary_search(&id) {
                Ok(slot) => {
                    let Some(arg) = rust::variable(&call.args[slot]) else {
                        return false;
                    };
                    if symbol_name(arg) != symbol_name(&v.name) {
                        return false;
                    }
                    self.needed[slot] |= live;
                }
                Err(_) if live => return false,
                Err(_) => {}
            }
        }
        self.callers.insert(caller);
        true
    }
}

/// Formal rule DL-Factor: erase calls in order (ViewExtension.checked_body).
/// Check a proposed extension independently of discovery,
/// interval selection, or assumptions about the profitability of a join.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    let analysis = source::contract::check(source)?;
    if source == target {
        return Ok(());
    }
    check_changed(source, target, &analysis.positions, None)
}

fn check_changed(
    source: &Program,
    target: &Program,
    positions: &BTreeMap<String, usize>,
    selected: Option<&BTreeMap<(usize, usize), Pick>>,
) -> syn::Result<()> {
    source::contract::check(target)?;
    let nr = source.rules.len();
    let nd = source.declarations.len();
    ensure(
        eligible(source)
            && eligible(target)
            && target.name == source.name
            && target.outputs == source.outputs
            && target.evidence == source.evidence
            && target.declared_evidence == source.declared_evidence
            && target.declarations.starts_with(&source.declarations)
            && target.rules.len() > nr
            && target.rules.len() - nr == target.declarations.len() - nd
            && target.labels.starts_with(&source.labels)
            && target.labels[nr..].iter().all(Option::is_none)
            && source
                .models
                .iter()
                .all(|(name, model)| target.models.get(name) == Some(model)),
        target,
        "expected only private factors and their calls in unobserved source",
    )?;
    let mut fresh = Fresh::new(source);
    let mut definitions = BTreeMap::new();
    for (decl, helper) in target.declarations[nd..].iter().zip(&target.rules[nr..]) {
        let rule = positive(source, positions, helper).ok_or_else(|| {
            syn::Error::new_spanned(
                helper,
                "expected a positive definition over original relations",
            )
        })?;
        let columns = rule.head.iter().map(|&id| {
            let v = &rule.vars[id];
            (v.relation, v.column)
        });
        ensure(
            fresh.reserve(&decl.name)
                && helper.head.relation == decl.name
                && !rule.head.is_empty()
                && rule.head.windows(2).all(|pair| pair[0] < pair[1])
                && helper
                    .head
                    .args
                    .iter()
                    .all(|arg| rust::variable(arg).is_some())
                && *decl == schema(source, &decl.name, columns),
            helper,
            "invalid private factor definition, schema or projection",
        )?;
        definitions.insert(
            symbol_name(&decl.name),
            Definition {
                needed: vec![false; rule.head.len()],
                rule,
                callers: BTreeSet::new(),
            },
        );
    }
    // In addition to semantic equivalence, a planned result must use
    // exactly the selected intervals and one private relation per group.
    let mut groups = BTreeMap::new();
    let mut calls = 0;
    for (caller, (old, new)) in source.rules.iter().zip(&target.rules).enumerate() {
        if old == new {
            continue;
        }
        let parsed = positive(source, positions, old).ok_or_else(|| {
            syn::Error::new_spanned(old, "only positive variable rules can call a factor")
        })?;
        ensure(
            old.head == new.head && old.group == new.group && old.captures == new.captures,
            new,
            "factor changed the consumer head or scope",
        )?;
        let mut cursor = 0;
        let mut replaced = false;
        for item in &new.body {
            if let BodyItem::Positive { atom } = item {
                if let Some(def) = definitions.get_mut(&symbol_name(&atom.relation)) {
                    ensure(
                        def.expands(atom, &parsed, cursor, caller),
                        atom,
                        "expanding factor did not restore the original conjunction and bindings",
                    )?;
                    if let Some(picks) = selected {
                        let pick = picks.get(&(caller, cursor)).ok_or_else(|| {
                            syn::Error::new_spanned(atom, "unselected factor call")
                        })?;
                        ensure(
                            pick.site.end == cursor + def.rule.body.len()
                                && *groups.entry(pick.group).or_insert(&atom.relation)
                                    == &atom.relation,
                            atom,
                            "factor call does not match selected group",
                        )?;
                        calls += 1;
                    }
                    cursor += def.rule.body.len();
                    replaced = true;
                    continue;
                }
            }
            ensure(
                cursor < old.body.len() && old.body[cursor] == *item,
                item,
                "factor changed an unrelated clause",
            )?;
            cursor += 1;
        }
        ensure(
            replaced && cursor == old.body.len(),
            new,
            "factor did not reconstruct the original rule",
        )?;
    }
    if let Some(picks) = selected {
        ensure(
            calls == picks.len() && groups.len() == definitions.len(),
            target,
            "missing selected factor calls or definitions",
        )?;
    }
    for def in definitions.values() {
        ensure(
            def.callers.len() >= 2 && def.needed.iter().all(|&live| live),
            target,
            "a factor must project exactly the live union of at least two rules",
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_union_preserves_external_join_and_local_repetition() {
        let source: Program = syn::parse_quote! {
            struct Paths;
            relation P(a: u32) = (p);
            relation E(a: u32, b: u32, c: u32) = (e);
            relation F(a: u32, b: u32, c: u32) = (f);
            relation Q(a: u32) = (q);
            relation A(a: u32);
            relation B(a: u32);
            output A, B;
            Step: A(t) :- P(x), E(x, y, _), F(y, y, z), Q(t);
            B(v) :- E(u, w, _), F(w, w, v);
        };
        let factors = Factors::discover(source).unwrap();
        assert_eq!(factors.site().as_deref(), Some("Step@1..3"));
        let selected = factors.choose(true).unwrap();
        let target = selected.propose().unwrap();
        selected.validate(&target).unwrap();
        let name = &target.declarations.last().unwrap().name;
        let helper: Query = syn::parse_quote!(#name(x, z) :- E(x, y, _), F(y, y, z););
        assert_eq!(target.rules.last(), Some(&helper));

        let mut bad = target.clone();
        bad.rules[0] = syn::parse_quote!(A(t) :- P(x), #name(u, z), Q(t););
        assert!(check(factors.source(), &bad).is_err());
        *bad.rules.last_mut().unwrap() = syn::parse_quote!(#name(x, z) :- E(x, y, _), F(y, w, z););
        bad.rules[0] = target.rules[0].clone();
        assert!(check(factors.source(), &bad).is_err());
        *bad.rules.last_mut().unwrap() = syn::parse_quote!(#name(x, z) :- E(x, y, y), F(y, y, z););
        assert!(check(factors.source(), &bad).is_err());
    }

    #[test]
    fn overlapping_calls_can_skip_the_leftmost_match_but_not_drop_live_columns() {
        let source: Program = syn::parse_quote! {
            struct Paths;
            relation E(x:u32) = (e);
            relation F(x:u32) = (f);
            relation A(x:u32);
            relation B(x:u32);
            output A, B;
            Left: A(z) :- E(x), E(y), E(z);
            Right: B(w) :- E(a), E(b), F(w);
        };
        // Only the second occurrence in Left has a live variable. Greedy
        // selection must reserve that occurrence rather than lose the site.
        let space = Factors::discover(source).unwrap();
        assert_eq!(space.site().as_deref(), Some("Left@0..2"));
        let selected = space.choose(true).unwrap();
        let target = selected.propose().unwrap();
        selected.validate(&target).unwrap();
        let name = &target.declarations.last().unwrap().name;
        let expected: Query = syn::parse_quote!(A(z) :- E(x), #name(z););
        assert_eq!(target.rules[0], expected);
        assert_eq!(target.declarations.last().unwrap().columns.len(), 1);
    }

    #[test]
    fn subset_domain_skips_permutations_aliases_overlaps_and_single_rule_sets() {
        use std::ops::ControlFlow;
        let source: Program = syn::parse_quote! {
            struct Paths;
            relation E(x:u32) = (e);
            relation A(x:u32);
            relation B(x:u32);
            output A, B;
            P: A(z) :- E(x), E(y), E(z);
            Q: B(b) :- E(a), E(b);
        };
        let space = Factors::discover(source).unwrap();
        let default = space.choose(true).unwrap();
        let mut stack = vec![(String::new(), space.choices())];
        let mut choices = BTreeMap::new();
        while let Some((prefix, node)) = stack.pop() {
            match node.expand() {
                ControlFlow::Continue(children) => {
                    stack.extend(
                        children
                            .into_iter()
                            .map(|(s, child)| (format!("{prefix}{s}"), child)),
                    );
                }
                ControlFlow::Break(selection) => {
                    let target = selection.propose().unwrap();
                    selection.validate(&target).unwrap();
                    assert!(choices.insert(prefix, target).is_none());
                }
            }
        }
        assert_eq!(choices.len(), 3);
        assert_eq!(choices["inline"], *default.source());
        assert_eq!(choices["materialize"], default.propose().unwrap());
        let second = &choices["materialize(P@1..3,Q@0..2)"];
        check(default.source(), second).unwrap();
        assert!(default.validate(second).is_err());
    }

    #[test]
    fn disjoint_choices_must_preserve_the_bridge() {
        let source: Program = syn::parse_quote! {
            struct Paths;
            relation E(a: u32, b: u32) = (e);
            relation F(a: u32, b: u32) = (f);
            relation G(a: u32, b: u32) = (g);
            relation H(a: u32, b: u32) = (h);
            relation A(a: u32, b: u32);
            relation B(a: u32, b: u32);
            output A, B;
            A(x, w) :- E(x, y), F(y, z), G(z, t), H(t, w);
            B(a, e) :- E(a, b), F(b, c), G(c, d), H(d, e);
        };
        let factors = Factors::discover(source).unwrap().choose(true).unwrap();
        assert_eq!(factors.site().as_deref(), Some("0@2..4"));
        let selected = factors.choose(true).unwrap();
        let mut target = selected.propose().unwrap();
        selected.validate(&target).unwrap();
        let left = &target.rules[2].head.relation;
        let right = &target.rules[3].head.relation;
        let expected: Query = syn::parse_quote!(A(x, w) :- #left(x, z), #right(z, w););
        assert_eq!(target.rules[0], expected);
        let broken: Query = syn::parse_quote!(A(x, w) :- #left(x, z), #right(t, w););
        target.rules[0] = broken;
        assert!(check(factors.source(), &target).is_err());
    }
}
