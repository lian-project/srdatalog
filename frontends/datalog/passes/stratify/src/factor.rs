//! Share positive subqueries before stratification. A private IDB
//! projects the union of the bindings needed by its callers. Its equation is
//! positive and mentions only original relations: every original fixed point
//! extends uniquely, even when the new equation belongs to a recursive SCC.
use crate::projection;
use crate::source::{self, BodyItem, Program, Query};
use cq_datalog_support::{Fresh, ensure, live_columns};
use cq_syntax::{Atom, RelationDecl, rust, symbol_name};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use syn::{Expr, Ident};

fn eligible(source: &Program) -> bool {
    source.observer.is_none() && !source.specialized() && source.invariants.is_empty()
}

struct Variable {
    name: Ident,
    relation: usize,
    column: usize,
    // Count occurrences, not distinct clauses: one read can repeat a key.
    uses: usize,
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
    for item in &q.body {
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
                    uses: 0,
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
            v.uses += 1;
            args.push(Some(id));
        }
        body.push(Literal { relation, args });
    }
    let mut head = Vec::with_capacity(q.head.args.len());
    for term in &q.head.args {
        let id = *ids.get(&symbol_name(projection(term)?))?;
        vars[id].uses += 1;
        head.push(id);
    }
    Some(Rule { body, vars, head })
}

#[derive(Clone, PartialEq, Eq)]
struct Occurrence {
    rule: usize,
    start: usize,
    end: usize,
    // The common interval case needs no allocation.
    sparse: Option<Rc<[usize]>>,
    // Source order identifies a site; helper order identifies the local
    // renaming. Only a nonidentity permutation needs a second witness.
    order: Option<Rc<[usize]>>,
    live: bool,
}

impl Occurrence {
    fn positions<'a>(&self, explicit: Option<&'a [usize]>) -> impl Iterator<Item = usize> + 'a {
        let end = if explicit.is_some() {
            self.start
        } else {
            self.end
        };
        (self.start..end).chain(explicit.into_iter().flatten().copied())
    }

    fn indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.positions(self.sparse.as_deref())
    }

    fn expansion(&self) -> impl Iterator<Item = usize> + '_ {
        self.positions(self.order.as_deref().or(self.sparse.as_deref()))
    }

    // Random access in the same helper order as expansion().
    fn at(&self, atom: usize) -> usize {
        match self.order.as_ref().or(self.sparse.as_ref()) {
            Some(order) => order[atom],
            None => self.start + atom,
        }
    }

    fn overlaps(&self, other: &Self) -> bool {
        if self.rule != other.rule || self.end <= other.start || other.end <= self.start {
            return false;
        }
        match (&self.sparse, &other.sparse) {
            (None, None) => true,
            (Some(xs), _) => other.indices().any(|i| xs.binary_search(&i).is_ok()),
            (_, Some(_)) => other.overlaps(self),
        }
    }
}

// All callers have the same alpha-normalized template. Its first binding
// positions and occurrence counts are shared, not its rule-local IDs.
struct Slot {
    atom: usize,
    column: usize,
    uses: usize,
}

impl Slot {
    fn binding<'a>(&self, rule: &'a Rule, site: &Occurrence) -> &'a Variable {
        let id = rule.body[site.at(self.atom)].args[self.column].unwrap();
        &rule.vars[id]
    }
}

fn template(rule: &Rule, site: &Occurrence) -> Vec<Slot> {
    let mut slots = Vec::new();
    let mut indices = vec![usize::MAX; rule.vars.len()];
    for (atom, i) in site.expansion().enumerate() {
        for (column, &arg) in rule.body[i].args.iter().enumerate() {
            let Some(id) = arg else { continue };
            if indices[id] == usize::MAX {
                indices[id] = slots.len();
                slots.push(Slot { atom, column, uses: 0 });
            }
            slots[indices[id]].uses += 1;
        }
    }
    slots
}

/// Scope of join discovery, independent of the limit on complete plans.
#[derive(Clone, Copy, Default)]
pub enum Discovery {
    #[default]
    Intervals,
    Subsets {
        max_atoms: usize,
        limit: usize,
    },
    /// Match up to atom permutation. The limit counts orders within
    /// equal-relation blocks, not just subsets.
    Unordered {
        max_atoms: usize,
        limit: usize,
    },
}

/// Which disjoint calls can justify a shared definition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sharing {
    AcrossRules,
    AcrossOccurrences,
}

#[derive(Hash, PartialEq, Eq)]
enum Symbol {
    Relation(usize),
    Argument(Option<usize>),
}

// Check the subset count before allocating postings. In unordered mode
// this is a lower bound; charge each block permutation as it is visited.
// The previous binomial always fits usize (or is n).
fn budget(rules: &[Option<Rule>], max_atoms: usize, mut remaining: usize) -> bool {
    for q in rules.iter().flatten() {
        let n = q.body.len();
        let mut count = n as u128;
        for k in 2..=max_atoms.min(n) {
            count = count * (n - k + 1) as u128 / k as u128;
            if count > remaining as u128 {
                return false;
            }
            remaining -= count as usize;
        }
    }
    true
}

// Each relation block starts in source order. Advance its lexicographic
// permutation, carrying into the preceding block on wraparound.
fn advance_order(order: &mut [usize], q: &Rule) -> bool {
    let mut end = order.len();
    while end > 1 {
        let relation = q.body[order[end - 1]].relation;
        let mut i = end - 1;
        while i > 0 && q.body[order[i - 1]].relation == relation {
            if order[i - 1] < order[i] {
                let j = (i..end).rev().find(|&j| order[j] > order[i - 1]).unwrap();
                order.swap(i - 1, j);
                order[i..end].reverse();
                return true;
            }
            i -= 1;
        }
        order[i..end].reverse();
        end = i;
    }
    false
}

// Intern all relation-sorted orders with the same first-use numbering
// as the ordered trie. Isomorphic subsets have exactly the same set of
// terminal IDs. Taking its minimum chooses one witness even for symmetric
// self-joins. IDs are allocated by traversal, never by hash iteration.
struct Orders {
    order: Vec<usize>,
    best: Vec<usize>,
    slots: Vec<usize>,
}

impl Orders {
    fn canonical(
        &mut self,
        q: &Rule,
        path: &[usize],
        remaining: &mut usize,
        mut step: impl FnMut(usize, Symbol) -> usize,
    ) -> Option<(usize, Option<Rc<[usize]>>)> {
        self.order.clear();
        self.order.extend_from_slice(path);
        self.order
            .sort_unstable_by_key(|&i| (q.body[i].relation, i));
        let mut best = usize::MAX;
        loop {
            *remaining = remaining.checked_sub(1)?;
            let mut node = 0;
            let mut next = 0;
            for &i in &self.order {
                let atom = &q.body[i];
                node = step(node, Symbol::Relation(atom.relation));
                for arg in &atom.args {
                    let slot = arg.map(|id| {
                        if self.slots[id] == usize::MAX {
                            self.slots[id] = next;
                            next += 1;
                        }
                        self.slots[id]
                    });
                    node = step(node, Symbol::Argument(slot));
                }
            }
            if node < best {
                best = node;
                self.best.clone_from(&self.order);
            }
            for &i in path {
                for &id in q.body[i].args.iter().flatten() {
                    self.slots[id] = usize::MAX;
                }
            }
            if !advance_order(&mut self.order, q) {
                return Some((
                    best,
                    (self.best != path).then(|| Rc::from(self.best.as_slice())),
                ));
            }
        }
    }
}

// Intern ordered, alpha-normalized prefixes. Traverse only interval
// extensions by default. Subset discovery also visits later siblings;
// undo just the bindings introduced by the atom being popped.
fn index(
    rules: &[Option<Rule>],
    discovery: Discovery,
    sharing: Sharing,
) -> Option<Vec<Vec<Occurrence>>> {
    let mut remaining = match discovery {
        Discovery::Unordered { limit, .. } => Some(limit),
        _ => None,
    };
    let mut transitions = HashMap::new();
    let mut step = |from, symbol| {
        let next = transitions.len() + 1;
        *transitions.entry((from, symbol)).or_insert(next)
    };
    let mut postings: HashMap<usize, Vec<Occurrence>> = HashMap::new();
    for (rule, parsed) in rules.iter().enumerate() {
        let Some(q) = parsed else { continue };
        let n = q.body.len();
        let width = match discovery {
            Discovery::Intervals => n,
            Discovery::Subsets { max_atoms, .. } | Discovery::Unordered { max_atoms, .. } => {
                max_atoms.min(n)
            }
        };
        let mut orders = remaining.map(|_| Orders {
            order: Vec::with_capacity(width),
            best: Vec::with_capacity(width),
            slots: vec![usize::MAX; q.vars.len()],
        });
        let mut slots = vec![0; q.vars.len()];
        let mut inside = vec![0; q.vars.len()];
        let mut path = Vec::with_capacity(width);
        let mut nodes = vec![0];
        // LiveCounts.push_many/pop_many: first and last use are separate
        // events even when they coincide. Head uses are never pushed.
        let (mut next, mut live) = (0usize, 0usize);
        let mut i = 0;
        loop {
            if i < n && path.len() < width {
                let atom = &q.body[i];
                let mut node = if orders.is_none() {
                    step(*nodes.last().unwrap(), Symbol::Relation(atom.relation))
                } else {
                    0
                };
                for arg in &atom.args {
                    let slot = arg.map(|id| {
                        if inside[id] == 0 {
                            slots[id] = next;
                            next += 1;
                            live += 1;
                        }
                        inside[id] += 1;
                        if inside[id] == q.vars[id].uses {
                            live -= 1;
                        }
                        slots[id]
                    });
                    if orders.is_none() {
                        node = step(node, Symbol::Argument(slot));
                    }
                }
                nodes.push(node);
                path.push(i);
                if path.len() >= 2 {
                    let start = path[0];
                    let (node, order) = match (&mut orders, &mut remaining) {
                        (Some(orders), Some(limit)) => {
                            orders.canonical(q, &path, limit, &mut step)?
                        }
                        _ => (node, None),
                    };
                    postings.entry(node).or_default().push(Occurrence {
                        rule,
                        start,
                        end: i + 1,
                        sparse: (path.len() != i + 1 - start).then(|| Rc::from(path.as_slice())),
                        order,
                        live: live != 0,
                    });
                }
                i += 1;
            } else {
                let Some(last) = path.pop() else { break };
                nodes.pop();
                for &id in q.body[last].args.iter().rev().flatten() {
                    if inside[id] == q.vars[id].uses {
                        live += 1;
                    }
                    inside[id] -= 1;
                    if inside[id] == 0 {
                        next -= 1;
                        live -= 1;
                    }
                }
                i = if path.is_empty() || !matches!(discovery, Discovery::Intervals) {
                    last + 1
                } else {
                    n
                };
            }
        }
    }
    let mut groups: Vec<_> = postings
        .into_values()
        .filter(|sites| match sharing {
            Sharing::AcrossRules => sites[0].rule != sites.last().unwrap().rule,
            Sharing::AcrossOccurrences => sites.len() >= 2,
        })
        .collect();
    // Postings are visited in (rule, lexicographic path) order.
    groups.sort_unstable_by(|a, b| {
        let (a, b) = (&a[0], &b[0]);
        (a.rule, a.start).cmp(&(b.rule, b.start)).then_with(|| {
            if a.sparse.is_none() && b.sparse.is_none() {
                a.end.cmp(&b.end)
            } else {
                a.indices().cmp(b.indices())
            }
        })
    });
    Some(groups)
}

struct Catalog {
    source: Program,
    positions: BTreeMap<String, usize>,
    rules: Vec<Option<Rule>>,
    groups: Vec<Vec<Occurrence>>,
    sharing: Sharing,
}

#[derive(Clone)]
struct Pick {
    group: usize,
    site: Occurrence,
}

/// A persistent prefix of inline/materialize decisions, not a product of plans.
pub struct Factors {
    catalog: Rc<Catalog>,
    next: usize,
    // Disjoint sets of original reads, indexed by (rule, first read).
    picked: Rc<BTreeMap<(usize, usize), Pick>>,
}

impl Factors {
    pub fn discover(source: Program) -> syn::Result<Self> {
        Self::discover_with(source, Discovery::Intervals)
    }

    pub fn discover_with(source: Program, discovery: Discovery) -> syn::Result<Self> {
        Self::discover_sharing(source, discovery, Sharing::AcrossRules)
    }

    pub fn discover_sharing(
        source: Program,
        discovery: Discovery,
        sharing: Sharing,
    ) -> syn::Result<Self> {
        ensure(
            sharing == Sharing::AcrossRules || !matches!(discovery, Discovery::Intervals),
            &source.name,
            "within-rule sharing requires bounded discovery",
        )?;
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
        if let Discovery::Subsets { max_atoms, limit } | Discovery::Unordered { max_atoms, limit } =
            discovery
        {
            ensure(
                max_atoms >= 2,
                &source.name,
                "factor width must be at least two",
            )?;
            ensure(
                budget(&rules, max_atoms, limit),
                &source.name,
                "factor subset limit exceeded; reduce the width or raise the discovery limit",
            )?;
        }
        let groups = index(&rules, discovery, sharing).ok_or_else(|| {
            syn::Error::new_spanned(
                &source.name,
                "factor order limit exceeded; reduce the width or raise the discovery limit",
            )
        })?;
        Ok(Self {
            catalog: Rc::new(Catalog {
                source,
                positions,
                rules,
                groups,
                sharing,
            }),
            next: 0,
            picked: Rc::new(BTreeMap::new()),
        }
        .advance())
    }

    pub fn source(&self) -> &Program {
        &self.catalog.source
    }

    fn available(&self) -> impl Iterator<Item = &Occurrence> + Clone {
        self.catalog.groups[self.next].iter().filter(|s| {
            !self
                .picked
                .range((s.rule, 0)..(s.rule, s.end))
                .any(|(_, p)| s.overlaps(&p.site))
        })
    }

    fn advance(mut self) -> Self {
        while self.next < self.catalog.groups.len() {
            // Ordinary IDBs cannot represent zero-column propositions.
            let mut first = None;
            let mut live = false;
            let across_rules = self.available().any(|s| {
                live |= s.live;
                *first.get_or_insert(s.rule) != s.rule && live
            });
            if across_rules
                || (live
                    && self.catalog.sharing == Sharing::AcrossOccurrences
                    && shareable(self.available()).is_some())
            {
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

    fn label(&self, s: &Occurrence) -> String {
        let label = self.source().labels[s.rule]
            .as_ref()
            .map(symbol_name)
            .unwrap_or_else(|| s.rule.to_string());
        match &s.sparse {
            None => format!("{label}@{}..{}", s.start, s.end),
            Some(xs) => format!(
                "{label}@{}",
                xs.iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join("+")
            ),
        }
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
            self.select(greedy(&self.available().cloned().collect::<Vec<_>>()))
        } else {
            self.select([])
        })
    }

    fn select(&self, sites: impl IntoIterator<Item = Occurrence>) -> Self {
        let mut picked = Rc::clone(&self.picked);
        for site in sites {
            let key = (site.rule, site.start);
            Rc::make_mut(&mut picked).insert(
                key,
                Pick {
                    group: self.next,
                    site,
                },
            );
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
            groups
                .entry(pick.group)
                .or_default()
                .push(pick.site.clone());
        }
        let mut target = source.clone();
        let mut fresh = Fresh::new(source);
        let mut calls: BTreeMap<usize, Vec<(Occurrence, Atom)>> = BTreeMap::new();
        for sites in groups.into_values() {
            let name = fresh.id("factor");
            let first = &sites[0];
            let rule = |site: &Occurrence| self.catalog.rules[site.rule].as_ref().unwrap();
            let slots = template(rule(first), first);
            // LiveColumns.caller_read: under injective renaming the extra
            // uses are exactly the head and the unselected argument positions.
            let reads = sites.iter().flat_map(|site| {
                let q = rule(site);
                slots.iter().enumerate().filter_map(move |(i, slot)| {
                    (slot.uses < slot.binding(q, site).uses).then_some(i)
                })
            });
            let live = live_columns(slots.len(), reads);
            let call = |site: &Occurrence| {
                let q = rule(site);
                read(&name, live.iter().map(|&i| &slots[i].binding(q, site).name))
            };
            let body = first.expansion().map(|i| &source.rules[first.rule].body[i]);
            let head = call(first);
            // Take the column contract from inside the template, not a
            // variable's possibly earlier occurrence in the enclosing rule.
            let columns = live.iter().map(|&i| {
                let slot = &slots[i];
                (rule(first).body[first.at(slot.atom)].relation, slot.column)
            });
            target.declarations.push(schema(source, &name, columns));
            target.rules.push(syn::parse_quote!(#head :- #(#body),*;));
            target.labels.push(None);
            target
                .models
                .insert(symbol_name(&name), syn::parse_quote!(set));
            for site in sites {
                let atom = call(&site);
                calls.entry(site.rule).or_default().push((site, atom));
            }
        }
        for (rule, replacements) in calls {
            let body = &mut target.rules[rule].body;
            let mut removed = vec![false; body.len()];
            for (site, atom) in replacements {
                body[site.start] = BodyItem::Positive { atom };
                for i in site.indices().skip(1) {
                    removed[i] = true;
                }
            }
            *body = std::mem::take(body)
                .into_iter()
                .zip(removed)
                .filter_map(|(item, removed)| (!removed).then_some(item))
                .collect();
        }
        Ok(target)
    }

    /// Check expansion independently, then compare the recovered calls
    /// with the selected reads. Equivalence alone does not check replay.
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
            None,
        )
    }
}

// A usable family contains a live site with a disjoint partner. The first
// live site alone need not work: it can intersect both ends of a valid pair.
fn shareable<'a>(sites: impl Iterator<Item = &'a Occurrence> + Clone) -> Option<&'a Occurrence> {
    sites
        .clone()
        .find(|s| s.live && sites.clone().any(|t| !s.overlaps(t)))
}

// The short label denotes exactly one set, not a second path to that set.
fn greedy(sites: &[Occurrence]) -> Vec<Occurrence> {
    let mut result = Vec::new();
    let mut fill = |required: Option<&Occurrence>| {
        result.clear();
        for s in sites {
            if required.is_some_and(|r| s != r && s.overlaps(r)) {
                continue;
            }
            if !result
                .iter()
                .rev()
                .take_while(|p: &&Occurrence| p.rule == s.rule)
                .any(|p| p.overlaps(s))
            {
                result.push(s.clone());
            }
        }
        result.len() >= 2 && result.iter().any(|s| s.live)
    };
    if !fill(None) {
        fill(shareable(sites.iter()));
    }
    result
}

struct Group {
    sites: Vec<Occurrence>,
    default: Vec<Occurrence>,
    last_live: usize,
}

// Siblings share the preceding calls; no source or selection map is
// cloned while spelling a label.
struct Calls {
    site: Occurrence,
    index: usize,
    previous: Option<Rc<Calls>>,
    live: bool,
    multiple: bool,
}

impl Calls {
    fn reverse(&self) -> impl Iterator<Item = &Occurrence> {
        std::iter::successors(Some(self), |call| call.previous.as_deref()).map(|c| &c.site)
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
/// increasing source positions, so permutations never duplicate a plan.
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
            Branch::End(calls) => return Break(space.select(calls.reverse().cloned())),
            Branch::Subsets => {
                let sites: Vec<_> = space.available().cloned().collect();
                let last_live = sites.iter().rposition(|s| s.live).expect("active factor");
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
            if calls.multiple && calls.live && !calls.reverse().eq(group.default.iter().rev()) {
                children.push(child(")", Branch::End(Rc::clone(calls))));
            }
        }
        let last_rule = group.sites.last().unwrap().rule;
        let start = previous.as_ref().map_or(0, |p| p.index + 1);
        for (index, site) in group.sites.iter().enumerate().skip(start) {
            if previous.as_ref().is_some_and(|p| {
                p.reverse()
                    .take_while(|s| s.rule == site.rule)
                    .any(|s| s.overlaps(site))
            }) {
                continue;
            }
            let within = space.catalog.sharing == Sharing::AcrossOccurrences;
            let multiple = previous
                .as_ref()
                .is_some_and(|p| within || p.multiple || p.site.rule != site.rule);
            let live = site.live || previous.as_ref().is_some_and(|p| p.live);
            // An extension must still be able to supply each missing
            // property. Disjointness is checked against every earlier call.
            let last = if within {
                index + 1 == group.sites.len()
            } else {
                site.rule == last_rule
            };
            if (!multiple && last) || (!live && index >= group.last_live) {
                continue;
            }
            let calls = Rc::new(Calls {
                index,
                site: site.clone(),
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

pub(crate) fn schema(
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
    calls: usize,
}

// Definition variables are numbered on first use. Bind them in that
// order, so backtracking need only undo the suffix introduced by one read.
// Check a projected argument immediately: waiting for the whole body can
// enumerate factorially many impossible matches of a repeated relation.
struct Renaming {
    actuals: Vec<usize>,
    seen: Vec<bool>,
}

impl Renaming {
    fn new(def: &Rule, old: &Rule) -> Self {
        Self {
            actuals: Vec::with_capacity(def.vars.len()),
            seen: vec![false; old.vars.len()],
        }
    }

    fn rewind(&mut self, saved: usize) {
        for id in self.actuals.drain(saved..) {
            self.seen[id] = false;
        }
    }

    fn extend(&mut self, def: &Rule, old: &Rule, call: &Atom, k: usize, i: usize) -> bool {
        let (formal, actual) = (&def.body[k], &old.body[i]);
        if formal.relation != actual.relation {
            return false;
        }
        for (&x, &y) in formal.args.iter().zip(&actual.args) {
            match (x, y) {
                (None, None) => {}
                (Some(x), Some(y)) => {
                    if let Some(&bound) = self.actuals.get(x) {
                        if bound != y {
                            return false;
                        }
                        continue;
                    }
                    if self.seen[y] {
                        return false;
                    }
                    let v = &old.vars[y];
                    if let Ok(slot) = def.head.binary_search(&x) {
                        let Some(arg) = rust::variable(&call.args[slot]) else {
                            return false;
                        };
                        if symbol_name(arg) != symbol_name(&v.name) {
                            return false;
                        }
                    } else if v.uses != def.vars[x].uses {
                        // No occurrence of a hidden name may escape the call.
                        return false;
                    }
                    self.seen[y] = true;
                    self.actuals.push(y);
                }
                _ => return false,
            }
        }
        true
    }

    fn needed(&self, def: &Rule, old: &Rule) -> Vec<bool> {
        // A projected formal occurs once in the definition head.
        def.head
            .iter()
            .map(|&x| old.vars[self.actuals[x]].uses > def.vars[x].uses - 1)
            .collect()
    }
}

impl Definition {
    fn expansion(
        &self,
        call: &Atom,
        old: &Rule,
        mut positions: impl Iterator<Item = usize>,
    ) -> Option<Vec<bool>> {
        let mut names = Renaming::new(&self.rule, old);
        for k in 0..self.rule.body.len() {
            if !names.extend(&self.rule, old, call, k, positions.next()?) {
                return None;
            }
        }
        positions
            .next()
            .is_none()
            .then(|| names.needed(&self.rule, old))
    }
}

/// Original positions by (consumer rule, rewritten body position).
pub type Positions = BTreeMap<(usize, usize), Vec<usize>>;

// The checker consumes each original position exactly once. A helper is
// anchored at the first unconsumed read; a skipped read remains available
// to the suffix, even when it starts a second, interleaved call.
struct Reconstruction<'a, 'target> {
    old: &'a Query,
    new: &'target Query,
    parsed: &'a Rule,
    caller: usize,
    selected: Option<&'a BTreeMap<(usize, usize), Pick>>,
    definitions: &'a BTreeMap<String, Definition>,
    used: Vec<bool>,
    calls: Vec<(usize, &'target Atom, Vec<bool>)>,
    witnesses: Option<&'a mut Positions>,
}

impl<'target> Reconstruction<'_, 'target> {
    fn restore(&mut self, mut cursor: usize, mut next: usize) -> bool {
        loop {
            while self.used.get(cursor) == Some(&true) {
                cursor += 1;
            }
            if next == self.new.body.len() {
                return cursor == self.used.len();
            }
            let item = &self.new.body[next];
            next += 1;
            if let BodyItem::Positive { atom } = item {
                if let Some(def) = self.definitions.get(&symbol_name(&atom.relation)) {
                    if let Some(picks) = self.selected {
                        // Replay has a position witness. Never enumerate other subsets.
                        let Some(pick) = picks.get(&(self.caller, cursor)) else {
                            return false;
                        };
                        let Some(needed) = def.expansion(atom, self.parsed, pick.site.expansion())
                        else {
                            return false;
                        };
                        for i in pick.site.indices() {
                            if std::mem::replace(&mut self.used[i], true) {
                                return false;
                            }
                        }
                        self.calls.push((cursor, atom, needed));
                    } else {
                        return self.recover(cursor, atom, def, next);
                    }
                    continue;
                }
            }
            if self.old.body.get(cursor) != Some(item) {
                return false;
            }
            cursor += 1;
        }
    }

    // A standalone Source pair has no selection receipt. Recover a witness
    // in helper order, backtracking on ambiguous self-joins. The earliest
    // consumed position must be `start`, not necessarily the first formal.
    // Only helper calls recurse; matching an individual body is iterative.
    fn recover(
        &mut self,
        start: usize,
        atom: &'target Atom,
        def: &Definition,
        tail: usize,
    ) -> bool {
        let pattern = &def.rule.body;
        let n = self.used.len();
        if n - start < pattern.len() {
            return false;
        }
        let Some(anchor) = pattern
            .iter()
            .rposition(|a| a.relation == self.parsed.body[start].relation)
        else {
            return false;
        };
        let mut positions = Vec::with_capacity(pattern.len());
        let mut names = Renaming::new(&def.rule, self.parsed);
        let mut i = start;
        loop {
            let k = positions.len();
            if k == pattern.len() {
                if self.restore(start + 1, tail) {
                    // Record only after the whole suffix succeeded. In
                    // particular, a failed self-join match leaves no entry.
                    if let Some(sites) = &mut self.witnesses {
                        sites.insert(
                            (self.caller, tail - 1),
                            positions.iter().map(|&(i, _)| i).collect(),
                        );
                    }
                    self.calls
                        .push((start, atom, names.needed(&def.rule, self.parsed)));
                    return true;
                }
            } else if i < n && (k != anchor || self.used[start] || i == start) {
                let saved = names.actuals.len();
                if !self.used[i] && names.extend(&def.rule, self.parsed, atom, k, i) {
                    positions.push((i, saved));
                    self.used[i] = true;
                    i = start;
                } else {
                    names.rewind(saved);
                    i += 1;
                }
                continue;
            }
            let Some((last, saved)) = positions.pop() else {
                return false;
            };
            names.rewind(saved);
            self.used[last] = false;
            i = last + 1;
        }
    }
}

/// Formal rule DL-Factor: expansion is a permutation of the original reads
/// (ViewExtension.checked_permuted_program), not merely a set inclusion.
/// Check a proposed extension independently of discovery,
/// position selection, or assumptions about the profitability of a join.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    reconstruct(source, target, None)
}

/// Check an independently supplied extension and recover each private call's
/// original read positions, in definition order. Keys are zero-based (rule,
/// rewritten body position). This is a witness, not a claim of uniqueness.
pub fn witnesses(source: &Program, target: &Program) -> syn::Result<Positions> {
    let mut sites = Positions::new();
    reconstruct(source, target, Some(&mut sites))?;
    Ok(sites)
}

fn reconstruct(
    source: &Program,
    target: &Program,
    sites: Option<&mut Positions>,
) -> syn::Result<()> {
    let analysis = source::contract::check(source)?;
    if source == target {
        return Ok(());
    }
    check_changed(source, target, &analysis.positions, None, sites)
}

fn check_changed(
    source: &Program,
    target: &Program,
    positions: &BTreeMap<String, usize>,
    selected: Option<&BTreeMap<(usize, usize), Pick>>,
    mut witnesses: Option<&mut Positions>,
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
                calls: 0,
            },
        );
    }
    // In addition to semantic equivalence, a planned result must use
    // exactly the selected positions and one private relation per group.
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
        let mut reconstruction = Reconstruction {
            old,
            new,
            parsed: &parsed,
            caller,
            selected,
            definitions: &definitions,
            used: vec![false; old.body.len()],
            calls: Vec::new(),
            witnesses: witnesses.as_deref_mut(),
        };
        ensure(
            reconstruction.restore(0, 0) && !reconstruction.calls.is_empty(),
            new,
            "factor did not reconstruct the original reads and bindings",
        )?;
        for (start, atom, needed) in reconstruction.calls {
            if let Some(picks) = selected {
                let pick = &picks[&(caller, start)];
                ensure(
                    *groups.entry(pick.group).or_insert(&atom.relation) == &atom.relation,
                    atom,
                    "factor call does not match selected group",
                )?;
                calls += 1;
            }
            let def = definitions.get_mut(&symbol_name(&atom.relation)).unwrap();
            // Reconstruction consumes disjoint original positions, even
            // for two uses of the same template in one valuation.
            def.calls += 1;
            for (slot, live) in def.needed.iter_mut().zip(needed) {
                *slot |= live;
            }
        }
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
            def.calls >= 2 && def.needed.iter().all(|&live| live),
            target,
            "a factor must project exactly the live union of at least two calls",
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
    fn within_rule_requires_a_disjoint_live_pair() {
        let source: Program = syn::parse_quote! {
            struct Paths;
            relation E(x:u32,y:u32) = (e);
            relation A(x:u32);
            output A;
            P: A(x) :- E(x,y), E(y,z), E(z,w);
        };
        let space = Factors::discover_sharing(
            source,
            Discovery::Subsets {
                max_atoms: 2,
                limit: 3,
            },
            Sharing::AcrossOccurrences,
        )
        .unwrap();
        assert!(space.site().is_none());

        // The first match blocks both others. Greedy must restart from
        // the live partner, not publish a helper that is used only once.
        let site = |a, b| Occurrence {
            rule: 0,
            start: a,
            end: b + 1,
            sparse: Some(Rc::from([a, b])),
            order: None,
            live: true,
        };
        let sites = [site(0, 2), site(0, 3), site(1, 2)];
        let calls = greedy(&sites);
        assert_eq!(calls.len(), 2);
        assert!(calls == sites[1..]);
    }

    #[test]
    fn interleaved_factors_share_keys_but_not_read_positions() {
        let source: Program = syn::parse_quote! {
            struct Interleaved;
            relation E(x:u32, k:u32) = (e);
            relation F(k:u32, y:u32) = (f);
            relation G(x:u32, k:u32) = (g);
            relation H(k:u32, y:u32) = (h);
            relation A(x:u32, y:u32);
            relation B(x:u32, y:u32);
            output A, B;
            P: A(x,y) :- E(x,k), F(k,y), G(x,k), H(k,y);
            Q: B(u,v) :- E(u,j), F(j,v), G(u,j), H(j,v);
        };
        let subsets = |limit| Discovery::Subsets {
            max_atoms: 2,
            limit,
        };
        // Two four-atom rules have exactly twelve unordered pairs.
        assert!(Factors::discover_with(source.clone(), subsets(11)).is_err());
        let mut space = Factors::discover_with(source, subsets(12)).unwrap();
        while let Some(site) = space.site() {
            space = space
                .choose(matches!(site.as_str(), "P@0+2" | "P@1+3"))
                .unwrap();
        }
        let mut target = space.propose().unwrap();
        space.validate(&target).unwrap();
        check(space.source(), &target).unwrap();
        let left = target.rules[2].head.relation.clone();
        let right = &target.rules[3].head.relation;
        let expected: Query = syn::parse_quote!(A(x,y) :- #left(x,k), #right(k,y););
        assert_eq!(target.rules[0], expected);

        // Both calls lose their only shared key. This is still a well-typed
        // rule, but its expansion would now compute a Cartesian product.
        target.rules[0] = syn::parse_quote!(A(x,y) :- #left(x,k), #right(j,y););
        source::contract::check(&target).unwrap();
        assert!(space.validate(&target).is_err());
        assert!(check(space.source(), &target).is_err());
    }

    #[test]
    fn unordered_search_charges_both_self_join_blocks_without_duplicate_sites() {
        let source: Program = syn::parse_quote! {
            struct Blocks;
            relation E(x:u32,y:u32) = (e);
            relation F(x:u32,y:u32) = (f);
            relation A(x:u32,y:u32);
            relation B(x:u32,y:u32);
            output A, B;
            P: A(a,e) :- F(c,d), E(a,b), F(d,e), E(b,c);
            Q: B(u,z) :- E(v,w), F(y,z), E(u,v), F(w,y);
        };
        // Each rule has 8 pair orders, 8 triple orders and 2! * 2! full orders.
        let mode = |limit| Discovery::Unordered {
            max_atoms: 4,
            limit,
        };
        assert!(Factors::discover_with(source.clone(), mode(39)).is_err());
        let mut space = Factors::discover_with(source, mode(40)).unwrap();
        while let Some(label) = space.site() {
            space = space.choose(label == "P@0..4").unwrap();
        }
        let target = space.propose().unwrap();
        space.validate(&target).unwrap();
        check(space.source(), &target).unwrap();
        let helper = &target.rules[2].head.relation;
        let expected: Query = syn::parse_quote!(B(u,z) :- #helper(u,z););
        assert_eq!(target.rules[1], expected);
    }

    #[test]
    fn standalone_recovery_backtracks_on_repeated_reads() {
        let original: Program = syn::parse_quote! {
            struct Duplicate;
            relation E(x:u32) = (e);
            relation F(x:u32) = (f);
            relation G(x:u32) = (g);
            relation A(x:u32);
            relation B(x:u32);
            output A, B;
            P: A(x) :- E(x), F(x), G(x), F(x);
            Q: B(y) :- E(y), F(y);
        };
        let mut space = Factors::discover_with(
            original,
            Discovery::Subsets {
                max_atoms: 2,
                limit: 7,
            },
        )
        .unwrap();
        let mut node = space.choices();
        for part in ["materialize(", "P@0+3", ",Q@0..2", ")"] {
            let std::ops::ControlFlow::Continue(children) = node.expand() else {
                panic!()
            };
            node = children
                .into_iter()
                .find(|(label, _)| label == part)
                .unwrap()
                .1;
        }
        let std::ops::ControlFlow::Break(choice) = node.expand() else {
            panic!()
        };
        space = choice;
        let mut target = space.propose().unwrap();
        space.validate(&target).unwrap();
        // Consuming the earlier F would leave G,F rather than F,G.
        let sites = witnesses(space.source(), &target).unwrap();
        assert_eq!(sites[&(0, 0)], [0, 3]);
        target.rules[0].body.pop();
        assert!(witnesses(space.source(), &target).is_err());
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
