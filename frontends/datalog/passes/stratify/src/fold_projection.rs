//! Reuse an existing intensional relation instead of repeating its joins.
//! Match a union of projected rule bodies, not a single convenient producer.
use crate::projection;
use crate::source::{self, BodyItem, Graph, Program, Query};
use cq_datalog_support::{Fresh, ensure};
use cq_syntax::{ColumnDecl, RelationDecl, rust, symbol_name};
use proc_macro2::TokenStream;
use std::collections::BTreeMap;
use std::rc::Rc;
use syn::{Expr, Ident, Token, parse::ParseStream, punctuated::Punctuated};

pub mod maintenance;

// Intern variables locally; each wildcard is a fresh existential. A homomorphism
// preserves predicates and argument positions, not syntactic occurrence order.
struct Arm {
    rule: usize,
    body: Vec<(usize, Vec<usize>)>,
    output: Vec<usize>,
    variables: usize,
}

fn arm(rule: usize, query: &Query, graph: &Graph) -> Option<Arm> {
    if query.group.is_some() || !query.captures.items.is_empty() {
        return None;
    }
    let mut vars = BTreeMap::new();
    let mut variables = 0;
    let mut body = Vec::with_capacity(query.body.len());
    for item in &query.body {
        let BodyItem::Positive { atom } = item else {
            return None;
        };
        let mut args = Vec::with_capacity(atom.args.len());
        for arg in &atom.args {
            let mut fresh = || {
                variables += 1;
                variables - 1
            };
            args.push(if matches!(rust::unparen(arg), Expr::Infer(_)) {
                fresh()
            } else {
                *vars
                    .entry(symbol_name(rust::variable(arg)?))
                    .or_insert_with(fresh)
            });
        }
        body.push((graph.index(&atom.relation).ok()?, args));
    }
    let output = query
        .head
        .args
        .iter()
        .map(|arg| vars.get(&symbol_name(projection(arg)?)).copied())
        .collect::<Option<_>>()?;
    Some(Arm {
        rule,
        body,
        output,
        variables,
    })
}

// ProjectionRules.aligns_spec. Bind the distinguished tuple first. Each
// remaining atom can map to ANY matching atom, including an already used
// one. Backtrack only bindings introduced since this particular attempt.
fn maps(from: &Arm, to: &Arm, head: impl Iterator<Item = (usize, usize)>) -> bool {
    let Ok(found) = visit_maps(from, to, head, || Ok::<_, std::convert::Infallible>(()), |_| true);
    found
}

// The same homomorphisms give all canonical view tuples. Short-circuit
// for containment, enumerate for projection. An explicit stack keeps the
// host stack independent of the number of conjuncts.
fn visit_maps<E>(
    from: &Arm,
    to: &Arm,
    head: impl Iterator<Item = (usize, usize)>,
    mut probe: impl FnMut() -> Result<(), E>,
    mut visit: impl FnMut(&[usize]) -> bool,
) -> Result<bool, E> {
    const FREE: usize = usize::MAX;
    let mut map = vec![FREE; from.variables];
    for (x, y) in head {
        if map[x] != FREE && map[x] != y {
            return Ok(false);
        }
        map[x] = y;
    }
    let mut trail = Vec::new();
    let mut frames = Vec::new();
    let mut next = 0;
    'search: loop {
        if let Some((relation, args)) = from.body.get(frames.len()) {
            for (i, (other, row)) in to.body.iter().enumerate().skip(next) {
                probe()?;
                if relation != other {
                    continue;
                }
                let mark = trail.len();
                // Both occurrences have the declaration's checked arity.
                if args.iter().zip(row).all(|(&x, &y)| {
                    if map[x] == FREE {
                        map[x] = y;
                        trail.push(x);
                    }
                    map[x] == y
                }) {
                    frames.push((i + 1, mark));
                    next = 0;
                    continue 'search;
                }
                for x in trail.drain(mark..) {
                    map[x] = FREE;
                }
            }
        } else if visit(&map) {
            return Ok(true);
        }
        let Some((resume, mark)) = frames.pop() else {
            return Ok(false);
        };
        next = resume;
        for x in trail.drain(mark..) {
            map[x] = FREE;
        }
    }
}

// A contiguous restriction of the distinguished tuple. The full match,
// a prefix and a single position all use the same containment test.
#[derive(Clone, Copy)]
struct Selection<'a> {
    start: usize,
    slots: &'a [usize],
}

impl<'a> Selection<'a> {
    fn pairs(self, p: &'a Arm, q: &'a Arm) -> impl Iterator<Item = (usize, usize)> + 'a {
        self.slots
            .iter()
            .zip(&q.output[self.start..])
            .map(|(&s, &x)| (p.output[s], x))
    }
}

fn equivalent(p: &Arm, q: &Arm, selected: Selection<'_>) -> bool {
    let pairs = || selected.pairs(p, q);
    // Identity is only a fast path: a self-join can have other automorphisms.
    (p.body == q.body && pairs().all(|(x, y)| x == y))
        || (maps(p, q, pairs()) && maps(q, p, pairs().map(|(x, y)| (y, x))))
}

fn compatible(src: &ColumnDecl, dest: &ColumnDecl) -> bool {
    src.ty == dest.ty
        && src.logical_type_id == dest.logical_type_id
        && src.domain == dest.domain
        && src.refinement == dest.refinement
}

fn check_phase(source: &Program, producer: &Ident) -> syn::Result<()> {
    ensure(
        source.observer.is_none(),
        producer,
        "folding changes observed rounds",
    )?;
    ensure(
        !source.specialized() && source.invariants.is_empty(),
        producer,
        "fold before specialization and invariant selection",
    )
}

// Mutual containment requires equal sets of predicate names. Use that
// inexpensive necessary condition only as an index, never as a proof.
type Heads = BTreeMap<Vec<usize>, Vec<Arm>>;

fn insert(heads: &mut Heads, arm: Arm) {
    let mut support: Vec<_> = arm.body.iter().map(|a| a.0).collect();
    support.sort_unstable();
    support.dedup();
    heads.entry(support).or_default().push(arm);
}

fn unsupported(rule: &Query) -> syn::Error {
    syn::Error::new_spanned(
        rule,
        "folding requires positive variable patterns and direct producer projections",
    )
}

// One slot per consumer column. Rules are indices in the *original* Source.
// A projection cannot be applied outside its source and consumer.
struct Projection {
    slots: Vec<usize>,
    rules: Vec<usize>,
}

// ProjectionRules.matching_exact. Remove consumer arms equivalent to projected
// producers. These cover the whole union iff they cover every maximal arm:
// in a finite union a strict subquery need not have its own copy. Conversely
// if any subset of consumers is equivalent, following alternating containment
// witnesses from a maximal producer reaches an equivalent consumer.
fn covered(p: &Arm, producers: &Heads, consumers: &Heads, selected: Selection<'_>) -> bool {
    consumers.iter().any(|(support, qs)| {
        let Some(ps) = producers.get(support) else {
            return false;
        };
        support.iter().all(|r| p.body.iter().any(|a| a.0 == *r))
            && qs.iter().any(|q| {
                maps(q, p, selected.pairs(p, q).map(|(x, y)| (y, x)))
                    && ps.iter().any(|other| equivalent(other, q, selected))
            })
    })
}

fn matching(producers: &Heads, consumers: &Heads, slots: &[usize]) -> Result<Projection, usize> {
    let selected = Selection { start: 0, slots };
    let mut rules = Vec::new();
    for (support, heads) in producers {
        for p in heads {
            let start = rules.len();
            if let Some(qs) = consumers.get(support) {
                rules.extend(
                    qs.iter()
                        .filter(|q| equivalent(p, q, selected))
                        .map(|q| q.rule),
                );
            }
            if start == rules.len() && !covered(p, producers, consumers, selected) {
                return Err(p.rule);
            }
        }
    }
    rules.sort_unstable();
    rules.dedup();
    Ok(Projection {
        slots: slots.to_vec(),
        rules,
    })
}

/// Formal rule DL-FoldProjection: replace exactly the matched arms by the
/// image of the producer. The stage runner checks both Source contracts.
pub fn rewrite(source: &Program, arguments: TokenStream) -> syn::Result<Program> {
    use syn::parse::Parser;
    let (consumer, producer, columns) = (|input: ParseStream<'_>| {
        let consumer: Ident = input.parse()?;
        input.parse::<Token![,]>()?;
        let producer: Ident = input.parse()?;
        let args;
        syn::parenthesized!(args in input);
        let columns = Punctuated::<Ident, Token![,]>::parse_separated_nonempty(&args)?;
        Ok((consumer, producer, columns))
    })
    .parse2(arguments)?;
    check_phase(source, &producer)?;
    let graph = Graph::new(source)?;
    let c = graph.index(&consumer)?;
    let p = graph.index(&producer)?;
    ensure(
        c != p && graph.reach[c][p] && graph.reach[p][c],
        &producer,
        "folding requires distinct relations in the same recursive component",
    )?;
    let input = &source.declarations[p].columns;
    let output = &source.declarations[c].columns;
    ensure(
        columns.len() == output.len(),
        &consumer,
        "projection arity mismatch",
    )?;
    let mut slots = Vec::with_capacity(columns.len());
    for (id, dest) in columns.iter().zip(output) {
        let name = symbol_name(id);
        let i = input
            .iter()
            .position(|col| symbol_name(&col.name) == name)
            .ok_or_else(|| syn::Error::new_spanned(id, "unknown projection column"))?;
        ensure(
            compatible(&input[i], dest),
            id,
            "projection must preserve column type, domain and refinement",
        )?;
        slots.push(i);
    }

    let mut producers = Heads::new();
    let mut consumers = Heads::new();
    for (i, rule) in source.rules.iter().enumerate() {
        let name = symbol_name(&rule.head.relation);
        if name == graph.names[p] {
            insert(
                &mut producers,
                arm(i, rule, &graph).ok_or_else(|| unsupported(rule))?,
            );
        } else if name == graph.names[c] {
            if let Some(q) = arm(i, rule, &graph) {
                insert(&mut consumers, q);
            }
        }
    }
    let choice = matching(&producers, &consumers, &slots).map_err(|i| {
        syn::Error::new_spanned(
            &source.rules[i],
            "no matching consumer for this projected producer rule",
        )
    })?;
    Ok(apply(source, [(c, p, &choice)]))
}

// All indices refer to the original program. Distinct consumers write
// disjoint rules, so a chain does not need intermediate Source clones.
fn apply<'a>(
    source: &Program,
    selected: impl IntoIterator<Item = (usize, usize, &'a Projection)>,
) -> Program {
    let mut target = source.clone();
    let mut remove = Vec::new();
    for (c, p, choice) in selected {
        let first = choice.rules[0];
        target.rules[first] = replacement(
            &source.declarations[c].name,
            &source.declarations[p],
            &choice.slots,
        );
        target.labels[first] = None;
        remove.extend_from_slice(&choice.rules[1..]);
    }
    if !remove.is_empty() {
        remove.sort_unstable();
        discard(&mut target.rules, &remove);
        discard(&mut target.labels, &remove);
    }
    target
}

fn replacement(consumer: &Ident, input: &RelationDecl, slots: &[usize]) -> Query {
    let producer = &input.name;
    // One binder per *input* position even when a column is requested twice.
    // The new rule has no old advice identity. Preserve all unrelated labels.
    // This is a new, closed rule. Its variables have no caller scope and
    // no embedded Rust to capture; freshen only against the relation names.
    let mut fresh = Fresh::new(quote::quote!(#consumer #producer));
    let mut args = vec![None; input.arity()];
    let head: Vec<_> = slots
        .iter()
        .map(|&i| args[i].get_or_insert_with(|| fresh.id("fold")).clone())
        .collect();
    let args = args.into_iter().map(|id| match id {
        Some(id) => quote::quote!(#id),
        None => quote::quote!(_),
    });
    syn::parse_quote!(#consumer(#(#head),*) :- #producer(#(#args),*);)
}

struct Candidate {
    producer: usize,
    witness: Rc<[usize]>,
}

struct Site {
    consumer: usize,
    producers: Vec<Candidate>,
}

struct Catalog {
    source: Program,
    heads: Vec<Heads>,
    sites: Vec<Site>,
    // Declaration index -> decision index, or None for a fixed equation.
    site_of: Vec<Option<usize>>,
}

/// A prefix of a forest of reuse edges, in consumer declaration order.
/// Only the chosen indices vary between branches. Logical dependencies
/// (including ordinary recursive cycles) are not reuse edges.
pub struct Projections {
    catalog: Rc<Catalog>,
    selected: Vec<Option<Rc<(usize, Projection)>>>,
}

impl Projections {
    pub fn discover(source: Program, producer: Option<&Ident>) -> syn::Result<Self> {
        check_phase(&source, producer.unwrap_or(&source.name))?;
        let analysis = source::contract::check(&source)?;
        let graph = &analysis.graph;
        let only = producer.map(|id| graph.index(id)).transpose()?;
        if let Some(p) = only {
            ensure(
                graph.reach[p][p],
                &source.declarations[p].name,
                "expected a recursive producer",
            )?;
        }

        // Normalize once per recursive rule, not once per candidate pair.
        // An opaque arm rules out the entire relation as a producer. Its
        // other arms may still be replaced when it is a consumer.
        let n = source.declarations.len();
        let mut heads: Vec<_> = (0..n).map(|_| Heads::new()).collect();
        let mut complete = vec![true; n];
        for (i, rule) in source.rules.iter().enumerate() {
            let r = analysis.positions[&symbol_name(&rule.head.relation)];
            if !graph.reach[r][r] || only.is_some_and(|p| !graph.reach[p][r] || !graph.reach[r][p])
            {
                continue;
            }
            if let Some(key) = arm(i, rule, graph) {
                insert(&mut heads[r], key);
            } else if only == Some(r) {
                return Err(unsupported(rule));
            } else {
                complete[r] = false;
            }
        }

        // A minimum-cardinality support cannot shrink under containment
        // by another producer. At least one equivalent consumer must have
        // that support. Larger supports can belong to redundant arms.
        let mut readers: BTreeMap<&[usize], Vec<usize>> = BTreeMap::new();
        for (r, rules) in heads.iter().enumerate() {
            for body in rules.keys() {
                readers.entry(body).or_default().push(r);
            }
        }
        let mut by_consumer: BTreeMap<usize, Vec<Candidate>> = BTreeMap::new();
        for (p, rules) in heads.iter().enumerate() {
            if !complete[p] || only.is_some_and(|id| id != p) {
                continue;
            }
            let Some(key) = rules
                .keys()
                .min_by_key(|b| (b.len(), readers[b.as_slice()].len()))
            else {
                continue;
            };
            for &c in &readers[key.as_slice()] {
                if c == p || !graph.reach[p][c] || !graph.reach[c][p] {
                    continue;
                }
                // Existence, not enumeration. Even a single producer can
                // admit arity^arity different maps of repeated columns.
                let pair = Pair::new(&source, &heads, p, c);
                if let Some(witness) = pair.witness() {
                    by_consumer.entry(c).or_default().push(Candidate {
                        producer: p,
                        witness,
                    });
                }
            }
        }
        let mut site_of = vec![None; n];
        let sites = by_consumer
            .into_iter()
            .enumerate()
            .map(|(i, (consumer, producers))| {
                site_of[consumer] = Some(i);
                Site {
                    consumer,
                    producers,
                }
            })
            .collect();
        Ok(Self {
            catalog: Rc::new(Catalog {
                source,
                heads,
                sites,
                site_of,
            }),
            selected: Vec::new(),
        })
    }

    pub fn source(&self) -> &Program {
        &self.catalog.source
    }

    // ProjectionRules.checked_forest: the length of a path to an unchanged
    // equation gives a decreasing rank. An edge c -> p creates a cycle iff
    // the already selected path from p reaches c. Every prefix is acyclic.
    fn closes_cycle(&self, mut p: usize) -> bool {
        while let Some(i) = self.catalog.site_of[p] {
            if i == self.selected.len() {
                return true;
            }
            let Some(Some(choice)) = self.selected.get(i) else {
                break;
            };
            p = choice.0;
        }
        false
    }

    pub fn consumer(&self) -> Option<&Ident> {
        let site = self.catalog.sites.get(self.selected.len())?;
        Some(&self.source().declarations[site.consumer].name)
    }

    pub fn choices(self) -> ProjectionDomain {
        ProjectionDomain(Rc::new(self), Prefix::Root)
    }

    fn choose(&self, choice: Option<(usize, Projection)>) -> Self {
        let mut selected = Vec::with_capacity(self.selected.len() + 1);
        selected.extend_from_slice(&self.selected);
        selected.push(choice.map(Rc::new));
        Self {
            catalog: Rc::clone(&self.catalog),
            selected,
        }
    }

    /// The stage runner checks the resulting Source and its rewrite contract.
    pub fn finish(&self) -> syn::Result<Program> {
        ensure(
            self.selected.len() == self.catalog.sites.len(),
            &self.source().name,
            "incomplete projection selection",
        )?;
        Ok(apply(
            self.source(),
            self.catalog
                .sites
                .iter()
                .zip(&self.selected)
                .filter_map(|(site, selected)| {
                    let (p, choice) = selected.as_deref()?;
                    Some((site.consumer, *p, choice))
                }),
        ))
    }
}

struct Pair<'a> {
    input: &'a RelationDecl,
    output: &'a RelationDecl,
    producers: &'a Heads,
    consumers: &'a Heads,
}

impl<'a> Pair<'a> {
    fn new(source: &'a Program, heads: &'a [Heads], p: usize, c: usize) -> Self {
        Self {
            input: &source.declarations[p],
            output: &source.declarations[c],
            producers: &heads[p],
            consumers: &heads[c],
        }
    }

    // ProjectionRules.covered_project: the same witnesses work when
    // restricted to any common set of positions on both sides.
    fn survives(&self, start: usize, slots: &[usize]) -> bool {
        let selected = Selection { start, slots };
        self.producers.iter().all(|(support, rules)| {
            let qs = self.consumers.get(support);
            rules.iter().all(|p| {
                qs.is_some_and(|qs| qs.iter().any(|q| equivalent(p, q, selected)))
                    || covered(p, self.producers, self.consumers, selected)
            })
        })
    }

    // ProjectionRules.check_aliases: swapping two identically bound
    // positions in EVERY producer arm leaves the projected union unchanged.
    // Use this quotient for existence only. Different column names remain
    // distinct physical choices, with distinct receipts and potentially costs.
    fn aliases(&self, i: usize, j: usize) -> bool {
        i == j
            || self
                .producers
                .values()
                .flatten()
                .all(|p| p.output[i] == p.output[j])
    }

    fn representatives(&self, pos: usize) -> impl Iterator<Item = usize> + '_ {
        let dest = &self.output.columns[pos];
        self.input
            .columns
            .iter()
            .enumerate()
            .filter_map(move |(s, src)| {
                (compatible(src, dest)
                    && !(0..s)
                        .any(|i| self.aliases(i, s) && compatible(&self.input.columns[i], dest)))
                .then_some(s)
            })
    }

    fn witness(&self) -> Option<Rc<[usize]>> {
        // Test each position before the product. An impossible last column
        // must not force enumeration of every otherwise valid prefix.
        let mut slots = Vec::with_capacity(self.output.arity());
        for pos in 0..self.output.arity() {
            slots.push(
                self.representatives(pos)
                    .find(|&s| self.survives(pos, &[s]))?,
            );
        }
        // Separate witnesses need not agree on joins or clause identities.
        if slots.len() > 1 && !self.survives(0, &slots) {
            slots.clear();
            if !self.complete(&mut slots) {
                return None;
            }
        }
        Some(slots.into())
    }

    // On success leave one joint witness in slots, not a list of answers.
    fn complete(&self, slots: &mut Vec<usize>) -> bool {
        if slots.len() == self.output.arity() {
            return true;
        }
        for s in self.representatives(slots.len()) {
            slots.push(s);
            if self.survives(0, slots) && self.complete(slots) {
                return true;
            }
            slots.pop();
        }
        false
    }
}

enum Prefix {
    Root,
    Inline,
    Columns(usize, Vec<usize>, Rc<[usize]>),
}

/// Opaque cursor for one parameter. Every complete label has the same
/// spelling as the explicit projection, regardless of exploration limits.
pub struct ProjectionDomain(Rc<Projections>, Prefix);

impl ProjectionDomain {
    pub fn expand(self) -> std::ops::ControlFlow<Projections, Vec<(String, Self)>> {
        use std::ops::ControlFlow::{Break, Continue};
        let Self(space, prefix) = self;
        let Some(site) = space.catalog.sites.get(space.selected.len()) else {
            return Continue(Vec::new());
        };
        let mut children = Vec::new();
        let mut child = |label, prefix| children.push((label, Self(Rc::clone(&space), prefix)));
        match prefix {
            Prefix::Root => {
                child("inline".into(), Prefix::Inline);
                for candidate in &site.producers {
                    let p = candidate.producer;
                    if !space.closes_cycle(p) {
                        let view = &space.source().declarations[p];
                        child(
                            format!("{}(", view.name),
                            Prefix::Columns(p, Vec::new(), Rc::clone(&candidate.witness)),
                        );
                    }
                }
            }
            Prefix::Inline => return Break(space.choose(None)),
            Prefix::Columns(p, mut slots, mut witness) => {
                let pair = Pair::new(space.source(), &space.catalog.heads, p, site.consumer);
                if slots.len() == pair.output.arity() {
                    if let Ok(projection) = matching(pair.producers, pair.consumers, &slots) {
                        return Break(space.choose(Some((p, projection))));
                    }
                } else {
                    // The parent has a completion. Only a reached, non-alias
                    // deviation needs a new search. Never substitute the
                    // witness at a leaf: the requested slots are observable.
                    let len = slots.len();
                    if len > 0 && !pair.aliases(slots[len - 1], witness[len - 1]) {
                        if !pair.survives(0, &slots) || !pair.complete(&mut slots) {
                            return Continue(children);
                        }
                        witness = Rc::from(slots.as_slice());
                        slots.truncate(len);
                    }
                    let dest = &pair.output.columns[slots.len()];
                    let last = slots.len() + 1 == pair.output.arity();
                    for (s, src) in pair.input.columns.iter().enumerate() {
                        if !compatible(src, dest) {
                            continue;
                        }
                        slots.push(s);
                        let sep = if last { ')' } else { ',' };
                        child(
                            format!("{}{sep}", src.name),
                            Prefix::Columns(p, slots.clone(), Rc::clone(&witness)),
                        );
                        slots.pop();
                    }
                }
            }
        }
        Continue(children)
    }
}

fn discard<T>(items: &mut Vec<T>, indices: &[usize]) {
    let mut remove = indices.iter().copied().peekable();
    let mut index = 0;
    items.retain(|_| {
        let keep = remove.next_if_eq(&index).is_none();
        index += 1;
        keep
    });
}
