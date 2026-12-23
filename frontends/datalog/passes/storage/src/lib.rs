//! Choose stable storage layouts in the independently checked occurrence order.
//! Each read's layout leads with the columns available at its written
//! position (DL-Available: constants, earlier atoms, `let` and `for`), then
//! with every lookup key set the planned rule hole probes it on
//! (DL-DemandLayout): the demands come from the holes Fork builds and plans
//! from this program with the same Fork arguments, and are recorded with their
//! binding (DL-LookupDemand).
//! A derived, returned or negated relation's canonical layout is the first
//! full layout keyed by every column (a read binding all columns); otherwise
//! the admission anti-join read adds the identity all-column-keyed layout.
//! Any other input relation names its first read layout and adds none: its
//! input is a set by the IO contract. It is an ordinary layout. Every
//! layout keyed by all columns is a payload-free hash set; the others are
//! grouped hash maps. Every negation projection records the default `hash_set`
//! Fx key-set provider; Storage rewrites may select another and fork copies it.
//! A DL-Specialize view gets its read layouts like any relation, each a
//! filtered layout (`view: Some(ViewLayout { base: None })`, DL-FilterView)
//! maintained with its base, and no canonical layout. A zero-column view gets
//! no layout at all: its occurrences are guard reads (DL-ViewGuard).
use cq_datalog_support::{columns, ensure, equalities, filters, partition_columns};
use cq_lang_datalog_seminaive as seminaive;
use cq_lang_datalog_storage::{
    BodyItem, Demand, Hasher, Layout, Negative, Policy, Program, Provider, Providers, Read,
    VIEW_OF_BASE, ViewLayout, default_key_set, guard_kind, leads, provider, read_columns, walk,
};
use cq_syntax::symbol_name;
use proc_macro2::TokenStream;
use std::collections::{BTreeMap, BTreeSet};

/// Storage with the demands of the default Fork arguments.
pub fn compile(source: &seminaive::Program) -> syn::Result<Program> {
    compile_with(source, TokenStream::new())
}
/// `args` is the Fork argument packet (`cq = ..; lower = ..; plan = ..;
/// terminals = ..; routes = [3 => pipeline { ... }, ...];`). Each variant
/// uses its own route for both lookup derivation and final Fork lowering.
/// The demands are the lookups of the holes Fork plans
/// from the written-order layouts with these arguments. The plan does not
/// depend on the layouts' column orders, so binding them is a fixed point;
/// CK-DL-LookupDemand rechecks the final holes.
pub fn compile_with(source: &seminaive::Program, args: TokenStream) -> syn::Result<Program> {
    compile_using(source, args, &cq_datalog_fork::demands::plan_prefix)
}
/// The `cq_stage::pass` body of [`compile_with`]. The stage runner checks the
/// target Storage contract (WF-DL-Storage) exactly once after this body
/// returns; the remaining CK-DL-Storage obligation runs here.
pub fn pass(source: &seminaive::Program, args: TokenStream) -> syn::Result<Program> {
    let target = build(source, args, &cq_datalog_fork::demands::plan_prefix)?;
    check_admitted(source, &target)?;
    Ok(target)
}

/// Use the same lookup analysis here and in `cq_datalog_fork::compile_using`.
/// A layout-dependent plan must still pass the final coverage check.
pub fn compile_using(
    source: &seminaive::Program,
    args: TokenStream,
    analyze: &cq_datalog_fork::demands::Analysis<'_>,
) -> syn::Result<Program> {
    let target = build(source, args, analyze)?;
    check(source, &target)?;
    Ok(target)
}
fn build(
    source: &seminaive::Program,
    args: TokenStream,
    analyze: &cq_datalog_fork::demands::Analysis<'_>,
) -> syn::Result<Program> {
    let analysis = seminaive::contract::check(source)?;
    let written = storage(source, &analysis, BTreeMap::new())?;
    let mut demands: BTreeMap<_, Vec<Vec<usize>>> = BTreeMap::new();
    for demand in cq_datalog_fork::lookups_using(&written, args, analyze)? {
        demands
            .entry((demand.variant, demand.position))
            .or_default()
            .push(demand.columns);
    }
    storage(source, &analysis, demands)
}
/// Formal rule CK-DL-Storage: independent data-refinement correspondence.
/// Target admission checks its embedded Seminaive source; equality admits the input too.
pub fn check(source: &seminaive::Program, target: &Program) -> syn::Result<()> {
    cq_lang_datalog_storage::contract::check(target)?;
    check_admitted(source, target)
}
/// CK-DL-Storage for a target whose Storage contract has already been checked.
fn check_admitted(source: &seminaive::Program, target: &Program) -> syn::Result<()> {
    ensure(
        source == &target.seminaive,
        target,
        "storage changed its seminaive source",
    )
}
/// The default Storage program whose reads serve `demands`, keyed by
/// (variant, emitted position).
fn storage(
    source: &seminaive::Program,
    analysis: &seminaive::Analysis,
    mut demands: BTreeMap<(usize, usize), Vec<Vec<usize>>>,
) -> syn::Result<Program> {
    for keys in demands.values_mut() {
        keys.sort_unstable_by_key(Vec::len);
    }
    let occurrences = bind(source, &demands)?;
    let (layouts, delta_layouts, canonical, reads) = choose_layouts(source, analysis, &occurrences);
    let mut recorded: Vec<Demand> = Vec::new();
    // Replay observes every lookup, even those irrelevant to ordering.
    // Each group came from this same occurrence walk; only its binding
    // may have changed. Both the groups and reads are in occurrence order.
    let mut bindings = reads.iter();
    for (occurrence, keys) in demands {
        let read = bindings.find(|r| (r.variant, r.position) == occurrence)
            .expect("demand from a checked occurrence");
        let relation = if read.kind == "direct" {
            &source.strata.source.declarations[read.index].name
        } else if read.kind == "delta" {
            &delta_layouts[read.index].relation
        } else {
            &layouts[read.index].relation
        };
        for columns in keys {
            recorded.push(Demand {
                variant: read.variant,
                position: read.position,
                kind: read.kind.clone(),
                index: read.index,
                relation: relation.clone(),
                columns,
            });
        }
    }
    recorded.sort();
    recorded.dedup();
    Ok(Program {
        seminaive: source.clone(),
        device: None,
        // Base tokens; `hash_set` also types the recorded negation key sets.
        tokens: vec![
            provider::hash_set(),
            provider::hash_map(),
            provider::rows_vec(),
        ],
        providers: source
            .strata
            .source
            .declarations
            .iter()
            .zip(canonical)
            .map(|(declaration, canonical)| {
                let rows = rows(declaration);
                Providers {
                    canonical,
                    delta: rows.clone(),
                    next: rows,
                    delta_init: syn::parse_quote!(::std::vec::Vec::new()),
                    next_init: syn::parse_quote!(::std::vec::Vec::new()),
                }
            })
            .collect(),
        layouts,
        delta_layouts,
        reads,
        demands: recorded,
        negations: negations(source, analysis),
        policy: Policy {
            insertion: syn::parse_quote!(all_columns),
            negation_keys: syn::parse_quote!(borrowed),
        },
    })
}
/// The `rows_vec` buffer of a relation's full rows.
fn rows(declaration: &cq_syntax::RelationDecl) -> Provider {
    let token = provider::rows_vec();
    let row = cq_lang_datalog_storage::row_type(declaration);
    let ty = provider::spell(&token, &row, &syn::parse_quote!(()), Hasher::None)
        .expect("rows_vec spells unhashed rows");
    Provider {
        token: token.token,
        ty,
    }
}
/// Default providers (DL-LayoutProtocol): a layout keyed by every column has no
/// payload, so it is a `hash_set`; other layouts are `hash_map`s grouping their
/// payload rows by key. Both record the default Fx hasher. A view's layout is
/// filtered and maintained with its base.
fn layout(
    declaration: &cq_syntax::RelationDecl,
    columns: Vec<usize>,
    key: usize,
    delta: bool,
    view: bool,
) -> Layout {
    let token = if key == columns.len() {
        provider::hash_set()
    } else {
        provider::hash_map()
    };
    let (key_row, payload) = cq_lang_datalog_storage::layout_schema(declaration, &columns, key);
    let ty = provider::spell(&token, &key_row, &payload, Hasher::Fx)
        .expect("base tokens spell the Fx hasher");
    Layout {
        relation: declaration.name.clone(),
        columns,
        key,
        protocol: token
            .protocol
            .expect("base layout tokens declare a protocol"),
        provider: Provider {
            token: token.token,
            ty,
        },
        hasher: Hasher::Fx,
        maintenance: if view {
            syn::Ident::new(VIEW_OF_BASE, proc_macro2::Span::call_site())
        } else if delta {
            syn::parse_quote!(replace_each_run)
        } else {
            syn::parse_quote!(admitted_rows)
        },
        view: view.then_some(ViewLayout { base: None }),
    }
}
/// How one positive occurrence is read.
enum Binding {
    /// DL-ViewGuard: a zero-column view occurrence.
    Guard,
    /// The delta relation in declaration order.
    Direct,
    Layout { columns: Vec<usize>, key: usize },
}
/// One positive occurrence of a variant, in (rule, delta) order.
struct Occurrence<'a> {
    variant: usize,
    position: usize,
    /// The relation read: the base relation of a delta occurrence.
    relation: &'a syn::Ident,
    delta: bool,
    binding: Binding,
}
/// PrefixProjection.proper. Round has already resolved source names to
/// distinct ordinals in this schema. With keys sorted by size, the proper
/// subsets form a slice. The omitted full key leads every permutation.
#[derive(Clone, Copy)]
struct Prefixes<'a>(&'a [Vec<usize>]);

impl<'a> Prefixes<'a> {
    fn new(keys: &'a [Vec<usize>], width: usize) -> Option<Self> {
        let proper = &keys[..keys.partition_point(|key| key.len() < width)];
        proper.windows(2).all(|pair| {
            pair[0].iter().all(|column| pair[1].binary_search(column).is_ok())
        }).then_some(Self(proper))
    }

    fn accepts(self, columns: &[usize]) -> bool {
        self.0.iter().all(|key| leads(columns, &[key.as_slice()]))
    }
}

/// LookupDemand.refine: freeze each leading set, then split the residual
/// columns. By nesting, the last set alone describes all frozen columns.
/// Read from the original order, so no intermediate layout is needed.
fn demand_order(own: &[usize], Prefixes(chain): Prefixes<'_>) -> Vec<usize> {
    let Some((last, earlier)) = chain.split_last() else { return own.to_vec() };
    let mut order = Vec::with_capacity(own.len());
    let mut frozen: &[usize] = &[];
    for demand in earlier {
        // Only the last split needs to materialize its payload.
        order.extend(own.iter().copied().filter(|col| {
            demand.binary_search(col).is_ok() && frozen.binary_search(col).is_err()
        }));
        frozen = demand;
    }
    order.resize(own.len(), 0);
    let rest = own.iter().copied().filter(|col| frozen.binary_search(col).is_err());
    partition_columns(
        &mut order[frozen.len()..],
        rest.map(|col| (col, last.binary_search(&col).is_ok())),
    );
    order
}

#[test]
fn nested_column_orders() {
    use std::fmt::Write;
    let path = std::env::var_os("CQ_ROCQ_COLUMNS");
    let mut proof = String::new();
    if path.is_some() {
        proof.push_str("From Calculus Require Import LookupDemand PrefixProjection LayoutObservation.\nFrom Stdlib Require Import List.\nImport ListNotations.\n");
    }
    // First demand containing each column (3 = never). Allow missing
    // bands, including empty demands before normalization and repeated keys.
    for n in 0..=4 {
        let own: Vec<_> = (0..n).rev().collect();
        for code in 0..4usize.pow(n as u32) {
            let rank = |i: usize| (code >> (2 * i)) & 3;
            let keys: Vec<Vec<_>> = (0..3)
                .map(|level| (0..n).filter(|&i| rank(i) <= level).collect())
                .filter(|key: &Vec<_>| !key.is_empty())
                .collect();
            let prefixes = Prefixes::new(&keys, n).unwrap();
            let order = demand_order(&own, prefixes);
            let mut expected = own.clone();
            expected.sort_by_key(|&i| rank(i));
            assert_eq!(order, expected);
            let all: Vec<_> = keys.iter().map(Vec::as_slice).collect();
            assert!(leads(&order, &all));
            let accepted = prefixes.accepts(&own);
            assert_eq!(accepted, leads(&own, &all));
            assert!(prefixes.accepts(&order));
            if path.is_some() {
                let cuts = prefixes.0;
                let example = format!(
                    "proper {n} {keys:?} = {cuts:?} /\\ refine {keys:?} {own:?} = {order:?} /\\ check_layout {own:?} {keys:?} = {accepted}"
                ).replace(',', ";");
                writeln!(proof, "Example columns_{n}_{code} : {example}. Proof. repeat split. Qed.").unwrap();
            }
        }
    }
    if let Some(path) = path {
        std::fs::write(path, proof).unwrap();
    }
}

/// Formal rule DL-DemandLayout: bind every positive occurrence. A read
/// first takes its written-order layout: the columns available at its
/// position (DL-Available) first, then the payload, both in declaration order;
/// a key-zero changing first occurrence reads its delta directly and a
/// factored root its J ++ P order (DL-KeyFactorization). When that order does not
/// lead with the occurrence's lookup demands (nested key sets; the hole
/// probes it on each), the read takes the order of an earlier read of the
/// same relation and lifetime that leads with them, or else its own order
/// with the demanded columns moved first (smaller set first, otherwise
/// stable). Its key is then the longest run of available leading columns. An
/// atom repeating a variable keeps its own order: normalization probes the
/// first copy in that order, so only its own order is a fixed point.
fn bind<'a>(
    source: &'a seminaive::Program,
    demands: &BTreeMap<(usize, usize), Vec<Vec<usize>>>,
) -> syn::Result<Vec<Occurrence<'a>>> {
    let mut ordered: Vec<_> = source.variants.iter().enumerate().collect();
    ordered.sort_by_key(|(_, variant)| (variant.rule, variant.delta));
    let mut occurrences = Vec::new();
    // Read orders kept by occurrences without a rebinding, per lifetime and
    // relation, in visit order; rebound orders are appended when chosen.
    let mut orders: BTreeMap<(bool, String), Vec<Vec<usize>>> = BTreeMap::new();
    // Occurrences to rebind, with their sorted lookups and whether the atom
    // repeats a variable.
    let mut pending: Vec<(usize, Prefixes<'_>, bool)> = Vec::new();
    for (variant_index, variant) in ordered {
        let query = &source.strata.source.rules[variant.rule];
        walk(query, variant, |position, entry, item, bound| {
            let BodyItem::Positive { atom } = item else {
                return Ok(());
            };
            let delta = variant.reads_delta(entry);
            let (columns, key, factored) = read_columns(variant, position, atom, bound);
            let keys = demands.get(&(variant_index, position)).map(Vec::as_slice).unwrap_or_default();
            let prefixes = Prefixes::new(keys, columns.len()).ok_or_else(|| {
                syn::Error::new_spanned(
                    atom,
                    "DL-DemandLayout: the lookups of one occurrence must be nested key sets",
                )
            })?;
            let binding = if source.strata.source.guard(&atom.relation) {
                Binding::Guard
            } else if prefixes.accepts(&columns) {
                if delta && position == 0 && key == 0 && !factored {
                    Binding::Direct
                } else {
                    orders
                        .entry((delta, symbol_name(&atom.relation)))
                        .or_default()
                        .push(columns.clone());
                    Binding::Layout { columns, key }
                }
            } else {
                // Seminaive already checked the split. Even an identity
                // J ++ P permutation must not be rebound to another order.
                ensure(
                    !(position == 0 && variant.factorize_delta),
                    atom,
                    "DL-DemandLayout: a factored delta root keeps its J ++ P order, which does not lead with its lookups",
                )?;
                let mut names = BTreeSet::new();
                let repeated = !atom
                    .variables()
                    .all(|variable| names.insert(symbol_name(variable)));
                pending.push((occurrences.len(), prefixes, repeated));
                // Rebound below; its written-order layout until then.
                Binding::Layout { columns, key }
            };
            occurrences.push(Occurrence {
                variant: variant_index,
                position,
                relation: &atom.relation,
                delta,
                binding,
            });
            Ok(())
        })?;
    }
    for (index, prefixes, repeated) in pending {
        let occurrence = &mut occurrences[index];
        let Binding::Layout { columns: own, key } = &occurrence.binding else {
            unreachable!("pending occurrences start from their written-order layout")
        };
        let available = &own[..*key];
        let kept = orders
            .entry((occurrence.delta, symbol_name(occurrence.relation)))
            .or_default();
        let order = match kept.iter().find(|order| !repeated && prefixes.accepts(order)) {
            Some(order) => order.clone(),
            None => {
                let order = demand_order(own, prefixes);
                kept.push(order.clone());
                order
            }
        };
        let key = order
            .iter()
            .take_while(|column| available.contains(column))
            .count();
        occurrence.binding = Binding::Layout {
            columns: order,
            key,
        };
    }
    Ok(occurrences)
}
/// Formal rule DL-Canonical: read layouts first, then one canonical member
/// per relation. Layouts are created in (rule, delta) occurrence order, one per
/// distinct lifetime, relation, order and key.
fn choose_layouts(
    source: &seminaive::Program,
    analysis: &seminaive::Analysis,
    occurrences: &[Occurrence<'_>],
) -> (Vec<Layout>, Vec<Layout>, Vec<Option<usize>>, Vec<Read>) {
    let mut layouts: Vec<Layout> = Vec::new();
    let mut delta_layouts: Vec<Layout> = Vec::new();
    let mut reads = Vec::new();
    for occurrence in occurrences {
        let relation = analysis.positions[&symbol_name(occurrence.relation)];
        let (kind, index, columns) = match &occurrence.binding {
            Binding::Guard => (guard_kind(occurrence.delta), relation, Vec::new()),
            Binding::Direct => (
                syn::parse_quote!(direct),
                relation,
                (0..source.strata.source.declarations[relation].arity()).collect(),
            ),
            Binding::Layout { columns, key } => {
                let selected = if occurrence.delta {
                    &mut delta_layouts
                } else {
                    &mut layouts
                };
                let index = selected
                    .iter()
                    .position(|layout| {
                        layout.relation == *occurrence.relation
                            && layout.columns == *columns
                            && layout.key == *key
                    })
                    .unwrap_or_else(|| {
                        let declaration = &source.strata.source.declarations[relation];
                        let view = source.strata.source.view(occurrence.relation).is_some();
                        let mut layout =
                            layout(declaration, columns.clone(), *key, occurrence.delta, view);
                        layout.relation = occurrence.relation.clone();
                        selected.push(layout);
                        selected.len() - 1
                    });
                let kind = if occurrence.delta {
                    syn::parse_quote!(delta)
                } else {
                    syn::parse_quote!(full)
                };
                (kind, index, columns.clone())
            }
        };
        reads.push(Read {
            variant: occurrence.variant,
            position: occurrence.position,
            kind,
            index,
            columns,
        });
    }
    reads.sort_by_key(|read| (read.variant, read.position));
    // Admission, outputs and frozen-key scans read complete rows through an
    // all-column key: reuse a full layout already keyed by all columns, else
    // complete it in identity order. An input relation without those consumers
    // names its first read layout; one with no read gets an empty-key layout.
    // A view has none of these consumers and no canonical layout.
    let canonical = source
        .strata
        .source
        .declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| {
            if source.strata.source.view(&declaration.name).is_some() {
                return None;
            }
            let name = symbol_name(&declaration.name);
            let complete_key = analysis.component[index].is_some()
                || source.strata.source.outputs.iter().any(|output| *output == declaration.name)
                || source.variants.iter().any(|variant| {
                    variant.query.body.iter().any(|item| {
                        matches!(item, BodyItem::Negation(negative) if negative.atom.relation == declaration.name)
                    })
                });
            let arity = declaration.arity();
            Some(layouts
                .iter()
                .position(|layout| symbol_name(&layout.relation) == name && layout.key == arity)
                .or_else(|| {
                    (!complete_key)
                        .then(|| layouts.iter().position(|layout| symbol_name(&layout.relation) == name))
                        .flatten()
                })
                .unwrap_or_else(|| {
                    let key = if complete_key { arity } else { 0 };
                    layouts.push(layout(declaration, (0..arity).collect(), key, false, false));
                    layouts.len() - 1
                }))
        })
        .collect();
    (layouts, delta_layouts, canonical, reads)
}
/// The default `hash_set` Fx negation key sets, one per distinct projection
/// of each component, in variant order.
fn negations(source: &seminaive::Program, analysis: &seminaive::Analysis) -> Vec<Negative> {
    let mut negations: Vec<Negative> = Vec::new();
    for variant in &source.variants {
        let head = analysis.positions[&symbol_name(&variant.query.head.relation)];
        let component = analysis.component[head].expect("checked IDB component");
        for item in &variant.query.body {
            let BodyItem::Negation(negative) = item else {
                continue;
            };
            let atom = &negative.atom;
            let (provider, hasher) = default_key_set();
            let entry = Negative {
                component,
                relation: analysis.positions[&symbol_name(&atom.relation)],
                columns: columns(atom),
                filters: filters(atom),
                equalities: equalities(atom),
                provider,
                hasher,
            };
            if !negations.iter().any(|n| n.same_projection(&entry)) {
                negations.push(entry);
            }
        }
    }
    negations
}
