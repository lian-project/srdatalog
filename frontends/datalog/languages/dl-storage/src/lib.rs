//! Checked storage refinement of Boolean seminaive Datalog.
//! Records concrete Rust providers, per-layout maintenance, each relation's
//! canonical layout, occurrence bindings, and negation-key projections.
//! Applicable provider types and initializers are opaque Rust syntax whose
//! collection laws are premises. Delta and next share a move type.
//! A relation's canonical layout is an ordinary member of its full layouts. For
//! a derived, returned or negated relation its key covers every column:
//! admission deduplicates against it, and outputs and frozen-key scans read it.
//! Any other input relation names an ordinary read layout and builds no
//! all-column layout. There is no separate seen, all, or canonical set.
//! A DL-Specialize view has no canonical layout: it has no admission, output or
//! negation. Each of its layouts records `view` and `view_of_base` maintenance
//! (DL-FilterView, DL-SubtreeView): it is maintained in its base's transaction.
//! Optional per-host certificates record canonical admission roots, complete
//! maintained layout permutations, and set-valued negation projections.
//! Negative projections record first variable columns, repeated-column equality
//! pairs and constant filters; their key sets are prepared once per component.
//! Each projection also records its key-set provider token and hasher state
//! (WF-DL-Storage): a `set`-protocol token spelled over the inferred key row
//! `_` with no payload. Round copies these facts; it never chooses them.
//! Uncertified hosts remain valid storage but cannot discharge CQ host facts.
//! See doc/formal/datalog.tex for the storage refinement obligations.
use cq_datalog_support::{ensure, key_columns};
pub use cq_lang_datalog_seminaive as seminaive;
use cq_lang_structures::{Declaration, provider::InputSchema};
use cq_syntax::{rust, symbol_name};
pub use seminaive::strata::source::{BodyItem, Query};
use std::collections::BTreeSet;
use syn::{Expr, Ident, Type};
mod layouts;
pub mod provider;
pub mod text;
pub use provider::{Hasher, Provider};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub seminaive: seminaive::Program,
    /// Declared provider tokens (WF-DL-Storage); Round embeds this table.
    pub tokens: Vec<provider::Token>,
    pub providers: Vec<Providers>,
    pub layouts: Vec<Layout>,
    pub delta_layouts: Vec<Layout>,
    pub reads: Vec<Read>,
    /// Native lookups of the planned rule holes, each bound to its read's
    /// layout (DL-LookupDemand).
    pub demands: Vec<Demand>,
    pub negations: Vec<Negative>,
    pub policy: Policy,
    /// Explicit device realization records, never recovered from provider types.
    pub device: Option<DeviceStorage>,
}
/// Device realization of the Storage records. The device refinement fills and
/// checks every entry; its printer consumes them instead of choosing providers,
/// initializers or scratch lifetimes. Expressions may read the device pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceStorage {
    /// GPU read facts keyed by the Storage provider token, never its spelling.
    pub providers: Vec<Declaration>,
    pub symbols: Vec<SymbolCodec>,
    /// Fallback geometric run-maintenance ratio for relations without an override.
    pub ratio: usize,
    /// Per declaration: relation-order rows and candidate storage.
    pub relations: Vec<DeviceRelation>,
    /// Per `Program::layouts` entry, canonical layouts included.
    pub layouts: Vec<DeviceState>,
    /// Per `Program::delta_layouts` entry.
    pub delta_layouts: Vec<DeviceState>,
    /// Per `Program::negations` entry: the prepared negative key set.
    pub negations: Vec<DeviceState>,
    pub scratch: DeviceScratch,
}

/// Authored codec declaration; device storage copies its interned identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolCodec {
    pub logical: Type,
    pub logical_type_id: Option<cq_syntax::LogicalTypeId>,
    pub codec_id: cq_lang_structures::CodecId,
    pub codec: Type,
}
record!(SymbolCodec {
    logical: Type,
    logical_type_id: Option<cq_syntax::LogicalTypeId>,
    codec_id: cq_lang_structures::CodecId,
    codec: Type
});
/// Relation-order packed rows: EDB upload, rule candidates and output decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceRelation {
    /// Override of `DeviceStorage::ratio`; subtree aliases inherit their owner's override.
    pub ratio: Option<usize>,
    /// Relation-order logical/storage columns and authored codecs for delta views.
    pub input: InputSchema,
    pub word: Type,
    pub packing: Expr,
    /// Container of one round's candidate batches, before admission.
    pub candidates: Type,
    pub candidates_init: Expr,
    /// Scratch arena owning the candidate batches of this relation's holes.
    pub arena: Type,
    pub arena_init: Expr,
    /// How NEW is realized: `fresh_run` builds the `next` provider directly
    /// from admission's fresh rows, so `next_init` is only its declared empty
    /// value and is never printed.
    pub next: Ident,
    /// One certified admitted-row order per publication, shared by all views.
    pub admitted_orders: Vec<DeviceAdmittedOrder>,
    /// Relation-order delta references this certified order.
    pub relation_order: usize,
    /// Candidate relation order is `canonical` or requires `permutation`.
    pub candidate_order: Ident,
    /// Relation output field to canonical packed field, without device reordering.
    pub output_permutation: Vec<usize>,
}
/// A construction certificate rooted in canonical admission's sorted unique batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceAdmittedOrder {
    pub columns: Vec<usize>,
    /// Destination position to canonical input position, recorded once.
    pub permutation: Vec<usize>,
    /// `sorted_unique` adopts canonical order; `unique_permutation` sorts once.
    pub certificate: Ident,
}
/// The maintained backing state of one device provider and its empty view.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceState {
    /// Complete-key physical row order; logical lookup prefixes remain in Layout.
    pub input: InputSchema,
    pub token: Ident,
    pub provider: Type,
    pub word: Type,
    pub offset: Type,
    /// Full-key set positions are unit offsets, not a materialized offset lane.
    pub offset_layout: Ident,
    /// Full-row keys carry no item columns and need no item-source map.
    pub item_sources: Ident,
    /// Ordinary full-key set construction and encoded key-prefix reads.
    pub construction: Ident,
    pub read: Ident,
    pub packing: Expr,
    /// Significant low-bit window, derived only from the declared codec schema.
    pub active_bits: Expr,
    /// Native scalar keys or stable lane pairs, never value-inspected selection.
    pub sort: Ident,
    /// Index into the relation's admitted_orders; negative projections have none.
    pub admitted_order: Option<usize>,
    pub state: Type,
    /// Resolved maintenance and auxiliary launch parameters, consumed verbatim.
    pub ratio: usize,
    pub radix_bits: u32,
    pub merge_tile_rows: u32,
    pub block_threads: u32,
    pub permutation_threads: u32,
    pub state_init: Expr,
    pub init: Expr,
}
/// Scratch lifetimes: `arenas` names the scope owning candidate arenas and
/// `release` the boundary after which cached scratch and unused pool storage
/// return to the device. `first_launch` says how a writer without a count gets
/// room: estimated from its `inputs`, or not at all, so that it may have to
/// `count` its output first and run again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceScratch {
    pub arenas: Ident,
    pub release: Ident,
    pub first_launch: Ident,
}
record!(DeviceStorage {
    providers: Vec<Declaration>,
    symbols: Vec<SymbolCodec>,
    ratio: usize,
    relations: Vec<DeviceRelation>,
    layouts: Vec<DeviceState>,
    delta_layouts: Vec<DeviceState>,
    negations: Vec<DeviceState>,
    scratch: DeviceScratch
});
record!(DeviceRelation {
    ratio: Option<usize>,
    input: InputSchema,
    word: Type,
    packing: Expr,
    candidates: Type,
    candidates_init: Expr,
    arena: Type,
    arena_init: Expr,
    next: Ident,
    admitted_orders: Vec<DeviceAdmittedOrder>,
    relation_order: usize,
    candidate_order: Ident,
    output_permutation: Vec<usize>
});
record!(DeviceAdmittedOrder {
    columns: Vec<usize>,
    permutation: Vec<usize>,
    certificate: Ident
});
record!(DeviceState {
    input: InputSchema,
    token: Ident,
    provider: Type,
    word: Type,
    offset: Type,
    offset_layout: Ident,
    item_sources: Ident,
    construction: Ident,
    read: Ident,
    packing: Expr,
    active_bits: Expr,
    sort: Ident,
    admitted_order: Option<usize>,
    state: Type,
    ratio: usize,
    radix_bits: u32,
    merge_tile_rows: u32,
    block_threads: u32,
    permutation_threads: u32,
    state_init: Expr,
    init: Expr
});
record!(DeviceScratch {
    arenas: Ident,
    release: Ident,
    first_launch: Ident
});
/// Concrete providers for one relation, indexed by source declaration order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Providers {
    /// Index of this relation's canonical member of `Program::layouts`;
    /// `None` exactly for a DL-Specialize view, which has no admission.
    pub canonical: Option<usize>,
    /// Delta/next row buffers (`rows_vec` unless a refinement declares another token).
    pub delta: Provider,
    pub next: Provider,
    pub delta_init: Expr,
    pub next_init: Expr,
}
impl Providers {
    /// The canonical layout index of a relation that is not a view.
    pub fn canonical_layout(&self) -> usize {
        self.canonical
            .expect("WF-DL-Storage: a non-view relation has a canonical layout")
    }
}
/// Formal rule DL-LayoutProtocol: checked maintenance operations are independent of provider spelling.
/// `GroupedMap` is `entry(key).or_default().push(value)`; `Set` is a set of
/// all-column keys with no payload (`insert`, `contains`, `extend`);
/// `Bulk` is `push(key, value)` / `extend_from` with exact membership.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutProtocol {
    GroupedMap,
    Set,
    Bulk,
}
impl text::Text for LayoutProtocol {
    fn parse_text(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        match name.to_string().as_str() {
            "grouped_map" => Ok(Self::GroupedMap),
            "set" => Ok(Self::Set),
            "bulk" => Ok(Self::Bulk),
            _ => Err(syn::Error::new_spanned(
                name,
                "unknown layout maintenance protocol",
            )),
        }
    }
    fn text(&self) -> proc_macro2::TokenStream {
        match self {
            Self::GroupedMap => quote::quote!(grouped_map),
            Self::Set => quote::quote!(set),
            Self::Bulk => quote::quote!(bulk),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub relation: Ident,
    pub columns: Vec<usize>,
    pub key: usize,
    pub provider: Provider,
    /// Recorded hasher state, `none` for unhashed tokens.
    pub hasher: Hasher,
    pub maintenance: Ident,
    pub protocol: LayoutProtocol,
    /// `Some` exactly for a layout of a DL-Specialize view (maintenance `view_of_base`).
    pub view: Option<ViewLayout>,
}
/// How a view layout is realized. `base: None` is a filtered layout of the
/// view, fed with the rows its view holes compute from its base
/// (DL-FilterView). `base: Some(i)` is the subtree of the base relation's
/// layout `layouts[i]` (`delta_layouts[i]` for a delta layout) whose columns
/// start with the view's constant positions (DL-SubtreeView).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewLayout {
    pub base: Option<usize>,
}
/// Maintenance of every view layout: never published on its own, maintained
/// inside its base relation's publication transaction.
pub const VIEW_OF_BASE: &str = "view_of_base";
impl Program {
    /// DL-FilterView: whether `relation` is a view whose rows are maintained
    /// from its base (by Round view holes): a view with columns (a zero-column
    /// view is a DL-ViewGuard proposition) not realized entirely as subtrees,
    /// i.e. one with no layout or with a filtered layout.
    pub fn filtered_view(&self, relation: &Ident) -> bool {
        let source = &self.seminaive.strata.source;
        if source.view(relation).is_none() || source.guard(relation) {
            return false;
        }
        let name = symbol_name(relation);
        let mut layouts = self
            .layouts
            .iter()
            .chain(&self.delta_layouts)
            .filter(|layout| symbol_name(&layout.relation) == name)
            .peekable();
        layouts.peek().is_none()
            || layouts.any(|layout| matches!(layout.view, Some(ViewLayout { base: None })))
    }
    /// The lookup key sets recorded for the read at (`variant`, `position`).
    pub fn lookups(&self, variant: usize, position: usize) -> impl Iterator<Item = &[usize]> {
        self.demands
            .iter()
            .filter(move |demand| demand.variant == variant && demand.position == position)
            .map(|demand| demand.columns.as_slice())
    }
    /// Copy each demand's binding from its read again, after a rewrite
    /// rebinds reads (DL-LookupDemand); the contract checks the result.
    pub fn rebind_demands(&mut self) {
        for demand in &mut self.demands {
            if let Some(read) = self
                .reads
                .iter()
                .find(|read| read.variant == demand.variant && read.position == demand.position)
            {
                demand.kind = read.kind.clone();
                demand.index = read.index;
            }
        }
    }
}
/// DL-ViewGuard: the read kinds of a zero-column view occurrence.
/// It has no layout; its read records the view relation as `index`, no
/// columns, and whether the occurrence is the variant's delta position.
pub const FULL_GUARD: &str = "full_guard";
pub const DELTA_GUARD: &str = "delta_guard";
/// The guard read kind of a zero-column view occurrence.
pub fn guard_kind(delta: bool) -> Ident {
    Ident::new(
        if delta { DELTA_GUARD } else { FULL_GUARD },
        proc_macro2::Span::call_site(),
    )
}
/// Whether a read kind is a DL-ViewGuard read, and if so whether it is the delta one.
pub fn guard_read(kind: &Ident) -> Option<bool> {
    if kind == FULL_GUARD {
        Some(false)
    } else if kind == DELTA_GUARD {
        Some(true)
    } else {
        None
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub variant: usize,
    pub position: usize,
    pub kind: Ident,
    pub index: usize,
    pub columns: Vec<usize>,
}
/// Formal rule DL-LookupDemand (record): one lookup key set of a planned rule
/// hole's positive occurrence, in source column ordinals (sorted, distinct).
/// `variant`/`position` name the read; `kind`/`index` copy its binding and
/// `relation` is the relation it reads (the base relation of a delta).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Demand {
    pub variant: usize,
    pub position: usize,
    pub kind: Ident,
    pub index: usize,
    pub relation: Ident,
    pub columns: Vec<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Negative {
    pub component: usize,
    pub relation: usize,
    pub columns: Vec<usize>,
    pub filters: Vec<(usize, Expr)>,
    pub equalities: Vec<(usize, usize)>,
    /// Key-set provider, spelled over [`negative_schema`].
    pub provider: Provider,
    /// Recorded hasher state of the key set.
    pub hasher: Hasher,
}
impl Negative {
    /// Whether both records describe the same logical projection, whatever
    /// provider realizes it.
    pub fn same_projection(&self, other: &Self) -> bool {
        self.component == other.component
            && self.relation == other.relation
            && self.columns == other.columns
            && self.filters == other.filters
            && self.equalities == other.equalities
    }
}
/// Key and payload schema of every negation key set: the inferred key row `_`
/// (the hole's projected row) and no payload.
pub fn negative_schema() -> (Type, Type) {
    (syn::parse_quote!(_), syn::parse_quote!(()))
}
/// The default negation key set: the base `hash_set` token with the Fx hasher.
pub fn default_key_set() -> (Provider, Hasher) {
    let token = provider::hash_set();
    let (key, payload) = negative_schema();
    let ty =
        provider::spell(&token, &key, &payload, Hasher::Fx).expect("hash_set spells the Fx hasher");
    (
        Provider {
            token: token.token,
            ty,
        },
        Hasher::Fx,
    )
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub insertion: Ident,
    pub negation_keys: Ident,
}
record!(Program { seminaive: seminaive::Program, tokens: Vec<provider::Token>, providers: Vec<Providers>, layouts: Vec<Layout>, delta_layouts: Vec<Layout>, reads: Vec<Read>, demands: Vec<Demand>, negations: Vec<Negative>, policy: Policy, device: Option<DeviceStorage> });
record!(Providers {
    canonical: Option<usize>,
    delta: Provider,
    next: Provider,
    delta_init: Expr,
    next_init: Expr
});
record!(Layout { relation: Ident, columns: Vec<usize>, key: usize, provider: Provider, hasher: Hasher, maintenance: Ident, protocol: LayoutProtocol, view: Option<ViewLayout> });
record!(ViewLayout { base: Option<usize> });
/// Key and payload row types of a layout of `declaration` (its recorded schema).
pub fn layout_schema(
    declaration: &cq_syntax::RelationDecl,
    columns: &[usize],
    key: usize,
) -> (Type, Type) {
    let types: Vec<_> = columns
        .iter()
        .map(|&column| &declaration.columns[column].ty)
        .collect();
    let (keys, values) = types.split_at(key);
    (
        syn::parse_quote!((#(#keys,)*)),
        syn::parse_quote!((#(#values,)*)),
    )
}
/// The full row type of `declaration`, the schema of its row buffers.
pub fn row_type(declaration: &cq_syntax::RelationDecl) -> Type {
    let types = declaration.columns.iter().map(|column| &column.ty);
    syn::parse_quote!((#(#types,)*))
}
record!(Read { variant: usize, position: usize, kind: Ident, index: usize, columns: Vec<usize> });
record!(Demand { variant: usize, position: usize, kind: Ident, index: usize, relation: Ident, columns: Vec<usize> });
record!(Negative { component: usize, relation: usize, columns: Vec<usize>, filters: Vec<(usize, Expr)>, equalities: Vec<(usize, usize)>, provider: Provider, hasher: Hasher });
record!(Policy {
    insertion: Ident,
    negation_keys: Ident
});

pub use seminaive::Analysis;
/// An occurrence's physical columns and key length, and whether it is a
/// DL-KeyFactorization read: a factored delta root scans an unkeyed delta layout in
/// its J ++ P order, so each J group is contiguous. When J ++ P is the
/// declaration order the direct delta already is that order (no layout; hand
/// kernels bound to the direct delta keep their input).
pub fn read_columns(
    variant: &seminaive::Variant,
    position: usize,
    atom: &cq_syntax::Atom,
    bound: &BTreeSet<String>,
) -> (Vec<usize>, usize, bool) {
    if position == 0
        && variant.factorize_delta
        && let Some(columns) = seminaive::factorized_delta(variant)
    {
        let direct = columns.iter().copied().eq(0..columns.len());
        return (columns, 0, !direct);
    }
    let (mut columns, key) = key_columns(atom, bound);
    if position != 0 && key < columns.len() {
        // Keep the equality prefix; order each matching group by the fresh
        // field compared to a parent. Only the suffix may be permuted.
        let is_parent = |id: &proc_macro2::Ident| {
            bound.contains(&symbol_name(id)) || variant.query.body.iter().take(position).any(|item| {
                let pattern = match item {
                    BodyItem::Let(binding) => &binding.pattern,
                    BodyItem::For(binding) => &binding.pattern,
                    _ => return false,
                };
                cq_syntax::rust::bindings(pattern).contains(id)
            })
        };
        for item in &variant.query.body {
            let BodyItem::Constraint(condition) = item else { continue };
            let mut first = None;
            condition.column_bounds(&mut |lo, hi, _| {
                if first.is_some() { return; }
                for (field, parent) in [(lo, hi), (hi, lo)] {
                    if let Some(index) = columns[key..].iter().position(|&column|
                        cq_syntax::rust::variable(&atom.args[column]) == Some(field))
                        && is_parent(parent)
                    {
                        first = Some(index);
                        break;
                    }
                }
            });
            if let Some(first) = first {
                columns[key..=key + first].rotate_right(1);
                break;
            }
        }
    }
    (columns, key, false)
}
/// Formal rule DL-Available: the names bound before each emitted position of
/// a variant, in its checked occurrence order. A positive atom binds its
/// variables and a `let` or `for` binds its pattern; nothing else binds.
/// `visit` receives the emitted position, its order entry, the source item
/// read there (DL-RejoinPayload's re-read is the changing occurrence again) and the
/// names bound before it. The Storage producer and checker share this walk.
pub fn walk<'a>(
    query: &'a Query,
    variant: &seminaive::Variant,
    mut visit: impl FnMut(usize, usize, &'a BodyItem, &BTreeSet<String>) -> syn::Result<()>,
) -> syn::Result<()> {
    let mut bound = BTreeSet::new();
    for (position, &entry) in seminaive::variant_order(query, variant)?
        .iter()
        .enumerate()
    {
        let item = &query.body[variant.source_occurrence(entry)];
        visit(position, entry, item, &bound)?;
        match item {
            BodyItem::Positive { atom } => bound.extend(atom.variables().map(symbol_name)),
            BodyItem::Let(binding) => {
                bound.extend(rust::bindings(&binding.pattern).iter().map(symbol_name));
            }
            BodyItem::For(binding) => {
                bound.extend(rust::bindings(&binding.pattern).iter().map(symbol_name));
            }
            _ => {}
        }
    }
    Ok(())
}
/// Whether the leading columns of `columns` are each key set of `demands`
/// (each sorted).
pub fn leads(columns: &[usize], demands: &[&[usize]]) -> bool {
    demands.iter().all(|demand| {
        demand.len() <= columns.len()
            && columns[..demand.len()]
                .iter()
                .all(|column| demand.binary_search(column).is_ok())
    })
}
pub mod contract {
    use super::*;
    /// Formal rule WF-DL-Storage: admissible bindings, layouts and total maintenance.
    pub fn check(program: &Program) -> syn::Result<Analysis> {
        let analysis = seminaive::contract::check(&program.seminaive)?;
        if let Some(device) = &program.device {
            ensure(
                device.ratio >= 2
                    && device.relations.iter().all(|relation| relation.ratio.is_none_or(|ratio| ratio >= 2)),
                program,
                "device maintenance ratio must be at least two",
            )?;
            for (index, symbol) in device.symbols.iter().enumerate() {
                ensure(
                    symbol.logical_type_id.is_some()
                        && !device.symbols[..index]
                            .iter()
                            .any(|previous| previous.logical_type_id == symbol.logical_type_id),
                    program,
                    "duplicate logical symbol type",
                )?;
                ensure(
                    program
                        .seminaive
                        .strata
                        .source
                        .declarations
                        .iter()
                        .any(|declaration| {
                            declaration
                                .columns
                                .iter()
                                .any(|column| column.logical_type_id == symbol.logical_type_id)
                        }),
                    program,
                    "symbol type does not occur in a relation",
                )?;
            }
            // Device records cover their Storage vectors and realize the
            // recorded layout providers; the device refinement checks the rest.
            let realizes = |states: &[DeviceState], layouts: &[Layout]| {
                states.len() == layouts.len()
                    && states
                        .iter()
                        .zip(layouts)
                        .all(|(state, layout)| state.provider == layout.provider.ty)
            };
            ensure(
                device.relations.len() == program.seminaive.strata.source.declarations.len()
                    && realizes(&device.layouts, &program.layouts)
                    && realizes(&device.delta_layouts, &program.delta_layouts)
                    && device.negations.len() == program.negations.len(),
                program,
                "device records must cover every relation, layout and negative key set",
            )?;
            for (index, declaration) in device.providers.iter().enumerate() {
                ensure(
                    !device.providers[..index]
                        .iter()
                        .any(|previous| previous.token == declaration.token)
                        && program
                            .tokens
                            .iter()
                            .any(|token| token.token == declaration.token)
                        && declaration.facts.abi.is_some(),
                    program,
                    "device provider declarations require unique declared Storage tokens and a native ABI",
                )?;
            }
            let declared = |token: &Ident| {
                device
                    .providers
                    .iter()
                    .any(|declaration| declaration.token == *token)
            };
            let schema_matches =
                |input: &InputSchema, columns: &[&cq_syntax::ColumnDecl], keys: usize| {
                    input.key_count == keys
                        && input.columns.len() == columns.len()
                        && input.columns.iter().zip(columns).all(|(input, logical)| {
                            input.logical_type_id.is_some()
                                && input.logical_type_id == logical.logical_type_id
                        })
                };
            for (index, (relation, declaration)) in device
                .relations
                .iter()
                .zip(&program.seminaive.strata.source.declarations)
                .enumerate()
            {
                let columns = declaration.columns.iter().collect::<Vec<_>>();
                ensure(
                    schema_matches(&relation.input, &columns, columns.len()),
                    program,
                    "device relation input must record its complete logical schema",
                )?;
                if seminaive::has_delta(&program.seminaive.strata.source, declaration) {
                    ensure(
                        program
                            .providers
                            .get(index)
                            .is_some_and(|provider| declared(&provider.delta.token)),
                        program,
                        "device delta provider must have declared GPU facts",
                    )?;
                }
            }
            for (state, layout) in device
                .layouts
                .iter()
                .zip(&program.layouts)
                .chain(device.delta_layouts.iter().zip(&program.delta_layouts))
            {
                let relation = analysis
                    .positions
                    .get(&symbol_name(&layout.relation))
                    .and_then(|&index| program.seminaive.strata.source.declarations.get(index))
                    .ok_or_else(|| {
                        syn::Error::new_spanned(layout, "unknown device layout relation")
                    })?;
                let columns = layout
                    .columns
                    .iter()
                    .filter_map(|&column| relation.columns.get(column))
                    .collect::<Vec<_>>();
                ensure(
                    declared(&state.token)
                        && state.token == layout.provider.token
                        && columns.len() == layout.columns.len()
                        && schema_matches(&state.input, &columns, columns.len()),
                    program,
                    "device full-key input and token must match its recorded logical layout",
                )?;
            }
            for (state, negative) in device.negations.iter().zip(&program.negations) {
                let relation = program
                    .seminaive
                    .strata
                    .source
                    .declarations
                    .get(negative.relation)
                    .ok_or_else(|| {
                        syn::Error::new_spanned(negative, "unknown device negative relation")
                    })?;
                let columns = negative
                    .columns
                    .iter()
                    .filter_map(|&column| relation.columns.get(column))
                    .collect::<Vec<_>>();
                ensure(
                    declared(&state.token)
                        && columns.len() == negative.columns.len()
                        && schema_matches(&state.input, &columns, columns.len()),
                    program,
                    "device negative input must match its recorded logical projection",
                )?;
            }
        }
        provider::check_table(&program.tokens)?;
        ensure(
            program.providers.len() == program.seminaive.strata.source.declarations.len(),
            program,
            "storage providers must cover every declaration in declaration order",
        )?;
        for (index, (provider, declaration)) in program
            .providers
            .iter()
            .zip(&program.seminaive.strata.source.declarations)
            .enumerate()
        {
            ensure(
                provider.delta == provider.next,
                provider,
                "delta and next providers must have the same type for move publication",
            )?;
            // Row buffers are unhashed; the payload schema is empty.
            let rows = row_type(declaration);
            let unit: Type = syn::parse_quote!(());
            provider::check_instance(&program.tokens, &provider.delta, &rows, &unit, Hasher::None)?;
            // Formal rule DL-Canonical: one member of the relation's own full
            // layouts, keyed by every column when admission, an output or a
            // frozen-key scan reads it; no separate membership store. A view
            // has none: it is never admitted, returned or negated.
            if program.seminaive.strata.source.view(&declaration.name).is_some() {
                ensure(
                    provider.canonical.is_none(),
                    provider,
                    "a view has no canonical layout",
                )?;
                continue;
            }
            let canonical = provider.canonical.and_then(|index| program.layouts.get(index));
            let complete_key = analysis.component[index].is_some()
                || program
                    .seminaive
                    .strata
                    .source
                    .outputs
                    .iter()
                    .any(|output| *output == declaration.name)
                || program
                    .negations
                    .iter()
                    .any(|negative| negative.relation == index);
            ensure(
                canonical.is_some_and(|layout| {
                    analysis.positions.get(&symbol_name(&layout.relation)) == Some(&index)
                        && (!complete_key || layout.key == declaration.arity())
                }),
                provider,
                "canonical must name one of the relation's full layouts, keyed by every column when the relation is derived, returned or negated",
            )?;
            if declaration.value.is_some() {
                let empty: Expr = syn::parse_quote!(::std::vec::Vec::new());
                ensure(
                    provider.delta.token == provider::ROWS_VEC
                        && provider.delta_init == empty
                        && provider.next_init == empty,
                    provider,
                    "EDB providers must retain defaults for unused IDB storage fields",
                )?;
            }
        }
        layouts::check(program, &analysis)?;
        let p = &program.policy;
        ensure(
            p.insertion == "all_columns" && p.negation_keys == "borrowed",
            program,
            "unsupported storage insertion or negation semantics",
        )?;
        Ok(analysis)
    }
}
pub fn check_rewrite(source: &Program, target: &Program) -> syn::Result<()> {
    contract::check(source)?;
    contract::check(target)?;
    check_rewrite_admitted(source, target)
}
// The stage runner has already checked both language contracts.
fn check_rewrite_admitted(source: &Program, target: &Program) -> syn::Result<()> {
    ensure(
        source.seminaive == target.seminaive && source.policy == target.policy,
        target,
        "storage rewrite changed its seminaive base program",
    )?;
    // DL-LookupDemand: the planned lookups are facts of the holes, not of the
    // representation; a rewrite may rebind them (checked by the contract) but
    // neither adds nor drops one.
    ensure(
        source.demands.len() == target.demands.len()
            && source.demands.iter().zip(&target.demands).all(|(before, after)| {
                before.variant == after.variant
                    && before.position == after.position
                    && before.columns == after.columns
            }),
        target,
        "storage rewrite changed the recorded lookup demands",
    )
}
/// The rewrite callback assumes `cq_stage::run` checked both contracts.
/// Standalone callers must use the public free [`check_rewrite`] function.
impl cq_stage::Language for Program {
    fn check(&self) -> syn::Result<()> {
        contract::check(self).map(|_| ())
    }
    fn check_rewrite(source: &Self, target: &Self) -> syn::Result<()> {
        check_rewrite_admitted(source, target)
    }
}
