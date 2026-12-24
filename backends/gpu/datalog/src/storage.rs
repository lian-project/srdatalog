//! Device realizations of the existing checked Datalog storage records.
//!
//! At the printer boundary, `FullStates` records and independently checks
//! physical full-state ownership. Logical prefix lengths remain in Storage
//! and Round bindings; canonical layouts retain ownership. Only compatible
//! full states coalesce, never delta or negative-projection lifetimes.
use cq_datalog_support::ensure;
use cq_lang_datalog_storage::{
    self as storage, DeviceAdmittedOrder, DeviceRelation, DeviceScratch, DeviceState, DeviceStorage, Hasher,
    LayoutProtocol, Program, Provider, Providers, SymbolCodec, provider,
};
use cq_lang_structures::provider::{CodecId, InputColumn, InputSchema, intern_codecs};
use proc_macro2::TokenStream;
use quote::quote;
use syn::{Expr, Ident, Type};

/// Authored logical identities and their host-codec declarations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Symbols(pub Vec<SymbolCodec>);

impl syn::parse::Parse for Symbols {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        if input.is_empty() {
            return Ok(Self::default());
        }
        let name: syn::Ident = input.parse()?;
        if name != "symbols" {
            return Err(syn::Error::new_spanned(
                name,
                "expected symbols(T => Codec, ...)",
            ));
        }
        let content;
        syn::parenthesized!(content in input);
        let mut columns: Vec<InputColumn> = Vec::new();
        while !content.is_empty() {
            let logical_type_id = if content.peek(syn::token::Bracket) {
                let id;
                syn::bracketed!(id in content);
                let value = id.parse::<syn::LitInt>()?.base10_parse::<u32>()?;
                if !id.is_empty() {
                    return Err(id.error("expected one logical type id"));
                }
                Some(cq_syntax::LogicalTypeId(value))
            } else {
                None
            };
            let ty: Type = content.parse()?;
            content.parse::<syn::Token![=>]>()?;
            let codec_id = if content.peek(syn::token::Bracket) {
                let id;
                syn::bracketed!(id in content);
                let value = id.parse::<syn::LitInt>()?.base10_parse::<u32>()?;
                if !id.is_empty() {
                    return Err(id.error("expected one codec id"));
                }
                Some(CodecId(value))
            } else {
                None
            };
            let codec: Type = content.parse()?;
            if logical_type_id.is_some()
                && columns
                    .iter()
                    .any(|column| column.logical_type_id == logical_type_id)
            {
                return Err(syn::Error::new_spanned(ty, "duplicate symbol type"));
            }
            columns.push(InputColumn {
                storage: ty.clone(),
                logical: ty,
                logical_type_id,
                codec_id,
                codec: Some(codec),
            });
            if content.is_empty() {
                break;
            }
            content.parse::<syn::Token![,]>()?;
        }
        if !input.is_empty() {
            return Err(input.error("unexpected device_storage arguments"));
        }
        intern_codecs(&mut columns)?;
        Ok(Self(
            columns
                .into_iter()
                .map(|column| SymbolCodec {
                    logical: column.logical,
                    logical_type_id: column.logical_type_id,
                    codec_id: column.codec_id.expect("declared codec was interned"),
                    codec: column.codec.expect("symbol declarations have codecs"),
                })
                .collect(),
        ))
    }
}
struct Advice {
    symbols: Symbols,
    ratio: usize,
    ratios: Vec<(Ident, usize)>,
    first_launch: Ident,
}

/// The policies a first launch may record.
fn first_launch(policy: &Ident) -> bool {
    policy == "inputs" || policy == "count"
}

fn parse_ratio(input: syn::parse::ParseStream<'_>) -> syn::Result<usize> {
    let literal: syn::LitInt = input.parse()?;
    let ratio = literal.base10_parse()?;
    ensure(ratio >= 2, &literal, "device maintenance ratio must be at least two")?;
    Ok(ratio)
}

impl syn::parse::Parse for Advice {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let mut advice = Self {
            symbols: Symbols::default(),
            ratio: 4,
            ratios: Vec::new(),
            first_launch: syn::parse_quote!(inputs),
        };
        let mut seen_first_launch = false;
        let mut seen_symbols = false;
        let mut seen_ratio = false;
        let mut seen_ratios = false;
        while !input.is_empty() {
            let name: syn::Ident = input.parse()?;
            let content;
            syn::parenthesized!(content in input);
            match name.to_string().as_str() {
                "symbols" if !seen_symbols => {
                    let tokens: TokenStream = content.parse()?;
                    advice.symbols = syn::parse2(quote!(symbols(#tokens)))?;
                    seen_symbols = true;
                }
                "ratio" if !seen_ratio => {
                    advice.ratio = parse_ratio(&content)?;
                    if !content.is_empty() {
                        return Err(content.error("unexpected ratio contents"));
                    }
                    seen_ratio = true;
                }
                "ratios" if !seen_ratios => {
                    while !content.is_empty() {
                        let relation: Ident = content.parse()?;
                        content.parse::<syn::Token![=>]>()?;
                        advice.ratios.push((relation, parse_ratio(&content)?));
                        if !content.is_empty() {
                            content.parse::<syn::Token![,]>()?;
                        }
                    }
                    seen_ratios = true;
                }
                "first_launch" if !seen_first_launch => {
                    advice.first_launch = content.parse()?;
                    ensure(first_launch(&advice.first_launch) && content.is_empty(), &advice.first_launch,
                        "expected first_launch(inputs) or first_launch(count)")?;
                    seen_first_launch = true;
                }
                _ => {
                    return Err(syn::Error::new_spanned(
                        name,
                        "expected unique symbols(...), ratio(...), ratios(Rel => n, ...) or first_launch(...) advice",
                    ));
                }
            }
            if !input.is_empty() {
                input.parse::<syn::Token![,]>()?;
            }
        }
        Ok(advice)
    }
}

impl Symbols {
    fn declaration(&self, id: Option<cq_syntax::LogicalTypeId>) -> Option<&SymbolCodec> {
        let id = id?;
        self.0
            .iter()
            .find(|symbol| symbol.logical_type_id == Some(id))
    }

    pub fn codec(&self, id: Option<cq_syntax::LogicalTypeId>) -> Option<&Type> {
        self.declaration(id).map(|symbol| &symbol.codec)
    }

    pub fn device_type(&self, column: &cq_syntax::ColumnDecl) -> Type {
        let ty = &column.ty;
        match self.codec(column.logical_type_id) {
            Some(codec) => syn::parse_quote!(::gpu_relational_runtime::Symbol<#ty, #codec>),
            None => ty.clone(),
        }
    }

    fn input(&self, logical: &[&cq_syntax::ColumnDecl], key_count: usize) -> InputSchema {
        InputSchema {
            key_count,
            columns: logical
                .iter()
                .map(|column| InputColumn {
                    logical: column.ty.clone(),
                    logical_type_id: column.logical_type_id,
                    storage: self.device_type(column),
                    codec_id: self
                        .declaration(column.logical_type_id)
                        .map(|symbol| symbol.codec_id),
                    codec: self.codec(column.logical_type_id).cloned(),
                })
                .collect(),
            fixed: Vec::new(),
        }
    }

    /// Resolve authored, unnumbered advice against the declaration table once.
    fn intern(&mut self, program: &Program) -> syn::Result<()> {
        if self.0.iter().any(|symbol| symbol.logical_type_id.is_none()) {
            let mut declarations = program.seminaive.strata.source.declarations.clone();
            let mut advice: cq_syntax::RelationDecl = syn::parse_quote!(relation __cq_symbols(););
            for symbol in &self.0 {
                let ty = &symbol.logical;
                let mut column: cq_syntax::ColumnDecl = syn::parse_quote!(__cq_symbol: #ty);
                column.logical_type_id = symbol.logical_type_id;
                advice.columns.push(column);
            }
            declarations.push(advice);
            cq_syntax::intern_logical_types(&mut declarations)?;
            for (symbol, column) in self.0.iter_mut().zip(&declarations.last().unwrap().columns) {
                symbol.logical_type_id = column.logical_type_id;
            }
        }
        self.validate(program)
    }

    fn validate(&self, program: &Program) -> syn::Result<()> {
        for (index, symbol) in self.0.iter().enumerate() {
            if self.0[..index]
                .iter()
                .any(|previous| previous.logical_type_id == symbol.logical_type_id)
            {
                return Err(syn::Error::new_spanned(
                    &symbol.logical,
                    "symbol declarations require unique logical types",
                ));
            }
            let ty = &symbol.logical;
            if !program
                .seminaive
                .strata
                .source
                .declarations
                .iter()
                .any(|declaration| {
                    declaration.columns.iter().any(|column| {
                        symbol.logical_type_id.is_some()
                            && column.logical_type_id == symbol.logical_type_id
                    })
                })
            {
                return Err(syn::Error::new_spanned(
                    ty,
                    "symbol logical type id does not occur in a relation",
                ));
            }
        }
        Ok(())
    }

    /// Formal rule DL-DeviceSymbols: codecs are the declared logical-type map,
    /// independent of opaque provider spelling and generic arguments.
    pub fn from_program(program: &Program) -> syn::Result<Self> {
        let advice = program
            .device
            .as_ref()
            .ok_or_else(|| syn::Error::new_spanned(program, "missing device storage advice"))?;
        let symbols = Self(advice.symbols.clone());
        symbols.validate(program)?;
        Ok(symbols)
    }
}

/// Carry a compact, deterministic name through the checked IR. The printer
/// defines it once from the same column tuple; rustc still derives the width
/// from `Scalar`, including user type aliases and codec storage types.
pub fn word_type<'a>(types: impl IntoIterator<Item = &'a Type>) -> syn::Result<Type> {
    Ok(alias_type("word", types))
}

fn alias_type<'a>(kind: &str, types: impl IntoIterator<Item = &'a Type>) -> Type {
    let types = types.into_iter();
    // Quoting parsed types normalizes whitespace; tuple punctuation preserves
    // column boundaries and order. Fixed FNV-1a avoids process/toolchain seeds.
    let text = quote!((#(#types,)* )).to_string();
    let hash = text.bytes().fold(0xcbf29ce484222325u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3)
    });
    let name = quote::format_ident!("__cq_gpu_{kind}_{hash:016x}");
    syn::parse_quote!(#name)
}

/// Define the native word only at the final printer boundary. Rustc resolves
/// scalar metadata and selects the scalar or most-significant-first lane ABI.
pub(crate) fn word_definition<'a>(types: impl IntoIterator<Item = &'a Type>) -> syn::Result<Type> {
    let types: Vec<_> = types.into_iter().collect();
    let lanes = quote!({
        let bits = 0usize #(+ <#types as ::gpu_relational_runtime::Scalar>::COLUMN.bits() as usize)*;
        let lanes = bits.div_ceil(64);
        if lanes == 0 { 1 } else { lanes }
    });
    syn::parse2(quote!(<::gpu_relational_runtime::pack::WordWidth<
        #lanes, { (#lanes) <= 2 }
    > as ::gpu_relational_runtime::pack::NativeWord>::Word))
}

/// Ordinary complete-row key index in its recorded physical column order.
pub fn layout_type(types: &[&Type]) -> Type {
    alias_type("layout_type", types.iter().copied())
}

/// Layout aliases also keep repeated providers and initializers compact.
pub(crate) fn layout_definition(types: &[&Type]) -> Type {
    let word = word_type(types.iter().copied()).expect("scalar word quotation");
    syn::parse_quote!(::gpu_relational_runtime::RadixLayout<(#(#types,)*), (), #word, u64, ()>)
}

/// The device layout token covers maintained layouts and relation-order views.
pub const RADIX_RELATION: &str = "radix_relation";

fn device_tokens() -> [provider::Token; 1] {
    [provider::declared(
        RADIX_RELATION,
        provider::Spelling::Verbatim,
        Some(LayoutProtocol::Bulk),
        provider::Admission::None,
        false,
        provider::TaskHasher::Fx,
        &[],
        &[],
    )]
}

fn instance(token: &str, ty: Type) -> Provider {
    Provider {
        token: Ident::new(token, proc_macro2::Span::call_site()),
        ty,
    }
}

/// The default `rows_vec` buffer of a relation's full rows.
fn rows(types: &[&Type]) -> Provider {
    let token = provider::rows_vec();
    let ty = provider::spell(
        &token,
        &syn::parse_quote!((#(#types,)*)),
        &syn::parse_quote!(()),
        Hasher::None,
    )
    .expect("rows_vec spells unhashed rows");
    Provider {
        token: token.token,
        ty,
    }
}

/// The default Storage relation providers, keeping the source's canonical layout.
fn default_provider(types: &[&Type], canonical: Option<usize>) -> Providers {
    Providers {
        canonical,
        delta: rows(types),
        next: rows(types),
        delta_init: syn::parse_quote!(::std::vec::Vec::new()),
        next_init: syn::parse_quote!(::std::vec::Vec::new()),
    }
}

/// IDB delta and NEW are relation-order device views of fresh rows, so
/// publishing NEW as the next delta remains a move. EDB relations keep the
/// defaults required for their unused IDB fields.
fn device_provider(
    logical: &[&Type],
    device: &[&Type],
    edb: bool,
    canonical: Option<usize>,
    ratio: usize,
) -> syn::Result<Providers> {
    if edb {
        return Ok(default_provider(logical, canonical));
    }
    let view = layout_type(device);
    let init = empty_view(&view, ratio, 0, 32, 256);
    let view = instance(RADIX_RELATION, view);
    Ok(Providers {
        canonical,
        delta: view.clone(),
        next: view,
        delta_init: init.clone(),
        next_init: init,
    })
}

/// The default Storage layout: a layout keyed by every column is a `hash_set`,
/// otherwise a `hash_map`, both with the default Fx hasher.
fn default_layout(types: &[&Type], key: usize) -> (Provider, Hasher, LayoutProtocol) {
    let (keys, values) = types.split_at(key);
    let token = if values.is_empty() {
        provider::hash_set()
    } else {
        provider::hash_map()
    };
    let ty = provider::spell(
        &token,
        &syn::parse_quote!((#(#keys,)*)),
        &syn::parse_quote!((#(#values,)*)),
        Hasher::Fx,
    )
    .expect("base tokens spell the Fx hasher");
    let protocol = token
        .protocol
        .expect("base layout tokens declare a protocol");
    (
        Provider {
            token: token.token,
            ty,
        },
        Hasher::Fx,
        protocol,
    )
}

fn empty_view(provider: &Type, ratio: usize, radix_bits: u32, merge_tile_rows: u32, block_threads: u32) -> Expr {
    syn::parse_quote!(<#provider>::empty(
        __cq_gpu_pool.clone(), <#provider>::derive_packing()?,
        ::gpu_relational_runtime::RadixDirectoryRunParams {
            ratio: #ratio, radix_bits: #radix_bits,
            merge_tile_rows: #merge_tile_rows, block_threads: #block_threads
        }, __cq_gpu_active_bits)?)
}

pub(crate) fn active_bits(types: &[&Type]) -> Expr {
    syn::parse_quote!(0u32 #(+ <#types as ::gpu_relational_runtime::Scalar>::COLUMN.bits())*)
}

/// A full-key set in recorded physical order, with encoded-prefix reads.
fn device_state(provider: Type, input: InputSchema, ratio: usize) -> syn::Result<DeviceState> {
    let types = input
        .columns
        .iter()
        .map(|column| &column.storage)
        .collect::<Vec<_>>();
    let word = word_type(types.iter().copied())?;
    let active_bits = active_bits(&types);
    let state: Type = syn::parse_quote!(::gpu_relational_runtime::RadixDirectoryRun<#word, u64, ()>);
    let radix_bits = 16u32;
    let (merge_tile_rows, block_threads, permutation_threads) = (32u32, 256u32, 256u32);
    Ok(DeviceState {
        token: Ident::new(RADIX_RELATION, proc_macro2::Span::call_site()),
        input,
        packing: syn::parse_quote!(<#provider>::derive_packing()?),
        state_init: syn::parse_quote!(<#state>::new_set(__cq_gpu_pool.clone(), ::gpu_relational_runtime::RadixDirectoryRunParams {
            ratio: #ratio, radix_bits: #radix_bits, merge_tile_rows: #merge_tile_rows, block_threads: #block_threads
        }, #active_bits)?),
        init: syn::parse_quote!(<#provider>::publish(&__cq_gpu_state, __cq_gpu_packing.clone())?),
        provider,
        word,
        offset: syn::parse_quote!(u64),
        offset_layout: syn::parse_quote!(implicit_unit),
        item_sources: syn::parse_quote!(none),
        construction: syn::parse_quote!(full_key_set),
        read: syn::parse_quote!(key_prefix),
        active_bits,
        sort: syn::parse_quote!(native_keys_or_lanes),
        admitted_order: None,
        state,
        ratio,
        radix_bits,
        merge_tile_rows,
        block_threads,
        permutation_threads,
    })
}

fn device_relation(input: InputSchema) -> syn::Result<DeviceRelation> {
    let types = input
        .columns
        .iter()
        .map(|column| &column.storage)
        .collect::<Vec<_>>();
    let columns = types
        .iter()
        .map(|ty| quote!(<#ty as ::gpu_relational_runtime::Scalar>::COLUMN));
    let relation = DeviceRelation {
        ratio: None,
        word: word_type(types.iter().copied())?,
        packing: syn::parse_quote!(::gpu_relational_runtime::Packing::with_columns(&[#(#columns),*])?),
        candidates: syn::parse_quote!(::std::vec::Vec<::gpu_relational_runtime::CandidateBatch>),
        candidates_init: syn::parse_quote!(::std::vec::Vec::new()),
        arena: syn::parse_quote!(::gpu_relational_runtime::CandidateArena),
        arena_init: syn::parse_quote!(::gpu_relational_runtime::CandidateArena::new(
            __cq_gpu_pool.clone()
        )),
        next: syn::parse_quote!(fresh_run),
        admitted_orders: Vec::new(),
        relation_order: 0,
        candidate_order: syn::parse_quote!(canonical),
        output_permutation: Vec::new(),
        input,
    };
    Ok(relation)
}

/// Whether an occurrence scans this relation's delta in relation order.
fn direct_read(program: &Program, relation: usize) -> bool {
    program
        .reads
        .iter()
        .any(|read| read.kind == "direct" && read.index == relation)
}

fn admitted_order(
    record: &mut DeviceRelation,
    canonical: &[usize],
    columns: &[usize],
) -> usize {
    if let Some(index) = record.admitted_orders.iter().position(|order| order.columns == columns) {
        return index;
    }
    let permutation = columns.iter().map(|column| {
        canonical.iter().position(|source| source == column).expect("checked complete heading")
    }).collect();
    let certificate = if canonical == columns {
        syn::parse_quote!(sorted_unique)
    } else {
        syn::parse_quote!(unique_permutation)
    };
    let index = record.admitted_orders.len();
    record.admitted_orders.push(DeviceAdmittedOrder {
        columns: columns.to_vec(), permutation, certificate,
    });
    index
}

/// The layout of `base` among `layouts` that a subtree view with fixed width
/// `fixed` can alias: an R layout (not itself a view layout) in exactly
/// `order`, keyed by at least the fixed prefix.
fn subtree_base(layouts: &[storage::Layout], base: &Ident, order: &[usize], fixed: usize) -> Option<usize> {
    let base = cq_syntax::symbol_name(base);
    layouts.iter().position(|layout| {
        layout.view.is_none()
            && cq_syntax::symbol_name(&layout.relation) == base
            && layout.columns == order
            && layout.key >= fixed
    })
}

/// Whether `relation` is a view with a repeat or a predicate, realized as a
/// filtered view (DL-FilterView) maintained from its base's rows.
pub(crate) fn filtered_view(program: &Program, relation: usize) -> bool {
    let source = &program.seminaive.strata.source;
    source.declarations.get(relation)
        .and_then(|declaration| source.view(&declaration.name))
        .is_some_and(|view| !view.repeats().is_empty() || !view.predicates.is_empty())
}

/// The relation-order full-key set state of `relation`'s device record: the
/// sorter of a filtered view's projected rows and the radix advice of its
/// direct delta read. Derived from the record, so it adds no fact to check.
pub(crate) fn relation_state(program: &Program, relation: usize) -> syn::Result<DeviceState> {
    let device = program.device.as_ref()
        .ok_or_else(|| syn::Error::new_spanned(program, "missing device storage records"))?;
    let record = &device.relations[relation];
    let types = record.input.columns.iter().map(|column| &column.storage).collect::<Vec<_>>();
    device_state(layout_type(&types), record.input.clone(), record.ratio.unwrap_or(device.ratio))
}

/// The R delta layout serving a constant-only view's direct delta read: R's
/// rows ordered by the fixed prefix, then the view columns in view order.
/// `None` for a non-view, a view with a repeat or predicate, or an unread view delta.
pub(crate) fn direct_base(program: &Program, relation: usize) -> Option<usize> {
    let source = &program.seminaive.strata.source;
    let view = source.view(&source.declarations.get(relation)?.name)?;
    if !view.repeats().is_empty() || !view.predicates.is_empty() || !direct_read(program, relation) {
        return None;
    }
    let fixed = view.fixed();
    let order: Vec<usize> = fixed.iter().copied().chain(view.columns()).collect();
    subtree_base(&program.delta_layouts, &view.base, &order, fixed.len())
}

/// Formal rule DL-SubtreeView, the device realization choice: every full and
/// delta layout of a view whose pattern has only constants becomes the
/// fixed-prefix subtree of an R layout of the same lifetime ordered
/// `View::fixed() ++ map(view layout columns)`. An existing R layout in that
/// order is reused; otherwise one keyed `fixed + view key` is appended with
/// R's ordinary maintenance. A directly read view delta is served by the
/// P-first R delta layout in view column order, appended when absent. Views
/// with a repeat or a predicate keep their filtered realization (`base: None`).
fn subtree_views(target: &mut Program, analysis: &storage::Analysis) {
    let source = target.seminaive.strata.source.clone();
    for view in &source.views {
        if !view.repeats().is_empty() || !view.predicates.is_empty() {
            continue;
        }
        let fixed = view.fixed();
        let columns = view.columns();
        let name = cq_syntax::symbol_name(&view.name);
        for delta in [false, true] {
            let maintenance = if delta { "replace_each_run" } else { "admitted_rows" };
            for index in 0..if delta { target.delta_layouts.len() } else { target.layouts.len() } {
                let layouts = if delta { &mut target.delta_layouts } else { &mut target.layouts };
                if cq_syntax::symbol_name(&layouts[index].relation) != name {
                    continue;
                }
                let order: Vec<usize> = fixed.iter().copied()
                    .chain(layouts[index].columns.iter().map(|&column| columns[column]))
                    .collect();
                let key = fixed.len() + layouts[index].key;
                let base = subtree_base(layouts, &view.base, &order, fixed.len())
                    .unwrap_or_else(|| append(layouts, &view.base, order, key, maintenance));
                layouts[index].view = Some(storage::ViewLayout { base: Some(base) });
            }
        }
        let relation = analysis.positions[&name];
        if direct_read(target, relation) {
            let order: Vec<usize> = fixed.iter().copied().chain(columns.iter().copied()).collect();
            if subtree_base(&target.delta_layouts, &view.base, &order, fixed.len()).is_none() {
                let key = order.len();
                append(&mut target.delta_layouts, &view.base, order, key, "replace_each_run");
            }
        }
    }
}

/// Append an ordinary R layout; its device provider is assigned with the rest.
fn append(layouts: &mut Vec<storage::Layout>, relation: &Ident, columns: Vec<usize>, key: usize, maintenance: &str) -> usize {
    let (provider, hasher, protocol) = default_layout(&[], 0);
    layouts.push(storage::Layout {
        relation: relation.clone(),
        columns,
        key,
        provider,
        hasher,
        maintenance: Ident::new(maintenance, proc_macro2::Span::call_site()),
        protocol,
        view: None,
    });
    layouts.len() - 1
}

/// Realize a default Storage program on the device: every layout becomes a
/// bulk-maintained full-key `RadixLayout` set, and every
/// relation, layout and negative key set records its state and initializers.
fn realize(source: &Program, advice: Advice) -> syn::Result<Program> {
    let Advice { symbols, ratio, ratios, first_launch } = advice;
    let analysis = storage::contract::check(source)?;
    let declarations = &source.seminaive.strata.source.declarations;
    let mut relations = declarations.iter().map(|declaration| {
        device_relation(symbols.input(
            &declaration.columns.iter().collect::<Vec<_>>(),
            declaration.arity(),
        ))
    }).collect::<syn::Result<Vec<_>>>()?;
    for (name, value) in ratios {
        let index = analysis.positions.get(&cq_syntax::symbol_name(&name)).ok_or_else(|| {
            syn::Error::new_spanned(&name, format!("unknown device maintenance relation `{name}`"))
        })?;
        let record = &mut relations[*index];
        if record.ratio.replace(value).is_some() {
            return Err(syn::Error::new_spanned(&name, format!("duplicate device maintenance ratio for `{name}`")));
        }
    }
    // Only filtered views own a sorter and layouts. A subtree, including its
    // direct delta, shares the base's physical runs and cannot tune them.
    for view in &source.seminaive.strata.source.views {
        if view.repeats().is_empty() && view.predicates.is_empty() {
            let index = analysis.positions[&cq_syntax::symbol_name(&view.name)];
            let base = analysis.positions[&cq_syntax::symbol_name(&view.base)];
            ensure(
                relations[index].ratio.is_none(),
                &view.name,
                "a subtree view cannot override its base's device maintenance ratio",
            )?;
            relations[index].ratio = relations[base].ratio;
        }
    }
    let ratio_for = |index: usize| relations[index].ratio.unwrap_or(ratio);
    let mut target = source.clone();
    subtree_views(&mut target, &analysis);
    for token in device_tokens() {
        provider::declare(&mut target.tokens, token);
    }
    for (index, (provider, declaration)) in
        target.providers.iter_mut().zip(declarations).enumerate()
    {
        let logical = declaration.columns.iter().map(|column| &column.ty).collect::<Vec<_>>();
        let device = relations[index].input.columns.iter().map(|column| &column.storage).collect::<Vec<_>>();
        *provider = device_provider(
            &logical,
            &device,
            declaration.value.is_some(),
            provider.canonical,
            ratio_for(index),
        )?;
    }
    let mut states = [Vec::new(), Vec::new()];
    for (states, layouts) in states
        .iter_mut()
        .zip([&mut target.layouts, &mut target.delta_layouts])
    {
        for layout in layouts.iter_mut() {
            let relation = analysis.positions[&cq_syntax::symbol_name(&layout.relation)];
            let declaration = &declarations[relation];
            let logical = layout
                .columns
                .iter()
                .map(|&column| &declaration.columns[column])
                .collect::<Vec<_>>();
            let input = symbols.input(&logical, logical.len());
            let types = input
                .columns
                .iter()
                .map(|column| &column.storage)
                .collect::<Vec<_>>();
            layout.provider = instance(RADIX_RELATION, layout_type(&types));
            layout.hasher = Hasher::None;
            layout.protocol = LayoutProtocol::Bulk;
            states.push(device_state(layout.provider.ty.clone(), input, ratio_for(relation))?);
        }
    }
    let [mut layouts, mut delta_layouts] = states;
    let negations = source
        .negations
        .iter()
        .map(|negative| {
            let declaration = &declarations[negative.relation];
            let logical = negative
                .columns
                .iter()
                .map(|&column| &declaration.columns[column])
                .collect::<Vec<_>>();
            let input = symbols.input(&logical, logical.len());
            let types = input
                .columns
                .iter()
                .map(|column| &column.storage)
                .collect::<Vec<_>>();
            device_state(layout_type(&types), input, ratio_for(negative.relation))
        })
        .collect::<syn::Result<Vec<_>>>()?;
    for (negative, state) in target.negations.iter_mut().zip(&negations) {
        negative.provider = instance(RADIX_RELATION, state.provider.clone());
        negative.hasher = Hasher::None;
    }
    for (index, record) in relations.iter_mut().enumerate() {
        // A filtered view (DL-FilterView) has no canonical layout: its rows
        // are admitted in relation order by its GPU-ViewHole sort.
        let identity: Vec<usize> = (0..declarations[index].arity()).collect();
        let canonical = match target.providers[index].canonical {
            Some(canonical) => &target.layouts[canonical].columns,
            None if filtered_view(&target, index) => &identity,
            None => continue,
        };
        admitted_order(record, canonical, canonical);
        let relation_order = (0..declarations[index].arity()).collect::<Vec<_>>();
        record.candidate_order = if canonical == &relation_order {
            syn::parse_quote!(canonical)
        } else {
            syn::parse_quote!(permutation)
        };
        record.output_permutation = relation_order.iter().map(|column| {
            canonical.iter().position(|source| source == column).expect("checked complete heading")
        }).collect();
        // NEW is relation-order rows only where an occurrence scans the delta
        // directly. An unread delta adopts the canonical batch as it is,
        // instead of sorting one more order nobody reads.
        if declarations[index].value.is_none() && direct_read(source, index) {
            record.relation_order = admitted_order(record, canonical, &relation_order);
        }
        for (layout, state) in target.layouts.iter().zip(&mut layouts)
            .chain(target.delta_layouts.iter().zip(&mut delta_layouts))
        {
            if analysis.positions[&cq_syntax::symbol_name(&layout.relation)] == index {
                state.admitted_order = Some(admitted_order(record, canonical, &layout.columns));
            }
        }
    }
    // A subtree view layout is an alias of its base's device state: the same
    // record and provider, read through the view's fixed prefix.
    for (program_layouts, states) in [(&mut target.layouts, &mut layouts), (&mut target.delta_layouts, &mut delta_layouts)] {
        for index in 0..program_layouts.len() {
            if let Some(storage::ViewLayout { base: Some(base) }) = program_layouts[index].view {
                // The view's own logical input stays (WF-DL-Storage); every
                // physical fact is its base's.
                let input = states[index].input.clone();
                states[index] = states[base].clone();
                states[index].input = input;
                program_layouts[index].provider = program_layouts[base].provider.clone();
            }
        }
    }
    // A directly read view delta holds its P-first R delta layout's rows.
    for index in 0..declarations.len() {
        if let Some(base) = direct_base(&target, index) {
            let ty = target.delta_layouts[base].provider.ty.clone();
            let init = empty_view(&ty, delta_layouts[base].ratio, 0, 32, 256);
            let view = instance(RADIX_RELATION, ty);
            let providers = &mut target.providers[index];
            (providers.delta, providers.next) = (view.clone(), view);
            (providers.delta_init, providers.next_init) = (init.clone(), init);
        }
    }
    target.device = Some(DeviceStorage {
        providers: vec![cq_gpu_sequence_core::providers::declaration(RADIX_RELATION)],
        symbols: symbols.0,
        ratio,
        relations,
        layouts,
        delta_layouts,
        negations,
        scratch: DeviceScratch {
            arenas: syn::parse_quote!(component),
            release: syn::parse_quote!(component),
            first_launch,
        },
    });
    Ok(target)
}

/// Restore default providers and erase the device records. With the source's
/// layout counts, appended subtree bases are erased too; every view layout
/// returns to the generic filtered record.
fn restore(target: &Program, lengths: Option<(usize, usize)>) -> syn::Result<Program> {
    let analysis = storage::contract::check(target)?;
    let declarations = &target.seminaive.strata.source.declarations;
    let mut source = target.clone();
    source.device = None;
    source.tokens.retain(|token| token.token != RADIX_RELATION);
    if let Some((full, delta)) = lengths {
        source.layouts.truncate(full);
        source.delta_layouts.truncate(delta);
    }
    for layout in source.layouts.iter_mut().chain(&mut source.delta_layouts) {
        if let Some(view) = &mut layout.view {
            view.base = None;
        }
    }
    for (provider, declaration) in source.providers.iter_mut().zip(declarations) {
        let types = declaration
            .columns
            .iter()
            .map(|column| &column.ty)
            .collect::<Vec<_>>();
        *provider = default_provider(&types, provider.canonical);
    }
    for layout in source.layouts.iter_mut().chain(&mut source.delta_layouts) {
        let declaration =
            &declarations[analysis.positions[&cq_syntax::symbol_name(&layout.relation)]];
        let types = layout
            .columns
            .iter()
            .map(|&column| &declaration.columns[column].ty)
            .collect::<Vec<_>>();
        (layout.provider, layout.hasher, layout.protocol) = default_layout(&types, layout.key);
    }
    for negative in &mut source.negations {
        (negative.provider, negative.hasher) = storage::default_key_set();
    }
    Ok(source)
}

pub fn compile(source: &Program) -> syn::Result<Program> {
    compile_with(source, TokenStream::new())
}

pub fn compile_with(source: &Program, args: TokenStream) -> syn::Result<Program> {
    let mut advice: Advice = syn::parse2(args)?;
    advice.symbols.intern(source)?;
    let target = realize(source, advice)?;
    check(source, &target)?;
    Ok(target)
}

/// Formal rule CK-DL-DeviceStorage: independently check token facts, schemas,
/// state parameters, initializers and scratch policy; structural erasure alone
/// restores the source. No device producer is replayed by the checker.
pub fn check(source: &Program, target: &Program) -> syn::Result<()> {
    ensure(
        source.device.is_none(),
        source,
        "device storage requires a source without device records",
    )?;
    check_device(target)?;
    // Appended layouts exist only as subtree bases of view layouts or as the
    // P-first R delta layout of a directly read view delta.
    let based = |layouts: &[storage::Layout], index: usize| {
        layouts.iter().any(|layout| layout.view == Some(storage::ViewLayout { base: Some(index) }))
    };
    ensure(
        (source.layouts.len()..target.layouts.len()).all(|index| based(&target.layouts, index))
            && (source.delta_layouts.len()..target.delta_layouts.len()).all(|index| {
                based(&target.delta_layouts, index)
                    || (0..target.providers.len()).any(|relation| direct_base(target, relation) == Some(index))
            }),
        target,
        "device storage appends only subtree view bases",
    )?;
    ensure(
        restore(target, Some((source.layouts.len(), source.delta_layouts.len())))? == *source,
        target,
        "device storage changed logical, read, layout, negative, policy, certificate, or default provider records",
    )
}

/// Validate recorded facts at the printer boundary, independently of realization.
pub fn check_device(program: &Program) -> syn::Result<()> {
    let advice = program
        .device
        .as_ref()
        .ok_or_else(|| syn::Error::new_spanned(program, "missing device storage records"))?;
    let analysis = storage::contract::check(program)?;
    let symbols = Symbols::from_program(program)?;
    let declarations = &program.seminaive.strata.source.declarations;
    ensure(
        advice.relations.len() == declarations.len()
            && advice.layouts.len() == program.layouts.len()
            && advice.delta_layouts.len() == program.delta_layouts.len()
            && advice.negations.len() == program.negations.len(),
        program,
        "device records must cover every relation, layout and negative key set",
    )?;
    ensure(
        advice.scratch.arenas == "component" && advice.scratch.release == "component",
        program,
        "device scratch must be component scoped",
    )?;
    ensure(
        first_launch(&advice.scratch.first_launch),
        &advice.scratch.first_launch,
        "a first launch gets room from its `inputs` or can only `count`",
    )?;
    let token = program
        .tokens
        .iter()
        .find(|token| token.token == RADIX_RELATION)
        .ok_or_else(|| syn::Error::new_spanned(program, "missing device layout token"))?;
    ensure(
        token.protocol == Some(LayoutProtocol::Bulk)
            && !token.hashed
            && token.spelling == provider::Spelling::Verbatim
            && token.admission == provider::Admission::None
            && token.task_hasher == provider::TaskHasher::Fx,
        program,
        "device layout token has incompatible declared facts",
    )?;
    ensure(
        advice.providers.len() == 1
            && advice.providers[0] == cq_gpu_sequence_core::providers::declaration(RADIX_RELATION),
        program,
        "device read token facts differ from its declared ABI",
    )?;
    for (index, ((relation, declaration), providers)) in advice
        .relations
        .iter()
        .zip(declarations)
        .zip(&program.providers)
        .enumerate()
    {
        let ratio = relation.ratio.unwrap_or(advice.ratio);
        let logical = declaration.columns.iter().collect::<Vec<_>>();
        check_input(&relation.input, &logical, logical.len(), &symbols, program)?;
        let types = relation
            .input
            .columns
            .iter()
            .map(|column| &column.storage)
            .collect::<Vec<_>>();
        let columns = types
            .iter()
            .map(|ty| quote!(<#ty as ::gpu_relational_runtime::Scalar>::COLUMN));
        ensure(
            relation.word == word_type(types.iter().copied())?
                && relation.packing
                    == syn::parse_quote!(::gpu_relational_runtime::Packing::with_columns(&[#(#columns),*])?)
                && relation.candidates
                    == syn::parse_quote!(::std::vec::Vec<::gpu_relational_runtime::CandidateBatch>)
                && relation.candidates_init == syn::parse_quote!(::std::vec::Vec::new())
                && relation.arena == syn::parse_quote!(::gpu_relational_runtime::CandidateArena)
                && relation.arena_init
                    == syn::parse_quote!(::gpu_relational_runtime::CandidateArena::new(
                        __cq_gpu_pool.clone()
                    ))
                && relation.next == "fresh_run",
            program,
            "inconsistent relation storage ABI or initializer",
        )?;
        if let Some(view) = program.seminaive.strata.source.view(&declaration.name) {
            // DL-ViewGuard (device choice): a zero-column view of an input is a
            // host flag computed once at load. One of a derived relation would
            // change every round, which needs a device count; there is none.
            let base = cq_syntax::symbol_name(&view.base);
            ensure(
                !view.columns().is_empty()
                    || program.seminaive.strata.source.declarations.iter().any(|declaration| {
                        cq_syntax::symbol_name(&declaration.name) == base && declaration.value.is_some()
                    }),
                &view.name,
                "DL-ViewGuard: zero-column views of derived relations need a device count on GPU",
            )?;
            // Formal rule DL-SubtreeView (device choice): every layout of a
            // constant-only view without predicates is a subtree; a view with
            // a repeat or a predicate is a filtered view (DL-FilterView) with
            // its own device records, maintained by GPU-ViewHole in its base's
            // transaction.
            let constant_only = view.repeats().is_empty() && view.predicates.is_empty();
            ensure(
                program.layouts.iter().chain(&program.delta_layouts)
                    .filter(|layout| analysis.positions[&cq_syntax::symbol_name(&layout.relation)] == index)
                    .all(|layout| subtree(layout).is_some() == constant_only),
                program,
                "device storage realizes exactly the constant-only view layouts as subtrees",
            )?;
            if constant_only {
                ensure(
                    relation.ratio == advice.relations[analysis.positions[&base]].ratio,
                    &view.name,
                    "a subtree view must inherit its base's device maintenance ratio",
                )?;
                // A directly read view delta is a view of its P-first R delta layout.
                let ty = match direct_base(program, index) {
                    Some(base) => program.delta_layouts[base].provider.ty.clone(),
                    None if direct_read(program, index) => {
                        return Err(syn::Error::new_spanned(&view.name, "missing subtree view delta base"));
                    }
                    None => layout_type(&types),
                };
                let init = empty_view(&ty, ratio, 0, 32, 256);
                ensure(
                    providers.delta.token == RADIX_RELATION
                        && providers.next.token == RADIX_RELATION
                        && providers.delta.ty == ty
                        && providers.next.ty == ty
                        && providers.delta_init == init
                        && providers.next_init == init,
                    program,
                    "view row views must use the declared device token and their direct base's schema",
                )?;
                continue;
            }
        }
        // A filtered view's admitted orders are certified against its
        // relation order, which GPU-ViewHole produces.
        let identity = (0..declaration.arity()).collect::<Vec<_>>();
        let canonical = match providers.canonical {
            Some(canonical) => &program.layouts[canonical].columns,
            None if filtered_view(program, index) => &identity,
            None => continue,
        };
        ensure(
            relation.output_permutation.len() == canonical.len()
                && relation.output_permutation.iter().enumerate().all(|(column, &position)| {
                    canonical.get(position) == Some(&column)
                }),
            program,
            "output item-source map must reconstruct relation order from canonical fields",
        )?;
        ensure(
            relation.admitted_orders.first().is_some_and(|order| {
                order.columns == *canonical && order.certificate == "sorted_unique"
            })
                && match relation.candidate_order.to_string().as_str() {
                    "canonical" => canonical == &identity,
                    "permutation" => true,
                    _ => false,
                },
            program,
            "admission order certificate disagrees with canonical provenance",
        )?;
        for order in &relation.admitted_orders {
            ensure(
                order.columns.len() == canonical.len()
                    && order.permutation.len() == canonical.len()
                    && order.permutation.iter().enumerate().all(|(destination, &source)| {
                        canonical.get(source) == order.columns.get(destination)
                            && !order.permutation[..destination].contains(&source)
                    })
                    && match order.certificate.to_string().as_str() {
                        "sorted_unique" => order.columns == *canonical,
                        "unique_permutation" => true,
                        _ => false,
                    },
                program,
                "admitted order requires a complete injective canonical permutation",
            )?;
        }
        ensure(
            relation.admitted_orders.get(relation.relation_order).is_some_and(|order| {
                declaration.value.is_some()
                    || order.columns == identity
                    || (relation.relation_order == 0 && !direct_read(program, index))
            }),
            program,
            "relation delta has no certified relation-order input",
        )?;
        if declaration.value.is_none() {
            let ty = layout_type(&types);
            let init = empty_view(&ty, ratio, 0, 32, 256);
            ensure(
                providers.delta.token == RADIX_RELATION
                    && providers.next.token == RADIX_RELATION
                    && providers.delta.ty == ty
                    && providers.next.ty == ty
                    && providers.delta_init == init
                    && providers.next_init == init,
                program,
                "IDB row views must use the declared device token and relation schema",
            )?;
        } else {
            ensure(
                providers.delta.token == provider::ROWS_VEC
                    && providers.next.token == provider::ROWS_VEC
                    && providers.delta_init == syn::parse_quote!(::std::vec::Vec::new())
                    && providers.next_init == syn::parse_quote!(::std::vec::Vec::new()),
                program,
                "unused EDB row buffers must retain their default initializers",
            )?;
        }
    }
    let lifetimes = [(&program.layouts, &advice.layouts), (&program.delta_layouts, &advice.delta_layouts)];
    for (layouts, (layout, state)) in lifetimes
        .iter()
        .flat_map(|layouts| layouts.0.iter().zip(layouts.1).map(move |pair| (layouts, pair)))
    {
        let index = analysis.positions[&cq_syntax::symbol_name(&layout.relation)];
        let declaration = &declarations[index];
        let logical = layout
            .columns
            .iter()
            .map(|&column| &declaration.columns[column])
            .collect::<Vec<_>>();
        ensure(
            layout.provider.token == RADIX_RELATION
                && layout.provider.ty == state.provider
                && layout.protocol == LayoutProtocol::Bulk
                && layout.hasher == Hasher::None,
            program,
            "every device layout must use its declared bulk provider",
        )?;
        check_input(&state.input, &logical, logical.len(), &symbols, program)?;
        if let Some(storage::ViewLayout { base: Some(base) }) = layout.view {
            // DL-SubtreeView: the base's record read through the view's own
            // logical input; the base is checked as an ordinary layout
            // (WF-DL-Storage checks its P-first order).
            ensure(
                layouts.0.get(base).is_some_and(|base| base.provider == layout.provider)
                    && layouts.1.get(base).is_some_and(|base| aliases(state, base)),
                program,
                "a subtree view layout must alias its base's device provider and state",
            )?;
            continue;
        }
        let relation = &advice.relations[index];
        check_state(state, relation.ratio.unwrap_or(advice.ratio), program)?;
        ensure(
            state.admitted_order.and_then(|index| relation.admitted_orders.get(index))
                .is_some_and(|order| order.columns == layout.columns),
            program,
            "layout admitted-order reference has stale or foreign columns",
        )?;
    }
    for (negative, state) in program.negations.iter().zip(&advice.negations) {
        let declaration = &declarations[negative.relation];
        ensure(
            negative.provider.token == RADIX_RELATION
                && negative.provider.ty == state.provider
                && negative.hasher == Hasher::None
                && state.admitted_order.is_none(),
            program,
            "every negative key set must use its recorded device provider without a hasher",
        )?;
        let logical = negative
            .columns
            .iter()
            .map(|&column| &declaration.columns[column])
            .collect::<Vec<_>>();
        check_input(&state.input, &logical, logical.len(), &symbols, program)?;
        let relation = &advice.relations[negative.relation];
        check_state(state, relation.ratio.unwrap_or(advice.ratio), program)?;
    }
    storage::contract::check(&restore(program, None)?)?;
    Ok(())
}

fn check_input(
    input: &InputSchema,
    logical: &[&cq_syntax::ColumnDecl],
    key: usize,
    symbols: &Symbols,
    program: &Program,
) -> syn::Result<()> {
    ensure(
        input.key_count == key && input.columns.len() == logical.len(),
        program,
        "device input schema has an incorrect key boundary or column count",
    )?;
    for (column, ty) in input.columns.iter().zip(logical) {
        let declared = symbols.declaration(ty.logical_type_id);
        ensure(
            column.logical_type_id.is_some()
                && column.logical_type_id == ty.logical_type_id
                && column.codec_id == declared.map(|symbol| symbol.codec_id)
                && column.codec.as_ref() == declared.map(|symbol| &symbol.codec),
            program,
            "device column disagrees with its logical schema or declared codec",
        )?;
        // Scalar's sealed implementation set checks fixed-width integer support
        // in rustc, including aliases. Do not classify a type by its spelling.
        ensure(
            column.storage == symbols.device_type(ty),
            program,
            "device column storage disagrees with its codec ABI",
        )?;
    }
    Ok(())
}

fn check_state(record: &DeviceState, advice_ratio: usize, program: &Program) -> syn::Result<()> {
    ensure(
        record.token == RADIX_RELATION
            && record.ratio == advice_ratio
            && record.ratio >= 2
            && record.radix_bits <= 32
            && record.offset == syn::parse_quote!(u64)
            && record.offset_layout == "implicit_unit"
            && record.item_sources == "none"
            && record.construction == "full_key_set"
            && record.read == "key_prefix"
            && record.sort == "native_keys_or_lanes"
            && record.merge_tile_rows >= 1
            && record.block_threads == 256
            && record.permutation_threads == 256,
        program,
        "device state has an invalid token, ratio, merge tile or kernel geometry",
    )?;
    let types = record
        .input
        .columns
        .iter()
        .map(|column| &column.storage)
        .collect::<Vec<_>>();
    let radix_bits = record.radix_bits;
    let provider = &record.provider;
    let word = &record.word;
    let state = &record.state;
    let active_bits = &record.active_bits;
    ensure(
        *active_bits == self::active_bits(&types)
            || *active_bits == syn::parse_quote!(<#word as ::gpu_relational_runtime::Word>::BITS),
        program,
        "active radix window must cover the complete declared codec widths",
    )?;
    let (ratio, merge_tile_rows, block_threads) =
        (record.ratio, record.merge_tile_rows, record.block_threads);
    ensure(
        *provider == layout_type(&types)
            && *word == word_type(types.iter().copied())?
            && *state == syn::parse_quote!(::gpu_relational_runtime::RadixDirectoryRun<#word, u64, ()>)
            && record.packing == syn::parse_quote!(<#provider>::derive_packing()?)
            && record.state_init
                == syn::parse_quote!(<#state>::new_set(__cq_gpu_pool.clone(), ::gpu_relational_runtime::RadixDirectoryRunParams {
            ratio: #ratio, radix_bits: #radix_bits, merge_tile_rows: #merge_tile_rows, block_threads: #block_threads
        }, #active_bits)?) && record.init
            == syn::parse_quote!(<#provider>::publish(&__cq_gpu_state, __cq_gpu_packing.clone())?),
        program,
        "device state ABI and initializers disagree with its recorded schema or parameters",
    )
}

/// GPU-only ownership side table, indexed by logical full-layout identity.
///
/// Logical prefix bindings and canonical identities are not rewritten. Only
/// full layouts participate: delta publications have replacement lifetimes.
/// Equal complete device records include payload ABI, codecs, packing, active
/// window, initializers and maintenance parameters, not merely column order.
#[derive(Clone, Debug)]
pub(crate) struct FullStates {
    owners: Vec<usize>,
}

impl FullStates {
    pub(crate) fn build(program: &Program) -> syn::Result<Self> {
        let device = program.device.as_ref().ok_or_else(|| {
            syn::Error::new_spanned(program, "full-state sharing requires device storage")
        })?;
        let mut owners = Vec::with_capacity(program.layouts.len());
        for (index, layout) in program.layouts.iter().enumerate() {
            if subtree(layout).is_some() {
                // Resolved below: its base may follow it.
                owners.push(index);
                continue;
            }
            let compatible = |other: usize| {
                let candidate = &program.layouts[other];
                candidate.relation == layout.relation
                    && candidate.columns == layout.columns
                    && device.layouts[other] == device.layouts[index]
            };
            let owner = program.providers.iter().filter_map(|provider| provider.canonical)
                .find(|&canonical| compatible(canonical))
                .or_else(|| (0..index).find(|&prior| compatible(prior)).map(|prior| owners[prior]))
                .unwrap_or(index);
            owners.push(owner);
        }
        for (index, layout) in program.layouts.iter().enumerate() {
            if let Some(base) = subtree(layout) {
                owners[index] = owners[base];
            }
        }
        let table = Self { owners };
        table.check(program)?;
        Ok(table)
    }

    pub(crate) fn owner(&self, layout: usize) -> usize {
        self.owners[layout]
    }

    /// Check the supplied certificate, without replaying owner selection.
    /// Alternative representatives are legal except that canonicals own themselves.
    ///
    /// Formal rule DL-DeviceSharedOrder: a subtree view layout (DL-SubtreeView)
    /// is exactly an alias of its base layout's owner, with that owner's
    /// device record; it never owns a state.
    pub(crate) fn check(&self, program: &Program) -> syn::Result<()> {
        let device = program.device.as_ref().ok_or_else(|| {
            syn::Error::new_spanned(program, "full-state sharing requires device storage")
        })?;
        ensure(
            self.owners.len() == program.layouts.len()
                && device.layouts.len() == program.layouts.len(),
            program, "full-state table must cover exactly the logical full layouts",
        )?;
        for (index, &owner) in self.owners.iter().enumerate() {
            ensure(owner < self.owners.len(), program, "full-state owner is out of range")?;
            ensure(self.owners[owner] == owner, program, "full-state owners must be roots")?;
            let (logical, physical) = (&program.layouts[index], &program.layouts[owner]);
            ensure(subtree(physical).is_none(), program, "a subtree view layout never owns a full state")?;
            if let Some(base) = subtree(logical) {
                ensure(
                    self.owners.get(base) == Some(&owner)
                        && aliases(&device.layouts[index], &device.layouts[owner]),
                    program, "a subtree view layout must alias its base's full-state owner and device record",
                )?;
                continue;
            }
            ensure(
                logical.relation == physical.relation
                    && logical.columns == physical.columns
                    && device.layouts[index] == device.layouts[owner],
                program, "shared full states require identical relation, order and device ABI",
            )?;
        }
        for canonical in program.providers.iter().filter_map(|provider| provider.canonical) {
            ensure(
                self.owners.get(canonical) == Some(&canonical),
                program, "canonical layouts must retain their physical state identity",
            )?;
        }
        Ok(())
    }
}

/// The base of a subtree view layout (DL-SubtreeView), in the same vector.
pub(crate) fn subtree(layout: &storage::Layout) -> Option<usize> {
    layout.view.as_ref().and_then(|view| view.base)
}

/// Formal rule DL-SubtreeView (device record): a subtree view layout's state
/// is its base's, except that its input is the view's logical suffix of the
/// base input (the fixed prefix is supplied by value, GPU-FixedPrefix).
pub(crate) fn aliases(view: &DeviceState, base: &DeviceState) -> bool {
    let mut aliased = view.clone();
    aliased.input = base.input.clone();
    aliased == *base
        && view.input.key_count == view.input.columns.len()
        && view.input.fixed.is_empty()
        && base.input.columns.ends_with(&view.input.columns)
}

#[cfg(test)]
mod sharing_tests {
    use super::*;

    #[test]
    fn full_states_share_prefix_layouts_but_not_incompatible_packing() {
        let mut source = cq_datalog_storage::compile(&syn::parse_quote! {
            struct Shared;
            relation E(x:i32,y:i32) = (input);
            output E;
            strata {}
            seminaive { scheme seminaive_covering; }
        }).unwrap();
        let canonical = source.providers[0].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
        let mut prefix = source.layouts[canonical].clone();
        prefix.key = 1;
        let ty: Type = syn::parse_quote!(i32);
        (prefix.provider, prefix.hasher, prefix.protocol) = default_layout(&[&ty, &ty], 1);
        let alias = source.layouts.len();
        source.layouts.push(prefix);
        let target = compile(&source).unwrap();
        let table = FullStates::build(&target).unwrap();
        assert_eq!(table.owner(alias), canonical);
        assert_eq!(table.owner(canonical), canonical);
        assert_ne!(target.layouts[alias].key, target.layouts[canonical].key);

        let mut incompatible = target.clone();
        incompatible.device.as_mut().unwrap().layouts[alias].packing =
            syn::parse_quote!(different_packing);
        let separate = FullStates::build(&incompatible).unwrap();
        assert_eq!(separate.owner(alias), alias);
        assert!(table.check(&incompatible).is_err());
        let mut parameters = target.clone();
        parameters.device.as_mut().unwrap().layouts[alias].merge_tile_rows += 1;
        assert_eq!(FullStates::build(&parameters).unwrap().owner(alias), alias);
        assert!(table.check(&parameters).is_err());

        let mut invalid = table.clone();
        invalid.owners[alias] = target.layouts.len();
        assert!(invalid.check(&target).is_err());
        invalid.owners[alias] = canonical;
        invalid.owners[canonical] = alias;
        assert!(invalid.check(&target).is_err());
        invalid.owners.pop();
        assert!(invalid.check(&target).is_err());
    }

    fn view_of(program: &Program, layout: &storage::Layout) -> Option<storage::seminaive::strata::source::View> {
        program.seminaive.strata.source.view(&layout.relation).cloned()
    }

    #[test]
    fn subtree_views_reuse_or_append_their_p_first_base() {
        let host = crate::print_tests::view_storage(false).unwrap();
        let target = compile_with(&host, quote!(symbols(Tok => TokCodec))).unwrap();
        for (layouts, before) in [(&target.layouts, host.layouts.len()), (&target.delta_layouts, host.delta_layouts.len())] {
            for layout in layouts.iter() {
                let Some(view) = view_of(&target, layout) else { continue };
                let base = &layouts[subtree(layout).expect("every constant view layout is a subtree")];
                let columns = view.columns();
                let order: Vec<_> = view.fixed().into_iter()
                    .chain(layout.columns.iter().map(|&column| columns[column])).collect();
                assert_eq!((base.relation.to_string(), &base.columns), (view.base.to_string(), &order));
                assert_eq!(base.key, view.fixed().len() + layout.key);
                assert!(base.view.is_none());
            }
            // Appended layouts are bases of some view read, maintained like R's own.
            for appended in &layouts[before..] {
                assert!(appended.view.is_none());
                assert!(appended.maintenance == "admitted_rows" || appended.maintenance == "replace_each_run");
            }
        }
        // `E(1u32, y)` reuses E's existing (x, y) layout; `R(x, consts.k)`'s
        // direct delta read appends R's (y, x) delta layout.
        let reused = target.layouts.iter().find(|l| view_of(&target, l).is_some_and(|v| v.base == "E")).unwrap();
        assert!(subtree(reused).unwrap() < host.layouts.len());
        assert_eq!(target.delta_layouts.len(), host.delta_layouts.len() + 1);
        let r = target.seminaive.strata.source.declarations.iter()
            .position(|d| target.seminaive.strata.source.view(&d.name).is_some_and(|v| v.base == "R"))
            .unwrap();
        let base = direct_base(&target, r).unwrap();
        assert_eq!(base, host.delta_layouts.len());
        assert_eq!(target.delta_layouts[base].columns, vec![1, 0]);
        assert_eq!(target.delta_layouts[base].maintenance, "replace_each_run");
        assert_eq!(target.providers[r].delta.ty, target.delta_layouts[base].provider.ty);
        check(&host, &target).unwrap();
        // Mutations: a base outside the fixed-prefix order, an orphan appended
        // layout, a view state that is not its base's, a filtered view.
        let view = target.layouts.iter().position(|l| subtree(l).is_some()).unwrap();
        let mut wrong_base = target.clone();
        // E's (x, y) layout 0 is keyed by no column, so not by the fixed prefix.
        assert_eq!(wrong_base.layouts[0].key, 0);
        wrong_base.layouts[view].view = Some(storage::ViewLayout { base: Some(0) });
        assert!(check(&host, &wrong_base).is_err());
        let mut orphan = target.clone();
        let extra = orphan.delta_layouts[base].clone();
        orphan.delta_layouts.push(extra);
        let state = orphan.device.as_ref().unwrap().delta_layouts[base].clone();
        orphan.device.as_mut().unwrap().delta_layouts.push(state);
        assert!(check(&host, &orphan).is_err());
        let mut detached = target.clone();
        detached.device.as_mut().unwrap().layouts[view].radix_bits += 1;
        assert!(check_device(&detached).is_err());
        let mut filtered = target.clone();
        filtered.layouts[view].view = Some(storage::ViewLayout { base: None });
        assert!(check_device(&filtered).is_err());
        // A view with a repeat keeps its filtered layouts and gets its own
        // relation-order records; a subtree claim for it is rejected.
        let repeat = crate::print_tests::view_storage(true).unwrap();
        let target = compile_with(&repeat, quote!(symbols(Tok => TokCodec))).unwrap();
        let source = &target.seminaive.strata.source;
        let filtered: Vec<usize> = (0..source.declarations.len()).filter(|&r| filtered_view(&target, r)).collect();
        assert_eq!(filtered.len(), 2);
        let device = target.device.as_ref().unwrap();
        for &view in &filtered {
            let order = &device.relations[view].admitted_orders[0];
            assert_eq!(order.columns, (0..source.declarations[view].arity()).collect::<Vec<_>>());
            assert_eq!(order.certificate, "sorted_unique");
        }
        let layout = target.layouts.iter().position(|l| {
            filtered.iter().any(|&v| source.declarations[v].name == l.relation)
        }).unwrap();
        assert!(target.layouts[layout].view == Some(storage::ViewLayout { base: None }));
        let mut claimed = target.clone();
        claimed.layouts[layout].view = Some(storage::ViewLayout { base: Some(0) });
        assert!(check_device(&claimed).is_err());
        let mut stale = target.clone();
        stale.device.as_mut().unwrap().layouts[layout].admitted_order = None;
        assert!(check_device(&stale).is_err());
    }

    #[test]
    fn full_states_alias_subtree_views_to_their_base_owner() {
        let program = crate::print_tests::view_program(false).unwrap().storage;
        let table = FullStates::build(&program).unwrap();
        let view = program.layouts.iter().position(|l| subtree(l).is_some()).unwrap();
        let base = subtree(&program.layouts[view]).unwrap();
        assert_eq!(table.owner(view), table.owner(base));
        assert_ne!(table.owner(view), view);
        // The view as its own owner, or as the owner of its base, is rejected.
        let mut own = table.clone();
        own.owners[view] = view;
        assert!(own.check(&program).is_err());
        let mut inverted = table.clone();
        inverted.owners[view] = view;
        inverted.owners[base] = view;
        assert!(inverted.check(&program).is_err());
        // A view record that differs from its owner's is not an alias.
        let mut changed = program.clone();
        changed.device.as_mut().unwrap().layouts[view].merge_tile_rows += 1;
        assert!(table.check(&changed).is_err());
        // An ordinary layout of another relation may not alias like a view.
        let other = program.layouts.iter().position(|l| l.relation != program.layouts[base].relation && subtree(l).is_none()).unwrap();
        let mut foreign = table.clone();
        foreign.owners[other] = table.owner(base);
        assert!(foreign.check(&program).is_err());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_explicit_symbol_codecs_and_rejects_ambiguous_arguments() {
        let symbols: Symbols =
            syn::parse_quote!(symbols([3] String => TextCodec, [4] SymbolId => ids::Codec,));
        assert_eq!(
            symbols.codec(Some(cq_syntax::LogicalTypeId(3))),
            Some(&syn::parse_quote!(TextCodec))
        );
        assert_eq!(
            symbols.codec(Some(cq_syntax::LogicalTypeId(4))),
            Some(&syn::parse_quote!(ids::Codec))
        );
        assert!(syn::parse2::<Symbols>(quote!(symbols([0] String => A, [0] String => B))).is_err());
        assert!(syn::parse2::<Symbols>(quote!(symbols(u32 => A))).is_ok());
        assert!(syn::parse2::<Symbols>(quote!(symbols(String))).is_err());
        assert!(syn::parse2::<Symbols>(quote!(symbols(String => A) extra)).is_err());
        assert!(syn::parse2::<Symbols>(quote!(codecs(String => A))).is_err());
        assert!(syn::parse2::<Symbols>(quote!(symbols(String => [4294967296] A))).is_err());
        assert!(syn::parse2::<Symbols>(quote!(symbols(String => [1, 2] A))).is_err());
    }

    #[test]
    fn symbol_advice_interns_once_and_preserves_explicit_ids() {
        let symbols: Symbols = syn::parse_quote!(symbols(
            [0] First => Codec,
            [1] Second => Codec,
            [2] Third => [7] Codec,
            [3] Fourth => [8] Codec,
        ));
        assert_eq!(symbols.0[0].codec_id, symbols.0[1].codec_id);
        assert_eq!(symbols.0[2].codec_id, CodecId(7));
        assert_eq!(symbols.0[3].codec_id, CodecId(8));
        let declaration: cq_syntax::RelationDecl = syn::parse_quote! {
            relation R(a: First [0], b: Second [1], c: Third [2], d: Fourth [3]);
        };
        let input = symbols.input(&declaration.columns.iter().collect::<Vec<_>>(), 0);
        for (column, symbol) in input.columns.iter().zip(&symbols.0) {
            assert_eq!(column.codec_id, Some(symbol.codec_id));
        }
    }

    #[test]
    fn equal_spellings_with_distinct_logical_ids_keep_distinct_codecs() {
        let source = cq_datalog_storage::compile(&syn::parse_quote! {
            struct Distinct;
            relation E(a: String [7], b: String [8]) = (input);
            output E;
            strata {}
            seminaive { scheme seminaive_covering; }
        })
        .unwrap();
        let target = compile_with(
            &source,
            quote!(symbols(
                [7] String => [2] FirstCodec,
                [8] String => [3] SecondCodec
            )),
        )
        .unwrap();
        let symbols = Symbols::from_program(&target).unwrap();
        assert_eq!(
            symbols.codec(Some(cq_syntax::LogicalTypeId(7))),
            Some(&syn::parse_quote!(FirstCodec))
        );
        assert_eq!(
            symbols.codec(Some(cq_syntax::LogicalTypeId(8))),
            Some(&syn::parse_quote!(SecondCodec))
        );
        let mut changed = target.clone();
        changed.device.as_mut().unwrap().relations[0].input.columns[0].logical_type_id =
            Some(cq_syntax::LogicalTypeId(8));
        assert!(check(&source, &changed).is_err());
        let mut changed = target.clone();
        changed.device.as_mut().unwrap().symbols[0].logical_type_id =
            Some(cq_syntax::LogicalTypeId(99));
        assert!(check(&source, &changed).is_err());
        let mut changed = target.clone();
        changed.device.as_mut().unwrap().symbols[0].logical = syn::parse_quote!(AnotherSpelling);
        assert!(Symbols::from_program(&changed).is_ok());
        let inferred = compile_with(&source, quote!(symbols(String => Codec))).unwrap();
        assert_eq!(
            inferred.device.unwrap().symbols[0].logical_type_id,
            Some(cq_syntax::LogicalTypeId(8))
        );
    }

    #[test]
    fn symbol_storage_preserves_logic_and_checks_codec_metadata() {
        let mut seminaive = source().seminaive;
        for declaration in &mut seminaive.strata.source.declarations {
            for column in &mut declaration.columns {
                column.ty = syn::parse_quote!(String);
            }
        }
        let source = cq_datalog_storage::compile(&seminaive).unwrap();
        let target = compile_with(&source, quote!(symbols(String => TextCodec))).unwrap();
        assert!(compile_with(&source, quote!(symbols(String => A, String => B))).is_err());
        assert_eq!(source.seminaive, target.seminaive);
        let ty: Type = syn::parse_quote!(::gpu_relational_runtime::Symbol<String, TextCodec>);
        let word = word_type([&ty, &ty]).unwrap();
        let device = target.device.as_ref().unwrap();
        assert_eq!(
            device.layouts[target.providers[0].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].state,
            syn::parse_quote!(
                ::gpu_relational_runtime::RadixDirectoryRun<#word, u64, ()>
            )
        );
        assert_eq!(device.relations[0].word, word);
        assert_eq!(
            Symbols::from_program(&target)
                .unwrap()
                .codec(source.seminaive.strata.source.declarations[0].columns[0].logical_type_id),
            Some(&syn::parse_quote!(TextCodec))
        );
        assert_eq!(
            device.providers,
            vec![cq_gpu_sequence_core::providers::declaration(RADIX_RELATION)]
        );
        for input in device
            .relations
            .iter()
            .map(|relation| &relation.input)
            .chain(
                device
                    .layouts
                    .iter()
                    .chain(&device.delta_layouts)
                    .chain(&device.negations)
                    .map(|state| &state.input),
            )
        {
            assert!(input.key_count <= input.columns.len());
            assert!(
                input
                    .columns
                    .iter()
                    .all(|column| column.logical == syn::parse_quote!(String)
                        && column.storage == ty
                        && column.codec_id == Some(cq_lang_structures::provider::CodecId(0))
                        && column.codec == Some(syn::parse_quote!(TextCodec)))
            );
        }
        check(&source, &target).unwrap();
        check_device(&target).unwrap();
        let roundtrip: Program = syn::parse2(quote!(#target)).unwrap();
        assert_eq!(roundtrip, target);
        // Unmapped logical types are checked by rustc's Scalar bound, not by
        // recognizing the spelling of String in the query compiler.
        assert!(compile(&source).is_ok());
        assert!(compile_with(&source, quote!(symbols(other::String => TextCodec))).is_err());
        for mutate in [
            (|device: &mut DeviceStorage| device.symbols[0].codec_id = CodecId(99))
                as fn(&mut DeviceStorage),
            |device| device.relations[0].input.columns[0].codec_id = Some(CodecId(99)),
            |device| device.layouts[0].input.columns[0].codec_id = Some(CodecId(99)),
            |device| device.delta_layouts[0].input.columns[0].codec_id = Some(CodecId(99)),
            |device| device.negations[0].input.columns[0].codec_id = Some(CodecId(99)),
            |device| device.layouts[0].input.columns[0].codec_id = None,
            |device| device.symbols[0].logical_type_id = Some(cq_syntax::LogicalTypeId(99)),
            |device| {
                device.relations[0].input.columns[0].logical_type_id =
                    Some(cq_syntax::LogicalTypeId(99))
            },
            |device| {
                device.layouts[0].input.columns[0].logical_type_id =
                    Some(cq_syntax::LogicalTypeId(99))
            },
            |device| {
                device.delta_layouts[0].input.columns[0].logical_type_id =
                    Some(cq_syntax::LogicalTypeId(99))
            },
            |device| device.negations[0].input.columns[0].logical_type_id = None,
            |device| {
                device.relations[0].input.columns[0].codec =
                    Some(syn::parse_quote!(DifferentPayload))
            },
            |device| {
                device.layouts[0].input.columns[0].codec = Some(syn::parse_quote!(DifferentPayload))
            },
            |device| {
                device.delta_layouts[0].input.columns[0].codec =
                    Some(syn::parse_quote!(DifferentPayload))
            },
            |device| {
                device.negations[0].input.columns[0].codec =
                    Some(syn::parse_quote!(DifferentPayload))
            },
        ] {
            let mut changed = target.clone();
            mutate(changed.device.as_mut().unwrap());
            assert!(check(&source, &changed).is_err());
            assert!(check_device(&changed).is_err());
        }
        let mut changed = target.clone();
        changed.device.as_mut().unwrap().symbols[0].codec = syn::parse_quote!(WrongCodec);
        assert!(check(&source, &changed).is_err());
        assert!(check_device(&changed).is_err());
        let mut changed = target.clone();
        changed.layouts[0].provider.ty = layout_type(&[&syn::parse_quote!(u32), &syn::parse_quote!(u32)]);
        assert!(check(&source, &changed).is_err());
    }

    #[test]
    fn wide_symbol_schema_records_each_column_without_changing_host_types() {
        let source = cq_datalog_storage::compile(&syn::parse_quote! {
            struct Wide;
            relation E(a:String,b:String,c:String,d:String,e:String) = (input);
            relation R(a:String,b:String,c:String,d:String,e:String);
            output R;
            R(*a,*b,*c,*d,*e) :- E(a,b,c,d,e);
            strata { component [R]; }
            seminaive { scheme seminaive_covering;
                delta R = Changes;
                variant 0 seed { R(*a,*b,*c,*d,*e) :- E(a,b,c,d,e); }
            }
        })
        .unwrap();
        let target = compile_with(&source, quote!(symbols(String => TextCodec))).unwrap();
        assert_eq!(source.seminaive, target.seminaive);
        let schema = Symbols::from_program(&target).unwrap();
        let types = source.seminaive.strata.source.declarations[0]
            .columns
            .iter()
            .map(|column| schema.device_type(column))
            .collect::<Vec<_>>();
        let word = word_definition(&types).unwrap();
        assert_eq!(quote!(#word).to_string().matches("Scalar").count(), 10);
        check_device(&target).unwrap();
    }

    fn source() -> Program {
        cq_datalog_storage::compile(&syn::parse_quote! {
            struct Paths;
            relation Edge(x:i32,y:i32) = (edges);
            relation Blocked(x:i32,y:i32) = (blocked);
            relation Reach(x:i32,y:i32);
            relation Result(x:i32,y:i32);
            output Result;
            Reach(*x,*y) :- Edge(x,y);
            Reach(*x,*z) :- Reach(x,y), Reach(y,z);
            Result(*x,*y) :- Reach(x,y), !Blocked(x,_);
            strata { component [Reach]; component [Result]; }
            seminaive { scheme seminaive_covering;
                delta Reach = ReachChanges;
                delta Result = ResultChanges;
                variant 0 seed { Reach(*x,*y) :- Edge(x,y); }
                variant 1 delta 0 { Reach(*x,*z) :- ReachChanges(x,y), Reach(y,z); }
                variant 1 delta 1 { Reach(*x,*z) :- Reach(x,y), ReachChanges(y,z); }
                variant 2 seed { Result(*x,*y) :- Reach(x,y), !Blocked(x,_); }
            }
        })
        .unwrap()
    }

    #[test]
    fn admitted_order_certificates_share_full_and_delta_sorting() {
        let mut source = source();
        let reach = 2;
        let mut extra = source.layouts[source.providers[reach].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].clone();
        extra.columns.reverse();
        extra.key = 0;
        let ty: Type = syn::parse_quote!(i32);
        (extra.provider, extra.hasher, extra.protocol) = default_layout(&[&ty, &ty], 0);
        source.layouts.push(extra.clone());
        extra.maintenance = syn::parse_quote!(replace_each_run);
        source.delta_layouts.push(extra);
        let target = compile(&source).unwrap();
        let device = target.device.as_ref().unwrap();
        let orders = &device.relations[reach].admitted_orders;
        assert!(orders.iter().any(|order| order.certificate == "unique_permutation"));
        for (index, order) in orders.iter().enumerate() {
            assert!(!orders[..index].iter().any(|prior| prior.columns == order.columns));
        }
        for (layout, state) in target.layouts.iter().zip(&device.layouts) {
            for (delta, delta_state) in target.delta_layouts.iter().zip(&device.delta_layouts) {
                if layout.relation == delta.relation && layout.columns == delta.columns {
                    assert_eq!(state.admitted_order, delta_state.admitted_order);
                }
            }
        }
        // A legal, deliberately redundant sort is not the producer's preference.
        // The checker validates its certificate rather than replaying selection.
        let mut alternative = target.clone();
        let device = alternative.device.as_mut().unwrap();
        let canonical = alternative.providers[reach].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
        let mut redundant = device.relations[reach].admitted_orders[0].clone();
        redundant.certificate = syn::parse_quote!(unique_permutation);
        let index = device.relations[reach].admitted_orders.len();
        device.relations[reach].admitted_orders.push(redundant);
        device.layouts[canonical].admitted_order = Some(index);
        check(&source, &alternative).unwrap();
        let mut stale = target.clone();
        let order = stale.device.as_mut().unwrap().relations[reach].admitted_orders
            .iter_mut().find(|order| order.certificate == "unique_permutation").unwrap();
        order.certificate = syn::parse_quote!(sorted_unique);
        assert!(check_device(&stale).is_err());
    }

    #[test]
    fn scalar_aliases_are_resolved_by_rustc() {
        let ty: Type = syn::parse_quote!(MyScalar);
        let word = word_definition([&ty]).unwrap();
        let text = quote!(#word).to_string();
        assert!(text.contains("< MyScalar as :: gpu_relational_runtime :: Scalar > :: COLUMN"));
        assert!(text.contains("NativeWord"));
    }

    #[test]
    fn packing_boundaries_and_complete_row_layout_keys() {
        let empty = word_type(std::iter::empty::<&Type>()).unwrap();
        assert!(matches!(empty, Type::Path(_)));
        let types: Vec<Type> = vec![syn::parse_quote!(i16), syn::parse_quote!(u32)];
        let types: Vec<_> = types.iter().collect();
        let word = word_type(types.iter().copied()).unwrap();
        assert_eq!(
            layout_definition(&types),
            syn::parse_quote!(::gpu_relational_runtime::RadixLayout<(i16, u32,), (), #word, u64, ()>)
        );
        assert_eq!(
            layout_definition(&[]),
            syn::parse_quote!(::gpu_relational_runtime::RadixLayout<(), (), #empty, u64, ()>)
        );
    }

    #[test]
    fn rewrite_preserves_all_nonprovider_records_and_unused_defaults() {
        let source = source();
        let target = compile(&source).unwrap();
        check(&source, &target).unwrap();
        storage::contract::check(&target).unwrap();
        assert_eq!(target.seminaive, source.seminaive);
        assert_eq!(target.reads, source.reads);
        assert_eq!(target.negations.len(), source.negations.len());
        for (before, after) in source.negations.iter().zip(&target.negations) {
            assert!(before.same_projection(after));
            assert_eq!(after.provider.token, RADIX_RELATION);
            assert_eq!(after.hasher, Hasher::None);
        }
        assert_eq!(target.policy, source.policy);
        let ty: Type = syn::parse_quote!(i32);
        let word = word_type([&ty, &ty]).unwrap();
        // EDB relations keep the defaults of their unused IDB fields.
        assert_eq!(target.providers[0], source.providers[0]);
        let layout = layout_type(&[&ty, &ty]);
        let view: Provider = syn::parse_quote!(@radix_relation as #layout);
        let idb = &target.providers[2];
        assert_eq!(
            (&idb.delta, &idb.next, idb.canonical),
            (&view, &view, source.providers[2].canonical)
        );
        assert_eq!(idb.delta_init, idb.next_init);
        let device = target.device.as_ref().unwrap();
        assert_eq!(
            device.layouts[idb.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].state,
            syn::parse_quote!(::gpu_relational_runtime::RadixDirectoryRun<#word, u64, ()>)
        );
        assert_eq!(device.layouts.len(), target.layouts.len());
        assert_eq!(device.delta_layouts.len(), target.delta_layouts.len());
        assert_eq!(device.negations.len(), target.negations.len());
        assert_eq!(device.negations[0].provider, layout_type(&[&ty]));
        for state in device
            .layouts
            .iter()
            .chain(&device.delta_layouts)
            .chain(&device.negations)
        {
            assert_eq!(state.token, "radix_relation");
            assert_eq!(state.offset, syn::parse_quote!(u64));
            assert_eq!(state.construction, "full_key_set");
            assert_eq!(state.read, "key_prefix");
            assert_eq!(state.radix_bits, 16);
            assert_eq!(state.input.key_count, state.input.columns.len());
        }
        for (before, after) in source
            .layouts
            .iter()
            .zip(&target.layouts)
            .chain(source.delta_layouts.iter().zip(&target.delta_layouts))
        {
            assert_eq!(after.protocol, LayoutProtocol::Bulk);
            let mut restored = after.clone();
            restored.provider = before.provider.clone();
            restored.hasher = before.hasher;
            restored.protocol = before.protocol;
            assert_eq!(&restored, before);
        }
        assert!(compile(&target).is_err());
    }

    #[test]
    fn relation_ratios_cover_owned_runs_and_survive_roundtrip() {
        let host = source();
        let target = compile_with(&host, quote!(ratios(Reach => 2, Blocked => 8,), ratio(5))).unwrap();
        let target: Program = syn::parse2(quote!(#target)).unwrap();
        check(&host, &target).unwrap();
        let device = target.device.as_ref().unwrap();
        for (layout, state) in target.layouts.iter().zip(&device.layouts)
            .chain(target.delta_layouts.iter().zip(&device.delta_layouts))
        {
            let expected = match layout.relation.to_string().as_str() {
                "Reach" => 2,
                "Blocked" => 8,
                _ => 5,
            };
            assert_eq!(state.ratio, expected);
        }
        assert_eq!(device.negations[0].ratio, 8);
        assert_eq!(relation_state(&target, 2).unwrap().ratio, 2);
        assert_eq!(relation_state(&target, 3).unwrap().ratio, 5);

        // Even an internally consistent initializer cannot select a different
        // ratio from the owner of the layout or frozen negation projection.
        for collection in 0..3 {
            let mut forged = target.clone();
            let device = forged.device.as_mut().unwrap();
            let state = match collection {
                0 => &mut device.layouts[forged.providers[2].canonical_layout()],
                1 => &mut device.delta_layouts[0],
                _ => &mut device.negations[0],
            };
            state.ratio = 5;
            refresh_state_initializers(state);
            assert!(check_device(&forged).is_err());
        }
        let mut stale = target.clone();
        stale.providers[2].delta_init = target.providers[3].delta_init.clone();
        assert!(check_device(&stale).is_err());
        let mut stale = target;
        stale.device.as_mut().unwrap().relations[1].ratio = None;
        assert!(check_device(&stale).is_err());
    }

    #[test]
    fn relation_ratios_reject_stale_duplicate_and_invalid_keys() {
        let host = source();
        for args in [
            quote!(ratios(Missing => 2)),
            quote!(ratios(ReachChanges => 2)),
            quote!(ratios(Reach => 2, r#Reach => 8)),
            quote!(ratios(Reach => 2), ratios(Edge => 3)),
            quote!(ratios(Reach => 1)),
            quote!(ratios("Reach" => 2)),
            quote!(ratios(Reach => 2, 3)),
        ] {
            assert!(compile_with(&host, args).is_err());
        }
    }

    #[test]
    fn subtree_ratios_follow_base_while_filtered_sorters_own_theirs() {
        let host = crate::print_tests::view_storage(true).unwrap();
        let source = &host.seminaive.strata.source;
        let view = |base: &str| source.views.iter().find(|view| view.base == base).unwrap();
        let index = |name: &Ident| source.declarations.iter().position(|d| d.name == *name).unwrap();
        let alias = &view("R").name;
        let filtered = &view("Q").name;
        let target = compile_with(&host, quote!(
            symbols(Tok => TokCodec), ratio(5), ratios(E => 8, R => 2, Q => 3, #filtered => 6)
        )).unwrap();
        let device = target.device.as_ref().unwrap();
        let owners = FullStates::build(&target).unwrap();
        let e = target.layouts.iter().position(|layout| layout.relation == view("E").name).unwrap();
        assert_eq!(device.layouts[e].ratio, 8);
        assert_eq!(device.layouts[owners.owner(e)].ratio, 8);
        let base = direct_base(&target, index(alias)).unwrap();
        assert_eq!(device.delta_layouts[base].ratio, 2);
        assert_eq!(relation_state(&target, index(alias)).unwrap().ratio, 2);
        assert_eq!(relation_state(&target, index(filtered)).unwrap().ratio, 6);
        assert_eq!(relation_state(&target, index(&view("Q").base)).unwrap().ratio, 3);
        assert!(compile_with(&host, quote!(ratios(#alias => 9))).is_err());
        let mut stale = target;
        stale.device.as_mut().unwrap().relations[index(alias)].ratio = Some(5);
        assert!(check_device(&stale).is_err());
    }

    #[test]
    fn gpu_reads_and_emitted_run_constructors_consume_relation_ratios() {
        let program = crate::print_tests::program_with_symbols(
            syn::parse_quote!(i32),
            quote!(ratios(Edge => 8, Reach => 2)),
        );
        let inputs = crate::bindings::input_providers(&program).unwrap();
        let read_ratio = |name: &Ident| inputs[&name.to_string()].radix.as_ref().unwrap().ratio;
        for layout in &program.context.layouts {
            assert_eq!(read_ratio(&layout.name), if layout.relation == 0 { 8 } else { 2 });
        }
        assert_eq!(read_ratio(program.context.relations[1].delta.as_ref().unwrap()), 2);

        #[derive(Default)]
        struct RunParams(std::collections::BTreeSet<usize>);
        impl<'ast> syn::visit::Visit<'ast> for RunParams {
            fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
                if expr.path.segments.last().unwrap().ident == "RadixDirectoryRunParams" {
                    let ratio = expr.fields.iter().find(|field| {
                        matches!(&field.member, syn::Member::Named(name) if name == "ratio")
                    }).unwrap();
                    let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(value), .. }) = &ratio.expr else {
                        panic!("expected a resolved integer run ratio");
                    };
                    self.0.insert(value.base10_parse().unwrap());
                }
                syn::visit::visit_expr_struct(self, expr);
            }
        }
        let mut emitted = RunParams::default();
        syn::visit::Visit::visit_expr(&mut emitted, &crate::print::compile(&program).unwrap());
        assert_eq!(emitted.0, [2, 8].into());
    }

    #[test]
    fn stored_advice_roundtrips_and_rejects_invalid_ratios() {
        let source = source();
        let default = compile(&source).unwrap();
        assert_eq!(default.device.as_ref().unwrap().ratio, 4);
        let target = compile_with(&source, quote!(ratio(8))).unwrap();
        let roundtrip: Program = syn::parse2(quote!(#target)).unwrap();
        assert_eq!(roundtrip, target);
        check_device(&roundtrip).unwrap();
        assert!(compile_with(&source, quote!(ratio(1))).is_err());
        assert!(compile_with(&source, quote!(ratio(0))).is_err());
        assert!(compile_with(&source, quote!(ratio(2), ratio(8))).is_err());
        let mut forged = target.clone();
        forged.device.as_mut().unwrap().ratio = 4;
        assert!(
            check_device(&forged).is_err(),
            "initializers must consume the recorded ratio"
        );
    }

    fn refresh_state_initializers(record: &mut DeviceState) {
        let state = &record.state;
        let provider = &record.provider;
        let (ratio, radix_bits, merge_tile_rows, block_threads) = (
            record.ratio,
            record.radix_bits,
            record.merge_tile_rows,
            record.block_threads,
        );
        let active_bits = &record.active_bits;
        record.state_init = syn::parse_quote!(<#state>::new_set(
            __cq_gpu_pool.clone(),
            ::gpu_relational_runtime::RadixDirectoryRunParams {
                ratio: #ratio, radix_bits: #radix_bits,
                merge_tile_rows: #merge_tile_rows, block_threads: #block_threads
            }, #active_bits
        )?);
        record.init = syn::parse_quote!(<#provider>::publish(
            &__cq_gpu_state, __cq_gpu_packing.clone()
        )?);
    }

    #[test]
    fn independent_checker_accepts_recorded_full_word_window() {
        let source = source();
        let mut target = compile(&source).unwrap();
        let device = target.device.as_mut().unwrap();
        for record in device.layouts.iter_mut()
            .chain(&mut device.delta_layouts).chain(&mut device.negations)
        {
            let word = &record.word;
            record.active_bits = syn::parse_quote!(<#word as ::gpu_relational_runtime::Word>::BITS);
            refresh_state_initializers(record);
        }
        check(&source, &target).unwrap();
        let roundtrip: Program = syn::parse2(quote!(#target)).unwrap();
        check_device(&roundtrip).unwrap();
    }

    #[test]
    fn independent_checker_accepts_legal_nondefault_merge_tiles() {
        let source = source();
        let mut target = compile(&source).unwrap();
        let device = target.device.as_mut().unwrap();
        for record in device
            .layouts
            .iter_mut()
            .chain(&mut device.delta_layouts)
            .chain(&mut device.negations)
        {
            record.merge_tile_rows = 7;
            refresh_state_initializers(record);
        }
        check(&source, &target).unwrap();
        let roundtrip: Program = syn::parse2(quote!(#target)).unwrap();
        check_device(&roundtrip).unwrap();
        target.device.as_mut().unwrap().layouts[0].merge_tile_rows = 8;
        assert!(
            check_device(&target).is_err(),
            "initializer must agree with its recorded tile"
        );
    }

    #[test]
    fn independent_checker_accepts_legal_nonzero_radix_directories() {
        let source = source();
        let default = compile(&source).unwrap();
        for radix_bits in [1, 8, 20, 32] {
            let mut target = default.clone();
            let device = target.device.as_mut().unwrap();
            for record in device
                .layouts
                .iter_mut()
                .chain(&mut device.delta_layouts)
                .chain(&mut device.negations)
            {
                record.radix_bits = radix_bits;
                refresh_state_initializers(record);
            }
            assert_ne!(target.device, default.device);
            check(&source, &target).unwrap();
            check_device(&target).unwrap();
            let roundtrip: Program = syn::parse2(quote!(#target)).unwrap();
            assert_eq!(roundtrip, target);
            check_device(&roundtrip).unwrap();

            let mut stale_state = target.clone();
            stale_state.device.as_mut().unwrap().layouts[0].state_init =
                default.device.as_ref().unwrap().layouts[0].state_init.clone();
            assert!(check(&source, &stale_state).is_err());
            assert!(check_device(&stale_state).is_err());
            // A view borrows the recorded state rather than allocating another
            // state with a duplicated parameter block.
            assert_eq!(
                target.device.as_ref().unwrap().layouts[0].init,
                default.device.as_ref().unwrap().layouts[0].init
            );
            let mut wrong_owner = target.clone();
            let record = &mut wrong_owner.device.as_mut().unwrap().layouts[0];
            let provider = &record.provider;
            record.init = syn::parse_quote!(<#provider>::publish(
                &__cq_gpu_other_state, __cq_gpu_packing.clone()
            )?);
            assert!(check(&source, &wrong_owner).is_err());
            assert!(check_device(&wrong_owner).is_err());
        }
    }

    #[test]
    fn checker_rejects_radix_state_fact_mutations_in_every_collection() {
        let source = source();
        let target = compile(&source).unwrap();
        let mutations: &[fn(&mut DeviceState)] = &[
            |state| state.offset = syn::parse_quote!(u32),
            |state| state.construction = syn::parse_quote!(occurrences),
            |state| state.read = syn::parse_quote!(item_range),
            |state| {
                state.radix_bits = 33;
                refresh_state_initializers(state);
            },
            |state| state.radix_bits = 1,
        ];
        for collection in 0..3 {
            for (index, mutate) in mutations.iter().enumerate() {
                let mut changed = target.clone();
                let device = changed.device.as_mut().unwrap();
                let states = match collection {
                    0 => &mut device.layouts,
                    1 => &mut device.delta_layouts,
                    _ => &mut device.negations,
                };
                mutate(&mut states[0]);
                assert!(check(&source, &changed).is_err(), "collection {collection}, mutation {index}");
                assert!(check_device(&changed).is_err(), "boundary collection {collection}, mutation {index}");
            }
        }
    }

    /// A `Custom` instance of an authored verbatim token declaring `protocol`.
    fn custom(program: &mut Program, protocol: Option<LayoutProtocol>) -> Provider {
        let name = match protocol {
            None => "custom_rows",
            Some(LayoutProtocol::Set) => "custom_set",
            Some(LayoutProtocol::GroupedMap) => "custom_map",
            Some(LayoutProtocol::Bulk) => "custom_bulk",
        };
        provider::declare(
            &mut program.tokens,
            provider::declared(
                name,
                provider::Spelling::Verbatim,
                protocol,
                provider::Admission::None,
                false,
                provider::TaskHasher::Fx,
                &[],
                &[],
            ),
        );
        instance(name, syn::parse_quote!(Custom))
    }

    #[test]
    fn rejects_nondefault_sources_and_incorrect_device_providers() {
        // Layout providers are mirrored by their device records.
        let mutations: &[fn(&mut Program)] = &[
            |p| {
                let rows = custom(p, None);
                p.providers[2].delta = rows.clone();
                p.providers[2].next = rows;
            },
            |p| p.providers[2].delta_init = syn::parse_quote!(custom()),
            |p| p.providers[2].next_init = syn::parse_quote!(custom()),
            |p| {
                p.layouts[0].provider = custom(p, Some(p.layouts[0].protocol));
                p.layouts[0].hasher = Hasher::None;
                if let Some(device) = &mut p.device {
                    device.layouts[0].provider = syn::parse_quote!(Custom);
                }
            },
            |p| {
                p.delta_layouts[0].provider = custom(p, Some(p.delta_layouts[0].protocol));
                p.delta_layouts[0].hasher = Hasher::None;
                if let Some(device) = &mut p.device {
                    device.delta_layouts[0].provider = syn::parse_quote!(Custom);
                }
            },
            |p| {
                let protocol = if p.layouts[0].protocol == LayoutProtocol::Bulk {
                    LayoutProtocol::GroupedMap
                } else {
                    LayoutProtocol::Bulk
                };
                // An authored token declaring the other protocol, same spelling.
                let ty = p.layouts[0].provider.ty.clone();
                p.layouts[0].provider = Provider {
                    ty,
                    ..custom(p, Some(protocol))
                };
                p.layouts[0].hasher = Hasher::None;
                p.layouts[0].protocol = protocol;
            },
        ];
        let source = source();
        let target = compile(&source).unwrap();
        for (index, mutate) in mutations.iter().enumerate() {
            let mut changed = source.clone();
            mutate(&mut changed);
            storage::contract::check(&changed).unwrap();
            assert!(compile(&changed).is_err(), "source {index}");
            assert!(check(&changed, &target).is_err(), "checker source {index}");
            let mut changed = target.clone();
            mutate(&mut changed);
            assert!(check(&source, &changed).is_err(), "target {index}");
        }
        let mut wrong_width = target.clone();
        let canonical = wrong_width.providers[0].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
        wrong_width.device.as_mut().unwrap().layouts[canonical].state =
            syn::parse_quote!(::gpu_relational_runtime::RadixDirectoryRun<u128, u64, ()>);
        assert!(check(&source, &wrong_width).is_err());
        let records: &[fn(&mut DeviceStorage)] = &[
            |d| d.providers.clear(),
            |d| d.providers.push(d.providers[0].clone()),
            |d| d.providers[0].facts.abi = None,
            |d| d.layouts[0].token = syn::parse_quote!(unknown),
            |d| d.layouts[0].ratio += 1,
            |d| d.layouts[0].merge_tile_rows = 0,
            |d| d.layouts[0].block_threads = 128,
            |d| d.layouts[0].permutation_threads = 512,
            |d| d.layouts[0].input.columns[0].storage = syn::parse_quote!(f32),
            |d| d.layouts[0].input.key_count += 1,
            |d| {
                d.relations[0].input.columns.pop();
            },
            |d| {
                d.negations[0].input.columns[0].logical_type_id =
                    Some(cq_syntax::LogicalTypeId(999))
            },
            |d| d.layouts[0].input.columns[0].codec = Some(syn::parse_quote!(WrongCodec)),
            |d| {
                d.layouts[0].input.columns[0].codec_id =
                    Some(cq_lang_structures::provider::CodecId(999))
            },
            |d| d.relations[2].candidates_init = syn::parse_quote!(custom()),
            |d| d.relations[2].arena = syn::parse_quote!(Custom),
            |d| d.relations[2].next = syn::parse_quote!(empty_then_extend),
            |d| d.relations[0].packing = syn::parse_quote!(custom()),
            |d| d.layouts[0].state_init = syn::parse_quote!(custom()),
            |d| d.layouts[0].packing = syn::parse_quote!(custom()),
            |d| d.delta_layouts[0].init = syn::parse_quote!(custom()),
            |d| d.negations[0].state = syn::parse_quote!(Custom),
            |d| d.layouts[0].active_bits = syn::parse_quote!(32u32),
            |d| d.layouts[0].sort = syn::parse_quote!(inspect_values),
            |d| d.layouts[0].offset_layout = syn::parse_quote!(materialized),
            |d| d.layouts[0].item_sources = syn::parse_quote!(allocated),
            |d| d.layouts[0].admitted_order = None,
            |d| d.layouts[0].admitted_order = Some(usize::MAX),
            |d| d.negations[0].admitted_order = Some(0),
            |d| d.relations[0].admitted_orders.clear(),
            |d| d.relations[0].admitted_orders[0].certificate = syn::parse_quote!(unchecked),
            |d| d.relations[0].admitted_orders[0].permutation.clear(),
            |d| d.relations[0].candidate_order = syn::parse_quote!(inspect_values),
            |d| d.relations[0].output_permutation.clear(),
            |d| d.relations[2].relation_order = usize::MAX,
            |d| d.scratch.release = syn::parse_quote!(never),
            |d| d.scratch.first_launch = syn::parse_quote!(guess),
            |d| {
                d.negations.pop();
            },
        ];
        for (index, mutate) in records.iter().enumerate() {
            let mut changed = target.clone();
            mutate(changed.device.as_mut().unwrap());
            assert!(check(&source, &changed).is_err(), "device record {index}");
            assert!(check_device(&changed).is_err(), "printer boundary {index}");
        }
        assert!(check(&source, &source).is_err());
    }

    #[test]
    fn checker_rejects_record_mutations() {
        let source = source();
        let target = compile(&source).unwrap();
        let mutations: &[fn(&mut Program)] = &[
            |p| p.seminaive.strata.source.name = syn::parse_quote!(Other),
            |p| p.reads.reverse(),
            |p| p.reads[0].columns.reverse(),
            |p| p.layouts[0].columns.reverse(),
            |p| p.layouts[0].key = 1,
            |p| p.layouts[0].maintenance = syn::parse_quote!(replace_each_run),
            |p| {
                p.layouts.pop();
            },
            |p| {
                p.delta_layouts.pop();
            },
            |p| p.negations[0].columns.clear(),
            |p| p.negations[0].filters.push((0, syn::parse_quote!(7))),
            |p| p.negations[0].equalities.push((0, 1)),
            |p| p.policy.insertion = syn::parse_quote!(keys_only),
        ];
        for (index, mutate) in mutations.iter().enumerate() {
            let mut changed = target.clone();
            mutate(&mut changed);
            assert!(check(&source, &changed).is_err(), "mutation {index}");
        }
    }

    #[test]
    fn scalar_trait_eligibility_is_deferred_to_rustc() {
        for name in ["bool", "u64", "String", "Alias"] {
            let ty: Type = syn::parse_str(name).unwrap();
            let source = cq_datalog_storage::compile(&syn::parse_quote! {
                struct Schema;
                relation E(x:#ty,y:#ty,z:#ty) = (input);
                relation R(x:#ty,y:#ty,z:#ty);
                output R;
                R(*x,*y,*z) :- E(x,y,z);
                strata { component [R]; }
                seminaive { scheme seminaive_covering;
                    delta R = Changes;
                    variant 0 seed { R(*x,*y,*z) :- E(x,y,z); }
                }
            })
            .unwrap();
            let target = compile(&source).unwrap();
            check(&source, &target).unwrap();
        }
    }

    #[test]
    fn wide_relations_use_recorded_widths_without_changing_scalar_layout_types() {
        let mut seminaive = source().seminaive;
        for declaration in &mut seminaive.strata.source.declarations {
            for column in &mut declaration.columns {
                column.ty = syn::parse_quote!(i64);
            }
        }
        let source = cq_datalog_storage::compile(&seminaive).unwrap();
        let target = compile(&source).unwrap();
        let ty: Type = syn::parse_quote!(i64);
        let word = word_type([&ty, &ty]).unwrap();
        let device = target.device.as_ref().unwrap();
        assert_eq!(
            device.layouts[target.providers[0].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].state,
            syn::parse_quote!(::gpu_relational_runtime::RadixDirectoryRun<#word, u64, ()>)
        );
        assert_eq!(device.layouts[target.providers[2].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].word, word);
        let layout = layout_type(&[&ty, &ty]);
        assert_eq!(
            target.layouts[0].provider,
            syn::parse_quote!(@radix_relation as #layout)
        );
        check(&source, &target).unwrap();
    }

    #[test]
    fn preserves_authored_extra_layouts() {
        let mut source = source();
        let mut extra = source.layouts[0].clone();
        extra.columns.reverse();
        extra.key = 0;
        let ty: Type = syn::parse_quote!(i32);
        (extra.provider, extra.hasher, extra.protocol) = default_layout(&[&ty, &ty], 0);
        source.layouts.push(extra);
        storage::contract::check(&source).unwrap();
        let target = compile(&source).unwrap();
        assert_eq!(target.layouts.len(), source.layouts.len());
        assert_eq!(
            target.layouts.last().unwrap().columns,
            source.layouts.last().unwrap().columns
        );
        check(&source, &target).unwrap();
    }
}
