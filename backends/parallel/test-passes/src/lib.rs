//! Test-only bridge from checked execution certificates to the base Round oracle.
use cq_lang_datalog_round::storage;
use quote::quote;

/// Check the extension language, then evaluate its recorded Round meaning.
/// The base interpreter reads certified whole-input bindings as complete sets;
/// shard ownership and barriers are validated by the extension contract.
#[proc_macro]
pub fn eval_round(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    cq_stage::pass::<cq_datalog_partition::ShardedProgram, syn::Expr>(
        input.into(),
        |program, arguments| {
            if !arguments.is_empty() {
                return Err(syn::Error::new_spanned(
                    arguments,
                    "reference terminal takes no arguments",
                ));
            }
            let round = &program.round;
            syn::parse2(quote!(
                ::cq_datalog_test_passes::eval_round! { pipeline {}; #round }
            ))
        },
    )
    .into()
}

/// Exercise per-hole advice without adding a production policy parser.
#[proc_macro]
pub fn hole_policy(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    cq_stage::pass::<cq_lang_datalog_round::Program, cq_datalog_partition::ShardedProgram>(
        input.into(),
        |program, _| {
            let mut program = program.clone();
            program.schedule = program.schedule.with_policy(
                0,
                syn::parse_quote!(phase { seed } index { 0 } grain { [1] } inline_below { [0] }),
            );
            cq_datalog_partition::compile_sharded(&program)
        },
    )
    .into()
}

/// Supply a legal nondefault publication order through the public Round pipeline.
#[proc_macro]
pub fn reorder_publication(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_round::Program>(input.into(), |program, _| {
        let mut target = program.clone();
        for stratum in &mut target.context.strata {
            for publication in &mut stratum.publication {
                let mut full = Vec::new();
                let mut delta = Vec::new();
                let views = |kind: &str| {
                    publication
                        .operations
                        .iter()
                        .filter(|operation| operation.kind == kind)
                        .cloned()
                        .collect::<Vec<_>>()
                };
                let (view_layouts, view_swaps, view_rebuilds) =
                    (views("view_layouts"), views("view_swap"), views("view_rebuild"));
                for operation in &publication.operations {
                    if operation.kind == "full_layouts" {
                        full.extend(operation.layouts.iter().copied());
                    } else if operation.kind == "delta_rebuild" {
                        delta.extend(operation.layouts.iter().copied());
                    }
                }
                let operation = |kind: syn::Ident, layouts: Vec<usize>| {
                    cq_lang_datalog_round::PublicationOp {
                        kind,
                        layouts,
                        view: None,
                    }
                };
                let mut operations: Vec<cq_lang_datalog_round::PublicationOp> = full
                    .into_iter()
                    .rev()
                    .map(|index| operation(syn::parse_quote!(full_layouts), vec![index]))
                    .collect();
                // DL-FilterView: view maintenance keeps its place after the
                // base's corresponding operations.
                operations.extend(view_layouts);
                operations.push(operation(syn::parse_quote!(delta_swap), Vec::new()));
                operations.extend(view_swaps);
                operations.extend(
                    delta
                        .into_iter()
                        .rev()
                        .map(|index| operation(syn::parse_quote!(delta_rebuild), vec![index])),
                );
                operations.extend(view_rebuilds);
                publication.operations = operations;
            }
        }
        cq_lang_datalog_round::check_rewrite(program, &target)?;
        Ok(target)
    })
    .into()
}

/// Instrument native full-layout hashing without changing publication records.
#[proc_macro]
pub fn trace_publication(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_round::storage::Program>(
        input.into(),
        |program, arguments| {
            let alias = if arguments.is_empty() {
                false
            } else {
                let name: syn::Ident = syn::parse2(arguments)?;
                if name != "alias" {
                    return Err(syn::Error::new_spanned(name, "expected alias"));
                }
                true
            };
            let mut target = program.clone();
            // Traced maps are authored verbatim tokens with the grouped-map
            // protocol; their `HashMap<K, Vec<V>, _>` answers the grouped reads.
            let traced = |name: &str| {
                storage::provider::declared(
                    name,
                    storage::provider::Spelling::Verbatim,
                    Some(storage::LayoutProtocol::GroupedMap),
                    storage::provider::Admission::None,
                    false,
                    storage::provider::TaskHasher::Fx,
                    &[
                        storage::provider::HostRead::Exact,
                        storage::provider::HostRead::Membership,
                        storage::provider::HostRead::Candidates,
                    ],
                    &[],
                )
            };
            storage::provider::declare(&mut target.tokens, traced("traced_map"));
            let mut ordinal = 0usize;
            for layout in &mut target.layouts {
                let declaration = target
                    .incremental
                    .strata
                    .source
                    .declarations
                    .iter()
                    .find(|declaration| declaration.name == layout.relation)
                    .expect("checked layout relation");
                // A bulk (sharded or run) layout, such as a sharded canonical
                // layout, keeps its provider: parallel admission requires it.
                if declaration.value.is_some()
                    || layout.protocol == cq_lang_datalog_round::storage::LayoutProtocol::Bulk
                {
                    continue;
                }
                let types: Vec<_> = layout
                    .columns
                    .iter()
                    .map(|&index| &declaration.columns[index].ty)
                    .collect();
                let (keys, values) = types.split_at(layout.key);
                layout.provider = syn::parse_quote!(
                    @traced_map as ::std::collections::HashMap<
                        (#(#keys,)*),
                        ::std::vec::Vec<(#(#values,)*)>,
                        PublicationHasher<#ordinal>
                    >
                );
                layout.hasher = storage::Hasher::None;
                // DL-LayoutProtocol: the replacement declares its operations, not its spelling.
                layout.protocol = cq_lang_datalog_round::storage::LayoutProtocol::GroupedMap;
                ordinal += 1;
            }
            if alias {
                // A misleading spelling under authored tokens: maintenance
                // follows each token's declared protocol, never the spelling.
                let set = storage::provider::declared(
                    "alias_set",
                    storage::provider::Spelling::Verbatim,
                    Some(storage::LayoutProtocol::Set),
                    storage::provider::Admission::None,
                    false,
                    storage::provider::TaskHasher::Fx,
                    &[storage::provider::HostRead::Membership],
                    &[],
                );
                let map = traced("alias_map");
                for layout in target.layouts.iter_mut().chain(&mut target.delta_layouts) {
                    let token = match layout.protocol {
                        storage::LayoutProtocol::Set => &set,
                        storage::LayoutProtocol::GroupedMap => &map,
                        storage::LayoutProtocol::Bulk => continue,
                    };
                    let provider = &layout.provider.ty;
                    layout.provider = storage::Provider {
                        token: token.token.clone(),
                        ty: syn::parse_quote!(RunLayout<#provider>),
                    };
                    layout.hasher = storage::Hasher::None;
                }
                target.tokens.extend([set, map]);
            }
            Ok(target)
        },
    )
    .into()
}
