//! GPU interpretation of checked Round/Schedule records on one ordered stream.
//! Providers, initializers, backing states and scratch lifetimes come from the
//! recorded device Storage; this printer composes their fixed operations.
//! Packed-word and layout aliases are defined once in the generated block,
//! before hole functions. Their schemas, collision checks and use checks stay
//! printer-local: no alias definitions travel through the whole-program IR.
use cq_datalog_support::ensure;
use crate::storage::FullStates;
use cq_lang_datalog_round::{
    self as round, HoleInterface, InputSource, KeySet, Program, RoundContext, storage,
};
use proc_macro2::TokenStream;
use quote::{ToTokens, format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};
use syn::{Ident, Type};

mod expansion;

fn local(kind: &str, index: usize) -> Ident {
    format_ident!("__cq_gpu_{}_{}", kind, index)
}
fn device(program: &Program) -> &storage::DeviceStorage {
    program
        .storage
        .device
        .as_ref()
        .expect("checked device records")
}
fn admitted_name(relation: usize, order: usize) -> Ident {
    format_ident!("__cq_gpu_admitted_{}_{}", relation, order)
}

/// A name must denote exactly one normalized column tuple, even if the stable
/// hash collides. Keep the tuple, rather than trusting the hash as identity.
#[derive(Default)]
struct PackedAliases(BTreeMap<String, (Type, Type)>);

impl PackedAliases {
    fn insert(
        &mut self,
        name: &Type,
        types: &[&Type],
        definition: impl FnOnce() -> syn::Result<Type>,
    ) -> syn::Result<()> {
        let key = name.to_token_stream().to_string();
        let tuple: Type = syn::parse_quote!((#(#types,)*));
        if let Some((previous, _)) = self.0.get(&key) {
            ensure(
                *previous == tuple,
                name,
                &format!("GPU packed-type alias collision for `{key}`: different column tuples"),
            )?;
        } else {
            self.0.insert(key, (tuple, definition()?));
        }
        Ok(())
    }

    fn check_uses(&self, tokens: TokenStream) -> syn::Result<()> {
        for token in tokens {
            match token {
                proc_macro2::TokenTree::Group(group) => self.check_uses(group.stream())?,
                proc_macro2::TokenTree::Ident(name) => {
                    let key = name.to_string();
                    if (key.starts_with("__cq_gpu_word_") || key.starts_with("__cq_gpu_layout_type_"))
                        && !self.0.contains_key(&key)
                    {
                        return Err(syn::Error::new_spanned(
                            name,
                            format!("undefined GPU packed-type alias `{key}`"),
                        ));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn definitions(program: &Program) -> syn::Result<TokenStream> {
        let device = program.storage.device.as_ref().ok_or_else(|| {
            syn::Error::new_spanned(program, "missing device storage advice")
        })?;
        let mut aliases = Self::default();
        for input in device.relations.iter().map(|record| &record.input).chain(
            device.layouts.iter().chain(&device.delta_layouts).chain(&device.negations)
                .map(|record| &record.input),
        ) {
            let types = input.columns.iter().map(|column| &column.storage).collect::<Vec<_>>();
            aliases.insert(&crate::storage::word_type(types.iter().copied())?, &types, || {
                crate::storage::word_definition(types.iter().copied())
            })?;
            aliases.insert(&crate::storage::layout_type(&types), &types, || {
                Ok(crate::storage::layout_definition(&types))
            })?;
        }
        aliases.check_uses(program.to_token_stream())?;
        let definitions = aliases.0.iter().map(|(name, (_, definition))| {
            let name = Ident::new(name, proc_macro2::Span::call_site());
            quote!(#[allow(non_camel_case_types)] type #name = #definition;)
        });
        Ok(quote!(#(#definitions)*))
    }
}

/// The Storage negative projection a component's key set realizes.
pub(crate) fn negation(program: &Program, component: usize, key: &KeySet) -> syn::Result<usize> {
    program
        .storage
        .negations
        .iter()
        .position(|negative| {
            negative.component == component
                && negative.relation == key.relation
                && negative.columns == key.columns
                && negative.filters == key.filters
                && negative.equalities == key.equalities
        })
        .ok_or_else(|| syn::Error::new_spanned(key, "negative key set has no Storage projection"))
}

/// Whether the recorded policy sizes a first launch from its inputs.
fn room_from_inputs(device: &storage::DeviceStorage) -> bool {
    device.scratch.first_launch == "inputs"
}

fn memory_snapshot(
    context: &RoundContext,
    full_states: &FullStates,
    indices: &[usize],
    arenas: &[usize],
    stage: &str,
) -> TokenStream {
    // A view owns no device memory: its layouts alias its base's states.
    let entries = indices.iter().filter(|&&index| context.relations[index].providers.canonical.is_some()).map(|&index| {
        let relation = &context.relations[index];
        let name = relation.declaration.name.to_string();
        let canonical = local("layout", relation.providers.canonical.expect("filtered to non-view relations"));
        let arena = local("arena", index);
        let arena_bytes = if arenas.contains(&index) {
            quote!(#arena.allocated_bytes())
        } else {
            quote!(0usize)
        };
        let layouts = context
            .layouts
            .iter()
            .enumerate()
            .filter(|(index, _)| full_states.owner(*index) == *index)
            .map(|(_, layout)| layout)
            .chain(&context.delta_layouts)
            .filter(|layout| layout.relation == index)
            .map(|layout| &layout.host)
            .collect::<Vec<_>>();
        quote!(__cq_gpu_memory_usage[#index] = ::gpu_relational_runtime::MemoryUse {
            name: #name, rows: #canonical.len(), accepted_live_bytes: #canonical.live_bytes(),
            accepted_bytes: #canonical.allocated_bytes(),
            layout_live_bytes: 0usize #(+ #layouts.live_bytes())*,
            layout_bytes: 0usize #(+ #layouts.allocated_bytes())*,
            arena_bytes: #arena_bytes,
        };)
    });
    quote!(if __cq_gpu_trace_memory {
        #(#entries)*
        ::gpu_relational_runtime::trace_memory(&__cq_gpu_pool, #stage, &__cq_gpu_memory_usage);
    })
}

/// Bind `fresh` to the sorted unique rows of `candidates` (relation order)
/// absent from the committed canonical layout, in canonical column order.
/// The canonical state is read, not changed: publication appends separately.
fn admission(
    program: &Program,
    context: &RoundContext,
    index: usize,
    candidates: &Ident,
    fresh: &Ident,
) -> TokenStream {
    let canonical = context.relations[index].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
    let threads = device(program).layouts[canonical].permutation_threads;
    let state = local("layout", canonical);
    let packing = local("packing", index);
    let record = &device(program).relations[index];
    let order = &record.admitted_orders[0].columns;
    let ordered = match record.candidate_order.to_string().as_str() {
        "canonical" => quote!(),
        "permutation" => quote!(
            let #candidates = #packing.permute_device(&#candidates, #candidates.len(), &[#(#order),*], #threads)?;
        ),
        _ => unreachable!("checked candidate order certificate"),
    };
    quote!(#ordered
        // SAFETY: declared packing initializes exactly the recorded codec bit window.
        let #fresh = unsafe { #state.fresh(&#candidates, #candidates.len())? };
    )
}

/// Materialize each recorded admitted order once; full and delta views share it.
fn admitted_orders(program: &Program, index: usize, fresh: &Ident) -> TokenStream {
    let canonical = program.context.relations[index].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
    let threads = device(program).layouts[canonical].permutation_threads;
    let state = local("layout", canonical);
    let packing = local("layout_packing", canonical);
    let orders = device(program).relations[index].admitted_orders.iter().enumerate().map(|(i, order)| {
        let name = admitted_name(index, i);
        let permutation = &order.permutation;
        let build = match order.certificate.to_string().as_str() {
            "sorted_unique" => quote!(#fresh.clone()),
            // SAFETY: the checked full-heading bijection preserves uniqueness
            // and the same declared active bit width, but not ordering.
            "unique_permutation" => quote!(unsafe {
                #state.reorder_unique(&#packing, &#fresh, &[#(#permutation),*], #threads)?
            }),
            _ => unreachable!("checked admitted input certificate"),
        };
        quote!(let #name = #build;)
    });
    quote!(#(#orders)*)
}

/// Formal rule DL-DeviceSharedOrder: append and publish once per checked
/// physical full state (the owner of each admitted order), then refresh all
/// logical prefix-read hosts with Arc-backed clones of that publication.
fn full_layouts(
    program: &Program,
    full_states: &FullStates,
    context: &RoundContext,
    index: usize,
    layouts: &[usize],
) -> syn::Result<TokenStream> {
    for &layout in layouts {
        ensure(
            layouts.contains(&full_states.owner(layout)), program,
            "full-state publication must include every referenced owner",
        )?;
    }
    let updates = layouts.iter().filter(|&&j| full_states.owner(j) == j).map(|&j| {
        let layout = &context.layouts[j];
        let state = local("layout", j);
        let host = &layout.host;
        let run = admitted_name(index, device(program).layouts[j].admitted_order.expect("checked admitted order"));
        quote!({
            let run = #run.clone();
            // SAFETY: fresh rows are absent from the canonical layout, and every
            // full layout holds exactly the canonical rows in its own order.
            unsafe { #state.append_sorted(run)?; }
            #host = #host.republish(&#state)?;
        })
    });
    let aliases = layouts.iter().filter(|&&j| full_states.owner(j) != j).map(|&j| {
        let source = &context.layouts[full_states.owner(j)].host;
        let host = &context.layouts[j].host;
        quote!(#host = #source.clone();)
    });
    Ok(quote!(#(#updates)* #(#aliases)*))
}

/// Formal rule DL-SubtreeView (GPU print): a subtree view layout has no device
/// work. After its base publishes, each view host re-clones the Arc-backed
/// host it aliases: a full layout its base's full-state owner, a delta layout
/// its base delta layout, and a directly read view delta the P-first R delta
/// layout (an unread view delta stays empty).
fn view_operation(
    program: &Program,
    full_states: &FullStates,
    operation: &round::PublicationOp,
) -> syn::Result<TokenStream> {
    let context = &program.context;
    let view = operation.view.ok_or_else(|| {
        syn::Error::new_spanned(&operation.kind, "view publication operation without a view")
    })?;
    let alias = |delta: bool, j: usize| -> syn::Result<TokenStream> {
        let (layouts, records) = if delta {
            (&context.delta_layouts, &program.storage.delta_layouts)
        } else {
            (&context.layouts, &program.storage.layouts)
        };
        let base = crate::storage::subtree(&records[j]).ok_or_else(|| {
            syn::Error::new_spanned(&layouts[j].name, "constant-only view layout is not a recorded subtree")
        })?;
        let source = if delta { &layouts[base].host } else { &layouts[full_states.owner(j)].host };
        ensure(delta || full_states.owner(j) == full_states.owner(base), &layouts[j].name, "view alias differs from its base's owner")?;
        let host = &layouts[j].host;
        Ok(quote!(#host = #source.clone();))
    };
    Ok(match operation.kind.to_string().as_str() {
        "view_layouts" => operation.layouts.iter().map(|&j| alias(false, j)).collect::<syn::Result<TokenStream>>()?,
        "view_rebuild" => operation.layouts.iter().map(|&j| alias(true, j)).collect::<syn::Result<TokenStream>>()?,
        "view_swap" => match crate::storage::direct_base(&program.storage, view) {
            Some(base) => {
                let delta = context.relations[view].delta_host.as_ref().expect("checked view delta");
                let source = &context.delta_layouts[base].host;
                quote!(#delta = #source.clone();)
            }
            None => quote!(),
        },
        _ => unreachable!("checked view publication operation"),
    })
}

/// Formal rule GPU-ViewHole (GPU print): a filtered view (DL-FilterView) is
/// maintained from its base's fresh rows `fresh` by its compiled view hole
/// `entry` (`Stratum::view_holes` over the base delta in the base's
/// transaction, `RoundContext::view_loads` over the base's canonical layout
/// at a load). The hole's answer is the view's fresh rows, duplicate-free and
/// disjoint from the old view, so it is only concatenated in the view packing
/// and sorted known-unique into relation order. An empty base batch yields
/// an empty view batch without launching the hole (GPU-EmptyInputSkip). The
/// same admitted-order and publication machinery as a relation's maintains
/// its full layouts (`view_layouts`), replaces its delta (`view_swap`) and
/// rebuilds its delta layouts (`view_rebuild`).
fn filtered_view(
    program: &Program,
    full_states: &FullStates,
    holes: &[TokenStream],
    entry: &round::ViewHole,
    fresh: &Ident,
    operations: &[&round::PublicationOp],
) -> syn::Result<TokenStream> {
    let context = &program.context;
    let view = entry.view;
    let (definition, _) = context.view(view).ok_or_else(|| {
        syn::Error::new_spanned(program, "filtered view operation names a non-view relation")
    })?;
    let host = match entry.scan.source {
        InputSource::Delta(base) => context.relations[base].delta_host.as_ref().ok_or_else(|| {
            syn::Error::new_spanned(&definition.base, "a view hole scans a base without a delta")
        })?,
        InputSource::Layout(layout) => &context.layouts[layout].host,
        InputSource::DeltaLayout(_) => {
            return Err(syn::Error::new_spanned(&entry.scan.binding, "a view hole scans its base's delta or canonical layout"));
        }
    };
    let binding = &entry.scan.binding;
    let invocation = &holes[entry.hole];
    // A view keeps at most the rows it scans.
    let room = room_from_inputs(device(program)).then(|| {
        let (packing, label) = (local("packing", view), definition.name.to_string());
        quote!(::gpu_datalog_runtime::first_launch::reserve(&mut arena, &#packing, #host.len(), 1, #label)?;)
    });
    let sorter = local("view_sorter", view);
    let packing = local("packing", view);
    let view_fresh = local("fresh", view);
    let record = &device(program).relations[view];
    let (word, arena_ty, arena_init) = (&record.word, &record.arena, &record.arena_init);
    let threads = crate::storage::relation_state(&program.storage, view)?.permutation_threads;
    let orders = record.admitted_orders.iter().enumerate().map(|(k, order)| {
        let name = admitted_name(view, k);
        let permutation = &order.permutation;
        match order.certificate.to_string().as_str() {
            "sorted_unique" => quote!(let #name = #view_fresh.clone();),
            // SAFETY: the checked full-heading bijection preserves uniqueness.
            "unique_permutation" => quote!(let #name = unsafe {
                #sorter.reorder_unique(&#packing, &#view_fresh, &[#(#permutation),*], #threads)?
            };),
            _ => unreachable!("checked admitted input certificate"),
        }
    });
    let mut maintained = Vec::new();
    for operation in operations {
        maintained.push(match operation.kind.to_string().as_str() {
            "view_layouts" => full_layouts(program, full_states, context, view, &operation.layouts)?,
            "view_swap" => {
                let delta = context.relations[view].delta_host.as_ref().ok_or_else(|| {
                    syn::Error::new_spanned(&definition.name, "view delta replacement without a delta")
                })?;
                let run = admitted_name(view, record.relation_order);
                quote!(#delta = #delta.with_sorted(#run.clone(), #sorter.params())?;)
            }
            "view_rebuild" => operation.layouts.iter().map(|&j| {
                let host = &context.delta_layouts[j].host;
                let state = local("delta_layout", j);
                let run = admitted_name(view, device(program).delta_layouts[j].admitted_order.expect("checked admitted order"));
                quote!(#host = #host.with_sorted(#run.clone(), #state.params())?;)
            }).collect(),
            _ => unreachable!("checked view publication operation"),
        });
    }
    Ok(quote!({
        let #view_fresh = if #fresh.is_empty() {
            // SAFETY: an empty prefix is trivially sorted and unique.
            unsafe {
                ::gpu_relational_runtime::SortedBatch::from_sorted(
                    ::gpu_relational_runtime::Buffer::uninitialized(__cq_gpu_pool.clone(), 0)?, 0,
                )?
            }
        } else {
            let mut arena: #arena_ty = #arena_init;
            #room
            let __cq_gpu_arena = &mut arena;
            let #binding = &#host;
            let batch = #invocation;
            let buffer = ::gpu_relational_runtime::concatenate_batches::<#word>(__cq_gpu_pool.clone(), &#packing, &[batch])?;
            // SAFETY: the view hole's answer is duplicate-free (DL-FilterView:
            // distinct base rows, injective projection), packed in the view's
            // packing by the concatenation above.
            unsafe { #sorter.sort_known_unique(&buffer, buffer.len())? }
        };
        #(#orders)*
        #(#maintained)*
    }))
}

/// The view hole of filtered view `view` among `entries`.
fn view_hole(entries: &[round::ViewHole], view: usize) -> &round::ViewHole {
    entries.iter().find(|entry| entry.view == view).expect("checked Round: every filtered view has its view holes")
}

/// Maintain the full layouts of `relation`'s views after its full layouts
/// publish `fresh` outside a recorded transaction (EDB loading, a bit-vector closure);
/// a filtered view runs its hole among `entries`.
fn view_refresh(
    program: &Program,
    full_states: &FullStates,
    holes: &[TokenStream],
    entries: &[round::ViewHole],
    relation: usize,
    fresh: &Ident,
) -> syn::Result<TokenStream> {
    let context = &program.context;
    context.views_of(relation).into_iter().map(|view| {
        let layouts: Vec<usize> = context.layouts.iter().enumerate()
            .filter(|(_, layout)| layout.relation == view).map(|(j, _)| j).collect();
        if layouts.is_empty() {
            return Ok(TokenStream::new());
        }
        let operation = round::PublicationOp {
            kind: Ident::new("view_layouts", proc_macro2::Span::call_site()),
            layouts,
            view: Some(view),
        };
        if crate::storage::filtered_view(&program.storage, view) {
            filtered_view(program, full_states, holes, view_hole(entries, view), fresh, &[&operation])
        } else {
            view_operation(program, full_states, &operation)
        }
    }).collect()
}

/// One publication's admission, either serial (its own one-slot summary) or
/// split around the single summary observation of the whole publication cut.
struct AdmissionCode {
    serial: TokenStream,
    prepare: TokenStream,
    resolve: TokenStream,
    publish: TokenStream,
}

fn publication_code(
    program: &Program,
    full_states: &FullStates,
    holes: &[TokenStream],
    index_in_stratum: usize,
    transaction: &round::Publication,
    phase: &str,
    small_cut: bool,
    walk: Option<&TokenStream>,
) -> syn::Result<AdmissionCode> {
    let context = &program.context;
    let i = transaction.relation;
    let relation = &context.relations[i];
    let record = &device(program).relations[i];
    let packing = local("packing", i);
    let candidates = local("candidates", i);
    let fresh = local("fresh", i);
    let threads = device(program).layouts[relation.providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].permutation_threads;
    let order = &record.admitted_orders[0].columns;
    let permutation = match record.candidate_order.to_string().as_str() {
        "canonical" => quote!(::core::option::Option::None),
        "permutation" => quote!(::core::option::Option::Some((&[#(#order),*][..], #threads))),
        _ => unreachable!("checked candidate order certificate"),
    };
    let orders = admitted_orders(program, i, &fresh);
    let relation_name = relation.declaration.name.to_string();
    let canonical = local("layout", relation.providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout"));
    let mut operations = Vec::new();
    // View maintenance follows every base operation of the transaction: an
    // alias reads the base's published full and rebuilt delta hosts, and a
    // filtered view's operations share its one projected batch.
    let mut views = Vec::new();
    let mut filtered: Vec<(usize, Vec<&round::PublicationOp>)> = Vec::new();
    for operation in &transaction.operations {
        operations.push(match operation.kind.to_string().as_str() {
            "full_layouts" => full_layouts(program, full_states, context, i, &operation.layouts)?,
            "delta_swap" => {
                let delta = relation.delta_host.as_ref().expect("checked delta");
                let next = &relation.next;
                let ty = &relation.providers.next.ty;
                let run = admitted_name(i, record.relation_order);
                // Recorded `fresh_run` NEW: the fresh rows in relation order,
                // built directly; publishing it as the next delta is a move.
                quote!(
                    let #next: #ty = #delta.with_sorted(#run.clone(), #canonical.params())?;
                    #delta = #next;
                )
            }
            "delta_rebuild" => {
                let rebuilds = operation.layouts.iter().map(|&j| {
                    let layout = &context.delta_layouts[j];
                    let state = local("delta_layout", j);
                    let host = &layout.host;
                    let run = admitted_name(i, device(program).delta_layouts[j].admitted_order.expect("checked admitted order"));
                    quote!(#host = #host.with_sorted(#run.clone(), #state.params())?;)
                });
                quote!(#(#rebuilds)*)
            }
            "view_layouts" | "view_swap" | "view_rebuild" => {
                match operation.view.filter(|&view| crate::storage::filtered_view(&program.storage, view)) {
                    Some(view) => match filtered.iter_mut().find(|(v, _)| *v == view) {
                        Some((_, operations)) => operations.push(operation),
                        None => filtered.push((view, vec![operation])),
                    },
                    None => views.push(view_operation(program, full_states, operation)?),
                }
                continue;
            }
            _ => unreachable!("checked publication operation"),
        });
    }
    operations.extend(views);
    for (view, view_operations) in &filtered {
        let entry = context.strata.iter().flat_map(|s| &s.view_holes).find(|e| e.view == *view)
            .expect("checked Round: a filtered view of a member has its stratum view hole");
        operations.push(filtered_view(program, full_states, holes, entry, &fresh, view_operations)?);
    }
    let size = local("admit_input_len", i);
    let start = quote! {
        let #size = #candidates.iter().map(|batch| batch.len()).sum::<usize>();
        if ::gpu_relational_runtime::profiling() {
            ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #index_in_stratum, "admit", #relation_name);
        }
    };
    let report = quote! {
        if ::gpu_relational_runtime::trace_kernels() {
            ::std::eprintln!("gpu_datalog_admission\tstratum={}\tphase={}\tround={}\trelation={}\tcandidates={}\tadmitted={}",
                #index_in_stratum, #phase, __cq_gpu_round, #relation_name, #size, #fresh.len());
        }
    };
    let publish = quote!({
        #report
        #walk
        if ::gpu_relational_runtime::profiling() {
            ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #index_in_stratum, "orders", #relation_name);
        }
        #orders
        if ::gpu_relational_runtime::profiling() {
            ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #index_in_stratum, "publish", #relation_name);
        }
        #(#operations)*
        if ::gpu_relational_runtime::profiling() {
            ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #index_in_stratum, "holes", "");
        }
    });
    // SAFETY: every candidate uses this relation's checked packing. Each
    // admission gathers at most one radix portion at a time and leaves its
    // counts on device until the epoch's summary observation.
    let pending = local("pending_admission", i);
    let submit = quote!(unsafe {
        #canonical.admit_batches_in(&#packing, &#candidates, #permutation, &mut __cq_admit_group)?
    });
    let submit = if small_cut {
        quote!(match __cq_cut_fresh.take() {
            Some((fresh, distinct)) => {
                #canonical.record_admission(&#packing, #permutation, #size, distinct);
                ::gpu_relational_runtime::Admission::Ready(fresh)
            }
            None => #submit,
        })
    } else { submit };
    let prepare = quote! {
        #start
        let #pending = #submit;
        ::std::mem::drop(#candidates);
    };
    // SAFETY: the snapshot observed the group this admission was submitted to.
    let resolve = quote! {
        let #fresh = unsafe {
            #canonical.resolve_admission(#pending, &__cq_admit_snapshot, &#packing, #permutation)?
        };
    };
    // The prior delta and every maintained delta order have the same rows.
    // During recursion, replacing an already empty delta with an empty bag
    // changes neither the full index nor any view. A nonempty old delta MUST
    // still go through publication to clear it. Preserve diagnostic events.
    let (prepare, resolve, publish) = if phase == round::schedule::STEP
        && transaction.operations.iter().any(|op| op.kind == "delta_swap")
    {
        let delta = relation.delta_host.as_ref().expect("checked delta swap");
        let bridge = small_cut.then(|| quote!(|| __cq_cut_fresh.is_some()));
        let needed = quote! {
            #size != 0 || !#delta.is_empty() #bridge
                || ::gpu_relational_runtime::profiling() || ::gpu_relational_runtime::trace_kernels()
        };
        let prepare = quote! {
            #start
            let #pending = if #needed { Some(#submit) } else { None };
            ::std::mem::drop(#candidates);
        };
        let resolve = quote! {
            let #fresh = if let Some(#pending) = #pending {
                #resolve
                Some(#fresh)
            } else { None };
        };
        let publish = quote!(if let Some(#fresh) = #fresh { #publish });
        (prepare, resolve, publish)
    } else { (prepare, resolve, publish) };
    Ok(AdmissionCode {
        serial: quote!({
            let mut __cq_admit_group = ::gpu_relational_runtime::AdmissionCounts::new(__cq_gpu_pool.clone(), 1)?;
            #prepare
            let __cq_admit_snapshot = __cq_admit_group.observe()?;
            #resolve
            #publish
        }),
        prepare,
        resolve,
        publish,
    })
}

/// Replace each host identifier read by a hole with a dereferenced reference
/// parameter, recording `(parameter, host, type)` once per distinct host.
fn substitute(
    tokens: TokenStream,
    hosts: &std::collections::BTreeMap<String, Type>,
    parameters: &mut Vec<(Ident, Ident, Type)>,
) -> TokenStream {
    use proc_macro2::{Group, TokenTree};
    tokens
        .into_iter()
        .map(|token| match token {
            TokenTree::Ident(name) if hosts.contains_key(&name.to_string()) => {
                let position = parameters
                    .iter()
                    .position(|(_, host, _)| *host == name)
                    .unwrap_or_else(|| {
                        let parameter = format_ident!("__cq_gpu_input_{}", parameters.len());
                        parameters.push((
                            parameter,
                            name.clone(),
                            hosts[&name.to_string()].clone(),
                        ));
                        parameters.len() - 1
                    });
                let parameter = &parameters[position].0;
                quote!((*#parameter))
            }
            TokenTree::Group(group) => {
                let mut replacement = Group::new(
                    group.delimiter(),
                    substitute(group.stream(), hosts, parameters),
                );
                replacement.set_span(group.span());
                TokenStream::from(TokenTree::Group(replacement))
            }
            token => TokenStream::from(token),
        })
        .collect()
}

/// Whether a hole's query names anything bound outside the query, such as a
/// local of the function containing `datalog!`. Host declaration values are
/// substituted separately. Callees (`sym("…")`) are items visible to nested
/// functions; macros are opaque and conservatively count as environment reads.
pub(crate) fn reads_environment(cq: &round::cq::Program) -> bool {
    use round::cq::BodyItem;
    use syn::visit::Visit;
    struct Callees(std::collections::BTreeSet<String>);
    impl<'ast> Visit<'ast> for Callees {
        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(path) = &*call.func {
                if let Some(name) = path.path.get_ident() {
                    self.0.insert(cq_syntax::symbol_name(name));
                }
            }
            syn::visit::visit_expr_call(self, call);
        }
    }
    let mut bound = std::collections::BTreeSet::new();
    let mut expressions: Vec<&syn::Expr> = cq.query.head.args.iter().collect();
    expressions.extend(
        cq.query
            .captures
            .items
            .iter()
            .flat_map(cq_syntax::Capture::expressions),
    );
    for item in &cq.query.body {
        match item {
            BodyItem::Positive { atom } => {
                for argument in &atom.args {
                    match cq_syntax::rust::variable(argument) {
                        Some(variable) => {
                            bound.insert(cq_syntax::symbol_name(variable));
                        }
                        None => expressions.push(argument),
                    }
                }
            }
            BodyItem::Negation(negation) => expressions.extend(&negation.atom.args),
            BodyItem::Filter(filter) => expressions.push(&filter.condition),
            BodyItem::Let(binding) => {
                bound.extend(
                    cq_syntax::rust::bindings(&binding.pattern)
                        .iter()
                        .map(cq_syntax::symbol_name),
                );
                expressions.push(&binding.expression);
            }
            BodyItem::For(binding) => {
                bound.extend(
                    cq_syntax::rust::bindings(&binding.pattern)
                        .iter()
                        .map(cq_syntax::symbol_name),
                );
                expressions.push(&binding.expression);
            }
            _ => return true,
        }
    }
    expressions.into_iter().any(|expression| {
        let free = cq_syntax::rust::free_variables(expression);
        let mut callees = Callees(std::collections::BTreeSet::new());
        callees.visit_expr(expression);
        free.opaque
            || free
                .names
                .iter()
                .any(|name| !bound.contains(name) && !callees.0.contains(name))
    })
}

/// Formal rule P-DL-Gpu: interpret the recorded waves, admission owners,
/// publication placement and transactions over the recorded device states on
/// one device stream. Admission is fresh = unique(candidates) minus the
/// committed canonical layout; publication appends fresh rows to every layout.
/// Constructors consume recorded merge tiles and auxiliary geometry.
pub fn compile(program: &Program) -> syn::Result<syn::Expr> {
    compile_with(program, &HoleHooks::default())
}

/// A recursion policy never overrides a hand-scheduled step.
#[derive(Debug, PartialEq, Eq)]
pub enum Recursion {
    Rounds,
    BitvectorClosure,
    /// Seminaive variants selected by the offline planner.
    Adaptive(BTreeSet<usize>),
}

/// Round printer hooks keyed by `rule@delta` (the profile label without `#hole`).
/// Scheduling selectors also admit `#variant` relative to this Seminaive
/// program.
#[derive(Default)]
pub struct HoleHooks {
    /// Time isolated step writers without changing their checked execution strategy.
    pub single_profile: bool,
    /// Return final relation sizes instead of materializing host tuples.
    pub counts: bool,
    /// Borrow immutable publications across invocations of this declaration.
    pub resident: BTreeSet<String>,
    /// Requests GPU-ResumePasses from the generated terminal for each
    /// version, with its pass count (at least two).
    pub resume_passes: BTreeMap<String, u32>,
    /// Obsolete input observer requests are diagnosed with their rule and path.
    pub observe: BTreeMap<String, syn::Path>,
    /// Unpinned: plan guarded propagation or private diagonal closure.
    /// Explicit bit-vector closure or rounds pins never override structural legality checks.
    pub recursion: Option<Recursion>,
    /// GPU-BalanceLevels / GPU-BalanceOutput: versions whose generated terminal
    /// balances its first-level and terminal expansions over the grid (`balance_expansions;`).
    pub balance_expansions: BTreeSet<String>,
    /// GPU-WorkSharing: an allowlist for ordinary expansion pools. Unlisted
    /// generated versions without resume passes receive `no_work_sharing;`. Sequence still
    /// applies structural eligibility and the cooperative witness exception.
    /// Resume-pass versions keep their descriptor pools and are not listed.
    pub work_sharing: Option<BTreeSet<String>>,
}

/// `rule@delta` of a rule version: its rule label (or head relation) and the
/// delta occurrence it drives, `seed` for a seed version.
pub(crate) fn version_label(program: &Program, variant: usize, head: usize) -> String {
    let variant = &program.storage.seminaive.variants[variant];
    let label = program.storage.seminaive.strata.source.labels[variant.rule]
        .as_ref()
        .map(ToString::to_string)
        .unwrap_or_else(|| program.context.relations[head].declaration.name.to_string());
    let delta = variant
        .delta
        .map_or_else(|| "seed".to_owned(), |position| position.to_string());
    format!("{label}@{delta}")
}

/// [`compile`] with source-selected resume passes.
pub fn compile_with(program: &Program, hooks: &HoleHooks) -> syn::Result<syn::Expr> {
    print(program, hooks, true)
}

/// The `cq_stage::pass` body of [`compile_with`]: the stage runner has checked
/// the source Round contract (WF-DL-Round) once; target-owned checks still run.
pub fn pass(program: &Program, hooks: &HoleHooks) -> syn::Result<syn::Expr> {
    print(program, hooks, false)
}

fn print(program: &Program, hooks: &HoleHooks, standalone: bool) -> syn::Result<syn::Expr> {
    // Expansion instrumentation observes Sequence child and bag-output counts;
    // like an input hook, it is a consumer in addition to the set terminal.
    let observes_witnesses = std::env::var_os("CQ_EXPANSION_COUNTERS").is_some();
    let packed_aliases = PackedAliases::definitions(program)?;
    crate::storage::check_device(&program.storage)?;
    if standalone {
        round::contract::check(program)?;
    }
    let mut rule_inputs = crate::rule_inputs::Inputs::check(program, hooks)?;
    let crate::bindings::Checked { terminals, heads, shared } = crate::bindings::checked(program)?;
    let heads = &heads;
    let full_states = FullStates::build(&program.storage)?;
    ensure(
        program.policy.timing == "none",
        program,
        "GPU Datalog does not support recorded phase timing",
    )?;
    ensure(
        program.execution.is_empty(),
        program,
        "GPU Datalog does not support host execution certificates",
    )?;
    for hole in &program.holes {
        ensure(
            hole.interface == HoleInterface::Batch,
            hole,
            "GPU Datalog requires batch holes",
        )?;
    }
    for rule in program
        .context
        .strata
        .iter()
        .flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps))
    {
        ensure(
            rule.known == round::Admission::Admit,
            rule,
            "GPU Datalog admission is at admit only (ADM-InPlan GPU follow-up)",
        )?;
    }
    ensure(
        program
            .schedule
            .strata
            .iter()
            .all(|stratum| stratum.policy.is_empty()),
        &program.schedule,
        "GPU Datalog runs each hole as one device invocation; hole grain and inline advice are unsupported",
    )?;
    let context = &program.context;
    let device = device(program);
    ensure(
        device.scratch.arenas == "component" && device.scratch.release == "component",
        program,
        "GPU Datalog supports only component-scoped candidate arenas and scratch release",
    )?;
    // NEW is built from admission's fresh rows; its declared empty `next_init`
    // is checked by the device refinement and never printed.
    for relation in &device.relations {
        ensure(
            relation.next == "fresh_run",
            &relation.next,
            "GPU Datalog builds NEW only from fresh rows",
        )?;
    }
    for layout in context.layouts.iter().chain(&context.delta_layouts) {
        ensure(
            layout.protocol == storage::LayoutProtocol::Bulk,
            &layout.name,
            "GPU Datalog maintains bulk device layouts only",
        )?;
    }
    for output in &context.outputs {
        ensure(
            output.conversion == "borrowed_cloned_into_iter",
            output,
            "GPU Datalog outputs read borrowed canonical rows",
        )?;
    }
    let symbols = crate::storage::Symbols::from_program(&program.storage)?;
    // Hosts a hole may read through its CQ declarations, with their providers.
    let mut hosts = BTreeMap::<String, Type>::new();
    let relation_name = |relation: usize| context.relations[relation].declaration.name.to_string();
    for relation in &context.relations {
        if let Some(delta) = &relation.delta_host {
            hosts.insert(delta.to_string(), relation.providers.delta.ty.clone());
        }
    }
    for layout in context.layouts.iter().chain(&context.delta_layouts) {
        hosts.insert(layout.host.to_string(), layout.provider.ty.clone());
    }
    // The relation whose candidate arena each hole's terminal fills.
    let mut owners = vec![0usize; program.holes.len()];
    let mut scans = BTreeMap::new();
    let mut balanced_holes = BTreeSet::new();
    let mut no_work_sharing_holes = BTreeSet::new();
    let mut resume_passes = BTreeMap::new();
    for stratum in &context.strata {
        for key in &stratum.keys {
            hosts.insert(key.name.to_string(), key.provider.ty.clone());
            owners[key.hole] = key.relation;
        }
        for rule in stratum.seeds.iter().chain(&stratum.steps) {
            owners[rule.hole] = rule.head;
            let label = version_label(program, rule.variant, rule.head);
             // Variant indices (never hole ordinals) also distinguish two
             // unlabelled rules with the same head and delta position.
             let variant = format!("#{}", rule.variant);
             let requested = match (hooks.resume_passes.get(&label), hooks.resume_passes.get(&variant)) {
                 (Some(_), Some(_)) => return Err(syn::Error::new_spanned(rule, "duplicate resume_passes for one variant")),
                 (named, indexed) => named.or(indexed),
             };
             if let Some(&passes) = requested {
                resume_passes.insert(rule.hole, passes);
            }
             if hooks.balance_expansions.contains(&label) || hooks.balance_expansions.contains(&variant) {
                balanced_holes.insert(rule.hole);
            }
            if let Some(share) = &hooks.work_sharing {
                 let listed = share.contains(&label) || share.contains(&variant);
                 if listed && requested.is_some() {
                    return Err(syn::Error::new_spanned(rule, format!("rule version `{label}` cannot be both work_sharing and resume_passes")));
                }
                 if !listed && requested.is_none() {
                    no_work_sharing_holes.insert(rule.hole);
                }
            }
            if let Some(scan) = &rule.scan {
                let ty = match scan.source {
                    InputSource::Delta(relation) => &context.relations[relation].providers.delta.ty,
                    InputSource::Layout(layout) => &context.layouts[layout].provider.ty,
                    InputSource::DeltaLayout(layout) => &context.delta_layouts[layout].provider.ty,
                };
                scans.insert(rule.hole, (&scan.binding, ty));
            }
        }
    }
    // GPU-ViewHole: a view hole fills its view's candidate arena from the
    // scan of its base's delta (transaction) or canonical layout (load). It
    // is no rule: never in epochs, waves, admission or hooks.
    let view_holes: Vec<(&round::ViewHole, &str)> = context.strata.iter()
        .flat_map(|stratum| stratum.view_holes.iter().map(|entry| (entry, "delta")))
        .chain(context.view_loads.iter().map(|entry| (entry, "load")))
        .collect();
    let mut view_labels = BTreeMap::new();
    for &(entry, phase) in &view_holes {
        owners[entry.hole] = entry.view;
        let ty = match entry.scan.source {
            InputSource::Delta(relation) => &context.relations[relation].providers.delta.ty,
            InputSource::Layout(layout) => &context.layouts[layout].provider.ty,
            InputSource::DeltaLayout(layout) => &context.delta_layouts[layout].provider.ty,
        };
        scans.insert(entry.hole, (&entry.scan.binding, ty));
        view_labels.insert(entry.hole, (format!("view:{}", relation_name(entry.view)), phase));
    }
    if let Some(unknown) = hooks.resume_passes.keys().chain(&hooks.balance_expansions).chain(hooks.work_sharing.iter().flatten()).find(|key| {
        !context.strata.iter().flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps))
             .any(|rule| &version_label(program, rule.variant, rule.head) == *key
                 || &format!("#{}", rule.variant) == *key)
    }) {
        return Err(syn::Error::new(proc_macro2::Span::call_site(), format!("hole hook `{unknown}` names no rule version")));
    }
    let mut shared_epochs = BTreeMap::new();
    let mut shared_sinks = BTreeMap::new();
    for (epoch,groups) in shared {
        let mut emission = SharedEpoch::default();
        for group in groups {
            if observes_witnesses || group.holes().any(|i| resume_passes.contains_key(&i)) { continue; }
            shared_sinks.extend(crate::shared::lower(&group, heads, &mut emission));
        }
        if emission.slots != 0 { shared_epochs.insert(epoch, emission); }
    }
    // Only final rule writers are members: a key-set hole has an immediate
    // consumer, and a shared sink publishes without a Sequence result header.
    // GPU-KeyFactorization: holes whose Seminaive version factors its delta root
    // (DL-KeyFactorization) carry `factorize_delta;` on their terminal; nothing else does.
    let factored: BTreeSet<_> = context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps))
        .filter(|rule| program.storage.seminaive.variants[rule.variant].factorize_delta)
        .map(|rule| rule.hole).collect();
    let writer = |i: usize| {
        !observes_witnesses && !shared_sinks.contains_key(&i) && !heads.contains(&i)
    };
    // GPU-WriterLanes: a recursive stratum forks a writer lane for a head only
    // when a grouped-head writer or a syntactically replay-safe private writer
    // (`head_replay_safe`) already puts it on the cut.
    let lane_reasons = |cursor: bool| -> BTreeSet<(usize, usize)> {
        context.strata.iter().enumerate()
            .filter(|(_, s)| !s.steps.is_empty())
            .flat_map(|(index, s)| s.seeds.iter().chain(&s.steps).filter(move |rule| {
                let h = &program.holes[rule.hole];
                heads.contains(&rule.hole)
                    || (!cursor && writer(rule.hole) && crate::bindings::head_replay_safe(&h.cq))
            }).map(move |rule| (index, rule.head)))
            .collect()
    };
    let lane_heads = lane_reasons(false);
    let cursor_heads = lane_reasons(true);
    // A writer certified only by GPU-ReplayProof (staged scalars, codec calls,
    // constraints) joins the cut only as a recursive step. A seed that must
    // launch twice saves no read there. Since `first_launch { inputs }` most
    // seeds fit at once, so this could be measured again. A cut shortfall
    // resumes the hole at its final dispatch (retained counted stores and compacted roots), as the
    // immediate retry would.
    // On a head whose lane holds only private writers it stays on the owner
    // arena (`owner_private`): moving it onto the lane behind them would lose
    // the owner/lane overlap. A grouped cursor head already moved its writers
    // to the lane and re-runs whole holes on a cut shortfall (`retry_head`),
    // so there it only adds a member on the lane.
    let replay_writers: Vec<_> = context.strata.iter().enumerate()
        .flat_map(|(index, s)| s.seeds.iter().map(move |rule| (index, rule, false))
            .chain(s.steps.iter().map(move |rule| (index, rule, true))))
        .filter(|&(_, rule, step)| writer(rule.hole) && {
            let cq = &program.holes[rule.hole].cq;
            crate::bindings::head_replay_safe(cq) || (step && crate::bindings::replay_safe(cq))
        })
        .collect();
    let private: BTreeSet<_> = replay_writers.iter().map(|(_, rule, _)| rule.hole).collect();
    let owner_private: BTreeSet<_> = replay_writers.iter()
        .filter(|(index, rule, _)| {
            let head = (*index, rule.head);
            !crate::bindings::head_replay_safe(&program.holes[rule.hole].cq)
                && lane_heads.contains(&head) && !cursor_heads.contains(&head)
        })
        .map(|(_, rule, _)| rule.hole).collect();
    let set_writers: BTreeSet<_> = context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps))
        .map(|r| r.hole).filter(|i| !observes_witnesses
            && crate::bindings::set_replay_safe(&program.holes[*i].cq)).collect();
    // Shared sinks consume a group producer. They stay unconditional, so they
    // may not carry a guard.
    let required = required_inputs(program);
    let old_reads = disjoint_reads(program, &set_writers, |hole| shared_sinks.contains_key(&hole));
    let mut gates = vec![None; program.holes.len()];
    let mut rooms = vec![None; program.holes.len()];
    for rule in context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps)) {
        // DL-ViewGuard (GPU print): a guard is the load-time flag of a
        // zero-column view of an input; device storage rejects any other.
        let mut guards = Vec::new();
        for guard in &rule.guards {
            let edb = context.view(guard.relation)
                .is_some_and(|(_, base)| context.relations[base].declaration.value.is_some());
            ensure(
                !guard.delta && edb,
                &context.relations[guard.relation].declaration.name,
                "DL-ViewGuard: zero-column views of derived relations need a device count on GPU",
            )?;
            guards.push(cq_datalog_print::guard_full(guard.relation));
        }
        if shared_sinks.contains_key(&rule.hole) {
            ensure(
                guards.is_empty(),
                &program.holes[rule.hole].cq.name,
                "DL-ViewGuard: a guarded hole cannot be a shared sink",
            )?;
            continue;
        }
        let hosts = required[rule.variant].iter().map(|(&(full, relation), &host)| {
            if full && relation == rule.head {
                if let Some(&layout) = old_reads.get(&rule.hole) {
                    return local("old", layout);
                }
            }
            host.clone()
        });
        gates[rule.hole] = Some(quote!(true #(&& #guards)* #(&& !#hosts.is_empty())*));
        if room_from_inputs(device) {
            rooms[rule.hole] = Some(first_rows(context, &program.holes[rule.hole].cq, rule.scan.as_ref(), Some(&rule.fanout)));
        }
    }
    // Each hole is a separate function item: rustc type-checks a closure with
    // its enclosing body, so closures would keep the whole program one query.
    // A hole whose query reads a local of the code around `datalog!` keeps the
    // closure form, because a function item cannot capture locals.
    let mut hole_items = Vec::new();
    let mut hole_index = 0usize;
    let origins = crate::bindings::hole_origins(program);
    // Beside the Sequence dumps, record which rule version each rule hole
    // runs, so dumps of differently specialized builds match by rule label.
    if let Some(directory) = std::env::var_os("CQ_GPU_SEQUENCE_DUMP") {
        let mut rows = vec!["hole\tlabel\tdelta".to_owned()];
        for rule in context.strata.iter().flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps)) {
            let (label, phase, _) = crate::bindings::rule_version(program, rule);
            let name = &program.holes[rule.hole].cq.name;
            rows.push(format!("{name}\t{label}\t{phase}"));
        }
        for (&hole, (label, phase)) in &view_labels {
            let name = &program.holes[hole].cq.name;
            rows.push(format!("{name}\t{label}\t{phase}"));
        }
        let path = std::path::PathBuf::from(directory).join(format!("{}.round-holes.tsv", context.round_name));
        std::fs::write(&path, rows.join("\n") + "\n").map_err(|err| {
            syn::Error::new_spanned(program, format!("cannot dump Round holes to {}: {err}", path.display()))
        })?;
    }
    let mut unloaded: BTreeSet<usize> = context.view_loads.iter()
        .filter(|entry| context.view(entry.view).is_some_and(|(_, base)| context.relations[base].declaration.value.is_none()))
        .map(|entry| entry.hole).collect();
    let selected = match &hooks.recursion {
        Some(Recursion::Adaptive(variants)) => Some(variants),
        _ => None,
    };
    // Unlike a propagation bit-vector closure, a diagonal closure replaces both the seed
    // and the step. Never elide a scheduled writer or expose the restricted
    // relation to a custom reader. The checked view and consumer still run.
    let mut cycles = BTreeMap::new();
    if !observes_witnesses && matches!(hooks.recursion, None | Some(Recursion::Adaptive(_))) {
        let terminal = |hole: usize| program.holes[hole].pipeline.passes.last()
            .is_some_and(|p| p.path == syn::parse_quote!(::cq_gpu_sequence::translate_arena));
        let ordinary = |hole: usize| set_writers.contains(&hole) && terminal(hole);
        for (index, stratum) in context.strata.iter().enumerate() {
            let Some(cycle) = round::cycle::recognize(program, index) else { continue };
            let writers = cycle.paths.writers().map(|rule| rule.hole);
            if selected.is_some_and(|variants| !variants.contains(&cycle.paths.step.variant))
                || !ordinary(context.strata[cycle.consumer].seeds[0].hole)
                || stratum.view_holes.iter().any(|entry| !terminal(entry.hole))
                || writers.iter().any(|i| !ordinary(*i) || resume_passes.contains_key(i)
                    || balanced_holes.contains(i) || factored.contains(i) || shared_sinks.contains_key(i))
                || [cycle.paths.edge, cycle.paths.step.head, cycle.result].iter().any(|&i|
                    device.relations[i].input.columns.iter().any(|column| column.codec.is_some()))
                || context.relations[cycle.paths.edge].providers.canonical.is_none()
            {
                continue;
            }
            unloaded.extend(writers);
            cycles.insert(index, cycle);
        }
    }
    // Both entries have checked the Round contract of `program` above.
    let holes = cq_datalog_print::splice_admitted(program, |hole| {
        let index = hole_index;
        hole_index += 1;
        if let Some(sink) = shared_sinks.remove(&index) { return Ok(sink); }
        // A view load runs only where its base loads: an input's EDB load
        // (a swept base republishes through its delta view hole).
        if unloaded.contains(&index) { return Ok(TokenStream::new()); }
        let mut cq = hole.cq.clone();
        let encoded = rule_inputs.lower(&mut cq)?;
        // Staged view constants are read by the generated input reads.
        let standalone = !reads_environment(&cq) && !rule_inputs.reads_staged_view(&cq);
        let union_head = heads.contains(&index) && !observes_witnesses && terminals[index].union().is_some();
        let mut parameters = Vec::new();
        if standalone {
            for declaration in &mut cq.declarations {
                if let Some(value) = &mut declaration.value {
                    let expression = value.expression.to_token_stream();
                    value.expression =
                        syn::parse2(substitute(expression, &hosts, &mut parameters))?;
                }
            }
        }
        let generate = || {
            let mut pipeline = hole.invocation_pipeline()?;
            // Keep the recorded arena (including its hygiene) even when a
            // resume request displaces a shared group. The marker is not a CQ option.
            pipeline.passes.last_mut().expect("checked terminal").arguments = terminals[index].arena.clone();
            for pass in &mut pipeline.passes {
                pass.arguments = rule_inputs.respan(std::mem::take(&mut pass.arguments));
            }
            let terminal = pipeline.passes.last_mut().expect("checked GPU batch terminal");
            if private.contains(&index) {
                let arena = &terminal.arguments;
                terminal.arguments = quote!(private; #arena);
            }
            if let Some(&passes) = resume_passes.get(&index) {
                let arena = &terminal.arguments;
                terminal.arguments = if passes == 2 {
                    quote!(resume_passes; #arena)
                } else {
                    let passes = proc_macro2::Literal::u32_unsuffixed(passes);
                    quote!(resume_passes(#passes); #arena)
                };
            }
            if no_work_sharing_holes.contains(&index) {
                let arena = &terminal.arguments;
                terminal.arguments = quote!(no_work_sharing; #arena);
            }
            if balanced_holes.contains(&index) {
                let arena = &terminal.arguments;
                terminal.arguments = quote!(balance_expansions; #arena);
            }
            if factored.contains(&index) {
                let arena = &terminal.arguments;
                terminal.arguments = quote!(factorize_delta; #arena);
            }
            let label = match (origins[index], view_labels.get(&index)) {
                (Some(origin), _) => crate::bindings::source_label(program, origin),
                (None, Some((label, phase))) => syn::LitStr::new(&format!("{label}@{phase}"), hole.cq.name.span()),
                (None, None) => return Err(syn::Error::new_spanned(
                    &hole.cq.query, "GPU Datalog hole has no originating rule or view")),
            };
            let arena = &terminal.arguments;
            terminal.arguments = quote!(datalog_rule(#label, encoded #encoded); #arena);
            let ordinary = pipeline.start(cq.to_token_stream())?;
            if observes_witnesses { return Ok(ordinary); }
            let Some(plan) = terminals[index].union() else { return Ok(ordinary) };
            // The checked roles name CQ declarations *after* the scan/host
            // substitutions. No dependency on the order parameters were printed.
            let source = |role: &Ident| {
                cq.declarations.iter().find(|d| d.name == *role)
                    .and_then(|d| d.value.as_ref()).map(|v| &v.expression)
                    .ok_or_else(|| syn::Error::new_spanned(role, "missing UnionProject role"))
            };
            let (driver, lookup) = (source(&plan.driver)?, source(&plan.lookup)?);
            let (witness, group) = (plan.witness_second, plan.group_first);
            let trial = if union_head { quote!(Some(__cq_gpu_attempt)) } else { quote!(None) };
            let result = if heads.contains(&index) || private.contains(&index) { quote!(Some(batch)) } else { quote!(batch) };
            let deferred = if private.contains(&index) { quote!(None) } else { quote!(unreachable!("private union without a private writer slot")) };
            syn::parse2(quote!({
                match ::gpu_datalog_runtime::union_project::execute(
                    &mut *__cq_gpu_arena, #driver, #lookup, #witness, #group, #trial
                ).expect("checked UnionProject execution") {
                    ::gpu_datalog_runtime::union_project::Outcome::Detached(batch) => #result,
                    ::gpu_datalog_runtime::union_project::Outcome::Private => #deferred,
                    ::gpu_datalog_runtime::union_project::Outcome::Fallback => { #ordinary }
                }
            }))
        };
        let generate_set = || -> syn::Result<TokenStream> {
            let invocation = generate()?;
            if !set_writers.contains(&index) { return Ok(invocation); }
            let word = &device.relations[owners[index]].word;
            Ok(quote!(__cq_gpu_arena.with_set_output::<#word, _>(|__cq_gpu_arena| #invocation)))
        };
        if !standalone {
            return generate_set();
        }
        let function = format_ident!("__cq_gpu_hole_{}", index);
        let (scan_parameter, scan_argument) = match scans.get(&index) {
            Some((binding, ty)) => {
                (quote!(#binding: &#ty,), quote!(#binding,))
            }
            None => (quote!(), quote!()),
        };
        let arguments: Vec<_> = parameters.iter().map(|(_, host, _)| quote!(&#host)).collect();
        let invocation = generate_set()?;
        let arena = &device.relations[owners[index]].arena;
        let declared = parameters.iter().map(|(parameter, _, ty)| quote!(#parameter: &#ty));
        let batch = quote!(::gpu_relational_runtime::CandidateBatch);
        let result = if heads.contains(&index) || private.contains(&index) {
            quote!(::core::option::Option<#batch>)
        } else {
            batch
        };
        let trial_param = union_head.then(|| quote!(__cq_gpu_attempt: &mut ::gpu_datalog_runtime::HeadAttempt,));
        let trial_arg = union_head.then(|| quote!(__cq_gpu_attempt,));
        hole_items.push(quote!(
            fn #function(
                __cq_gpu_arena: &mut #arena,
                #trial_param #scan_parameter #(#declared,)*
            ) -> #result {
                #invocation
            }
        ));
        Ok(quote!(#function(&mut *__cq_gpu_arena, #trial_arg #scan_argument #(#arguments,)*)))
    })?;
    // GPU-ViewHole: a filtered view of an input is loaded while the input
    // loads, by a hole that may read staged rule inputs, so the staged inputs
    // are then defined before the loads rather than before the strata.
    let early_inputs = context.view_loads.iter().any(|entry| {
        context.view(entry.view).is_some_and(|(_, base)| context.relations[base].declaration.value.is_some())
    });
    // Setup and output run through the same partitioned runners as strata, so
    // the program body keeps only the owning locals rather than every
    // relation's construction, upload, permutation and error path.
    let mut slot = 0usize;
    let mut program_runner = || {
        let partition = format_ident!("partition_{}", slot % 16);
        slot += 1;
        quote!(::cq_gpu_sequence_runtime::__codegen::#partition::run)
    };
    let mut initialize = Vec::new();
    let mut union_inventory = Vec::new();
    for rule in context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps)) {
        if observes_witnesses { continue; }
        let Some(plan) = terminals[rule.hole].union() else { continue };
        let label = version_label(program, rule.variant, rule.head);
        union_inventory.push(format!("gpu_union_plan\t{label}#{}\tdriver={}\tlookup={}\twitness_col={}\tgroup_head_col={}",
            rule.hole, plan.driver, plan.lookup, usize::from(plan.witness_second), usize::from(!plan.group_first)));
    }
    if !union_inventory.is_empty() {
        let inventory = union_inventory.join("\n");
        initialize.push(quote! {
            if ::gpu_relational_runtime::trace_kernels() { ::std::eprintln!("{}", #inventory); }
        });
    }
    for (index, (layout, record)) in context.layouts.iter().zip(&device.layouts).enumerate() {
        if full_states.owner(index) != index {
            continue;
        }
        let (state, packing, host) = (
            local("layout", index),
            local("layout_packing", index),
            &layout.host,
        );
        let (state_ty, state_init, packing_init, ty, init) = (
            &record.state,
            &record.state_init,
            &record.packing,
            &layout.provider.ty,
            &record.init,
        );
        let runner = program_runner();
        initialize.push(quote!(
            let (#packing, mut #state, mut #host) = #runner(#[inline] || -> ::gpu_relational_runtime::Result<(_, #state_ty, #ty)> {
                let __cq_gpu_packing = #packing_init;
                let __cq_gpu_state: #state_ty = #state_init;
                let __cq_gpu_view: #ty = #init;
                Ok((__cq_gpu_packing, __cq_gpu_state, __cq_gpu_view))
            })?;
        ));
    }
    // Owners are initialized first: a canonical owner may occur after its alias.
    for (index, layout) in context.layouts.iter().enumerate() {
        let owner = full_states.owner(index);
        if owner != index {
            let host = &layout.host;
            let source = &context.layouts[owner].host;
            initialize.push(quote!(let mut #host = #source.clone();));
        }
    }
    for (index, (layout, record)) in context
        .delta_layouts
        .iter()
        .zip(&device.delta_layouts)
        .enumerate()
    {
        if crate::storage::subtree(&program.storage.delta_layouts[index]).is_some() {
            continue;
        }
        let (state, packing, host) = (
            local("delta_layout", index),
            local("delta_packing", index),
            &layout.host,
        );
        let (state_ty, state_init, packing_init, ty, init) = (
            &record.state,
            &record.state_init,
            &record.packing,
            &layout.provider.ty,
            &record.init,
        );
        let runner = program_runner();
        initialize.push(quote!(
            let (#packing, #state, mut #host) = #runner(#[inline] || -> ::gpu_relational_runtime::Result<(_, #state_ty, #ty)> {
                let __cq_gpu_packing = #packing_init;
                let __cq_gpu_state: #state_ty = #state_init;
                let __cq_gpu_view: #ty = #init;
                Ok((__cq_gpu_packing, __cq_gpu_state, __cq_gpu_view))
            })?;
        ));
    }
    // A subtree view delta layout aliases its base delta layout's host.
    for (index, layout) in context.delta_layouts.iter().enumerate() {
        if let Some(base) = crate::storage::subtree(&program.storage.delta_layouts[index]) {
            let (host, source) = (&layout.host, &context.delta_layouts[base].host);
            initialize.push(quote!(let mut #host = #source.clone();));
        }
    }
    for (index, (relation, record)) in context.relations.iter().zip(&device.relations).enumerate() {
        let packing = local("packing", index);
        let packing_init = &record.packing;
        let runner = program_runner();
        initialize.push(quote!(
            let #packing = #runner(#[inline] || -> ::gpu_relational_runtime::Result<::gpu_relational_runtime::Packing> {
                Ok(#packing_init)
            })?;
        ));
        // GPU-ViewHole sorts a filtered view's hole answer with an empty
        // full-key set state of its relation-order record.
        if crate::storage::filtered_view(&program.storage, index) {
            let state = crate::storage::relation_state(&program.storage, index)?;
            let (sorter, ty, init) = (local("view_sorter", index), &state.state, &state.state_init);
            let runner = program_runner();
            initialize.push(quote!(
                let #sorter: #ty = #runner(#[inline] || -> ::gpu_relational_runtime::Result<#ty> {
                    Ok(#init)
                })?;
            ));
        }
        let Some(delta) = &relation.delta_host else { continue };
        if let Some(base) = crate::storage::direct_base(&program.storage, index) {
            // A directly read view delta aliases its P-first R delta layout.
            let source = &context.delta_layouts[base].host;
            initialize.push(quote!(let mut #delta = #source.clone();));
            continue;
        }
        // An unread view delta has no canonical layout and stays empty.
        let active_bits = match relation.providers.canonical {
            Some(canonical) => device.layouts[canonical].active_bits.clone(),
            None => crate::storage::active_bits(&record.input.columns.iter().map(|column| &column.storage).collect::<Vec<_>>()),
        };
        let (ty, init) = (&relation.providers.delta.ty, &relation.providers.delta_init);
        let runner = program_runner();
        initialize.push(quote!(
            let mut #delta: #ty = #runner(#[inline] || -> ::gpu_relational_runtime::Result<#ty> {
                let __cq_gpu_active_bits = #active_bits;
                Ok(#init)
            })?;
        ));
    }
    for name in &hooks.resident {
        if !context.relations.iter().any(|r| r.declaration.value.is_some() && r.declaration.name == name.as_str()) {
            return Err(syn::Error::new_spanned(program, format!("resident input `{name}` is not an EDB declaration")));
        }
    }
    // EDB loading is one admission against the empty canonical layout followed
    // by publication into every full layout of the relation.
    for (index, relation) in context.relations.iter().enumerate() {
        let Some(value) = &relation.declaration.value else {
            continue;
        };
        let expression = &value.expression;
        let name = relation.declaration.name.to_string();
        let record = &device.relations[index];
        let word = &record.word;
        let columns = record.input.columns.iter().map(|column| &column.storage);
        let upload = format_ident!("__cq_gpu_upload");
        let fresh = local("fresh", index);
        let fallback = admission(program, context, index, &upload, &fresh);
        let (check_order, admit) = if record.candidate_order == "canonical" {
            (quote!(::gpu_relational_runtime::prepare_edb(words)), quote!(
                let #fresh = if __cq_gpu_ordered {
                    let len = #upload.len();
                    // SAFETY: prepare_edb established strict packed order, and this
                    // is the initial admission against an empty canonical set.
                    unsafe { ::gpu_relational_runtime::SortedBatch::from_sorted(#upload, len)? }
                } else { #fallback #fresh };
            ))
        } else { (quote!((words.len(), false)), fallback) };
        let orders = admitted_orders(program, index, &fresh);
        let layouts = context
            .layouts
            .iter()
            .enumerate()
            .filter(|(_, layout)| layout.relation == index)
            .map(|(j, _)| j)
            .collect::<Vec<_>>();
        let publish = full_layouts(program, &full_states, context, index, &layouts)?;
        let runner = program_runner();
        // DL-ViewGuard: each zero-column view of this input is a host flag,
        // computed once here from the input's host value by the view's pattern.
        let guards: Vec<usize> = context.views_of(index).into_iter()
            .filter(|&view| cq_datalog_print::is_guard(context, view)).collect();
        let constants = guards.iter().flat_map(|&view| cq_datalog_print::guard_constants(context, view));
        let flags: Vec<_> = guards.iter().map(|&view| cq_datalog_print::guard_full(view)).collect();
        let tests = guards.iter().map(|&view| {
            let test = cq_datalog_print::guard_filter(context, view, round::AnswerColumn::Borrowed);
            quote!(::cq_storage::rows::Rows::rows(host).any(|row| #test))
        });
        let flag_types = flags.iter().map(|_| quote!(bool));
        let build = quote! {
                __cq_gpu_edb_phase("edb/pack", #name);
                let (#upload, __cq_gpu_ordered) = ::gpu_relational_runtime::Buffer::from_iter_async(
                    __cq_gpu_pool.clone(),
                    ::cq_storage::rows::Rows::rows(host)
                        .map(<(#(#columns,)*) as ::gpu_relational_runtime::ScalarTuple>::pack_row::<#word>),
                    |words| {
                        let prepared = #check_order;
                        __cq_gpu_edb_phase("edb/upload", #name);
                        prepared
                    },
                )?;
                __cq_gpu_edb_phase("edb/admit", #name);
                #admit
                __cq_gpu_edb_phase("edb/orders", #name);
                #orders
                __cq_gpu_edb_phase("edb/publish", #name);
                #publish
        };
        if hooks.resident.contains(&name) {
            // A user codec may change its dictionary between invocations.
            // Cache only immutable scalar rows, never a derived relation.
            ensure(
                relation.declaration.columns.iter().all(|c| symbols.codec(c.logical_type_id).is_none())
                    && !context.strata.iter().any(|s| s.members.contains(&index)),
                &relation.declaration.name,
                "resident inputs require numeric EDBs without rule writers",
            )?;
            let types = relation.declaration.columns.iter().map(|c| &c.ty);
            let canonical = relation.providers.canonical.expect("EDB has a canonical layout");
            let state = local("layout", canonical);
            let canonical_host = &context.layouts[canonical].host;
            let hosts: Vec<_> = layouts.iter().map(|&j| &context.layouts[j].host).collect();
            let saved: Vec<_> = layouts.iter().map(|&j| local("resident", j)).collect();
            // Retain only immutable layout publications and the canonical
            // run used by the memory census. Re-evaluate guards and filtered
            // views: their constants can change independently of this EDB.
            let views = view_refresh(program, &full_states, &holes, &context.view_loads, index, canonical_host)?;
            initialize.push(quote!(
                #(#constants)*
                let ((#(#flags,)*), #state) = #runner(#[inline] || -> ::gpu_relational_runtime::Result<_> {
                    struct __CqInputSite;
                    let input: &::gpu_relational_runtime::ResidentInput<'_, (#(#types,)*)> = #expression;
                    let host = input.rows();
                    let __cq_gpu_guards = (#(#tests,)*);
                    let (run, (#(#saved,)*)) = input.prepare::<__CqInputSite, _>(&__cq_gpu_pool, || {
                        #build
                        Ok((::std::rc::Rc::new(#state), (#(#hosts.clone(),)*)))
                    })?;
                    #(#hosts = #saved.clone();)*
                    #views
                    Ok((__cq_gpu_guards, ::std::rc::Rc::clone(run)))
                })?;
            ));
        } else {
            let views = view_refresh(program, &full_states, &holes, &context.view_loads, index, &fresh)?;
            initialize.push(quote!(
                #(#constants)*
                let (#(#flags,)*) = #runner(#[inline] || -> ::gpu_relational_runtime::Result<(#(#flag_types,)*)> {
                    __cq_gpu_edb_phase("edb/input", #name);
                    let host = &(#expression);
                    let __cq_gpu_guards = (#(#tests,)*);
                    #build
                    #views
                    Ok(__cq_gpu_guards)
                })?;
            ));
        }
    }
    let mut strata = Vec::new();
    let mut closure_graphs = BTreeMap::new();
    // DL-PointerJumping: closures whose unordered rows go straight to the
    // output boundary, by relation.
    let mut returned_rows = BTreeMap::new();
    let automatic = !matches!(hooks.recursion, Some(Recursion::BitvectorClosure));
    let mut matched = cycles.len();
    for (index, stratum) in context.strata.iter().enumerate() {
        let mut keys = Vec::new();
        for key in &stratum.keys {
            let name = &key.name;
            let ty = &key.provider.ty;
            let record = &device.negations[negation(program, index, key)?];
            let (word, packing, state_ty, state_init) = (
                &record.word,
                &record.packing,
                &record.state,
                &record.state_init,
            );
            let relation = &device.relations[key.relation];
            let (arena_ty, arena_init) = (&relation.arena, &relation.arena_init);
            let invocation = &holes[key.hole];
            // A key set keeps at most the rows it reads.
            let room = room_from_inputs(device).then(|| {
                let (rows, label) = (first_rows(context, &program.holes[key.hole].cq, None, None), name.to_string());
                quote!(::gpu_datalog_runtime::first_launch::reserve(&mut arena, &#packing, #rows, 1, #label)?;)
            });
            keys.push(quote!(let #name: #ty = {
                let mut arena: #arena_ty = #arena_init;
                #room
                let __cq_gpu_arena = &mut arena;
                let batch = #invocation;
                let packing = #packing;
                let buffer = ::gpu_relational_runtime::concatenate_batches::<#word>(__cq_gpu_pool.clone(), &packing, &[batch])?;
                let state: #state_ty = #state_init;
                // SAFETY: candidate concatenation used this checked projected packing.
                let run = unsafe { state.sort_unique(&buffer, buffer.len())? };
                <#ty>::from_sorted(__cq_gpu_pool.clone(), packing, state.params(), run, state.active_bits())?
            };));
        }
        // Each stratum and phase runs as its own non-inlined function. Relation
        // states stay in the program body and are captured by reference, so
        // neither LLVM nor their error paths see one program-sized function.
        let runner = |offset: usize| {
            let partition = format_ident!("partition_{}", (3 * index + offset) % 16);
            quote!(::cq_gpu_sequence_runtime::__codegen::#partition::run)
        };
        let (stratum_runner, seed_runner, step_runner) = (runner(0), runner(1), runner(2));
        // Trim between strata, leaving the final pages for output materialization.
        let trim = (index + 1 < context.strata.len()).then(|| quote!(__cq_gpu_pool.release_unused()?;));
        let released = memory_snapshot(
            context, &full_states, &stratum.members, &[], &format!("stratum={index}/released"),
        );
        let stratum_id = u32::try_from(index).expect("stratum index exceeds marker ABI");
        let run_stratum = |body: TokenStream| quote!({
            let __cq_gpu_scc = ::gpu_relational_runtime::phases::SccRange::enter(#stratum_id);
            #stratum_runner(#[inline] || -> ::gpu_relational_runtime::Result<()> {
                #body
                Ok(())
            })?;
            if ::gpu_relational_runtime::release_at_stratum_boundary(&__cq_gpu_pool) {
                ::cq_gpu_sequence_runtime::release_cached_scratch(&__cq_gpu_pool);
                #trim
            }
            #released
            __cq_gpu_scc.finish();
        });
        if let Some(cycle) = cycles.get(&index) {
            let canonical = |i: usize| context.relations[i].providers.canonical_layout();
            // Either canonical edge order is valid: transposing the graph
            // preserves its cycles. Diagonal tuples are their own transpose.
            let edge = &context.layouts[canonical(cycle.paths.edge)].host;
            let closure = cycle.paths.step.head;
            let state = local("layout", canonical(closure));
            let fresh = local("fresh", closure);
            let size = local("admit_input_len", closure);
            // The initial state is empty and the emitted batch is already
            // sorted and distinct. Replay the ordinary seed transaction from
            // its publication boundary, including delta and filtered views.
            let publish = publication_code(program, &full_states, &holes, index,
                 &stratum.publication[0], round::schedule::SEED, false, None)?.publish;
            strata.push(run_stratum(quote!(
                let __cq_gpu_round = 0usize;
                let #fresh = ::gpu_datalog_runtime::cycle::diagonal(&#state, &#edge)?;
                let #size = #fresh.len();
                #publish
            )));
            continue;
        }
        // Only EpochCut writers can be forked: their output is consumed after
        // the joined cut. Other writers of the same head stay on the owner.
        let mut lanes = BTreeMap::new();
        for &i in &stratum.members {
            if lane_heads.contains(&(index, i)) {
                lanes.insert(i, lanes.len() % 4);
            }
        }
        // Capture before seed and before each step, not at a writer or replay:
        // old = the immutable publication immediately before this delta.
        let mut initial = TokenStream::new();
        let mut advance = TokenStream::new();
        for layout in stratum.steps.iter().filter_map(|r| old_reads.get(&r.hole).copied()).collect::<BTreeSet<_>>() {
            let host = &context.layouts[layout].host;
            let saved = local("saved", layout);
            let old = local("old", layout);
            initial.extend(quote!(let mut #saved = #host.clone();));
            advance.extend(quote!(let #old = ::core::mem::replace(&mut #saved, #host.clone());));
        }
        let mut walks = BTreeMap::new();
        let mut walk_setup = TokenStream::new();
        if automatic && !observes_witnesses && !hooks.single_profile
            && !matches!(hooks.recursion, Some(Recursion::Rounds))
            && cq_datalog_optimizations::sweep(program, index).is_none()
            && round::cycle::recognize(program, index).is_none()
        {
            for &relation in &stratum.members {
                if let Some(plan) = round::expansion::eligible(program, index, relation) {
                    if selected.is_some_and(|variants| !variants.contains(&plan.variant)) { continue; }
                    let first = plan.branches[0].hole;
                    let scheduled = |h: &usize| resume_passes.contains_key(h)
                        || balanced_holes.contains(h) || factored.contains(h);
                    if scheduled(&first) { continue; }
                    matched += 1;
                    let branches = plan.branches.iter().filter(|b| {
                        let h = b.hole;
                        // This is an independent one-witness probe, not an
                        // arena replay. Affine lets need the scalar proof.
                        !scheduled(&h) && crate::bindings::replay_safe(&program.holes[h].cq)
                            && !shared_sinks.contains_key(&h)
                            && program.holes[h].pipeline.passes.last()
                                .is_some_and(|p| p.path == syn::parse_quote!(::cq_gpu_sequence::translate_arena))
                    });
                    if let Some((setup, publish)) = expansion::lower(program, index, relation, branches, &rule_inputs) {
                        walk_setup.extend(setup);
                        walks.insert(relation, publish);
                    }
                    continue;
                }
                let walk = round::walk::eligible(program, index, relation);
                if selected.is_none() && walk.is_none() {
                    if let Some(variant) = round::expansion::chain(program, index, relation) {
                        let hole = stratum.steps.iter().find(|s| s.variant == variant).unwrap().hole;
                        if set_writers.contains(&hole) && !resume_passes.contains_key(&hole)
                            && !balanced_holes.contains(&hole) && !factored.contains(&hole)
                            && !shared_sinks.contains_key(&hole) && crate::bindings::replay_safe(&program.holes[hole].cq)
                            && program.holes[hole].pipeline.passes.last()
                                .is_some_and(|p| p.path == syn::parse_quote!(::cq_gpu_sequence::translate_arena))
                        {
                            if let Some((setup, publish)) = expansion::chain(program, index, relation, variant, &rule_inputs) {
                                walk_setup.extend(setup);
                                walks.insert(relation, publish);
                            }
                        }
                    }
                }
                let Some((variant, shape)) = walk else { continue };
                if selected.is_some_and(|variants| !variants.contains(&variant)) { continue; }
                let Some(rule) = stratum.steps.iter().find(|s| s.variant == variant) else { continue };
                if resume_passes.contains_key(&rule.hole) || balanced_holes.contains(&rule.hole)
                    || factored.contains(&rule.hole) { continue; }
                matched += 1;
                // An explicit adaptive choice may decline to ordinary rounds
                // when the terminal or its value representation is not a set.
                if !set_writers.contains(&rule.hole)
                    || shared_sinks.contains_key(&rule.hole)
                    || !program.holes[rule.hole].pipeline.passes.last()
                        .is_some_and(|p| p.path == syn::parse_quote!(::cq_gpu_sequence::translate_arena))
                    || [relation, shape.edge].into_iter().chain(shape.guards.iter().map(|g| g.relation))
                        .any(|i| device.relations[i].input.columns.iter().any(|c| c.codec.is_some()))
                { continue; }
                let policy = local("walk", relation);
                walk_setup.extend(quote!(let mut #policy = ::gpu_datalog_runtime::walk::Walk::default();));
                walks.insert(relation, walk_publication(context, index, relation, &shape, &policy));
            }
        }
        let (seed_groups, seed) = phase(program, &full_states, index, round::schedule::SEED, &holes, &shared_epochs, heads, &private, &owner_private, &gates, &rooms, &old_reads, &lanes, None, &BTreeMap::new())?;
        let seed = quote!(#initial #seed_runner(#[inline] || -> ::gpu_relational_runtime::Result<()> { #seed Ok(()) })?;);
        let (step_groups, step) = phase(program, &full_states, index, round::schedule::STEP, &holes, &shared_epochs, heads, &private, &owner_private, &gates, &rooms, &old_reads, &lanes, hooks.single_profile.then_some(&required), &walks)?;
        let step = quote!(#step_runner(#[inline] || -> ::gpu_relational_runtime::Result<()> { #advance #step Ok(()) })?;);
        let lengths = stratum
            .termination
            .iter()
            .map(|&i| {
                let delta = context.relations[i]
                    .delta_host
                    .as_ref()
                    .expect("checked delta");
                quote!(#delta.len())
            })
            .collect::<Vec<_>>();
        let condition = match stratum.termination_test.to_string().as_str() {
            "sum_delta_lengths" => quote!(0usize #(+ #lengths)* != 0),
            "any_delta" => quote!(false #(|| #lengths != 0)*),
            _ => unreachable!("checked termination"),
        };
        // A closure cannot replace an observed or hand-scheduled traversal.
        let bitvector_closure = match stratum.steps.as_slice() {
            [rule] if !matches!(hooks.recursion, Some(Recursion::Rounds))
                && selected.is_none_or(|variants| variants.contains(&rule.variant))
                && set_writers.contains(&rule.hole) && !resume_passes.contains_key(&rule.hole)
                && !balanced_holes.contains(&rule.hole) && !factored.contains(&rule.hole) =>
                crate::bitvector_closure::plan(program, index, automatic),
            _ => None,
        };
        let rounds = match bitvector_closure {
            Some(crate::bitvector_closure::Plan { relation, edge_rows, state, attempt, pointer_jumping, sweep, unread }) => {
                matched += 1;
                let next = closure_graphs.len();
                let observed = closure_graphs.entry(edge_rows.clone()).or_insert_with(|| local("swept", next));
                let fresh = local("fresh", relation);
                let orders = admitted_orders(program, relation, &fresh);
                let layouts = context.layouts.iter().enumerate()
                    .filter(|(_, layout)| layout.relation == relation).map(|(j, _)| j).collect::<Vec<_>>();
                let mut publish = full_layouts(program, &full_states, context, relation, &layouts)?;
                // GPU-ViewHole: the bit-vector closure publishes as one transaction; its
                // fresh rows become the base delta its view holes scan.
                if let Some(delta) = context.relations[relation].delta_host.as_ref()
                    && stratum.view_holes.iter().any(|entry| entry.scan.source == InputSource::Delta(relation))
                {
                    let run = admitted_name(relation, device.relations[relation].relation_order);
                    let canonical = local("layout", context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout"));
                    publish.extend(quote!(#delta = #delta.with_sorted(#run.clone(), #canonical.params())?;));
                }
                publish.extend(view_refresh(program, &full_states, &holes, &stratum.view_holes, relation, &fresh)?);
                // Reuse evidence of depth, not the closure: the next
                // direction and guards can differ.
                let publish = quote!(#observed.set(true); if !#fresh.is_empty() { #orders #publish } break;);
                // DL-PointerJumping: the rows are a duplicate-free bag disjoint
                // from the committed rows. A relation that is only returned
                // hands them, with its committed rows, to the output boundary,
                // which denotes a set whatever its order; any other relation
                // sorts them into an ordinary run for its readers.
                let returned = unread && context.outputs.iter().any(|output| output.relation == relation)
                    && context.relations[relation].declaration.columns.iter()
                        .all(|column| symbols.codec(column.logical_type_id).is_none());
                let jumped = pointer_jumping.map(|closure| {
                    let taken = if returned {
                        let rows = local("returned", relation);
                        returned_rows.insert(relation, rows.clone());
                        quote!(#observed.set(true); #rows = ::core::option::Option::Some(__cq_gpu_rows); break;)
                    } else {
                        quote!(
                            let #fresh = ::gpu_datalog_runtime::pointer_jumping::sorted(&#state, &__cq_gpu_rows)?;
                            #publish
                        )
                    };
                    quote!(
                        let __cq_gpu_whole = #returned;
                        if let Some(__cq_gpu_rows) = #closure { #taken }
                    )
                });
                let swept = sweep.map(|closure| quote!(if let Some(#fresh) = #closure { #publish }));
                quote!(
                    // The seed is round zero. Spend the probe budget doing
                    // useful sparse work; a short closure never reads back the
                    // graph. A later bit-vector closure starts from *all* committed rows,
                    // so its fresh set excludes the entire sparse prefix.
                    let __cq_gpu_observed = #observed.get();
                    let __cq_gpu_attempt = #attempt;
                    while #condition {
                        if Some(__cq_gpu_round) == __cq_gpu_attempt {
                            #jumped
                            #swept
                        }
                        #step
                    }
                )
            }
            None => match stratum.loop_form.to_string().as_str() {
                "while_nonempty" => quote!(while #condition { #step }),
                "loop_until_empty" => quote!(loop { if !(#condition) { break; } #step }),
                _ => unreachable!("checked loop"),
            },
        };
        let lane_count = lanes.len().min(4);
        let lane_setup = (lane_count != 0).then(|| quote!(
            let __cq_gpu_lanes = ::gpu_relational_runtime::Lanes::new(&__cq_gpu_pool, #lane_count)?;
        ));
        let arenas = stratum.members.iter().map(|&i| {
            let arena = local("arena", i);
            let (ty, init) = (&device.relations[i].arena, &device.relations[i].arena_init);
            match lanes.get(&i) {
                Some(&k) => {
                    let owner = local("arena_owner", i);
                    quote!(
                        let mut #arena: #ty = { let __cq_gpu_pool = __cq_gpu_lanes.pool(#k); #init };
                        #[allow(unused_mut, unused_variables)]
                        let mut #owner: #ty = #init;
                    )
                }
                None => quote!(let mut #arena: #ty = #init;),
            }
        });
        strata.push(run_stratum(quote!(
            #lane_setup
            #(#arenas)*
            #(#keys)*
            #seed_groups #step_groups
            #walk_setup
            let mut __cq_gpu_round = 0usize;
            #seed
            #rounds
        )));
    }
    let (outputs, output_types): (Vec<_>, Vec<_>) = context.outputs.iter().map(|output| {
        let relation = &context.relations[output.relation];
        let canonical = &context.layouts[relation.providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")];
        let host = &canonical.host;
        let whole = returned_rows.get(&output.relation);
        if hooks.counts {
            // A taken pointer jump returns the entire answer, including seeds.
            let count = match whole {
                Some(returned) => quote!(match &#returned {
                    Some(rows) => rows.len(),
                    None => #host.len(),
                }),
                None => quote!(#host.len()),
            };
            return (count, quote!(usize));
        }
        let at = &device.relations[output.relation].output_permutation;
        let row_types = relation.declaration.columns.iter().map(|declared| &declared.ty);
        let ty = quote!(::std::vec::IntoIter<(#(#row_types,)*)>);
        let fields = relation.declaration.columns.iter().zip(at).map(|(declared, position)| {
            let ty = &declared.ty;
            match symbols.codec(declared.logical_type_id) {
                // DECODE P: generated SymbolCodec inverse resolves final datalog host output fields.
                Some(codec) => quote!(<#codec as ::gpu_relational_runtime::SymbolCodec<#ty>>::decode(__cq_gpu_row.field(#position) as u32)),
                // DECODE P: generated numeric carrier inversion constructs final host output fields.
                None => quote!(__cq_gpu_row.field(#position) as #ty),
            }
        }).collect::<Vec<_>>();
        // Canonical keys cross to the host only at the output boundary, where
        // each is written once as its logical host row.
        let runner = program_runner();
        // DECODE P: invert canonical radix key fields only at final output.
        let committed = quote!(#host.publish_rows(&mut __cq_gpu_output, |__cq_gpu_row| (#(#fields,)*))?);
        let rows = match whole {
            // DL-PointerJumping: a taken closure holds the whole relation.
            Some(returned) => quote!(match &#returned {
                // DECODE P: the same field inversion, for rows that never entered a sorted run.
                Some(__cq_gpu_returned) => ::gpu_datalog_runtime::pointer_jumping::download(
                    &mut __cq_gpu_output, &#host, __cq_gpu_returned, |__cq_gpu_row| (#(#fields,)*),
                )?,
                None => #committed,
            }),
            None => committed,
        };
        (quote!(#runner(#[inline] || -> ::gpu_relational_runtime::Result<#ty> {
            Ok(#rows.into_iter())
        })?), ty)
    }).unzip();
    let (result, result_type) = if outputs.len() == 1 {
        (outputs[0].clone(), output_types[0].clone())
    } else {
        (quote!((#(#outputs,)*)), quote!((#(#output_types,)*)))
    };
    let publish = if hooks.counts {
        quote! {
            // No blocking copy to wait for the last writer when phase timing is off.
            if ::std::env::var_os("GPU_DATALOG_PHASES").is_none() {
                __cq_gpu_pool.stream().synchronize()?;
            }
            let __cq_gpu_result = #result;
        }
    } else {
        quote! {
            let mut __cq_gpu_output = ::gpu_datalog_runtime::output::staging(&__cq_gpu_pool);
            let __cq_gpu_result = #result;
            ::std::mem::drop(__cq_gpu_output);
        }
    };
    let relation_count = context.relations.len();
    let indices = (0..relation_count).collect::<Vec<_>>();
    let initialized = memory_snapshot(context, &full_states, &indices, &[], "initialized");
    let initialized_runner = program_runner();
    let initialized = quote!(#initialized_runner(#[inline] || { #initialized }););
    let census = context.layouts.iter().enumerate().map(|(index, layout)| {
        let host = &layout.host;
        let owner = full_states.owner(index);
        let relation = context.relations[layout.relation].declaration.name.to_string();
        quote!(#host.trace_full_state(#relation, #index, #owner);)
    });
    if !observes_witnesses && selected.is_some_and(|variants| matched != variants.len()) {
        return Err(syn::Error::new_spanned(program, "adaptive recursion requires eligible, unscheduled propagation or cycle step variants"));
    }
    let strategy = (!closure_graphs.is_empty()).then(|| {
        let observed = closure_graphs.values();
        quote!(
            let __cq_gpu_strategy = ::gpu_datalog_runtime::bitvector_closure::Strategy::select(#automatic);
            if __cq_gpu_strategy == ::gpu_datalog_runtime::bitvector_closure::Strategy::Whole
                || __cq_gpu_strategy == ::gpu_datalog_runtime::bitvector_closure::Strategy::Partition {
                ::gpu_datalog_runtime::bitvector_closure::preload(&__cq_gpu_pool)?;
            }
            #(let #observed = ::core::cell::Cell::new(false);)*
        )
    });
    let returned = returned_rows.values();
    let single_setup = hooks.single_profile.then(|| quote!(
        let mut __cq_gpu_single = ::gpu_datalog_runtime::single::Selection::from_env()?;
    ));
    let single_finish = hooks.single_profile.then(|| quote!(__cq_gpu_single.finish()?;));
    let input_setup = rule_inputs.setup();
    let (early_setup, input_setup) = if early_inputs { (input_setup, TokenStream::new()) } else { (TokenStream::new(), input_setup) };
    syn::parse2(quote!({
        #packed_aliases
        #(#hole_items)*
        // The result type is spelled out: with `Result<_>`, every `?` in this
        // body leaves trait, subtype and WF obligations on the unresolved
        // result that stay pending until the final `Ok`, and rustc rescans
        // them at each later inference step (quadratic type checking).
        (|| -> ::gpu_relational_runtime::Result<#result_type> {
            let __cq_gpu_pool = ::gpu_relational_runtime::thread_pool()?;
            #single_setup
            #strategy
            ::gpu_relational_runtime::phases::start();
            let __cq_gpu_edb_phase = |phase: &'static str, relation: &str| {
                if ::gpu_relational_runtime::profiling() {
                    ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, 0, phase, relation);
                }
            };
            __cq_gpu_edb_phase("setup", "");
            let __cq_gpu_trace_rounds = ::std::env::var_os("GPU_DATALOG_TRACE_ROUNDS").is_some();
            let __cq_gpu_trace_memory = ::std::env::var_os("GPU_DATALOG_TRACE_MEMORY").is_some();
            ::gpu_relational_runtime::reset_work_counters();
            let mut __cq_gpu_memory_usage = if __cq_gpu_trace_memory {
                ::std::vec![::gpu_relational_runtime::MemoryUse::default(); #relation_count]
            } else { ::std::vec::Vec::new() };
            #early_setup
            #(#initialize)*
            #initialized
            #input_setup
            ::gpu_relational_runtime::phases::mark(&__cq_gpu_pool, "setup")?;
            if ::gpu_relational_runtime::profiling() {
                ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, 0, "holes", "");
            }
            ::gpu_relational_runtime::trace_work("setup");
            ::gpu_relational_runtime::reset_work_counters();
            #(let mut #returned = ::core::option::Option::None;)*
            #(#strata)*
            #single_finish
            if ::gpu_relational_runtime::profiling() {
                ::std::eprintln!("gpu_datalog_begin_profile");
                ::gpu_relational_runtime::profile_report(&__cq_gpu_pool);
            }
            if __cq_gpu_trace_memory { #(#census)* }
            ::gpu_relational_runtime::phases::mark(&__cq_gpu_pool, "fixpoint")?;
            ::gpu_relational_runtime::trace_work("fixpoint");
            #publish
            ::gpu_relational_runtime::phases::mark(&__cq_gpu_pool, "output")?;
            Ok(__cq_gpu_result)
        })().expect("GPU Datalog execution failed")
    }))
}

#[derive(Default)]
pub(crate) struct SharedEpoch {
    pub(crate) state: TokenStream,
    pub(crate) prepare: TokenStream,
    pub(crate) submit: TokenStream,
    pub(crate) observe: TokenStream,
    pub(crate) outputs: BTreeMap<usize, Ident>,
    pub(crate) slots: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Member {
    // Validation follows the original order: private writers in wave order,
    // then grouped heads by relation. Member number need not be a word offset.
    // `owner`: a private writer that runs on its head's owner arena although
    // the head has a writer lane.
    Private { ordinal: usize, hole: usize, relation: usize, owner: bool },
    Head(usize),
}

/// For a recursive binary self-join, assign simultaneous arrivals to the
/// first pivot: (delta × full) union (old × delta). Admission publishes
/// full = old disjoint-union delta, so no witness is lost. Restrict this
/// to pure set writers with exactly the two reads, never a view, shared
/// producer or witness-counting execution.
fn disjoint_reads(
    program: &Program,
    set_writers: &BTreeSet<usize>,
    shared: impl Fn(usize) -> bool,
) -> BTreeMap<usize, usize> {
    let mut reads = vec![Vec::new(); program.storage.seminaive.variants.len()];
    for read in &program.storage.reads {
        reads[read.variant].push(read);
    }
    let context = &program.context;
    let mut old = BTreeMap::new();
    for stratum in &context.strata {
        let mut first = BTreeMap::new();
        for rule in &stratum.steps {
            let variant = &program.storage.seminaive.variants[rule.variant];
            if !set_writers.contains(&rule.hole) || shared(rule.hole) || context.view(rule.head).is_some() {
                continue;
            }
            let [a, b] = reads[rule.variant].as_slice() else { continue };
            let (full, delta) = if a.kind == "full" { (a, b) } else { (b, a) };
            if full.kind != "full" || context.layouts[full.index].relation != rule.head
                || storage::guard_read(&delta.kind).is_some() || delta.kind == "full" {
                continue;
            }
            let relation = if delta.kind == "direct" { delta.index } else { context.delta_layouts[delta.index].relation };
            if relation != rule.head { continue; }
            let Some(pivot) = variant.delta else { continue };
            if *first.entry(variant.rule).or_insert(pivot) != pivot {
                old.insert(rule.hole, full.index);
            }
        }
    }
    old
}

/// Storage records exactly one read per positive occurrence, never a frozen
/// anti-join or another version's alternative. All permutations of a snapshot
/// have the same row count. Test the delta first, even for static-root plans.
fn required_inputs(program: &Program) -> Vec<BTreeMap<(bool, usize), &Ident>> {
    let context = &program.context;
    let mut inputs = vec![BTreeMap::new(); program.storage.seminaive.variants.len()];
    for read in &program.storage.reads {
        // DL-ViewGuard: a guard read has no host to test for emptiness.
        if storage::guard_read(&read.kind).is_some() {
            continue;
        }
        let (full, relation, host) = if read.kind == "direct" {
            (false, read.index, context.relations[read.index].delta_host.as_ref().expect("checked delta"))
        } else {
            let full = read.kind == "full";
            let layout = if full { &context.layouts[read.index] } else { &context.delta_layouts[read.index] };
            (full, layout.relation, &layout.host)
        };
        inputs[read.variant].entry((full, relation)).or_insert(host);
    }
    inputs
}

/// The rows a writer without a count gets room for (`first_launch { inputs }`):
/// those of the reads that can add rows, split where the body splits into parts
/// that share no variable. `fanout` is the recorded DL-Fanout of each positive
/// read; without it every read may add rows. A computed value stands for the
/// variables it reads, and an equality joins its two sides. Other conditions and
/// negated atoms only remove rows, so they join nothing.
///
/// A step joins the rows that just arrived with finished relations. Its part
/// grows from the delta, so the size of those relations says little about it.
fn first_rows(
    context: &RoundContext, cq: &round::cq::Program, scan: Option<&round::ScanBinding>, fanout: Option<&[round::Fanout]>,
) -> TokenStream {
    use cq_syntax::{Constraint, EqualityValue, constraint::{Comparison, Term}, rust, symbol_name};
    use round::cq::BodyItem;
    #[derive(Default)]
    struct Part { names: BTreeSet<String>, growing: Vec<(TokenStream, bool)>, delta: Option<TokenStream> }
    let deltas = context.delta_layouts.iter().map(|layout| &layout.host)
        .chain(context.relations.iter().filter_map(|relation| relation.delta_host.as_ref()));
    let hosts: BTreeMap<_, _> = context.layouts.iter().map(|layout| (layout.host.to_string(), (&layout.host, false)))
        .chain(deltas.map(|host| (host.to_string(), (host, true)))).collect();
    // The query reads a provider under its own name, declared as `(&host)`.
    let host = |relation: &Ident| match scan.filter(|scan| scan.binding == *relation).map(|scan| &scan.source) {
        Some(InputSource::Delta(i)) => context.relations[*i].delta_host.as_ref().map(|host| (host, true)),
        Some(InputSource::Layout(i)) => Some((&context.layouts[*i].host, false)),
        Some(InputSource::DeltaLayout(i)) => Some((&context.delta_layouts[*i].host, true)),
        None => {
            let declared = cq.declarations.iter().find(|declaration| declaration.name == *relation)?.value.as_ref()?;
            rust::free_variables(&declared.expression).names.iter().find_map(|name| hosts.get(name).copied())
        }
    };
    let reads = cq.query.body.iter().filter(|item| matches!(item, BodyItem::Positive { .. })).count();
    let mut fanout = fanout.filter(|recorded| recorded.len() == reads).into_iter().flatten();
    // Every bound name, with the read variables it stands for.
    let mut origin: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut parts: Vec<Part> = Vec::new();
    for item in &cq.query.body {
        let of = |names: &[&Ident]| -> BTreeSet<String> {
            names.iter().filter_map(|name| origin.get(&symbol_name(name))).flatten().cloned().collect()
        };
        let read = |expression: &syn::Expr| -> BTreeSet<String> {
            let bound = origin.keys().cloned().collect();
            rust::free_variables(expression).dependencies(&bound).iter().flat_map(|name| &origin[name]).cloned().collect()
        };
        let mut part = Part::default();
        match item {
            BodyItem::Positive { atom } => {
                // The size of an unknown input is no bound: `0` beside it keeps its part a guess.
                let (rows, delta) = host(&atom.relation)
                    .map_or_else(|| (quote!(0usize), false), |(host, delta)| (quote!(#host.len()), delta));
                if fanout.next() != Some(&round::Fanout::Filter) { part.growing.push((rows.clone(), delta)); }
                part.delta = delta.then_some(rows);
                part.names = atom.args.iter().flat_map(read).collect();
                for name in atom.args.iter().filter_map(rust::variable).map(symbol_name) {
                    let stands = origin.entry(name.clone()).or_insert_with(|| BTreeSet::from([name]));
                    part.names.extend(stands.iter().cloned());
                }
            }
            BodyItem::Let(binding) => {
                let names = read(&binding.expression);
                origin.extend(rust::bindings(&binding.pattern).iter().map(|name| (symbol_name(name), names.clone())));
                continue;
            }
            BodyItem::For(binding) => {
                part.names = read(&binding.expression);
                part.growing.push((quote!(0usize), false));
                for name in rust::bindings(&binding.pattern).iter().map(symbol_name) {
                    part.names.insert(name.clone());
                    origin.insert(name.clone(), BTreeSet::from([name]));
                }
            }
            BodyItem::Equality(equality) => {
                let right = match &equality.right {
                    EqualityValue::Variable(name) => of(&[name]),
                    EqualityValue::Literal(expression) => read(expression),
                };
                let left = symbol_name(&equality.left);
                if !origin.contains_key(&left) { origin.insert(left, right); continue; }
                part.names = of(&[&equality.left]);
                part.names.extend(right);
            }
            BodyItem::Constraint(Constraint::Compare { left: Term::Variable(left), comparison: Comparison::Eq(_), right: Term::Variable(right) }) =>
                part.names = of(&[left, right]),
            _ => continue,
        }
        parts.retain_mut(|other| {
            if other.names.is_disjoint(&part.names) { return true; }
            part.names.append(&mut other.names);
            part.growing.append(&mut other.growing);
            part.delta = part.delta.take().or(other.delta.take());
            false
        });
        parts.push(part);
    }
    let parts = parts.into_iter().filter(|part| !part.growing.is_empty()).map(|part| {
        let rows: Vec<_> = match (part.delta, part.growing.as_slice()) {
            (Some(delta), growing) if !matches!(growing, [(_, true)]) => vec![delta, quote!(0usize)],
            _ => part.growing.into_iter().map(|(rows, _)| rows).collect(),
        };
        quote!(&[#(#rows),*][..])
    });
    quote!(::gpu_datalog_runtime::first_launch::rows(&[#(#parts),*]))
}

/// One cut and one replay loop. Head appends replay in the original wave
/// order; a private shortfall re-enters its ordinary checked terminal.
fn head_attempts(
    group: &Ident, members: &BTreeMap<Member, usize>, head_live: &BTreeMap<usize, Vec<Ident>>,
    head_rooms: &BTreeMap<usize, TokenStream>, phase: &str,
    functions: &[TokenStream], launches: &[TokenStream], replays: &[TokenStream],
    publish: &[TokenStream], lanes_used: bool,
    shared: Option<&SharedEpoch>, shared_heads: &[TokenStream], shared_owner_arenas: &TokenStream,
    small_cut: Option<&TokenStream>, profiles: &BTreeMap<usize, TokenStream>,
) -> TokenStream {
    let phase_index = usize::from(phase == round::schedule::STEP);
    let mut begin = TokenStream::new();
    let validate = members.iter().map(|(&member, &slot)| {
        let action = match member {
            Member::Private { hole, relation, owner, .. } => {
                let arena = local(if owner { "arena_owner" } else { "arena" }, relation);
                let batch = local("result", hole);
                let launch = local("launch", hole);
                // The cut admitted the rows of the attempt it now rejects. A
                // missed intermediate store reports few rows and no failure,
                // so its counts alone do not show that they are partial.
                let forget = small_cut.map(|_| quote!(__cq_cut_output = None;));
                quote! {
                    // SAFETY: the arena parks only this writer's lease, and
                    // private records are consumed in launch order.
                    #batch = unsafe { #arena.finish_private(#group.private_record(&__cq_gpu_words, #slot))? };
                    if #batch.is_none() { #forget #batch = #launch(&mut #arena)?; }
                    #group.complete(#slot);
                }
            }
            Member::Head(head) => {
                let arena = local("arena", head);
                let candidates = local("candidates", head);
                let packing = local("packing", head);
                let previous = local("previous", head);
                let live = &head_live[&head];
                let room = head_rooms.get(&head);
                let profile = profiles.get(&head);
                let attempt = local("attempt", head);
                // A short recursive group replays every writer. Bootstrap
                // one reusable MiB on a miss, not on every head or seed.
                let floor = if phase == round::schedule::STEP && live.len() > 1 {
                    quote!((1 << 20) / (#packing.word_bits() as usize / 8))
                } else { quote!(0usize) };
                // A head whose producers all have an empty positive input opens
                // no lease or cursor; its slot stays inactive, so the cut never
                // reads it (an all-inactive cut performs no download).
                begin.extend(quote! {
                    if false #(|| #live)* {
                        #room
                        #arena.begin_head(&#group, #slot, #packing.clone(), #phase_index)?;
                    } else {
                        #arena.skip_empty_head(#phase_index);
                    }
                    let mut #previous = 0usize;
                    let mut #attempt = ::gpu_datalog_runtime::HeadAttempt::default();
                });
                quote! {
                    let (rows, failure) = #group.record(&__cq_gpu_words, #slot);
                    if let Some(reserve) = #attempt.retry_rows(rows, failure, #arena.head_capacity(), #floor)? {
                        #candidates.clear();
                        #arena.retry_head(reserve)?;
                        if __cq_gpu_trace_rounds { __cq_gpu_head_replays += 1; }
                        #previous = 0;
                        retry = true;
                    } else {
                        // SAFETY: every append fit and the sticky failure bit is clear.
                        let batch = unsafe { #arena.finish_head(rows)? };
                        #profile
                        if !batch.is_empty() { #candidates.push(batch); }
                        #group.complete(#slot);
                    }
                }
            }
        };
        quote! {
            if #group.active(#slot) {
                #action
            }
        }
    }).collect::<TokenStream>();
    let snapshot = if let Some(epoch) = shared {
        let (submit, observe) = (&epoch.submit, &epoch.observe);
        quote! {
            let mut __cq_gpu_shared_pending = false;
            if __cq_gpu_shared_enabled {
                let __cq_gpu_shared_cursors = &#group;
                #shared_owner_arenas
                #submit
            }
            let __cq_gpu_words = if __cq_gpu_shared_pending {
                let all = #group.read_shared()?;
                let __cq_gpu_words = #group.shared_records(&all);
                __cq_gpu_shared_pending = false;
                #observe
                all
            } else { #group.read()? };
            let mut retry = __cq_gpu_shared_pending;
        }
    } else if let Some(submit) = small_cut {
        quote! {
            #[allow(unused_mut)]
            let (mut __cq_cut_output, __cq_gpu_words) = match #submit {
                Some((output, words)) => (Some(output), words),
                None => (None, #group.read()?),
            };
            let mut retry = false;
        }
    } else {
        quote! { let __cq_gpu_words = #group.read()?; let mut retry = false; }
    };
    let finish_small = small_cut.map(|_| quote! {
        if let Some(output) = __cq_cut_output {
            let (rows, failed) = #group.record(&__cq_gpu_words, 0);
            if !failed && rows <= output.len() {
                let (fresh, distinct) = #group.admitted_counts(&__cq_gpu_words)?;
                if fresh > distinct || distinct > rows { return Err("invalid small-admission summary".into()); }
                // SAFETY: the validated writer fed this same-cut, same-stream
                // stable sort and absent compaction. No consumer saw padding.
                __cq_cut_fresh = Some((unsafe { ::gpu_relational_runtime::SortedBatch::from_sorted(output, fresh)? }, distinct));
            }
        }
    });
    // Insert later holes first: positions exclude earlier deferred outputs.
    let shared_heads = shared_heads.iter().rev();
    let fork = lanes_used.then(|| quote!(__cq_gpu_lanes.fork()?;));
    let join = lanes_used.then(|| quote!(__cq_gpu_lanes.join()?;));
    quote!({
        #fork
        #begin #(#functions)* #(#launches)*
        loop {
            #join
            #snapshot
            #validate
            #finish_small
            if !retry { break; }
            #fork
            #(#replays)*
        }
        #join
        #(#shared_heads)*
        #(#publish)*
    })
}

/// Add only proven consequences to the ordinary fresh set. No separate
/// delta: every consumer (including a pivot on a newly arrived edge) must
/// see the same intermediate points, in all recorded layout orders.
fn walk_publication(
    ctx: &RoundContext,
    stratum: usize,
    relation: usize,
    shape: &round::walk::Walk,
    policy: &Ident,
) -> TokenStream {
    let canonical = |i: usize| ctx.relations[i].providers.canonical_layout();
    let layout = &ctx.layouts[canonical(relation)];
    let rows = &layout.host;
    let field = |column: usize| layout.columns.iter().position(|&c| c == column).unwrap();
    let point = field(shape.point);
    let edge = ctx
        .layouts
        .iter()
        .find(|l| l.relation == shape.edge && l.columns.first() == Some(&shape.from))
        .expect("eligible walk has a point-first full edge layout");
    let to = edge.columns.iter().position(|&c| c == shape.to).unwrap();
    let edges = &edge.host;
    let guards = shape.guards.iter().map(|guard| {
        let layout = &ctx.layouts[canonical(guard.relation)];
        let columns = layout.columns.iter().map(|&c| field(guard.columns[c]));
        let positive = guard.positive;
        let host = &layout.host;
        quote!(::gpu_datalog_runtime::walk::guard(&__cq_gpu_pool, &#host, &[#(#columns),*], #positive)?)
    });
    let state = local("layout", canonical(relation));
    let fresh = local("fresh", relation);
    let size = local("admit_input_len", relation);
    let name = ctx.relations[relation].declaration.name.to_string();
    quote! {
        let budget = #policy.budget(__cq_gpu_round, #fresh.len(), #size, #edges.len());
        let #fresh = if budget == 0 { #fresh } else {
            if ::gpu_relational_runtime::profiling() {
                ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #stratum, "walk", #name);
            }
            let guards = [#(#guards),*];
            // SAFETY: `fresh` was resolved by this canonical state and the
            // checked mappings above use the current publication's fields.
            unsafe { #policy.expand(&#state, &#rows, #fresh, #point, &#edges, #to,
                &guards, budget, #name, __cq_gpu_round)? }
        };
    }
}

fn phase(
    program: &Program,
    full_states: &FullStates,
    index: usize,
    phase: &str,
    holes: &[TokenStream],
    shared: &BTreeMap<(usize, &str, usize), SharedEpoch>,
    heads: &BTreeSet<usize>,
    private: &BTreeSet<usize>,
    owner_private: &BTreeSet<usize>,
    gates: &[Option<TokenStream>],
    rooms: &[Option<TokenStream>],
    old_reads: &BTreeMap<usize, usize>,
    lanes: &BTreeMap<usize, usize>,
    profile_inputs: Option<&[BTreeMap<(bool, usize), &Ident>]>,
    walks: &BTreeMap<usize, TokenStream>,
) -> syn::Result<(TokenStream, TokenStream)> {
    let context = &program.context;
    let device = device(program);
    let stratum = &context.strata[index];
    let schedule = &program.schedule.strata[index];
    let rules = if phase == round::schedule::SEED {
        &stratum.seeds
    } else {
        &stratum.steps
    };
    let batches = stratum.members.iter().map(|&i| {
        let candidates = local("candidates", i);
        let (ty, init) = (
            &device.relations[i].candidates,
            &device.relations[i].candidates_init,
        );
        quote!(let mut #candidates: #ty = #init;)
    });
    let mut groups = TokenStream::new();
    let mut steps = Vec::new();
    let waiting = format_ident!("__cq_gpu_{}_waiting", phase);
    let mut waiters = 0usize;
    let arenas: Vec<_> = stratum.members.iter().flat_map(|&i| {
        std::iter::once(local("arena", i)).chain(lanes.contains_key(&i).then(|| local("arena_owner", i)))
    }).collect();
    let arena_index = |arena: &Ident| arenas.iter().position(|a| a == arena).expect("a member's arena");
    for (point, epoch) in crate::bindings::epochs(stratum, schedule, phase).into_iter().enumerate() {
        let group = format_ident!("__cq_gpu_{}_group_{}", phase, point);
        let shared_join_prefix = shared.get(&(index,phase,point));
        let shared_prepare = shared_join_prefix.map(|e| {
            groups.extend(e.state.clone());
            let prepare = &e.prepare;
            quote!(let __cq_gpu_shared_enabled = #group.shared_enabled(); #prepare)
        });
        // Grouped prefix and suffix counters are owned by the cut stream.
        // Bind only their submitted projections to the owner's arena; ordinary
        // head writers of the same relation keep their split-lane arena.
        let shared_owner_arenas = epoch.rules.iter().map(|&r| &rules[r])
            .filter(|r| lanes.contains_key(&r.head) && shared_join_prefix.is_some_and(|e| e.outputs.contains_key(&r.hole)))
            .map(|r| r.head).collect::<BTreeSet<_>>().into_iter().map(|head| {
                let arena = local("arena", head);
                let owner = local("arena_owner", head);
                quote!(let #arena = &mut #owner;)
            }).collect::<TokenStream>();
        let mut members = BTreeMap::new();
        let mut functions = Vec::new();
        let mut launches = Vec::new();
        let mut replays = Vec::new();
        let mut shared_heads = Vec::new();
        let mut publish = Vec::new();
        // Formal rule GPU-EmptyInputSkip: evaluated on this epoch's host views.
        let mut checks = Vec::new();
        let mut head_live: BTreeMap<usize, Vec<Ident>> = BTreeMap::new();
        let mut head_rows: BTreeMap<usize, Vec<(Ident, usize, TokenStream)>> = BTreeMap::new();
        let waited = waiters;
        let mut profiles = BTreeMap::<usize, TokenStream>::new();
        // The bridge can consume a single published relation's one shared
        // cursor (possibly multiple head writers), or one private writer. An
        // immediate/detached sibling could contribute another batch.
        let cut_relation = epoch.publications.first().map(|p| p.relation).filter(|&rel|
            shared_join_prefix.is_none() && epoch.publications.len() == 1 && !epoch.rules.is_empty() &&
            epoch.rules.iter().all(|&r| {
                let rule = &rules[r];
                rule.head == rel && (heads.contains(&rule.hole)
                    || epoch.rules.len() == 1 && private.contains(&rule.hole))
            })
        );
        let writers = epoch.rules.len();
        for rule_index in epoch.rules {
            let rule = &rules[rule_index];
            let candidates = local("candidates", rule.head);
            let head = heads.contains(&rule.hole);
            let member = head || private.contains(&rule.hole);
            // An owner-arena private writer is a cut member that stays on its
            // head's owner stream (no lane move, no lost owner/lane overlap).
            let laned = member && !owner_private.contains(&rule.hole);
            let lane = if laned { lanes.get(&rule.head).copied() } else { None };
            let arena = if !laned && lanes.contains_key(&rule.head) {
                local("arena_owner", rule.head)
            } else {
                local("arena", rule.head)
            };
            let invocation = &holes[rule.hole];
            let hole = rule.hole;
            let live = local("enabled", hole);
            let gate = gates[hole].clone().unwrap_or_else(|| quote!(true));
            checks.push(quote!(let #live: bool = #gate;));
            let head_name = context.relations[rule.head].declaration.name.to_string();
            let scan = rule.scan.as_ref().map(|scan| {
                let binding = &scan.binding;
                let source = match scan.source {
                    InputSource::Delta(i) => context.relations[i]
                        .delta_host
                        .as_ref()
                        .expect("checked delta"),
                    InputSource::Layout(i) => &context.layouts[i].host,
                    InputSource::DeltaLayout(i) => &context.delta_layouts[i].host,
                };
                quote!(let #binding = &#source;)
            });
            let counter_scope = std::env::var_os("CQ_EXPANSION_COUNTERS").is_some().then(|| quote! {
                let __cq_expansion_capture = ::cq_gpu_runtime::expansions::Capture::begin();
                let __cq_expansion_previous_timing = ::cq_gpu_runtime::arena_timing_enabled();
                if ::gpu_relational_runtime::trace_kernels() {
                    ::cq_gpu_runtime::enable_arena_timing(true);
                }
            });
            let counter_report = if std::env::var_os("CQ_EXPANSION_COUNTERS").is_some() {
                let variant = rule.variant;
                let packing = local("packing", rule.head);
                let word = &device.relations[rule.head].word;
                let source_rule = program.storage.seminaive.variants[variant].rule;
                let delta = program.storage.seminaive.variants[variant]
                    .delta
                    .map_or_else(|| "seed".to_owned(), |position| position.to_string());
                let rule_name = program.storage.seminaive.strata.source.labels[source_rule]
                    .as_ref()
                    .map(ToString::to_string)
                    .unwrap_or_else(|| format!("{}/{}", head_name, program.holes[hole].cq.name));
                let rows = format_ident!("__cq_expansion_candidates");
                let fresh = format_ident!("__cq_expansion_fresh");
                let admit = admission(program, context, rule.head, &rows, &fresh);
                Some(quote! {
                    if ::gpu_relational_runtime::trace_kernels() {
                        if let Some(timing) = ::cq_gpu_runtime::take_last_timings() {
                            ::std::eprintln!("gpu_datalog_hole_timing\trule={}\tvariant={}\tdelta={}\titeration={}\thole={}\tkernel_ms={:.6}\ttotal_ms={:.6}\twall_ms={:.6}",
                                #rule_name, #variant, #delta, __cq_gpu_round, #hole,
                                timing.kernel_ms, timing.total_ms, timing.wall_ms);
                        }
                        ::cq_gpu_runtime::enable_arena_timing(__cq_expansion_previous_timing);
                    }
                    // SQ-ExpansionCounters: this rule's fresh rows against the
                    // committed canonical layout, without publishing them.
                    let #rows = ::gpu_relational_runtime::concatenate_batches::<#word>(
                        __cq_gpu_pool.clone(), &#packing, ::core::slice::from_ref(&__cq_gpu_batch))?;
                    #admit
                    __cq_expansion_capture.report(#rule_name, #variant, __cq_gpu_round, #fresh.len());
                })
            } else {
                None
            };
            // `GPU_DATALOG_PROFILE` names a hole by its rule, changing occurrence and index.
            let profile_label = format!("{}#{hole}", version_label(program, rule.variant, rule.head));
            let output = shared_join_prefix.and_then(|e| e.outputs.get(&hole));
            // A shared traversal has no separable per-writer dispatch clock.
            // Leave such requests pending so the run rejects them explicitly.
            let mut before = TokenStream::new();
            let mut after = TokenStream::new();
            if let Some(inputs) = profile_inputs.filter(|_| output.is_none()) {
                let probe = local("profile_writer", hole);
                let delta = inputs[rule.variant].iter().find(|&(&(full, _), _)| !full)
                    .map(|(_, host)| quote!(#host.len())).unwrap_or_else(|| quote!(0usize));
                let word = &device.relations[rule.head].word;
                let measure = head.then(|| {
                    let packing = local("packing", rule.head);
                    // SAFETY: the launch above writes complete reservations or
                    // flags failure. No sibling can launch between these probes.
                    quote!(unsafe { timer.measure_head(__cq_gpu_arena, &#packing, __cq_gpu_batch.as_ref())?; })
                });
                checks.push(quote!(let #probe = __cq_gpu_single.writer::<#word>(#hole, __cq_gpu_round, #live);));
                before = quote!(
                    let __cq_timer = #probe.as_ref().map(|p| p.start(__cq_gpu_arena, #head)).transpose()?;
                );
                after = quote!(
                    if let Some(timer) = __cq_timer {
                        timer.stop(__cq_gpu_arena, #profile_label, #delta)?;
                        #measure
                    }
                );
                if head {
                    profiles.entry(rule.head).or_default().extend(quote!(
                        if let Some(p) = &#probe { p.finish_head(&batch)?; }
                    ));
                } else if member {
                    let result = local("result", hole);
                    publish.push(quote!(
                        if let Some(p) = &#probe {
                            p.finish(#result.as_ref().expect("validated private writer"))?;
                        }
                    ));
                } else {
                    after.extend(quote!(
                        if let Some(p) = &#probe { p.finish(&__cq_gpu_batch)?; }
                    ));
                }
            }
            let trace_batch = quote! {
                if __cq_gpu_trace_memory {
                    ::std::eprintln!("gpu_datalog_hole_result\tstratum={}\tphase={}\thole={}\trows={}\tcapacity={}\tbytes={}",
                        #index, #phase, #hole, __cq_gpu_batch.len(), __cq_gpu_batch.reserved_capacity(), __cq_gpu_batch.allocated_bytes());
                }
            };
            let deliver = if head {
                let packing = local("packing", rule.head);
                quote! {
                    if let Some(__cq_gpu_batch) = __cq_gpu_batch {
                        #trace_batch
                        #candidates.push(__cq_gpu_batch);
                    } else if __cq_gpu_trace_memory || ::gpu_relational_runtime::trace_kernels() {
                        let count = __cq_gpu_arena.trace_head_count()?;
                        let rows = count.checked_sub(*__cq_gpu_last).ok_or("Sequence device cursor wrapped")?;
                        *__cq_gpu_last = count;
                        let capacity = __cq_gpu_arena.head_capacity();
                        if __cq_gpu_trace_memory {
                            ::std::eprintln!("gpu_datalog_hole_result\tstratum={}\tphase={}\thole={}\trows={}\tcapacity={}\tbytes={}",
                                #index, #phase, #hole, rows, capacity, capacity * (#packing.word_bits() as usize / 8));
                        }
                        if ::gpu_relational_runtime::trace_kernels() {
                            ::std::eprintln!("gpu_datalog_head_dispatch\tstratum={}\tphase={}\tround={}\thole={}\thead={}\tcapacity={}\tcandidates={}",
                                #index, #phase, __cq_gpu_round, #hole, #head_name, capacity, rows);
                        }
                    }
                }
            } else if private.contains(&hole) {
                quote! {
                    if let Some(__cq_gpu_batch) = &__cq_gpu_batch { #trace_batch }
                    __cq_gpu_batch
                }
            } else {
                quote!(#trace_batch Some(__cq_gpu_batch))
            };
            let skipped = if head { quote!(()) } else { quote!(None) };
            let prior = old_reads.get(&hole).map(|&layout| {
                let host = &context.layouts[layout].host;
                let old = local("old", layout);
                quote!(let #host = &#old;)
            });
            let launch = quote!({
                #prior
                #scan
                if #live {
                    if ::gpu_relational_runtime::profiling() {
                        ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #index, "holes", #profile_label);
                    }
                    if __cq_gpu_trace_memory {
                        let memory = __cq_gpu_pool.memory_stats();
                        ::std::eprintln!("gpu_datalog_hole\tstratum={}\tphase={}\thole={}\thead={}\tcurrent_bytes={}\treserved_bytes={}\tarena_bytes={}",
                            #index, #phase, #hole, #head_name, memory.current_bytes, memory.reserved_bytes, #arena.allocated_bytes());
                    }
                    // Sequence-ineligible fallback still owns its per-hole hint.
                    let __cq_gpu_arena = #arena.hole(#hole);
                    #counter_scope
                    #before
                    let __cq_gpu_batch = #invocation;
                    #after
                    #counter_report
                    #deliver
                } else {
                    // A positive input is empty: no lease, no launch, no readback.
                    #arena.skip_empty_hole(#hole);
                    if ::gpu_relational_runtime::trace_kernels() {
                        ::std::eprintln!("gpu_datalog_hole_skip\tstratum={}\tphase={}\tround={}\thole={}",
                            #index, #phase, __cq_gpu_round, #hole);
                    }
                    #skipped
                }
            });
            // A private or immediate writer finds the slot it is given here idle
            // when it asks for its first lease. A shared sink reserves its own.
            let room = rooms[hole].as_ref().filter(|_| !head && output.is_none()).map(|rows| {
                let (index, packing, writer) = (arena_index(&arena), local("packing", rule.head), waiters);
                waiters += 1;
                quote!(if #live && #waiting.first(#writer) {
                    #waiting.reserve(#index, &mut #arena, &#packing, #rows, #writers, #profile_label)?;
                })
            });
            if head {
                let next = members.len();
                let slot = *members.entry(Member::Head(rule.head)).or_insert(next);
                head_live.entry(rule.head).or_default().push(live.clone());
                if let Some(rows) = &rooms[hole] {
                    head_rows.entry(rule.head).or_default().push((live.clone(), waiters, rows.clone()));
                    waiters += 1;
                }
                // Share one body (and one expansion of its kernels) across
                // the original and retry call sites.
                let function = local("launch", hole);
                let arena_ty = &device.relations[rule.head].arena;
                let batches_ty = &device.relations[rule.head].candidates;
                functions.push(quote! {
                    let #function = |#arena: &mut #arena_ty, #candidates: &mut #batches_ty, __cq_gpu_last: &mut usize,
                        __cq_gpu_attempt: &mut ::gpu_datalog_runtime::HeadAttempt| -> ::gpu_relational_runtime::Result<()> {
                        #launch
                        Ok(())
                    };
                });
                let previous = local("previous", rule.head);
                let attempt = local("attempt", rule.head);
                let call = quote!(#function(&mut #arena, &mut #candidates, &mut #previous, &mut #attempt)?;);
                if let Some(output) = output {
                    // Keep this detached lease outside a sibling's head retry.
                    // Re-record its insertion point on each retry, since a
                    // failed attempt clears this head's immediate batches.
                    let position = local("shared_position", hole);
                    let owner = if lane.is_some() { local("arena_owner", rule.head) } else { arena.clone() };
                    let launch = quote!(if __cq_gpu_shared_enabled { #position = #candidates.len(); } else { #call });
                    launches.push((lane, quote!(let mut #position = 0usize; #launch)));
                    replays.push(quote!(if #group.active(#slot) { #launch }));
                    shared_heads.push(quote!(if __cq_gpu_shared_enabled {
                        let batch = unsafe { #output.finish(#owner.hole(#hole))? };
                        #candidates.insert(#position, batch);
                    }));
                } else {
                    replays.push(quote!(if #group.active(#slot) { #call }));
                    launches.push((lane, call));
                }
            } else if private.contains(&hole) {
                let slot = members.len();
                let owner = !laned && lanes.contains_key(&rule.head);
                members.insert(Member::Private { ordinal: slot, hole, relation: rule.head, owner }, slot);
                let batch = local("result", hole);
                let function = local("launch", hole);
                let arena_ty = &device.relations[rule.head].arena;
                functions.push(quote! {
                    let #function = |#arena: &mut #arena_ty| -> ::gpu_relational_runtime::Result<Option<::gpu_relational_runtime::CandidateBatch>> {
                        Ok(#launch)
                    };
                });
                launches.push((lane, quote! {
                    #room
                    #arena.begin_private(&#group, #slot)?;
                    let mut #batch = #function(&mut #arena)?;
                    #arena.end_private(&#group, #slot);
                }));
                publish.push(quote!(if #live { #candidates.push(#batch.expect("epoch validated private writer")); }));
            } else if let Some(output) = output {
                let batch = local("result", hole);
                launches.push((lane, quote!(let #batch = if __cq_gpu_shared_enabled { None } else { #launch };)));
                publish.push(quote!(if __cq_gpu_shared_enabled {
                    #candidates.push(unsafe { #output.finish(#arena.hole(#hole))? });
                } else if let Some(batch) = #batch { #candidates.push(batch); }));
            } else {
                let batch = local("result", hole);
                launches.push((lane, quote!(#room let #batch = #launch;)));
                publish.push(quote!(if let Some(batch) = #batch { #candidates.push(batch); }));
            }
        }
        // Keep order within each lane and submit the owner's blocking writers last.
        let lanes_used = launches.iter().any(|(lane, _)| lane.is_some());
        if lanes_used { launches.sort_by_key(|(lane, _)| lane.unwrap_or(usize::MAX)); }
        let launches: Vec<_> = launches.into_iter().map(|(_, launch)| launch).collect();
        steps.extend(checks);
        if members.is_empty() && shared_join_prefix.is_none() {
            steps.push(quote!({ #shared_prepare #(#launches)* #(#publish)* }));
        } else {
            let mut slots = vec![quote!(); members.len()];
            for (&member, &slot) in &members {
                let kind = match member { Member::Private { .. } => quote!(Private), Member::Head(_) => quote!(Head) };
                slots[slot] = quote!(::gpu_relational_runtime::EpochMember::#kind);
            }
            if let Some(epoch) = shared_join_prefix {
                let n = epoch.slots;
                groups.extend(quote!(let #group = ::gpu_relational_runtime::EpochCut::with_shared(__cq_gpu_pool.clone(), &[#(#slots),*], #n)?;));
            } else if cut_relation.is_some() {
                let kind = &slots[0];
                groups.extend(quote!(let #group = ::gpu_relational_runtime::EpochCut::with_small_admission(__cq_gpu_pool.clone(), #kind)?;));
            } else {
                groups.extend(quote!(let #group = ::gpu_relational_runtime::EpochCut::new(__cq_gpu_pool.clone(), &[#(#slots),*])?;));
            }
            let small = cut_relation.map(|rel| {
                // The sole private writer may have stayed on the owner arena.
                let owner = members.keys().any(|m| matches!(m, Member::Private { owner: true, .. }));
                let arena = local(if owner { "arena_owner" } else { "arena" }, rel);
                let candidates = local("candidates", rel);
                let packing = local("packing", rel);
                let canonical = local("layout", context.relations[rel].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout"));
                let record = &device.relations[rel];
                let order = &record.admitted_orders[0].columns;
                let permutation = if record.candidate_order == "canonical" { quote!(None) }
                    else { quote!(Some(&[#(#order),*][..])) };
                steps.push(quote!(let mut __cq_cut_fresh = None;));
                quote!(if #candidates.is_empty() {
                    unsafe { #canonical.try_admit_writer(&#group, &#arena, &#packing, #permutation)? }
                } else { None })
            });
            // All writers of a head append to one cursor. When one of them is
            // new, the head needs room for the rows of every live one.
            let head_rooms = head_rows.into_iter().map(|(head, rows)| {
                let (arena, packing, new) = (local("arena", head), local("packing", head), local("new", head));
                let index = arena_index(&arena);
                let label = format!("{}@{phase}", context.relations[head].declaration.name);
                let first = rows.iter().map(|(live, writer, _)| quote!(if #live { #new |= #waiting.first(#writer); }));
                let rows = rows.iter().map(|(live, _, rows)| quote!(if #live { #rows } else { 0 }));
                (head, quote! {
                    let mut #new = false;
                    #(#first)*
                    if #new {
                        #waiting.reserve(#index, &mut #arena, &#packing,
                            0usize #(.saturating_add(#rows))*, #writers, #label)?;
                    }
                })
            }).collect();
            let attempts = head_attempts(&group, &members, &head_live, &head_rooms, phase, &functions, &launches,
                &replays, &publish, lanes_used, shared_join_prefix, &shared_heads, &shared_owner_arenas, small.as_ref(), &profiles);
            steps.push(quote!({ #shared_prepare #attempts }));
        }
        // Publications in one cut admit disjoint canonical relations from
        // already materialized candidates: submit every admission, observe
        // all their counts with one download (the epoch's post-admission
        // summary), then publish in the recorded order (no run is installed
        // before that read). Two publications to one canonical state must
        // serialize: the second subtracts the first's installed keys.
        let txns = &epoch.publications;
        let canon = |p: &&round::Publication| program.context.relations[p.relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
        let distinct = txns.iter().map(canon).collect::<BTreeSet<_>>().len() == txns.len();
        if txns.len() == 1 || !distinct {
            for txn in txns {
                 steps.push(publication_code(program, full_states, holes, index, txn, phase, cut_relation.is_some(), walks.get(&txn.relation))?.serial);
            }
        } else {
             let code = txns.iter().map(|p| publication_code(program, full_states, holes, index, p, phase, false, walks.get(&p.relation)))
                .collect::<syn::Result<Vec<_>>>()?;
            let width = code.len();
            let prepare = code.iter().map(|p| &p.prepare);
            let resolve = code.iter().map(|p| &p.resolve);
            let publish = code.iter().map(|p| &p.publish);
            steps.push(quote!({
                let mut __cq_admit_group =
                    ::gpu_relational_runtime::AdmissionCounts::new(__cq_gpu_pool.clone(), #width)?;
                #(#prepare)*
                let __cq_admit_snapshot = __cq_admit_group.observe()?;
                #(#resolve)*
                #(#publish)*
            }));
        }
        if waiters != waited { steps.push(quote!(#waiting.settle(&mut [#(&mut #arenas),*]);)); }
    }
    if waiters != 0 {
        let count = arenas.len();
        groups.extend(quote!(let mut #waiting = ::gpu_datalog_runtime::first_launch::Waiting::new(#waiters, #count);));
    }
    let before = memory_snapshot(
        context,
        full_states,
        &[],
        &[],
        &format!("stratum={index}/{phase}/before"),
    );
    let after = memory_snapshot(
        context,
        full_states,
        &stratum.members,
        &stratum.members,
        &format!("stratum={index}/{phase}/after"),
    );
    Ok((groups, quote!(
        #before
        let __cq_gpu_readbacks_before = if __cq_gpu_trace_rounds {
            ::gpu_relational_runtime::readback_count()
        } else { 0 };
        let mut __cq_gpu_head_replays = 0usize;
        #(#batches)* #(#steps)*
        #after
        if __cq_gpu_trace_rounds {
            ::std::eprintln!(
                "gpu_datalog_round\tstratum={}\tphase={}\tround={}\thead_replays={}\treadbacks={}",
                #index, #phase, __cq_gpu_round, __cq_gpu_head_replays,
                ::gpu_relational_runtime::readback_count() - __cq_gpu_readbacks_before,
            );
        }
        __cq_gpu_round += 1;
    )))
}

#[cfg(test)]
mod alias_tests {
    use super::*;

    #[test]
    fn colliding_packed_aliases_are_rejected() {
        let mut aliases = PackedAliases::default();
        let ty: Type = syn::parse_quote!(u32);
        let other: Type = syn::parse_quote!(u64);
        let name = crate::storage::word_type([&ty]).unwrap();
        aliases.insert(&name, &[&ty], || crate::storage::word_definition([&ty])).unwrap();
        aliases.insert(&name, &[&ty], || panic!("duplicate definition")).unwrap();
        let error = aliases.insert(&name, &[&other], || panic!("colliding definition")).unwrap_err();
        assert!(error.to_string().contains("alias collision"));
    }
}

/// One transaction's publication tokens, for printer contract tests.
#[cfg(test)]
pub(crate) fn publication_code_for_tests(
    program: &Program,
    full_states: &FullStates,
    transaction: &round::Publication,
) -> TokenStream {
    let holes: Vec<TokenStream> = (0..program.holes.len()).map(|i| {
        let function = format_ident!("__cq_gpu_hole_{}", i);
        quote!(#function(&mut *__cq_gpu_arena))
    }).collect();
    publication_code(program, full_states, &holes, 0, transaction, round::schedule::STEP, false, None)
        .expect("checked publication")
        .publish
}
