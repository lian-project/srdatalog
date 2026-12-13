//! Hybrid publication with exclusive ownership of each original native layout.
use cq_datalog_partition::{LayoutOwnership, PublicationBarrier, ShardCertificate};
use cq_lang_datalog_round::{Program, Publication, Stratum};
use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use syn::Ident;

pub fn early_members(
    schedule: &cq_lang_datalog_round::schedule::StratumSchedule,
    phase: &str,
) -> Vec<usize> {
    let last = schedule.waves.iter().rposition(|wave| wave.phase == phase);
    schedule
        .publication
        .iter()
        .filter(|entry| entry.phase == phase && Some(entry.wave) < last)
        .map(|entry| entry.relation)
        .collect()
}

pub fn phase_publication(
    program: &Program,
    holes: &[TokenStream],
    barrier: &PublicationBarrier,
    certificate: &ShardCertificate,
    schedule: &cq_lang_datalog_round::schedule::StratumSchedule,
    phase: &str,
) -> Vec<TokenStream> {
    let early = early_members(schedule, phase);
    publication(program, holes, barrier, certificate, &early)
}

/// Publish a completed member of `stratum` in one task, after its last reader
/// has joined. It is a publication of its own (PS-After): it ticks the clock.
pub fn member(
    program: &Program,
    holes: &[TokenStream],
    stratum: &Stratum,
    publication: &Publication,
    certificate: &ShardCertificate,
) -> TokenStream {
    let next = &program.context.relations[publication.relation].next;
    let threshold = certificate.threshold;
    let inline = Ident::new("__cq_publication_inline", Span::mixed_site());
    let operations = operations(program, holes, stratum, publication, certificate, &inline);
    let tick = cq_datalog_print::publication_tick();
    quote!({
        let #inline = #next.len() < #threshold || ::rayon::current_num_threads() == 1;
        #tick
        #operations
    })
}

pub fn publication(
    program: &Program,
    holes: &[TokenStream],
    barrier: &PublicationBarrier,
    certificate: &ShardCertificate,
    excluded: &[usize],
) -> Vec<TokenStream> {
    let stratum = &program.context.strata[barrier.stratum];
    stratum
        .publication
        .iter()
        .filter(|publication| {
            barrier.relations.contains(&publication.relation)
                && !excluded.contains(&publication.relation)
        })
        .map(|publication| member(program, holes, stratum, publication, certificate))
        .collect()
}

/// The publication task exclusively owning layout owner `owner`.
fn task(owner: usize) -> Ident {
    format_ident!("__cq_publish_layout_{}", owner, span = Span::mixed_site())
}

/// Formal rule P-DL-PublicationOrder: Execute the recorded operations in order, joining each layout operation before the next.
/// The member's first full-layout phase also runs one task per filtered view
/// binding its `next` to the view hole's answer (DL-FilterView,
/// [`cq_datalog_print::view_answers`]) and one task feeding every
/// zero-column view's `next` (DL-ViewGuard); the view operations that follow
/// read only those fresh view rows.
fn operations(
    program: &Program,
    holes: &[TokenStream],
    stratum: &Stratum,
    publication: &Publication,
    certificate: &ShardCertificate,
    inline: &Ident,
) -> TokenStream {
    let context = &program.context;
    let relation = &context.relations[publication.relation];
    let full = |layouts: &[usize], next: &Ident| -> Vec<(Ident, TokenStream)> {
        layouts
            .iter()
            .map(|&index| {
                (
                    task(owner(&certificate.layouts, index)),
                    cq_datalog_print::full_insert(std::iter::once(&context.layouts[index]), next),
                )
            })
            .collect()
    };
    let rebuild = |layouts: &[usize], delta: &Ident| -> Vec<(Ident, TokenStream)> {
        layouts
            .iter()
            .map(|&index| {
                (
                    task(owner(&certificate.delta_layouts, index)),
                    cq_datalog_print::delta_rebuild(&context.delta_layouts[index], delta),
                )
            })
            .collect()
    };
    let mut feed = Some(cq_datalog_print::guard_feed(context, publication.relation));
    let mut answers =
        Some(cq_datalog_print::view_answers(program, holes, stratum, publication.relation));
    let mut operations = Vec::new();
    for operation in &publication.operations {
        let maintained = &context.relations[operation.view.unwrap_or(publication.relation)];
        let delta = maintained
            .delta_host
            .as_ref()
            .expect("checked IDB delta host");
        operations.push(match operation.kind.to_string().as_str() {
            "full_layouts" => {
                let mut updates = full(&operation.layouts, &relation.next);
                if let Some(feed) = feed.take().filter(|feed| !feed.is_empty()) {
                    let next = &relation.next;
                    updates.push((
                        Ident::new("__cq_publish_views", Span::mixed_site()),
                        quote!(for row in &#next { #feed }),
                    ));
                }
                let mut views = Vec::new();
                for (view, rows) in answers.take().into_iter().flatten() {
                    let (next, provider, init) =
                        (&view.next, &view.providers.next.ty, &view.providers.next_init);
                    views.push(quote!(let mut #next: #provider = #init;));
                    updates.push((
                        format_ident!("__cq_publish_{}", next, span = Span::mixed_site()),
                        quote!(#next = #rows;),
                    ));
                }
                let phase = layout_phase(updates, inline);
                quote!(#(#views)* #phase)
            }
            "view_layouts" => layout_phase(full(&operation.layouts, &maintained.next), inline),
            "delta_swap" | "view_swap" => cq_datalog_print::delta_swap(maintained),
            "delta_rebuild" | "view_rebuild" => layout_phase(rebuild(&operation.layouts, delta), inline),
            _ => unreachable!("checked publication operation"),
        });
    }
    quote!(#(#operations)*)
}

fn owner(ownership: &[LayoutOwnership], index: usize) -> usize {
    ownership
        .iter()
        .find(|entry| entry.index == index)
        .expect("checked complete layout ownership")
        .owner
}

/// Formal rule DL-LayoutPublication: Give each recorded layout one exclusive owner and join before the next operation.
/// Each task is named by its exclusive owner.
fn layout_phase(updates: Vec<(Ident, TokenStream)>, inline: &Ident) -> TokenStream {
    if updates.is_empty() {
        return TokenStream::new();
    }
    let scope = Ident::new("__cq_publication_scope", Span::mixed_site());
    let (tasks, updates): (Vec<_>, Vec<_>) = updates.into_iter().unzip();
    let closures = tasks
        .iter()
        .zip(updates)
        .map(|(task, update)| quote!(let mut #task = || { #update };));
    let spawned = tasks
        .iter()
        .map(|task| quote!(#scope.spawn(move |_| { #task(); });));
    // Each closure borrows a distinct layout (or the views' rows) exclusively
    // and its relation's rows immutably. Sharded layouts bulk-fill internally;
    // the phase block releases all borrows before relation swaps.
    quote!({
        #(#closures)*
        if #inline {
            #(#tasks();)*
        } else {
            ::rayon::scope(|#scope| { #(#spawned)* });
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layout(provider: syn::Type, host: Ident) -> cq_datalog_print::Layout {
        cq_datalog_print::Layout {
            relation: 0,
            columns: vec![1, 0, 2],
            key: 1,
            name: syn::parse_quote!(layout),
            host,
            // Printers read only the protocol; the token is irrelevant here.
            provider: cq_lang_datalog_round::storage::Provider {
                token: syn::parse_quote!(test_layout),
                ty: provider,
            },
            hasher: cq_lang_datalog_round::storage::Hasher::None,
            protocol: cq_lang_datalog_round::storage::LayoutProtocol::GroupedMap,
            maintenance: syn::parse_quote!(insert),
        }
    }

    #[test]
    fn hashmap_publication_tokens_stay_unchanged() {
        let layout = layout(
            syn::parse_quote!(::std::collections::HashMap<(u32,), Vec<(u32, u32)>>),
            syn::parse_quote!(map),
        );
        let insert = quote!(
            map.entry((::core::clone::Clone::clone(&row.1),))
                .or_default()
                .push((::core::clone::Clone::clone(&row.0), ::core::clone::Clone::clone(&row.2),));
        );
        assert_eq!(
            cq_datalog_print::insert_layout(&layout, false).to_string(),
            insert.to_string(),
        );
        assert_eq!(
            cq_datalog_print::full_insert([&layout], &syn::parse_quote!(next)).to_string(),
            quote!({ for row in &next { #insert } }).to_string(),
        );
        assert_eq!(
            cq_datalog_print::delta_rebuild(&layout, &syn::parse_quote!(delta)).to_string(),
            quote!({
                map = ::core::default::Default::default();
                for row in &delta { #insert }
            })
            .to_string(),
        );
        assert_eq!(
            cq_datalog_print::insert_layout(&layout, true).to_string(),
            quote!(
                map.entry((::core::clone::Clone::clone(row.1),))
                    .or_default()
                    .push((::core::clone::Clone::clone(row.0), ::core::clone::Clone::clone(row.2),));
            ).to_string(),
        );
    }

    #[test]
    fn sharded_publication_bulk_fills_outside_shared_hashmap_loop() {
        assert_bulk_publication(syn::parse_quote!(
            ::cq_datalog_parallel_runtime::ShardedLayout<(u32,), (u32, u32)>
        ));
    }

    #[test]
    fn run_publication_bulk_fills_outside_shared_hashmap_loop() {
        assert_bulk_publication(syn::parse_quote!(
            ::cq_datalog_parallel_runtime::RunLayout<(u32,), (u32, u32)>
        ));
    }

    fn assert_bulk_publication(provider: syn::Type) {
        let map = layout(
            syn::parse_quote!(::std::collections::HashMap<(u32,), Vec<(u32, u32)>>),
            syn::parse_quote!(map),
        );
        let mut sharded = layout(provider, syn::parse_quote!(sharded));
        sharded.protocol = cq_lang_datalog_round::storage::LayoutProtocol::Bulk;
        let insert = cq_datalog_print::insert_layout(&map, false);
        let bulk = quote!(
            sharded.extend_from(
                &next,
                |row| (::core::clone::Clone::clone(&row.1),),
                |row| (::core::clone::Clone::clone(&row.0), ::core::clone::Clone::clone(&row.2),)
            );
        );
        let printed = cq_datalog_print::full_insert([&sharded, &map], &syn::parse_quote!(next));
        assert_eq!(
            printed.to_string(),
            quote!({ for row in &next { #insert } #bulk }).to_string()
        );
        assert_eq!(
            cq_datalog_print::full_insert([&sharded], &syn::parse_quote!(next)).to_string(),
            quote!({ #bulk }).to_string(),
        );
        let phase = layout_phase(vec![(task(7), printed)], &syn::parse_quote!(inline)).to_string();
        assert_eq!(phase.matches("extend_from").count(), 1);
        assert_eq!(phase.matches("for row").count(), 1);
    }

    #[test]
    fn sharded_delta_clears_and_preserves_empty_payload_tuple() {
        assert_bulk_delta(syn::parse_quote!(ShardedLayout<(u32, u32, u32), ()>));
    }

    #[test]
    fn run_delta_clears_and_preserves_empty_payload_tuple() {
        assert_bulk_delta(syn::parse_quote!(RunLayout<(u32, u32, u32), ()>));
    }

    fn assert_bulk_delta(provider: syn::Type) {
        let mut layout = layout(provider, syn::parse_quote!(sharded));
        layout.protocol = cq_lang_datalog_round::storage::LayoutProtocol::Bulk;
        layout.key = 3;
        let rebuilt: syn::Block = syn::parse2(cq_datalog_print::delta_rebuild(
            &layout,
            &syn::parse_quote!(delta),
        ))
        .unwrap();
        // Statement order is significant: stale rows must be removed before filling.
        let [
            syn::Stmt::Expr(syn::Expr::MethodCall(clear), Some(_)),
            syn::Stmt::Expr(syn::Expr::MethodCall(extend), Some(_)),
        ] = rebuilt.stmts.as_slice()
        else {
            panic!("expected clear followed by extend_from");
        };
        assert_bulk_receiver(&clear.receiver);
        assert_eq!(clear.method, "clear");
        assert!(clear.args.is_empty());
        assert_bulk_receiver(&extend.receiver);
        assert_eq!(extend.method, "extend_from");
        assert_eq!(extend.args.len(), 3);
        let syn::Expr::Reference(rows) = &extend.args[0] else {
            panic!("expected borrowed delta rows");
        };
        assert!(rows.mutability.is_none());
        assert!(matches!(&*rows.expr, syn::Expr::Path(path) if path.path.is_ident("delta")));
        for (projection, columns) in [
            (&extend.args[1], &[1, 0, 2][..]),
            (&extend.args[2], &[][..]),
        ] {
            let syn::Expr::Closure(closure) = projection else {
                panic!("expected row projection closure");
            };
            assert_eq!(closure.inputs.len(), 1);
            assert!(matches!(&closure.inputs[0], syn::Pat::Ident(row)
                if row.ident == "row" && row.by_ref.is_none()
                    && row.mutability.is_none() && row.subpat.is_none()));
            assert_bulk_projection(&closure.body, columns);
        }

        let inserted: syn::Stmt =
            syn::parse2(cq_datalog_print::insert_layout(&layout, false)).unwrap();
        let syn::Stmt::Expr(syn::Expr::MethodCall(push), Some(_)) = inserted else {
            panic!("expected one push statement");
        };
        assert_bulk_receiver(&push.receiver);
        assert_eq!(push.method, "push");
        assert_eq!(push.args.len(), 2);
        assert_bulk_projection(&push.args[0], &[1, 0, 2]);
        assert_bulk_projection(&push.args[1], &[]);
    }

    fn assert_bulk_receiver(receiver: &syn::Expr) {
        assert!(matches!(receiver, syn::Expr::Path(path) if path.path.is_ident("sharded")));
    }

    fn assert_bulk_projection(mut projection: &syn::Expr, columns: &[u32]) {
        // A single tail-expression block and tuple trailing commas do not change
        // the projection. Do not discard statements or reorder tuple elements.
        while let syn::Expr::Block(block) = projection {
            assert!(block.label.is_none());
            let [syn::Stmt::Expr(tail, None)] = block.block.stmts.as_slice() else {
                panic!("expected a trivial projection block");
            };
            projection = tail;
        }
        let syn::Expr::Tuple(tuple) = projection else {
            panic!("expected a tuple projection (including unit for empty payload)");
        };
        assert_eq!(tuple.elems.len(), columns.len());
        for (element, column) in tuple.elems.iter().zip(columns) {
            let syn::Expr::Call(clone) = element else {
                panic!("expected cloned column");
            };
            let syn::Expr::Path(function) = &*clone.func else {
                panic!("expected Clone::clone");
            };
            assert!(function.qself.is_none());
            assert!(function.path.leading_colon.is_some());
            assert_eq!(function.path.segments.len(), 4);
            for (segment, expected) in function
                .path
                .segments
                .iter()
                .zip(["core", "clone", "Clone", "clone"])
            {
                assert_eq!(segment.ident, expected);
                assert!(matches!(segment.arguments, syn::PathArguments::None));
            }
            assert_eq!(clone.args.len(), 1);
            let syn::Expr::Reference(borrow) = &clone.args[0] else {
                panic!("expected borrowed column");
            };
            assert!(borrow.mutability.is_none());
            let syn::Expr::Field(field) = &*borrow.expr else {
                panic!("expected positional row field");
            };
            assert!(matches!(&*field.base, syn::Expr::Path(path) if path.path.is_ident("row")));
            assert!(matches!(&field.member, syn::Member::Unnamed(index) if index.index == *column));
        }
    }

    #[test]
    fn grouped_protocol_ignores_provider_spelling() {
        for provider in [
            syn::parse_quote!(ShardedLayout::HashMap<(u32,), Vec<(u32, u32)>>),
            syn::parse_quote!(RunLayout::HashMap<(u32,), Vec<(u32, u32)>>),
            syn::parse_quote!(HashMap<(u32,), Vec<RunLayout>>),
            syn::parse_quote!(ShardedLayout<(u32,), (u32, u32)>),
            syn::parse_quote!(RunLayout<(u32,), (u32, u32)>),
        ] {
            let layout = layout(provider, syn::parse_quote!(map));
            let printed =
                cq_datalog_print::full_insert([&layout], &syn::parse_quote!(next)).to_string();
            assert!(printed.contains("entry"));
            assert!(!printed.contains("extend_from"));
            let delta =
                cq_datalog_print::delta_rebuild(&layout, &syn::parse_quote!(delta)).to_string();
            assert!(delta.contains("Default"));
            assert!(!delta.contains("clear"));
        }
    }

    #[test]
    fn certified_owners_name_tasks_without_reordering_them() {
        let ownership = [
            LayoutOwnership { index: 0, owner: 9 },
            LayoutOwnership { index: 1, owner: 3 },
        ];
        let updates = vec![
            (task(owner(&ownership, 0)), quote!(second_map())),
            (task(owner(&ownership, 1)), quote!(first_map())),
        ];
        let printed = layout_phase(updates, &syn::parse_quote!(inline)).to_string();
        assert!(
            printed.find("__cq_publish_layout_9").unwrap()
                < printed.find("__cq_publish_layout_3").unwrap()
        );
        assert!(printed.find("second_map").unwrap() < printed.find("first_map").unwrap());
        assert_eq!(printed.matches("first_map").count(), 1);
        assert_eq!(printed.matches("second_map").count(), 1);
    }
}
