//! Event-driven step execution; seeds and the single-worker path stay synchronous.
//! The scheduler excludes every conflicting reader before dispatching a commit.
//! Host guards therefore never block a Rayon worker that could be running nested
//! chunk/admission work. Pending buffers are locked only to append or take;
//! canonical owners are touched only by commits, and task hashers are cloned
//! once before dispatch so tasks never borrow an owner undergoing admission.
use cq_lang_datalog_round::{self as round, Stratum};
use proc_macro2::{Group, Span, TokenStream, TokenTree};
use quote::{format_ident, quote};
use std::collections::BTreeMap;
use syn::Ident;

// Replace storage references, including those inside split evaluator arguments.
// Fresh local names must survive the enclosing component's storage splitting.
fn rename(tokens: TokenStream, names: &BTreeMap<String, TokenStream>) -> TokenStream {
    tokens
        .into_iter()
        .flat_map(|token| match token {
            TokenTree::Ident(ident) if names.contains_key(&ident.to_string()) => {
                names[&ident.to_string()].clone()
            }
            TokenTree::Group(group) => {
                let mut replaced = Group::new(group.delimiter(), rename(group.stream(), names));
                replaced.set_span(group.span());
                TokenStream::from(TokenTree::Group(replaced))
            }
            token => TokenStream::from(token),
        })
        .collect()
}

/// Formal rule P-DL-Asynchronous:
/// Ordered reader cuts and exclusive publication realize tiled member batches.
pub(super) fn step_loop(
    program: &cq_datalog_partition::ShardedProgram,
    holes: &[TokenStream],
    index: usize,
    stratum: &Stratum,
    default: TokenStream,
) -> syn::Result<TokenStream> {
    if program.round.schedule.progress != round::schedule::ASYNCHRONOUS || stratum.steps.is_empty() {
        return Ok(default);
    }
    let context = &program.round.context;
    assert!(context.observer.is_none());
    assert_eq!(program.round.policy.timing, "none");
    let schedule = &program.round.schedule.strata[index];
    let threshold = program.certificate.threshold;
    let locks: Vec<_> = (0..stratum.members.len())
        .map(|m| format_ident!("__cq_rel_lock_{m}", span = Span::mixed_site()))
        .collect();
    let admits: Vec<_> = (0..stratum.members.len())
        .map(|m| format_ident!("__cq_rel_admit_{m}", span = Span::mixed_site()))
        .collect();
    // DL-AdmitOnce: in-plan producers' candidates wait in their own buffer and
    // are admitted without the committed probe.
    let covered: Vec<_> = stratum
        .members
        .iter()
        .enumerate()
        .map(|(m, &member)| {
            stratum
                .steps
                .iter()
                .any(|rule| rule.head == member && rule.known == round::Admission::InPlan)
                .then(|| format_ident!("__cq_rel_covered_{m}", span = Span::mixed_site()))
        })
        .collect();
    let local: BTreeMap<_, _> = stratum
        .members
        .iter()
        .enumerate()
        .map(|(m, &relation)| (relation, m))
        .collect();
    let hosts: Vec<Vec<Ident>> = stratum
        .members
        .iter()
        .map(|&member| {
            let relation = &context.relations[member];
            let mut hosts = vec![relation.delta_host.clone().expect("checked delta host")];
            let publication = stratum
                .publication
                .iter()
                .find(|p| p.relation == member)
                .expect("checked publication");
            for op in &publication.operations {
                let layouts = if cq_datalog_print::is_delta_rebuild(op) {
                    &context.delta_layouts
                } else {
                    &context.layouts
                };
                hosts.extend(op.layouts.iter().map(|&i| layouts[i].host.clone()));
            }
            // DL-FilterView: the member's commit also replaces its views' deltas.
            hosts.extend(context.views_of(member).into_iter().map(|view| {
                context.relations[view]
                    .delta_host
                    .clone()
                    .expect("checked view delta host")
            }));
            // DL-ViewGuard: and sets its zero-column views' full flags.
            hosts.extend(
                context
                    .views_of(member)
                    .into_iter()
                    .filter(|&view| cq_datalog_print::is_guard(context, view))
                    .map(cq_datalog_print::guard_full),
            );
            hosts
        })
        .collect();
    let initial = hosts.iter().map(|hosts| {
        let delta = &hosts[0];
        quote!(!#delta.is_empty())
    });
    let declarations = stratum.members.iter().enumerate().map(|(m, &member)| {
        let lock = &locks[m];
        let admit = &admits[m];
        let hosts = &hosts[m];
        let relation = &context.relations[member];
        let types: Vec<_> = relation.declaration.columns.iter().map(|column| &column.ty).collect();
        let hasher = format_ident!("__cq_rel_hasher_{member}", span = Span::mixed_site());
        let state = super::task_hasher(&program.round.storage.tokens, &context.layouts[relation.providers.canonical_layout()]);
        let hasher = program.certificate.self_dedup.is_some().then(|| {
            quote!(let #hasher = <#state as ::core::default::Default>::default();)
        });
        let covered = covered[m].as_ref().map(|covered| {
            quote!(let #covered = ::std::sync::Mutex::new(::std::vec::Vec::<::std::vec::Vec<(#(#types,)*)>>::new());)
        });
        quote!(
            #hasher
            let #lock = ::std::sync::RwLock::new((#(&mut #hosts,)*));
            let #admit = ::std::sync::Mutex::new(::std::vec::Vec::<::std::vec::Vec<(#(#types,)*)>>::new());
            #covered
        )
    });
    let mut hole_reads = Vec::new();
    let mut hole_arms = Vec::new();
    for (h, rule) in stratum.steps.iter().enumerate() {
        let reads = &schedule
            .reads
            .iter()
            .find(|r| r.phase == round::schedule::STEP && r.index == h)
            .expect("checked hole reads")
            .reads;
        let deltas: Vec<_> = reads.iter().filter(|r| r.version == "delta").collect();
        assert_eq!(deltas.len(), 1, "step hole has exactly one delta read");
        let delta = *local
            .get(&deltas[0].relation)
            .expect("delta is a component member");
        let members: Vec<_> = stratum
            .members
            .iter()
            .enumerate()
            .filter(|(_, member)| reads.iter().any(|read| read.relation == **member))
            .map(|(m, _)| m)
            .collect();
        hole_reads.push(quote!((#delta, ::std::vec![#(#members,)*])));
        let mut bindings = Vec::new();
        let mut names = BTreeMap::new();
        for (m, &member) in stratum.members.iter().enumerate() {
            if !reads.iter().any(|read| read.relation == member) {
                continue;
            }
            let lock = &locks[m];
            let guard = format_ident!("__cq_rel_guard_{m}", span = Span::mixed_site());
            bindings.push(quote!(let #guard = #lock.try_read().expect("P-DL-Asynchronous: scheduler isolation");));
            for (k, host) in hosts[m].iter().enumerate() {
                let field = syn::Index::from(k);
                let ro = format_ident!("__cq_rel_ro_{}", host, span = Span::mixed_site());
                bindings.push(quote!(let #ro = &*#guard.#field;));
                names.insert(host.to_string(), quote!(#ro));
            }
        }
        let head = local[&rule.head];
        let admit = match rule.known {
            round::Admission::InPlan => covered[head].as_ref().expect("in-plan member buffer"),
            round::Admission::Admit => &admits[head],
        };
        let (evaluation, candidates) = super::evaluate(
            std::slice::from_ref(rule),
            context,
            holes,
            &program.round,
            &program.certificate,
            index,
            round::schedule::STEP,
            true,
            #[cfg(feature = "hole-timing")]
            &round::erase(&program.round)?,
        )?;
        let evaluation = rename(evaluation, &names);
        hole_arms.push(quote!(#h => {
            #(#bindings)*
            #evaluation
            let __cq_rel_chunks = #candidates;
            let __cq_rel_produced = __cq_rel_chunks.iter().any(|chunk| !chunk.is_empty());
            if __cq_rel_produced { #admit.lock().unwrap().extend(__cq_rel_chunks); }
            ::cq_datalog_parallel_runtime::asynchronous::Completion::Hole {
                produced: if __cq_rel_produced { ::std::vec![#head] } else { ::std::vec::Vec::new() },
            }
        }));
    }
    // Reuse provider-aware publication under each exclusive member guard:
    // sharded layouts bulk-fill without introducing a separate commit path.
    // DL-FilterView: it binds each filtered view's `next` to its view hole's
    // answer over the member's admitted rows, inside this exclusive commit.
    let publications = cq_datalog_print::publication(&program.round, holes, stratum);
    // A commit is one publication (PS-After).
    let tick = cq_datalog_print::publication_tick();
    let commit_arms = stratum.members.iter().enumerate().map(|(m, &member)| {
        let lock = &locks[m];
        let admit = &admits[m];
        let relation = &context.relations[member];
        let next = &relation.next;
        let canonical = &context.layouts[relation.providers.canonical_layout()];
        let provider = &canonical.provider.ty;
        let field = syn::Index::from(
            hosts[m]
                .iter()
                .position(|host| *host == canonical.host)
                .expect("canonical layout is published by its member"),
        );
        let take = |buffer: &Ident| quote!(::core::mem::take(&mut *#buffer.lock().unwrap()));
        let checked = take(admit);
        let covered = covered[m].as_ref().map(take);
        let admission = super::admit_chunks(
            &program.round.storage.tokens,
            context,
            member,
            Some(&checked),
            covered.as_ref(),
            &quote!(&*__cq_rel_write.#field),
            &quote!((&mut __cq_rel_new)),
            threshold,
            false,
        );
        let mut names = BTreeMap::new();
        for (k, host) in hosts[m].iter().enumerate() {
            let field = syn::Index::from(k);
            names.insert(host.to_string(), quote!((*__cq_rel_write.#field)));
        }
        let p = stratum.publication.iter().position(|p| p.relation == member).expect("checked publication");
        let publication = rename(publications[p].clone(), &names);
        // DL-ViewGuard: each zero-column view collects its matches during
        // this commit's publication.
        let views = context
            .views_of(member)
            .into_iter()
            .filter(|&view| cq_datalog_print::is_guard(context, view))
            .map(|view| {
                let view = &context.relations[view];
                let (next, provider, init) = (&view.next, &view.providers.next.ty, &view.providers.next_init);
                quote!(#[allow(unused_mut)] let mut #next: #provider = #init;)
            });
        quote!(#m => {
            // Commits exclude every reader, so the write guard is uncontended.
            let mut __cq_rel_write_guard = #lock.try_write().expect("P-DL-Asynchronous: scheduler isolation");
            // Reborrow the tuple once so Rust can split its disjoint fields.
            let __cq_rel_write = &mut *__cq_rel_write_guard;
            #[allow(unused_mut, unused_variables)]
            let mut __cq_rel_new: #provider = ::core::default::Default::default();
            let #next = #admission;
            let fresh = !#next.is_empty();
            if fresh {
                #tick
                #(#views)*
                #publication
            }
            ::cq_datalog_parallel_runtime::asynchronous::Completion::Commit { fresh }
        })
    });
    let action = quote!(match action {
        ::cq_datalog_parallel_runtime::asynchronous::Action::Hole { hole, .. } => match hole { #(#hole_arms,)* _ => unreachable!("checked hole index") },
        ::cq_datalog_parallel_runtime::asynchronous::Action::Commit { member } => match member { #(#commit_arms,)* _ => unreachable!("checked member index") },
    });
    Ok(quote!(if ::rayon::current_num_threads() > 1 {
        let __cq_rel_initial = [#(#initial,)*];
        #(#declarations)*
        let mut __cq_rel_scheduler = ::cq_datalog_parallel_runtime::asynchronous::AsynchronousScheduler::new(::std::vec![#(#hole_reads,)*], &__cq_rel_initial);
        ::cq_datalog_parallel_runtime::asynchronous::drive(&mut __cq_rel_scheduler, &|action| #action);
    } else { #default }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sharded_publication_reborrows_guarded_layouts_and_delta() {
        assert_bulk_publication_reborrows(syn::parse_quote!(
            ::cq_datalog_parallel_runtime::ShardedLayout<(u32,), (u32,)>
        ));
    }

    #[test]
    fn run_publication_reborrows_guarded_layouts_and_delta() {
        assert_bulk_publication_reborrows(syn::parse_quote!(
            ::cq_datalog_parallel_runtime::RunLayout<(u32,), (u32,)>
        ));
    }

    fn assert_bulk_publication_reborrows(provider: syn::Type) {
        let layout = round::Layout {
            relation: 0,
            columns: vec![0, 1],
            key: 1,
            name: syn::parse_quote!(layout),
            host: syn::parse_quote!(full),
            provider: round::storage::Provider {
                token: syn::parse_quote!(test_layout),
                ty: provider,
            },
            hasher: round::storage::Hasher::None,
            protocol: round::storage::LayoutProtocol::Bulk,
            maintenance: syn::parse_quote!(insert),
        };
        let mut delta_layout = layout.clone();
        delta_layout.host = syn::parse_quote!(delta_layout);
        let full = cq_datalog_print::full_insert([&layout], &syn::parse_quote!(next));
        let delta = cq_datalog_print::delta_rebuild(&delta_layout, &syn::parse_quote!(delta));
        let names = BTreeMap::from([
            ("full".into(), quote!((*__cq_rel_write.2))),
            ("delta_layout".into(), quote!((*__cq_rel_write.3))),
            ("delta".into(), quote!((*__cq_rel_write.1))),
        ]);
        assert_eq!(
            rename(quote!(#full #delta), &names).to_string(),
            quote!(
                {
                    (*__cq_rel_write.2).extend_from(
                        &next,
                        |row| (::core::clone::Clone::clone(&row.0),),
                        |row| (::core::clone::Clone::clone(&row.1),)
                    );
                }
                {
                    (*__cq_rel_write.3).clear();
                    (*__cq_rel_write.3).extend_from(
                        &(*__cq_rel_write.1),
                        |row| (::core::clone::Clone::clone(&row.0),),
                        |row| (::core::clone::Clone::clone(&row.1),)
                    );
                }
            )
            .to_string(),
        );
    }
}
