//! Checked sharded admission and exclusive-layout publication around CQ evaluation.
//! Bindings, synchronous seeds, observers and outputs reuse the base printer.
//! Chunk inputs remain sets after checked scan substitution. The checked
//! per-task realization removes local duplicates without cloning owned rows.
//! Cross-task/round duplicates still reach the recorded canonical admission owner.
//! Recorded waves join in order; completed heads admit and publish alongside
//! later waves only after every reader has joined.
//! Relational progress replaces only the step loop with member-batch scheduling;
//! a single worker retains the recorded synchronous step realization.
//! Standard rule tasks use the registered push adapter to feed the collector
//! directly; custom pull terminals retain iteration through their authored API.
//! Batch terminals require a batch-capable printer and are rejected here.
use cq_lang_datalog_round::{self as round, InputSource, RoundContext, RuleHole};
#[cfg(feature = "hole-timing")]
use cq_lang_datalog_round::{Execution, Program};
use proc_macro2::{Span, TokenStream};
#[cfg(feature = "hole-timing")]
use quote::ToTokens;
use quote::{format_ident, quote};
use round::storage::{self, provider::Token};
use syn::Ident;
mod publication;
mod relational;

pub fn compile(program: &cq_datalog_partition::ShardedProgram) -> syn::Result<syn::Expr> {
    cq_datalog_print::check_host_interfaces(&program.round)?;
    let source = round::erase(&program.round)?;
    cq_datalog_partition::check_sharded(&source, program)?;
    let holes = cq_datalog_print::splice(&program.round)?;
    let mut stratum_index = 0usize;
    let mut evaluation_index = 0usize;
    cq_datalog_print::render_with_kernels(
        &program.round,
        &holes,
        |rules, context, holes, _| {
            let stratum = evaluation_index / 2;
            let phase = if evaluation_index % 2 == 0 {
                round::schedule::SEED
            } else {
                round::schedule::STEP
            };
            evaluation_index += 1;
            evaluate(
                rules,
                context,
                holes,
                &program.round,
                &program.certificate,
                stratum,
                phase,
                false,
                #[cfg(feature = "hole-timing")]
                &source,
            )
        },
        |target, holes, _| {
            let barrier = program
                .certificate
                .publication
                .iter()
                .find(|barrier| barrier.stratum == stratum_index)
                .expect("checked complete publication barriers");
            let schedule = &target.schedule.strata[stratum_index];
            stratum_index += 1;
            let seed = publication::phase_publication(
                target,
                holes,
                barrier,
                &program.certificate,
                schedule,
                round::schedule::SEED,
            );
            let step = publication::phase_publication(
                target,
                holes,
                barrier,
                &program.certificate,
                schedule,
                round::schedule::STEP,
            );
            let seed_phase = Ident::new("__cq_seed_phase", Span::mixed_site());
            vec![quote!(if #seed_phase { #(#seed)* } else { #(#step)* })]
        },
        |index, stratum, default| relational::step_loop(program, &holes, index, stratum, default),
        |index| {
            let budget = &program.certificate.chunks;
            let stratum = &program.round.context.strata[index];
            if cfg!(feature = "hole-timing")
                || (!budget.is_empty()
                    && stratum.seeds.iter().chain(&stratum.steps).any(|rule| {
                        budget.binary_search_by_key(&rule.variant, |b| b.variant).is_ok()
                    }))
            {
                return None;
            }
            let seed = cq_datalog_print::diagonal_seed(
                &program.round,
                index,
                Some(program.certificate.threshold),
            )?;
            let seed_phase = Ident::new("__cq_seed_phase", Span::mixed_site());
            Some(quote!(let #seed_phase = true; #seed))
        },
    )
}

/// Formal rule P-DL-Waves:
/// Join waves before admitting and publishing members whose readers have finished.
fn evaluate(
    rules: &[RuleHole],
    context: &RoundContext,
    holes: &[TokenStream],
    program: &round::Program,
    certificate: &cq_datalog_partition::ShardCertificate,
    stratum_index: usize,
    phase: &str,
    standalone: bool,
    #[cfg(feature = "hole-timing")] original: &Program,
) -> syn::Result<(TokenStream, TokenStream)> {
    let threshold = certificate.threshold;
    let partition_grain = certificate.grain;
    let self_dedup = certificate.self_dedup.is_some();
    let specifications = &program.holes;
    let stratum = &context.strata[stratum_index];
    let schedule = &program.schedule.strata[stratum_index];
    let phase_rules = if phase == round::schedule::SEED {
        &stratum.seeds
    } else {
        &stratum.steps
    };
    let waves = &schedule.waves;
    let seed_phase = Ident::new("__cq_seed_phase", Span::mixed_site());
    let is_seed = phase == round::schedule::SEED;
    let execution = &program.execution;
    let mut declarations = Vec::new();
    let mut evaluations = Vec::new();
    let mut candidates_by_head =
        ::std::collections::BTreeMap::<usize, Vec<(Ident, round::Admission)>>::new();
    let scope = Ident::new("__cq_scope", Span::mixed_site());
    let source_name = Ident::new("__cq_source", Span::mixed_site());
    let evaluator = Ident::new("__cq_evaluate", Span::mixed_site());
    let grain = Ident::new("__cq_grain", Span::mixed_site());
    let bucket = Ident::new("__cq_bucket", Span::mixed_site());
    let inline = Ident::new("__cq_inline", Span::mixed_site());
    for rule in rules {
        let index = phase_rules
            .iter()
            .position(|entry| entry.hole == rule.hole)
            .expect("checked phase hole");
        let policy = schedule
            .policy
            .iter()
            .find(|entry| entry.phase == phase && entry.index == index);
        let partition_grain = policy
            .and_then(|entry| entry.grain)
            .unwrap_or(partition_grain);
        let inline_below = policy
            .and_then(|entry| entry.inline_below)
            .unwrap_or(threshold);
        let candidates = format_ident!("__cq_candidates_{}", rule.hole, span = Span::mixed_site());
        let invocation = &holes[rule.hole];
        let head = &context.relations[rule.head];
        let types = head.declaration.columns.iter().map(|column| &column.ty);
        // Task candidates cross the wave join as owned rows (DL-AnswerOwnership).
        let owned =
            cq_datalog_print::owned_answer(&head.declaration, &specifications[rule.hole].answer);
        let consume = if self_dedup {
            let hasher = format_ident!("__cq_task_hasher_{}", rule.hole, span = Span::mixed_site());
            // Task-local deduplication only needs some hasher of the canonical
            // layout's family; it never shares membership with admission.
            if standalone {
                let owned =
                    format_ident!("__cq_rel_hasher_{}", rule.head, span = Span::mixed_site());
                declarations.push(quote!(let #hasher = &#owned;));
            } else {
                let state = task_hasher(
                    &program.storage.tokens,
                    &context.layouts[head.providers.canonical_layout()],
                );
                declarations
                    .push(quote!(let #hasher = &<#state as ::core::default::Default>::default();));
            }
            collect_task(
                specifications[rule.hole].interface,
                invocation,
                quote!((#(#types,)*)),
                &hasher,
                !standalone,
                owned,
            )
        } else {
            cq_datalog_print::collect_hole(
                specifications[rule.hole].interface,
                invocation,
                quote!(::std::vec::Vec<(#(#types,)*)>),
                owned,
            )
        };
        #[cfg(feature = "hole-timing")]
        let consume = if standalone {
            consume
        } else {
            timed_chunk(consume, rule, execution, self_dedup)
        };
        let evaluation = if let Some(scan) = &rule.scan {
            let budget = certificate.chunks.binary_search_by_key(&rule.variant, |b| b.variant)
                .map(|i| certificate.chunks[i].per_worker)
                .unwrap_or(cq_datalog_partition::CHUNKS_PER_WORKER);
            let chunks_per_worker = proc_macro2::Literal::usize_unsuffixed(budget);
            let annotation = execution
                .iter()
                .find(|annotation| annotation.hole == rule.hole)
                .expect("checked execution coverage");
            let chunk = &annotation.binding;
            let (source, relation, columns) = match scan.source {
                InputSource::Delta(index) => {
                    let relation = &context.relations[index];
                    let host = relation.delta_host.as_ref().expect("checked delta host");
                    (
                        quote!(#host.as_slice()),
                        relation,
                        (0..relation.declaration.arity()).collect::<Vec<_>>(),
                    )
                }
                InputSource::Layout(index) => {
                    let layout = &context.layouts[index];
                    let host = &layout.host;
                    (
                        quote!(#host.get(&()).map_or(&[][..], |#bucket| #bucket.as_slice())),
                        &context.relations[layout.relation],
                        layout.columns.clone(),
                    )
                }
                InputSource::DeltaLayout(index) => {
                    let layout = &context.delta_layouts[index];
                    let host = &layout.host;
                    (
                        quote!(#host.get(&()).map_or(&[][..], |#bucket| #bucket.as_slice())),
                        &context.relations[layout.relation],
                        layout.columns.clone(),
                    )
                }
            };
            let input_types = columns
                .iter()
                .map(|&column| &relation.declaration.columns[column].ty);
            quote!({
                let #source_name = #source;
                let #evaluator = |#chunk: &[(#(#input_types,)*)]| {
                    #consume
                };
                // Widen the minimum grain for the actual pool and driver.
                let #grain = ::core::cmp::max(
                    #partition_grain,
                    #source_name.len() / (#chunks_per_worker * ::rayon::current_num_threads()),
                );
                if #source_name.len() < #inline_below || #source_name.len() <= #grain || ::rayon::current_num_threads() == 1 {
                    ::std::vec![#evaluator(#source_name)]
                } else {
                    use ::rayon::prelude::*;
                    #source_name.par_chunks(#grain).map(#evaluator).collect::<::std::vec::Vec<_>>()
                }
            })
        } else {
            quote!(::std::vec![#consume])
        };
        let evaluation = cq_datalog_print::split_evaluation(rule, context, evaluation);
        // DL-ViewGuard: a hole whose guards do not all hold yields no chunks.
        let evaluation = match cq_datalog_print::guard_test(context, rule) {
            Some(guard) => quote!(if #guard { #evaluation } else { ::std::vec::Vec::new() }),
            None => evaluation,
        };
        declarations.push(quote!(let mut #candidates = ::std::vec::Vec::new();));
        #[cfg(not(feature = "hole-timing"))]
        evaluations.push(quote!(#candidates = #evaluation;));
        #[cfg(feature = "hole-timing")]
        if standalone {
            evaluations.push(quote!(#candidates = #evaluation;));
        } else {
            let hole = rule.hole;
            let variant = rule.variant;
            let partitioned = rule.scan.is_some();
            // Erasure restores the original CQ bindings before partition renaming.
            let cq = original.holes[hole].cq.query.to_token_stream().to_string();
            let invocation_id = Ident::new("__cq_timing_invocation", Span::mixed_site());
            let chunk_counter = Ident::new("__cq_timing_chunks", Span::mixed_site());
            let raw_counter = Ident::new("__cq_timing_candidates_before", Span::mixed_site());
            let emitted = Ident::new("__cq_timing_candidates_after", Span::mixed_site());
            let sequence = Ident::new("__cq_timing_sequence", Span::mixed_site());
            let started = Ident::new("__cq_timing_started", Span::mixed_site());
            let elapsed = Ident::new("__cq_timing_elapsed", Span::mixed_site());
            evaluations.push(quote!({
                static #sequence: ::std::sync::atomic::AtomicUsize =
                    ::std::sync::atomic::AtomicUsize::new(0);
                let #invocation_id = #sequence.fetch_add(1, ::std::sync::atomic::Ordering::Relaxed);
                let #chunk_counter = ::std::sync::atomic::AtomicUsize::new(0);
                let #raw_counter = ::std::sync::atomic::AtomicUsize::new(0);
                let #started = ::std::time::Instant::now();
                #candidates = #evaluation;
                let #elapsed = #started.elapsed().as_nanos();
                let #emitted = #candidates.iter().map(|chunk| chunk.len()).sum::<usize>();
                ::std::eprintln!(
                    "cq_hole_timing\tkind=hole\thole={}\tvariant={}\tinvocation={}\tpartitioned={}\telapsed_ns={}\tcandidates={}\tchunks={}\tcq={:?}\tcandidates_before={}\tcandidates_after={}",
                    #hole, #variant, #invocation_id, #partitioned, #elapsed,
                    #emitted,
                    #chunk_counter.load(::std::sync::atomic::Ordering::Relaxed),
                    #cq, #raw_counter.load(::std::sync::atomic::Ordering::Relaxed), #emitted,
                );
            }));
        }
        // PS-After: a step hole consumes its member's delta against what is
        // published when it starts, whichever wave or action runs it.
        let consumed = schedule.reads.iter().find(|entry| entry.phase == phase && entry.index == index)
            .and_then(|entry| entry.reads.iter().find(|read| read.version == "delta"))
            .map(|read| cq_datalog_print::consumption_mark(&context.relations[read.relation]));
        if let Some(consumed) = consumed.filter(|consumed| !consumed.is_empty()) {
            let evaluation = evaluations.pop().expect("this rule's evaluation");
            evaluations.push(quote!(#consumed #evaluation));
        }
        candidates_by_head
            .entry(rule.head)
            .or_default()
            .push((candidates, rule.known));
    }
    if standalone {
        assert_eq!(rules.len(), 1);
        let candidates = format_ident!(
            "__cq_candidates_{}",
            rules[0].hole,
            span = Span::mixed_site()
        );
        return Ok((
            quote!(#(#declarations)* #(#evaluations)*),
            quote!(#candidates),
        ));
    }
    let early = publication::early_members(schedule, phase);
    let evaluators: Vec<_> = rules
        .iter()
        .map(|rule| format_ident!("__cq_run_hole_{}", rule.hole, span = Span::mixed_site()))
        .collect();
    let timing = program.policy.timing == "phases";
    let admissions: ::std::collections::BTreeMap<_, _> = candidates_by_head
        .into_iter()
        .map(|(index, candidates)| {
            let new = format_ident!("__cq_admit_new_{index}", span = Span::mixed_site());
            let next = format_ident!("__cq_admit_next_{index}", span = Span::mixed_site());
            // DL-AdmitOnce: in-plan holes' candidates form their own batch,
            // admitted without the committed probe.
            let (covered, checked): (Vec<_>, Vec<_>) = candidates
                .into_iter()
                .partition(|(_, known)| *known == round::Admission::InPlan);
            let batch = |batch: &[(Ident, round::Admission)]| {
                batch.split_first().map(|((first, _), rest)| {
                    let rest = rest.iter().map(|(rest, _)| rest);
                    (quote!(#(#first.extend(#rest);)*), quote!(#first))
                })
            };
            let (extend_checked, checked) = batch(&checked).unzip();
            let (extend_covered, covered) = batch(&covered).unzip();
            let canonical = &context.layouts[context.relations[index].providers.canonical_layout()];
            let committed = &canonical.host;
            let admit = admit_chunks(
                &program.storage.tokens,
                context,
                index,
                checked.as_ref(),
                covered.as_ref(),
                &quote!(&#committed),
                &quote!(#new),
                threshold,
                timing,
            );
            (
                index,
                quote!(
                    #extend_checked
                    #extend_covered
                    *#next = #admit;
                ),
            )
        })
        .collect();
    let mut emitted_waves = Vec::new();
    let mut pending = Vec::new();
    for (wave_index, wave) in waves
        .iter()
        .enumerate()
        .filter(|(_, wave)| wave.phase == phase)
    {
        let wave_evaluators: Vec<_> = wave
            .holes
            .iter()
            .map(|&index| {
                let hole = phase_rules[index].hole;
                rules
                    .iter()
                    .position(|rule| rule.hole == hole)
                    .expect("checked wave hole")
            })
            .collect();
        let closures = wave_evaluators.iter().map(|&index| {
            let run = &evaluators[index];
            let body = &evaluations[index];
            quote!(
                let mut #run = || {
                    #body
                };
            )
        });
        let runs: Vec<_> = wave_evaluators
            .iter()
            .map(|&index| &evaluators[index])
            .collect();
        let admit = || {
            pending
                .iter()
                .map(|head: &usize| {
                    let relation = &context.relations[*head];
                    let new = &relation.next_canonical;
                    let next = &relation.next;
                    let new_ref = format_ident!("__cq_admit_new_{head}", span = Span::mixed_site());
                    let next_ref =
                        format_ident!("__cq_admit_next_{head}", span = Span::mixed_site());
                    let body = admissions.get(head).cloned().unwrap_or_default();
                    let body = if early.contains(head) {
                        let record = program.context.strata[stratum_index]
                            .publication
                            .iter()
                            .find(|publication| publication.relation == *head)
                            .expect("checked member publication");
                        let publish =
                            publication::member(program, holes, stratum, record, certificate);
                        quote!(#body let #next = ::core::mem::take(#next_ref); #publish)
                    } else {
                        body.clone()
                    };
                    quote!({
                        let #new_ref = &mut #new;
                        let #next_ref = &mut #next;
                        #body
                    })
                })
                .collect::<Vec<_>>()
        };
        let inline_admit = admit();
        let admission_tasks: Vec<_> = pending
            .iter()
            .map(|head| format_ident!("__cq_publish_head_{head}", span = Span::mixed_site()))
            .collect();
        let admission_closures = admission_tasks
            .iter()
            .zip(&inline_admit)
            .map(|(task, body)| quote!(
                let #task = || {
                    #body
                };
            ));
        emitted_waves.push(quote! {
            #(#closures)*
            if #inline {
                // The preceding wave has joined; admit before the next evaluation.
                #(#inline_admit)*
                #(#runs();)*
            } else {
                #(#admission_closures)*
                ::rayon::scope(|#scope| {
                    #(#scope.spawn(move |_| { #admission_tasks(); });)*
                    #(#scope.spawn(move |_| { #runs(); });)*
                });
            }
        });
        pending = round::schedule::heads_completed_after(waves, stratum, wave_index)
            .into_iter()
            .filter(|head| !early.contains(head))
            .collect();
        pending.extend(
            schedule
                .publication
                .iter()
                .filter(|entry| {
                    entry.phase == phase
                        && entry.wave == wave_index
                        && early.contains(&entry.relation)
                })
                .map(|entry| entry.relation),
        );
    }
    let final_admissions = pending.iter().map(|head| {
        let relation = &context.relations[*head];
        let new = &relation.next_canonical;
        let next = &relation.next;
        let new_ref = format_ident!("__cq_admit_new_{head}", span = Span::mixed_site());
        let next_ref = format_ident!("__cq_admit_next_{head}", span = Span::mixed_site());
        let body = &admissions[head];
        quote!({ let #new_ref = &mut #new; let #next_ref = &mut #next; #body })
    });
    Ok((
        quote!(
            #(#declarations)*
            let #seed_phase = #is_seed;
            let #inline = ::rayon::current_num_threads() == 1;
            #(#emitted_waves)*
        ),
        quote!(#(#final_admissions)*),
    ))
}

fn collect_task(
    interface: round::HoleInterface,
    invocation: &TokenStream,
    row_type: TokenStream,
    hasher: &Ident,
    timing: bool,
    owned: Option<TokenStream>,
) -> TokenStream {
    let candidates = Ident::new("__cq_task_candidates", Span::mixed_site());
    #[cfg(feature = "hole-timing")]
    let count = {
        let raw = Ident::new("__cq_timing_chunk_before", Span::mixed_site());
        if timing {
            quote!(#raw += 1;)
        } else {
            TokenStream::new()
        }
    };
    #[cfg(not(feature = "hole-timing"))]
    let _ = timing;
    #[cfg(not(feature = "hole-timing"))]
    let count = TokenStream::new();
    let row = owned.map_or_else(|| quote!(row), |owned| quote!((#owned)(row)));
    let consume = cq_datalog_print::consume_hole(
        interface,
        invocation,
        quote!(|row| {
            #count
            #candidates.insert(#row);
        }),
    );
    quote!({
        let mut #candidates =
            ::cq_datalog_parallel_runtime::TaskCandidates::<#row_type, _>::with_hasher(#hasher);
        #consume;
        #candidates.into_rows()
    })
}

/// The checked token declaration of a canonical layout.
fn canonical_token<'a>(tokens: &'a [Token], canonical: &round::Layout) -> &'a Token {
    storage::provider::lookup(tokens, &canonical.provider.token)
        .expect("checked Storage declares every layout token")
}

/// A hasher type for task-local candidate deduplication, from the canonical
/// layout token's declared `task_hasher`: the layout's recorded hasher state,
/// else the default Fx state (A-128).
fn task_hasher(tokens: &[Token], canonical: &round::Layout) -> TokenStream {
    let hasher = match canonical_token(tokens, canonical).task_hasher {
        storage::provider::TaskHasher::Layout => canonical.hasher,
        storage::provider::TaskHasher::Fx => storage::Hasher::Fx,
    };
    let state = hasher
        .state()
        .expect("a layout task hasher names a hashed token");
    quote!(#state)
}

/// Formal rule DL-ShardedAdmission: subtract the committed canonical layout
/// from every candidate chunk and keep each survivor once, building the
/// round's NEW canonical version from them. A sharded canonical layout hashes
/// and routes chunks in parallel, then one task per shard checks the committed
/// shard and inserts into the NEW shard (`ShardedLayout::admit`, which takes
/// the committed hasher so one hash serves both); the per-shard results are
/// concatenated. A sorted-run canonical layout subtracts per chunk (in parallel
/// above the threshold) and its NEW is the sorted, deduplicated survivor vector.
/// `checked` chunks come from `admit` holes; `covered` chunks come from
/// `in_plan` holes, which already discharged the committed anti-join in their
/// plans (DL-AdmitOnce), so they only join the shared round-local distinct
/// (`ShardedLayout::admit_batches`; runs skip their subtraction). Without
/// covered chunks the realization is unchanged.
fn admit_chunks(
    tokens: &[Token],
    context: &RoundContext,
    head: usize,
    checked: Option<&TokenStream>,
    covered: Option<&TokenStream>,
    committed: &TokenStream,
    new: &TokenStream,
    threshold: usize,
    timing: bool,
) -> TokenStream {
    let relation = &context.relations[head];
    let canonical = &context.layouts[relation.providers.canonical_layout()];
    let identity = canonical
        .columns
        .iter()
        .copied()
        .eq(0..canonical.columns.len());
    let columns: Vec<_> = canonical
        .columns
        .iter()
        .map(|&column| {
            let column = syn::Index::from(column);
            quote!(::core::clone::Clone::clone(&row.#column))
        })
        .collect();
    let (probe, key) = if identity {
        (quote!(row), quote!(::core::clone::Clone::clone(row)))
    } else {
        (quote!(&(#(#columns,)*)), quote!((#(#columns,)*)))
    };
    let rows = Ident::new("__cq_admit_chunks", Span::mixed_site());
    let count = Ident::new("__cq_admit_count", Span::mixed_site());
    let membership = Ident::new("__cq_admit_committed", Span::mixed_site());
    let covered_rows = Ident::new("__cq_admit_covered", Span::mixed_site());
    let covered_count = Ident::new("__cq_admit_covered_count", Span::mixed_site());
    let total = cq_datalog_print::candidate_count();
    let counted =
        timing.then(|| quote!(#total.fetch_add(#count, ::core::sync::atomic::Ordering::Relaxed);));
    let covered_counted = timing.then(|| {
        quote!(
            let #covered_count = #covered_rows.iter().map(::std::vec::Vec::len).sum::<usize>();
            #total.fetch_add(#covered_count, ::core::sync::atomic::Ordering::Relaxed);
        )
    });
    // The canonical token's declared admission strategy (A-128).
    if canonical_token(tokens, canonical).admission != storage::provider::Admission::SortedSubtract
    {
        let admitted = Ident::new("__cq_admit_rows", Span::mixed_site());
        let fresh = Ident::new("__cq_admit_new", Span::mixed_site());
        let sharded_count = counted.as_ref().map_or_else(TokenStream::new, |counted| {
            quote!(let #count = #rows.iter().map(::std::vec::Vec::len).sum::<usize>(); #counted)
        });
        let Some(covered) = covered else {
            return quote!({
                let #rows = #checked;
                #sharded_count
                let (#fresh, #admitted) = ::cq_datalog_parallel_runtime::ShardedLayout::admit(
                    #committed,
                    #rows,
                    |row| #key,
                    #threshold,
                );
                *#new = #fresh;
                #admitted
            });
        };
        let checked = checked.map_or_else(|| quote!(::std::vec::Vec::new()), Clone::clone);
        return quote!({
            let #rows = #checked;
            let #covered_rows = #covered;
            #sharded_count
            #covered_counted
            let (#fresh, #admitted) = ::cq_datalog_parallel_runtime::ShardedLayout::admit_batches(
                #committed,
                #covered_rows,
                #rows,
                |row| #key,
                #threshold,
            );
            *#new = #fresh;
            #admitted
        });
    }
    let subtract = checked.map(|checked| {
        quote!(
            let mut #rows = #checked;
            let #membership = #committed;
            let #count = #rows.iter().map(::std::vec::Vec::len).sum::<usize>();
            #counted
            if #count < #threshold || ::rayon::current_num_threads() == 1 {
                for chunk in &mut #rows {
                    chunk.retain(|row| !::cq_storage::ExactMembership::contains(#membership, #probe));
                }
            } else {
                use ::rayon::prelude::*;
                #rows.par_iter_mut().for_each(|chunk| {
                    chunk.retain(|row| !::cq_storage::ExactMembership::contains(#membership, #probe));
                });
            }
        )
    });
    let survivors = Ident::new("__cq_admit_rows", Span::mixed_site());
    let batches: Vec<_> = subtract
        .as_ref()
        .map(|_| &rows)
        .into_iter()
        .chain(covered.map(|_| &covered_rows))
        .collect();
    let capacity = batches
        .iter()
        .map(|batch| quote!(#batch.iter().map(::std::vec::Vec::len).sum::<usize>()));
    let covered = covered.map(|covered| {
        quote!(
            let #covered_rows = #covered;
            #covered_counted
        )
    });
    quote!({
        #subtract
        #covered
        let mut #survivors = ::std::vec::Vec::with_capacity(
            #(#capacity)+*,
        );
        #(for chunk in #batches {
            #survivors.extend(chunk);
        })*
        if #survivors.len() < #threshold || ::rayon::current_num_threads() == 1 {
            #survivors.sort_unstable();
        } else {
            use ::rayon::prelude::*;
            #survivors.par_sort_unstable();
        }
        #survivors.dedup();
        #survivors
    })
}

/// Diagnostic records are tab-separated key/value fields. `cq` is a Rust-debug
/// escaped string (so tabs/newlines never split records); other fields are
/// integers, booleans, or `unknown`. Hole wall time includes chunk-record output,
/// while chunk elapsed time measures only CQ collection, excluding record output.
/// Invocation numbers are local to each generated hole evaluation site.
/// `candidates_before` counts raw CQ answers, `candidates_after` counts emitted
/// task candidates, and the existing `candidates` field aliases the latter.
#[cfg(feature = "hole-timing")]
fn timed_chunk(
    consume: TokenStream,
    rule: &RuleHole,
    execution: &[Execution],
    self_dedup: bool,
) -> TokenStream {
    let hole = rule.hole;
    let variant = rule.variant;
    let partitioned = rule.scan.is_some();
    let invocation_id = Ident::new("__cq_timing_invocation", Span::mixed_site());
    let chunk_counter = Ident::new("__cq_timing_chunks", Span::mixed_site());
    let chunk_id = Ident::new("__cq_timing_chunk_id", Span::mixed_site());
    let started = Ident::new("__cq_timing_chunk_started", Span::mixed_site());
    let elapsed = Ident::new("__cq_timing_chunk_elapsed", Span::mixed_site());
    let result = Ident::new("__cq_timing_chunk_result", Span::mixed_site());
    let raw = Ident::new("__cq_timing_chunk_before", Span::mixed_site());
    let raw_counter = Ident::new("__cq_timing_candidates_before", Span::mixed_site());
    let before = self_dedup.then(|| quote!(let mut #raw = 0usize;));
    let after = (!self_dedup).then(|| quote!(let #raw = #result.len();));
    let input_rows = if partitioned {
        let chunk = &execution
            .iter()
            .find(|entry| entry.hole == hole)
            .expect("checked execution coverage")
            .binding;
        quote!(#chunk.len())
    } else {
        quote!("unknown")
    };
    quote!({
        let #chunk_id = #chunk_counter.fetch_add(1, ::std::sync::atomic::Ordering::Relaxed);
        let #started = ::std::time::Instant::now();
        #before
        let #result = #consume;
        #after
        #raw_counter.fetch_add(#raw, ::std::sync::atomic::Ordering::Relaxed);
        let #elapsed = #started.elapsed().as_nanos();
        ::std::eprintln!(
            "cq_hole_timing\tkind=chunk\thole={}\tvariant={}\tinvocation={}\tchunk={}\tpartitioned={}\telapsed_ns={}\tcandidates={}\tinput_rows={}\tcandidates_before={}\tcandidates_after={}",
            #hole, #variant, #invocation_id, #chunk_id, #partitioned,
            #elapsed, #result.len(), #input_rows, #raw, #result.len(),
        );
        #result
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use quote::ToTokens;

    fn compile(program: &cq_datalog_partition::ShardedProgram) -> syn::Result<syn::Expr> {
        super::compile(program)
    }

    fn pull_program() -> round::Program {
        let source = syn::parse_quote! {
            struct Tasks;
            relation E(x:i32) = (rows);
            relation B(x:i32) = (blocked);
            relation R(x:i32);
            output R;
            R(*x % 2) :- E(x), !B(x);
            R(*x % 2) :- if enabled, E(x), !B(x);
            R((*x + 1) % 2) :- R(x);
        };
        let strata = cq_datalog_stratify::compile(&source).unwrap();
        let incremental = cq_datalog_incremental::compile(&strata).unwrap();
        let storage = cq_datalog_storage::compile(&incremental).unwrap();
        let storage = cq_datalog_partition::compile_storage(&storage).unwrap();
        cq_datalog_fork::compile(&storage).unwrap()
    }

    fn program() -> cq_datalog_partition::ShardedProgram {
        cq_datalog_partition::compile_sharded(&pull_program()).unwrap()
    }

    #[test]
    #[cfg(not(feature = "planner-calibration"))]
    fn diagonal_seed_respects_the_selected_host_schedule() {
        let source = syn::parse_quote! {
            struct Components;
            relation Input(x:u32, y:u32) = (rows);
            relation Edge(x:u32, y:u32);
            relation P(x:u32, y:u32);
            relation C(x:u32);
            output C;
            Edge(x,y) :- Input(x,y);
            P(x,y) :- Edge(x,y);
            P(x,z) :- P(x,y), Edge(y,z);
            C(x) :- P(x,x);
        };
        let strata = cq_datalog_stratify::compile(&source).unwrap();
        let incremental = cq_datalog_incremental::compile(&strata).unwrap();
        let storage = cq_datalog_storage::compile(&incremental).unwrap();
        let mut serial = cq_datalog_fork::compile(&storage).unwrap();
        let index = serial
            .context
            .strata
            .iter()
            .position(|s| !s.steps.is_empty())
            .unwrap();
        assert!(cq_datalog_print::diagonal_seed(&serial, index, None).is_some());
        serial.policy.timing = syn::parse_quote!(phases);
        assert!(cq_datalog_print::diagonal_seed(&serial, index, None).is_none());

        let storage = cq_datalog_partition::compile_storage(&storage).unwrap();
        let source = cq_datalog_fork::compile(&storage).unwrap();
        let mut parallel = cq_datalog_partition::compile_sharded(&source).unwrap();
        let selected = |p: &round::Program| {
            cq_datalog_print::diagonal_seed(p, index, Some(0)).is_some()
        };
        assert!(selected(&parallel.round));
        parallel.round.schedule.progress = syn::parse_quote!(relational);
        assert!(!selected(&parallel.round));
        let variant = source.context.strata[index].steps[0].variant;
        let tuned = cq_datalog_partition::compile_scan_policy_with(
            &source,
            quote!([{ variant { #variant } grain { 2 } inline_below { 8 } }]),
        )
        .unwrap();
        let tuned = cq_datalog_partition::compile_sharded(&tuned).unwrap();
        assert!(!selected(&tuned.round));
    }

    #[test]
    fn relational_step_has_event_driven_branch() {
        let mut source = pull_program();
        source.schedule.progress = syn::parse_quote!(relational);
        let sharded = cq_datalog_partition::compile_sharded(&source).unwrap();
        let holes = cq_datalog_print::splice(&sharded.round).unwrap();
        let block = relational::step_loop(
            &sharded,
            &holes,
            0,
            &sharded.round.context.strata[0],
            quote!(while fallback {}),
        )
        .unwrap();
        let expression: syn::ExprIf = syn::parse2(block).unwrap();
        let parallel = expression.then_branch.to_token_stream().to_string();
        assert!(parallel.contains("RwLock"));
        assert!(parallel.contains("drive ("));
        assert!(!parallel.contains("while"));
        // Also exercise whole-component storage splitting and contract checks.
        compile(&sharded).unwrap();
        println!("{}", expression.to_token_stream());
    }

    #[test]
    fn schedules_survive_partition_and_invalid_progress_is_rejected() {
        for constructor in [
            round::Schedule::whole,
            round::Schedule::per_hole,
            round::Schedule::by_head,
        ] {
            let mut source = pull_program();
            let analysis = round::storage::contract::check(&source.storage).unwrap();
            source.schedule = constructor(&source.storage, &analysis, &source.context).unwrap();
            let mut sharded = cq_datalog_partition::compile_sharded(&source).unwrap();
            assert_eq!(sharded.round.schedule, source.schedule);
            cq_datalog_partition::check_sharded(&source, &sharded).unwrap();
            compile(&sharded).unwrap();
            sharded.round.schedule.progress = syn::parse_quote!(asynchronous);
            assert!(compile(&sharded).is_err());
        }
    }

    #[test]
    fn hole_policy_is_applied_after_fork_before_partition() {
        let source = pull_program();
        let variant = source.context.strata[0].seeds[0].variant;
        let source = cq_datalog_partition::compile_scan_policy_with(
            &source,
            quote!([{ variant { #variant } grain { 1 } inline_below { 0 } }]),
        ).unwrap();
        let sharded = cq_datalog_partition::compile_sharded(&source).unwrap();
        assert_eq!(sharded.round.schedule, source.schedule);
        let text = compile(&sharded).unwrap().to_token_stream().to_string();
        assert!(text.contains("let __cq_grain = :: core :: cmp :: max (1usize"));
        assert!(text.contains("__cq_source . len () < 0usize"));
        assert!(text.contains("__cq_source . len () <= __cq_grain"));
        assert!(!text.contains("__cq_inline ||"));
        let budget = quote!({ variant { #variant } per_worker { 3 } });
        let tuned = cq_datalog_partition::compile_sharded_with(
            &source, quote!(chunks = [#budget]),
        ).unwrap();
        let text = compile(&tuned).unwrap().to_token_stream().to_string();
        assert!(text.contains("3 * :: rayon :: current_num_threads"));
        for args in [
            quote!(chunks = [#budget #budget]),
            quote!(chunks = [{ variant { #variant } per_worker { 0 } }]),
            quote!(chunks = [{ variant { 999 } per_worker { 1 } }]),
        ] {
            assert!(cq_datalog_partition::compile_sharded_with(&source, args).is_err());
        }
    }

    #[test]
    fn scan_policy_rejects_non_scans_stale_or_conflicting_addresses() {
        use cq_datalog_partition::{ScanPolicy, compile_scan_policy_with};
        let source = pull_program();
        let seeds = &source.context.strata[0].seeds;
        let variant = seeds[0].variant;
        let p = ScanPolicy { variant, grain: 2, inline_below: 0 };
        assert!(compile_scan_policy_with(&source, quote!([{ #p } { #p }])).is_err());
        for p in [
            ScanPolicy { variant: seeds[1].variant, ..p },
            ScanPolicy { variant: source.storage.incremental.variants.len(), ..p },
            ScanPolicy { grain: 0, ..p },
        ] {
            assert!(compile_scan_policy_with(&source, quote!([{ #p }])).is_err());
        }
    }

    #[test]
    fn early_member_publication_is_in_next_wave_not_phase_barrier() {
        let source = syn::parse_quote! {
            struct EarlyCycle;
            relation E(x:i32) = (rows);
            relation A(x:i32);
            relation B(x:i32);
            relation C(x:i32);
            output A, B, C;
            A(*x) :- E(x);
            A(*x) :- C(x);
            B(*x) :- A(x);
            C(*x + 1) :- B(x), if *x < 12;
        };
        let strata = cq_datalog_stratify::compile(&source).unwrap();
        let incremental = cq_datalog_incremental::compile(&strata).unwrap();
        let storage = cq_datalog_storage::compile(&incremental).unwrap();
        let storage = cq_datalog_partition::compile_storage(&storage).unwrap();
        let mut source = cq_datalog_fork::compile(&storage).unwrap();
        let analysis = round::storage::contract::check(&source.storage).unwrap();
        source.schedule =
            round::Schedule::per_hole(&source.storage, &analysis, &source.context).unwrap();
        let sharded =
            cq_datalog_partition::compile_sharded_with(&source, quote!(threshold = 0, grain = 2))
                .unwrap();
        let context = &sharded.round.context;
        let schedule = &sharded.round.schedule.strata[0];
        let early = publication::early_members(schedule, round::schedule::STEP);
        assert!(!early.is_empty());
        let holes = cq_datalog_print::splice(&sharded.round).unwrap();
        let (waves, admit) = evaluate(
            &context.strata[0].steps,
            context,
            &holes,
            &sharded.round,
            &sharded.certificate,
            0,
            round::schedule::STEP,
            false,
            #[cfg(feature = "hole-timing")]
            &round::erase(&sharded.round).unwrap(),
        )
        .unwrap();
        let waves = waves.to_string();
        let admit = admit.to_string();
        let barrier = publication::phase_publication(
            &sharded.round,
            &holes,
            &sharded.certificate.publication[0],
            &sharded.certificate,
            schedule,
            round::schedule::STEP,
        );
        let barrier = quote!(#(#barrier)*).to_string();
        for head in early {
            let relation = &context.relations[head];
            let canonical = &context.layouts[relation.providers.canonical_layout()].host;
            let delta = relation.delta_host.as_ref().unwrap();
            let next = &relation.next;
            let extend = quote!(#canonical.extend_from).to_string();
            let swap = quote!(#delta = #next).to_string();
            let task = format!("__cq_publish_head_{head}");
            assert!(waves.contains(&format!("let {task} =")));
            assert!(waves.contains(&format!("{task} ()")));
            assert!(waves.contains(&extend));
            assert!(waves.contains(&swap));
            assert!(waves.contains(&format!("__cq_admit_new_{head}")));
            assert!(!admit.contains(&format!("__cq_admit_new_{head}")));
            assert!(!barrier.contains(&extend));
            assert!(!barrier.contains(&swap));
        }
        let last = schedule
            .waves
            .iter()
            .rposition(|wave| wave.phase == round::schedule::STEP)
            .unwrap();
        let late = schedule
            .publication
            .iter()
            .find(|entry| entry.phase == round::schedule::STEP && entry.wave == last)
            .unwrap();
        let relation = &context.relations[late.relation];
        let canonical = &context.layouts[relation.providers.canonical_layout()].host;
        assert!(barrier.contains(&quote!(#canonical.extend_from).to_string()));
    }

    #[test]
    fn host_printer_rejects_batch_holes() {
        let mut program = program();
        program
            .round
            .terminals
            .0
            .push(syn::parse_quote!(custom::batch => batch));
        let hole = &mut program.round.holes[0];
        hole.interface = round::HoleInterface::Batch;
        hole.pipeline.passes.last_mut().unwrap().path = syn::parse_quote!(custom::batch);
        assert!(compile(&program).is_err());
    }

    /// Canonical admission and certified host inputs belong to Round, not to
    /// an individual CQ. Sequence must carry those facts across both serialized
    /// pass boundaries; dropping an envelope must not silently restore dedup.
    #[test]
    fn canonical_consumers_preserve_sequence_envelopes_without_local_dedup() {
        use cq_stage::Language;

        let pull = pull_program();
        let parallel = cq_datalog_partition::compile_sharded(&pull).unwrap();
        let machine = cq_sequence_pull::machine();
        assert!(!pull.context.strata[0].keys.is_empty());
        assert!(
            pull.context.strata[0]
                .seeds
                .iter()
                .any(|rule| rule.scan.is_none())
        );
        for program in [&pull, &parallel.round] {
            let splices = cq_datalog_print::splice(program).unwrap();
            assert_eq!(splices.len(), program.holes.len());
            for (hole, splice) in program.holes.iter().zip(splices) {
                assert!(hole.facts.consumer_canonical);
                let arguments = &hole.pipeline.passes[hole.lower].arguments;
                assert_eq!(
                    cq_physical_lowering::context(arguments.clone()).unwrap(),
                    hole.facts,
                );
                let ra = cq_planners_plan::compile(&hole.cq, cq_planners_plan::Planner::default())
                    .unwrap();
                let ix = cq_index_policy::compile(&ra).unwrap();
                let physical = cq_physical_lowering::compile_with(&ix, arguments.clone()).unwrap();
                assert_eq!(physical.context(), hole.facts);
                assert!(physical.program.return_canon.is_none());
                assert!(
                    physical
                        .program
                        .definitions
                        .iter()
                        .all(|definition| definition.canon.is_none())
                );
                let structures = cq_structure_selection::compile(&physical).unwrap();
                let stack = cq_stage::Structures::new(physical.clone(), structures.clone());
                assert_eq!(stack.context(), hole.facts);
                let facts = &hole.facts;
                let continuation = cq_stage::Structures::<cq_lang_structures::physical::Program, cq_lang_structures::Program>::pass::<
                    cq_stage::Sequence<cq_lang_sequence::structures::physical::Program, cq_lang_sequence::structures::Program, cq_lang_sequence::Program>,

                >(
                    quote!(context { #facts }; pipeline { sequential, translate_pull }; #stack),
                    |physical, source, _| {
                        let target = cq_sequence_lowering::compile(physical, source)?;
                        Ok(cq_stage::Sequence::new(physical.clone(), source.clone(), target))
                    },
                );
                let continuation: syn::Macro = syn::parse2(continuation).unwrap();
                let graded = cq_stage::Sequence::<cq_lang_sequence::structures::physical::Program, cq_lang_sequence::structures::Program, cq_lang_sequence::Program>::rewrite(
                    continuation.tokens,
                    |physical, structures, source, _| {
                        assert_eq!(physical.context(), hole.facts);
                        cq_lang_sequence::check_grading(physical, structures, source, &machine)?;
                        Ok((physical.clone(), structures.clone(), source.clone()))
                    },
                );
                let graded: syn::Macro = syn::parse2(graded).unwrap();
                let emitted = cq_stage::Sequence::<cq_lang_sequence::structures::physical::Program, cq_lang_sequence::structures::Program, cq_lang_sequence::Program>::pass::<syn::Expr>(
                    graded.tokens,
                    |physical, structures, source, _| {
                        assert_eq!(physical.context(), hole.facts);
                        let analysis = cq_lang_sequence::check_grading(physical, structures, source, &machine)?;
                        let plain = cq_sequence_pull::translate(physical, structures, source, &analysis)?;
                        let profile = cq_sequence_pull::translate_profile(physical, structures, source, &analysis)?;
                        for expression in [&plain, &profile] {
                            let tokens = expression.to_token_stream().to_string();
                            assert!(!tokens.contains("__cq_seen"), "{tokens}");
                            assert!(!tokens.contains("HashSet"), "{tokens}");
                        }
                        Ok(plain)
                    },
                );
                syn::parse2::<syn::Expr>(emitted).unwrap();
                let sequence = cq_sequence_lowering::compile(&physical, &structures).unwrap();
                let sequence = cq_stage::Sequence::new(physical.clone(), structures.clone(), sequence);
                let rejected = cq_stage::Sequence::<cq_lang_sequence::structures::physical::Program, cq_lang_sequence::structures::Program, cq_lang_sequence::Program>::pass::<syn::Expr>(
                    quote!(pipeline {}; #sequence),
                    |_, _, _, _| panic!("discharged Sequence entered without its envelope"),
                );
                assert!(rejected.to_string().contains("CTX-Entry"));

                let tail = &hole.pipeline.passes[hole.lower + 1..];
                let names: Vec<_> = tail
                    .iter()
                    .map(|pass| pass.path.segments.last().unwrap().ident.to_string())
                    .collect();
                if hole.interface == round::HoleInterface::Push {
                    // The registered push adapter is a Structures terminal,
                    // never an invented Sequence consumer entry.
                    assert_eq!(names.last().unwrap(), "print_push");
                    assert!(!names.iter().any(|name| name == "sequence"));
                    assert!(
                        splice
                            .to_string()
                            .contains("consumer { __cq_datalog_consumer }")
                    );
                } else {
                    assert!(names.ends_with(&[
                        "sequence".into(),
                        "sequential".into(),
                        "translate_pull".into(),
                    ]));
                }
            }
        }
        assert!(
            parallel
                .round
                .holes
                .iter()
                .any(|hole| hole.interface == round::HoleInterface::Push)
        );
        assert!(
            pull.holes
                .iter()
                .all(|hole| hole.interface == round::HoleInterface::Pull)
        );
    }

    #[test]
    fn checked_task_policy_covers_scan_and_single_task_rules_but_not_key_holes() {
        for interface in [round::HoleInterface::Pull, round::HoleInterface::Push] {
            let mut program = program();
            if interface == round::HoleInterface::Pull {
                program
                    .round
                    .terminals
                    .0
                    .push(syn::parse_quote!(custom::pull => pull));
                for rule in program
                    .round
                    .context
                    .strata
                    .iter()
                    .flat_map(|s| s.seeds.iter().chain(&s.steps))
                {
                    let hole = &mut program.round.holes[rule.hole];
                    hole.interface = interface;
                    hole.pipeline.passes.last_mut().unwrap().path = syn::parse_quote!(custom::pull);
                }
            }
            let component = &program.round.context.strata[0];
            assert_eq!(component.keys.len(), 1);
            assert!(component.seeds.iter().any(|rule| rule.scan.is_none()));
            let count = component.seeds.len() + component.steps.len();
            for rule in component.seeds.iter().chain(&component.steps) {
                assert_eq!(program.round.holes[rule.hole].interface, interface);
            }
            for key in &component.keys {
                assert_eq!(
                    program.round.holes[key.hole].interface,
                    round::HoleInterface::Pull
                );
            }
            let printed = compile(&program).unwrap().to_token_stream().to_string();
            assert_eq!(printed.matches("TaskCandidates").count(), count);
            // Each task collector hashes with its canonical layout's state.
            assert_eq!(printed.matches(":: with_hasher (").count(), count);
            assert_eq!(printed.matches(". into_rows ()").count(), count);
            assert!(!printed.contains("__cq_seen"));
            let holes = cq_datalog_print::splice(&program.round).unwrap();
            let (evaluation, _) = evaluate(
                &component.seeds,
                &program.round.context,
                &holes,
                &program.round,
                &program.certificate,
                0,
                round::schedule::SEED,
                false,
                #[cfg(feature = "hole-timing")]
                &round::erase(&program.round).unwrap(),
            )
            .unwrap();
            let evaluation = evaluation.to_string();
            assert_eq!(
                evaluation.contains("for row in"),
                interface == round::HoleInterface::Pull,
            );
            if interface == round::HoleInterface::Push {
                assert_eq!(printed.matches("print_push").count(), count);
                assert_eq!(
                    printed
                        .matches("consumer { __cq_datalog_consumer }")
                        .count(),
                    count
                );
            }
            // Hole evaluation never touches admission's NEW canonical version.
            for relation in &program.round.context.relations {
                let new = &relation.next_canonical;
                assert!(!evaluation.contains(&quote!(&mut #new).to_string()));
            }
            #[cfg(feature = "hole-timing")]
            {
                assert!(printed.contains("candidates_before="));
                assert!(printed.contains("candidates_after="));
                assert!(printed.contains("__cq_timing_chunk_before += 1"));
            }
            #[cfg(not(feature = "hole-timing"))]
            assert!(!printed.contains("__cq_timing_chunk_before"));

            program.certificate.self_dedup = None;
            for execution in &mut program.round.execution {
                execution.self_dedup = None;
            }
            let ordinary = compile(&program).unwrap().to_token_stream().to_string();
            assert!(!ordinary.contains("TaskCandidates"));
            assert!(!ordinary.contains(":: with_hasher ("));
        }
    }
}
