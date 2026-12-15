use cq_datalog_fork::{check, compile, compile_with, resolve_cq};
use cq_lang_datalog_round::{self as round, storage};
use quote::{ToTokens, quote};
fn source() -> storage::Program {
    let s = syn::parse_quote! {struct Q;relation E(x:i32)=(e);relation R(x:i32);output R;R(*x):-E(x);R(*x):-R(x);};
    let strata = cq_datalog_stratify::compile(&s).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    cq_datalog_storage::compile(&incremental).unwrap()
}
#[test]
fn storage_and_round_are_complete_checked_languages() {
    let source = source();
    let target = compile(&source).unwrap();
    let storage: storage::Program = syn::parse2(source.to_token_stream()).unwrap();
    assert_eq!(storage, source);
    let round: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(round, target);
    round::contract::check(&round).unwrap();
    assert!(round.execution.is_empty());
}

#[test]
fn answer_ownership_follows_each_head_variable_defining_binder() {
    let source = syn::parse_quote! {
        struct Q;
        relation E(x:i32,y:i32) = (e);
        relation R(x:i32,y:i32,z:i32,w:i32);
        output R;
        R(x, *y, z, w) :- E(x,y), for z in [*x], E(z,w);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&incremental).unwrap();
    let target = compile(&storage).unwrap();
    let rule = &target.context.strata[0].seeds[0];
    // `x` and `w` are atom-defined columns; `*y` is a value and `z` is defined
    // by its generator even though a later atom joins on it.
    assert_eq!(
        target.holes[rule.hole].answer,
        [
            round::AnswerColumn::Borrowed,
            round::AnswerColumn::Owned,
            round::AnswerColumn::Owned,
            round::AnswerColumn::Borrowed,
        ]
    );
    // The recorded fact is printed in Round text and parsed back unchanged.
    let reparsed: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(
        reparsed.holes[rule.hole].answer,
        target.holes[rule.hole].answer
    );
    // WF-DL-Hole admits any sound record: `owned` (a clone) everywhere, and
    // `borrowed` only where a positive atom defines the column.
    let mut cloned = target.clone();
    cloned.holes[rule.hole].answer = vec![round::AnswerColumn::Owned; 4];
    round::contract::check(&cloned).unwrap();
    for (column, binder) in [(1, "computed head"), (2, "generator-defined join variable")] {
        let mut tampered = target.clone();
        tampered.holes[rule.hole].answer[column] = round::AnswerColumn::Borrowed;
        assert!(round::contract::check(&tampered).is_err(), "{binder}");
    }
    let mut short = target.clone();
    short.holes[rule.hole].answer.pop();
    assert!(round::contract::check(&short).is_err());
}

#[test]
fn default_negation_sets_use_fx_without_a_hole_dedup_override() {
    let source = syn::parse_quote! {
        struct Q;
        relation E(x:i32) = (e);
        relation Blocked(x:i32) = (blocked);
        relation R(x:i32);
        output R;
        R(*x) :- E(x), !Blocked(x);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&incremental).unwrap();
    let target = compile(&storage).unwrap();
    let provider: storage::Provider = syn::parse_quote!(
        @hash_set as ::std::collections::HashSet<_, ::std::hash::BuildHasherDefault<::cq_datalog::rustc_hash::FxHasher>>
    );
    let keys: Vec<_> = target.context.strata.iter().flat_map(|s| &s.keys).collect();
    assert!(!keys.is_empty());
    assert!(keys.iter().all(|key| key.provider == provider));
    let expected: cq_stage::Pipeline = syn::parse_quote!(pipeline {
        ::mini_linq::passes::plan,
        ::mini_linq::passes::index_demands,
        ::mini_linq::passes::lower,
        ::mini_linq::passes::select,
        ::mini_linq::passes::represent,
        ::mini_linq::passes::stage,
        ::mini_linq::passes::sequence,
        ::mini_linq::passes::sequential,
        ::mini_linq::passes::translate_pull
    });
    assert!(!target.holes.is_empty());
    for hole in &target.holes {
        let mut expected = expected.clone();
        expected.passes[hole.lower].arguments = hole.facts.to_token_stream();
        assert_eq!(
            hole.pipeline.to_token_stream().to_string(),
            expected.to_token_stream().to_string()
        );
        assert!(hole.facts.consumer_canonical);
    }
    check(&storage, &target).unwrap();
    let batch = compile_with(
        &storage,
        quote! {
            terminals = [custom::batch => batch];
            cq = pipeline { custom::lower, custom::batch };
            lower = 0;
        },
    )
    .unwrap();
    for key in batch
        .context
        .strata
        .iter()
        .flat_map(|stratum| &stratum.keys)
    {
        let query = batch.holes[key.hole].cq.to_token_stream().to_string();
        assert!(query.contains(": i32"));
        assert!(!query.contains(": & i32"));
        // Key columns are projected variables; a batch arena owns their values.
        assert!(!query.contains("*"));
        assert!(
            batch.holes[key.hole]
                .answer
                .iter()
                .all(|column| *column == round::AnswerColumn::Owned)
        );
        // A batch arena holds values: a borrow claim is unsound even for an
        // atom-defined key variable.
        let mut tampered = batch.clone();
        tampered.holes[key.hole].answer[0] = round::AnswerColumn::Borrowed;
        assert!(round::contract::check(&tampered).is_err());
    }
    check(&storage, &batch).unwrap();
}

#[test]
fn explicit_push_skips_sequence_defaults_but_pull_inherits_them() {
    for (terminal, sequence) in [
        (quote!(::cq_datalog::passes::print_push), false),
        (quote!(::mini_linq::passes::translate_pull), true),
    ] {
        let input = if sequence {
            quote!(sequence)
        } else {
            quote!(structures)
        };
        let configuration =
            syn::parse2(quote!(pipeline { print = #terminal; print_input = #input; })).unwrap();
        let queue = resolve_cq(configuration).unwrap();
        let sequence_path: syn::Path = syn::parse_quote!(::mini_linq::passes::sequence);
        let grade_path: syn::Path = syn::parse_quote!(::mini_linq::passes::sequential);
        assert_eq!(
            queue.passes.iter().any(|pass| pass.path == sequence_path),
            sequence
        );
        assert_eq!(
            queue.passes.iter().any(|pass| pass.path == grade_path),
            sequence
        );
        assert_eq!(
            queue.passes.last().unwrap().path,
            syn::parse2::<syn::Path>(terminal).unwrap()
        );
    }
}
#[test]
fn per_hole_queues_check_terminal_path_not_incidental_tokens() {
    let source = source();
    let target = compile(&source).unwrap();
    let mut changed = target.clone();
    changed.holes[0].pipeline = syn::parse_quote!(pipeline { custom::transform(::mini_linq::passes::translate_pull), custom::print });
    assert!(round::contract::check(&changed).is_err());
    let facts = &changed.holes[0].facts;
    changed.holes[0].pipeline = syn::parse_quote!(pipeline { custom::transform, custom::lower(#facts), ::mini_linq::passes::translate_pull });
    changed.holes[0].lower = 1;
    round::contract::check(&changed).unwrap();
    round::check_rewrite(&target, &changed).unwrap();
    changed.holes[0].interface = round::HoleInterface::Push;
    assert!(round::contract::check(&changed).is_err());
    changed = target.clone();
    changed.holes[0].pipeline.passes.clear();
    assert!(round::contract::check(&changed).is_err());
    changed = target.clone();
    changed.holes[0].pipeline = syn::parse_quote!(pipeline{other::translate_pull});
    assert!(round::contract::check(&changed).is_err());
    changed = target.clone();
    let facts = &changed.holes[0].facts;
    changed.holes[0].pipeline = syn::parse_quote!(pipeline{custom::lower(#facts), mini_linq::passes::translate_pull(unchecked)});
    changed.holes[0].lower = 0;
    changed.holes[0].plan = None;
    round::check_rewrite(&target, &changed).unwrap();
}
#[test]
fn fork_arguments_record_queue_and_timing_and_reject_unknown_options() {
    let source = source();
    let target = compile_with(
        &source,
        quote!(timing=phases;cq=pipeline{custom::plan,custom::lower,mini_linq::passes::translate_pull};plan=0;lower=1;),
    )
    .unwrap();
    assert_eq!(target.policy.timing, "phases");
    check(&source, &target).unwrap();
    assert!(
        target
            .holes
            .iter()
            .all(|h| { h.pipeline.passes.len() == 3 && h.plan == Some(0) && h.lower == 1 })
    );
    for args in [
        quote!(unknown=none;),
        quote!(timing=none;timing=phases;),
        quote!(timing=invalid;),
        quote!(cq=pipeline{};),
        quote!(terminals=[];),
        quote!(terminals=[];terminals=[];),
        quote!(terminals=[printer => pull, printer => push];),
    ] {
        assert!(compile_with(&source, args).is_err());
    }
}

#[test]
fn variant_routes_replace_entire_queues_and_drive_storage_lookups() {
    let source = syn::parse_quote! {
        struct Paths;
        relation Edge(x:i32,y:i32) = (edges);
        relation Blocked(x:i32) = (blocked);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- Edge(x,y), !Blocked(x);
        R(*x,*z) :- R(x,y), Edge(y,z);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    // No recorded planner on the fallback queue. The key hole precedes the
    // first variant's hole and must not consume its route.
    let fallback = quote! {
        cq = pipeline { custom::lower, mini_linq::passes::translate_pull };
        lower = 0;
    };
    let args = quote! {
        routes = [
            1 => pipeline { plan = ::mini_linq::passes::plan(no_reduce); },
            0 => pipeline { surface = [custom::surface]; plan = custom::plan; },
        ];
        #fallback
    };
    let storage = cq_datalog_storage::compile_with(&incremental, args.clone()).unwrap();
    let target = compile_with(&storage, args.clone()).unwrap();
    let stratum = &target.context.strata[0];
    let key = &target.holes[stratum.keys[0].hole];
    assert_eq!((key.plan, key.lower), (None, 0));
    let seed = &target.holes[stratum.seeds[0].hole];
    assert_eq!((seed.plan, seed.lower), (Some(1), 3));
    assert_eq!(seed.pipeline.passes[1].path, syn::parse_quote!(custom::plan));
    assert_eq!(seed.pipeline.passes[3].path, syn::parse_quote!(::mini_linq::passes::lower));
    let step = &target.holes[stratum.steps[0].hole];
    assert_eq!((step.plan, step.lower), (Some(0), 2));
    assert_eq!(step.pipeline.passes[0].arguments.to_string(), "no_reduce");
    assert!(storage.demands.iter().any(|demand| demand.variant == 1));
    let unplanned = cq_datalog_storage::compile_with(&incremental, fallback).unwrap();
    let error = compile_with(&unplanned, args).unwrap_err();
    assert!(error.to_string().contains("CK-DL-LookupDemand"), "{error}");
}

#[test]
fn storage_and_fork_reject_invalid_variant_routes() {
    let storage = source();
    let facts = cq_stage::Context { consumer_canonical: true };
    for (args, message) in [
        (quote!(routes = [2 => pipeline {}];), "unknown Incremental variant"),
        (quote!(routes = [0 => pipeline {}, 0 => pipeline {}];), "duplicate variant"),
        (
            quote!(terminals = [::mini_linq::passes::translate_pull => pull, custom::arena => batch];
                   routes = [0 => pipeline { print = custom::arena; }];),
            "cannot mix host streams",
        ),
        (
            quote!(routes = [1 => pipeline { lower = custom::lower(#facts); }];),
            "fork derives lower facts",
        ),
    ] {
        for error in [
            cq_datalog_storage::compile_with(&storage.incremental, args.clone()).unwrap_err(),
            compile_with(&storage, args).unwrap_err(),
        ] {
            assert!(error.to_string().contains(message), "{error}");
        }
    }
}

#[test]
fn policy_and_correspondence_mutations_are_rejected() {
    let source = source();
    let target = compile(&source).unwrap();
    let mutations: &[fn(&mut round::Program)] = &[
        |p| p.context.strata[0].phases.reverse(),
        |p| p.context.strata[0].termination.clear(),
        |p| p.context.strata[0].observer = syn::parse_quote!(after_step),
        |p| p.context.outputs[0].conversion = syn::parse_quote!(borrowed),
        |p| p.context.strata[0].key_scope = syn::parse_quote!(global),
        |p| p.context.strata[0].loop_form = syn::parse_quote!(once),
        |p| p.context.outputs[0].relation = usize::MAX,
        |p| {
            p.execution.push(round::Execution {
                hole: usize::MAX,
                occurrence: 0,
                binding: syn::parse_quote!(fresh),
                strategy: syn::parse_quote!(custom),
                self_dedup: None,
            })
        },
        |p| p.context.strata[0].seeds[0].scan = None,
    ];
    for mutate in mutations {
        let mut changed = target.clone();
        mutate(&mut changed);
        assert!(round::contract::check(&changed).is_err());
    }
}

#[test]
fn input_certificates_erase_exactly_and_cannot_hide_other_changes() {
    let source = compile(&source()).unwrap();
    let mut target = source.clone();
    let rule = &source.context.strata[0].seeds[0];
    let original = &rule.scan.as_ref().unwrap().binding;
    let binding: syn::Ident = syn::parse_quote!(fresh_input);
    let hole = &mut target.holes[rule.hole].cq;
    let declaration = hole
        .declarations
        .iter_mut()
        .find(|d| d.name == *original)
        .unwrap();
    declaration.name = binding.clone();
    declaration.value = Some(syn::parse_quote!(= (#binding)));
    let round::cq::BodyItem::Positive { atom } = &mut hole.query.body[0] else {
        unreachable!()
    };
    atom.relation = binding.clone();
    target.holes[rule.hole].rename_host_evidence(original, &binding);
    target.execution.push(round::Execution {
        hole: rule.hole,
        occurrence: 0,
        binding,
        strategy: syn::parse_quote!(custom),
        self_dedup: None,
    });
    round::contract::check(&target).unwrap();
    round::check_rewrite(&source, &target).unwrap();
    assert_eq!(round::erase(&target).unwrap(), source);
    let replay: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(replay, target);
    assert!(cq_datalog_print::compile(&target).is_err());
    // Task-local suppression is an erasable realization, not another owner.
    let mut suppressed = target.clone();
    suppressed.execution[0].strategy = syn::parse_quote!(rayon_sharded);
    suppressed.execution[0].self_dedup = Some(syn::parse_quote!(per_task));
    round::contract::check(&suppressed).unwrap();
    round::check_rewrite(&target, &suppressed).unwrap();
    assert_eq!(round::erase(&suppressed).unwrap(), source);
    assert_eq!(suppressed.context, target.context);
    assert_eq!(suppressed.holes, target.holes);
    let replay: round::Program = syn::parse2(suppressed.to_token_stream()).unwrap();
    assert_eq!(replay, suppressed);
    assert!(cq_datalog_print::compile(&suppressed).is_err());
    let changes: &[fn(&mut round::Program)] = &[
        |p| p.execution[0].self_dedup = Some(syn::parse_quote!(global)),
        |p| p.execution[0].strategy = syn::parse_quote!(custom),
        |p| p.context.relations[1].admit.clear(),
        |p| p.holes[0].facts.consumer_canonical = false,
    ];
    for change in changes {
        let mut changed = suppressed.clone();
        change(&mut changed);
        assert!(round::contract::check(&changed).is_err());
        assert!(round::check_rewrite(&suppressed, &changed).is_err());
    }
    let mut invalid_mode = suppressed.clone();
    invalid_mode.execution[0].self_dedup = Some(syn::parse_quote!(unknown));
    assert!(round::erase(&invalid_mode).is_err());
    // Scan substitution preserves consumer context but must replace the host origin.
    let mut stale_host = target.clone();
    let binding = &stale_host.execution[0].binding;
    let declaration = stale_host.holes[rule.hole]
        .cq
        .declarations
        .iter_mut()
        .find(|declaration| declaration.name == *binding)
        .unwrap();
    declaration.value = Some(syn::parse_quote!(= (#original)));
    assert!(round::contract::check(&stale_host).is_err());
    assert!(round::check_rewrite(&source, &stale_host).is_err());
    let changes: &[fn(&mut round::Program)] = &[
        |p| p.execution.push(p.execution[0].clone()),
        |p| p.execution[0].occurrence = 1,
        |p| p.execution[0].binding = syn::parse_quote!(E),
        |p| p.execution[0].hole = usize::MAX,
        |p| p.holes[0].cq.query.head.args[0] = syn::parse_quote!(7),
        |p| p.holes[0].cq.query.body[0] = syn::parse_quote!(E(x)),
    ];
    for mutate in changes {
        let mut changed = target.clone();
        mutate(&mut changed);
        assert!(round::contract::check(&changed).is_err());
        assert!(round::check_rewrite(&source, &changed).is_err());
        assert!(round::check_rewrite(&changed, &source).is_err());
    }
}

#[test]
fn reusable_printer_splices_and_delegates_only_phase_evaluation() {
    let program = compile(&source()).unwrap();
    let holes = cq_datalog_print::splice_with(&program, |_| Ok(quote!(rows()))).unwrap();
    let mut phases = Vec::new();
    let printed =
        cq_datalog_print::render_with(&program, &holes, |rules, context, holes, execution| {
            assert!(execution.is_empty());
            phases.push(rules.iter().map(|r| r.hole).collect::<Vec<_>>());
            Ok(cq_datalog_print::evaluate(
                rules,
                context,
                holes,
                &program.holes,
                false,
            ))
        })
        .unwrap();
    assert_eq!(phases.len(), 2);
    let text = printed.to_token_stream().to_string();
    assert!(!text.contains("Canonical"));
    // Admission anti-joins the committed canonical set, then inserts into NEW.
    assert!(text.contains(". contains (") && text.contains(". insert ("));
    assert!(!text.contains("contains_key"));
    assert!(text.contains("while"));
    assert!(text.contains("into_iter"));
    assert!(cq_datalog_print::render_with(&program, &[], |_, _, _, _| unreachable!()).is_err());
}

#[test]
fn declared_terminal_paths_and_typed_interfaces_survive_round_text() {
    let source = source();
    let defaults = compile(&source).unwrap();
    assert_eq!(
        defaults.terminals,
        syn::parse_quote!([
            ::mini_linq::passes::translate_pull => pull,
            mini_linq::passes::translate_pull => pull,
            ::cq_datalog::passes::print_push => push
        ])
    );
    let target = compile_with(
        &source,
        quote! {
            cq = pipeline { custom::lower, crate::alias::pull };
            lower = 0;
            terminals = [crate::alias::pull => pull, ::declared::unused_push => push];
        },
    )
    .unwrap();
    assert!(
        target
            .holes
            .iter()
            .all(|hole| hole.interface == round::HoleInterface::Pull)
    );
    let replay: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(replay, target);
    round::contract::check(&replay).unwrap();
    check(&source, &replay).unwrap();
    assert_eq!(replay.terminals.0.len(), 2);
    for terminal in [quote!(unlisted::pull), quote!(::crate::alias::pull)] {
        let mut changed = replay.clone();
        changed.holes[0].pipeline = syn::parse2(quote!(pipeline { #terminal })).unwrap();
        assert!(round::contract::check(&changed).is_err());
    }
    let mut changed = replay.clone();
    changed.terminals.0.clear();
    assert!(round::contract::check(&changed).is_err());
    let mut changed = replay;
    changed.holes[0].interface = round::HoleInterface::Push;
    let text = changed.to_token_stream();
    let changed: round::Program = syn::parse2(text).unwrap();
    assert_eq!(changed.holes[0].interface, round::HoleInterface::Push);
    assert!(round::contract::check(&changed).is_err());
}

#[test]
fn default_registry_rejects_unregistered_push_terminals() {
    let source = source();
    for path in [
        quote!(mini_linq::passes::print_push),
        quote!(::mini_linq::passes::print_push),
    ] {
        assert!(compile_with(&source, quote!(cq = pipeline { #path };)).is_err());
        let mut changed = compile(&source).unwrap();
        changed.holes[0].pipeline = syn::parse2(quote!(pipeline { #path })).unwrap();
        assert!(round::contract::check(&changed).is_err());
    }
}

#[test]
fn fork_infers_both_interfaces_and_round_rewrites_preserve_the_registry() {
    let storage = source();
    for (terminal, interface) in [
        (
            quote!(::mini_linq::passes::translate_pull),
            round::HoleInterface::Pull,
        ),
        (
            quote!(::cq_datalog::passes::print_push),
            round::HoleInterface::Push,
        ),
    ] {
        let source = compile_with(
            &storage,
            quote!(cq = pipeline { custom::lower, #terminal }; lower = 0;),
        )
        .unwrap();
        assert!(source.holes.iter().all(|hole| hole.interface == interface));
        let replay: round::Program = syn::parse2(source.to_token_stream()).unwrap();
        assert_eq!(replay, source);
        round::contract::check(&replay).unwrap();
        check(&storage, &replay).unwrap();

        let mut changed = source.clone();
        for hole in &mut changed.holes {
            let facts = &hole.facts;
            hole.pipeline = syn::parse2(quote!(pipeline {
                custom::plan(any(tokens)), custom::rewrite(changed = arguments),
                custom::lower(#facts), #terminal(terminal = arguments)
            }))
            .unwrap();
            hole.lower = 2;
        }
        round::check_rewrite(&source, &changed).unwrap();

        let mut missing = changed.clone();
        missing.holes[0].pipeline.passes.last_mut().unwrap().path =
            syn::parse_quote!(unregistered::terminal);
        assert!(round::check_rewrite(&source, &missing).is_err());

        let mut mismatched = changed.clone();
        mismatched.holes[0].pipeline.passes.last_mut().unwrap().path = match interface {
            round::HoleInterface::Pull => syn::parse_quote!(::cq_datalog::passes::print_push),
            round::HoleInterface::Push | round::HoleInterface::Batch => {
                syn::parse_quote!(::mini_linq::passes::translate_pull)
            }
        };
        assert!(round::check_rewrite(&source, &mismatched).is_err());
        mismatched.holes[0].interface = match interface {
            round::HoleInterface::Pull => round::HoleInterface::Push,
            round::HoleInterface::Push | round::HoleInterface::Batch => round::HoleInterface::Pull,
        };
        round::contract::check(&mismatched).unwrap();
        round::check_rewrite(&source, &mismatched).unwrap();
        round::check_rewrite(&mismatched, &source).unwrap();
        assert_eq!(mismatched.holes[0].facts, source.holes[0].facts);
        assert_eq!(mismatched.context, source.context);

        let mut altered_cq = changed.clone();
        altered_cq.holes[0].cq.name = syn::parse_quote!(ChangedHole);
        assert!(round::check_rewrite(&source, &altered_cq).is_err());

        changed
            .terminals
            .0
            .push(syn::parse_quote!(unused::terminal => pull));
        round::contract::check(&changed).unwrap();
        assert!(round::check_rewrite(&source, &changed).is_err());
        let duplicate = changed.terminals.0[0].clone();
        changed.terminals.0.push(duplicate);
        assert!(round::contract::check(&changed).is_err());
        assert!(syn::parse2::<round::Program>(changed.to_token_stream()).is_err());
    }

    let alias = compile_with(
        &storage,
        quote! {
            terminals = [crate::alias::push => push];
            cq = pipeline { custom::lower, crate::alias::push };
            lower = 0;
        },
    )
    .unwrap();
    assert!(
        alias
            .holes
            .iter()
            .all(|hole| hole.interface == round::HoleInterface::Push)
    );
    let replay: round::Program = syn::parse2(alias.to_token_stream()).unwrap();
    assert_eq!(alias, replay);
    round::contract::check(&replay).unwrap();
}

#[test]
fn batch_registry_round_trips_and_fork_records_its_interface() {
    let registry: round::TerminalRegistry = syn::parse_quote!([
        ::cq_gpu_sequence::translate_arena => batch
    ]);
    let replay: round::TerminalRegistry = syn::parse2(registry.to_token_stream()).unwrap();
    assert_eq!(registry, replay);
    let program = compile_with(
        &source(),
        quote! {
            terminals = #registry;
            cq = pipeline { custom::lower, ::cq_gpu_sequence::translate_arena };
            lower = 0;
        },
    )
    .unwrap();
    assert!(!program.holes.is_empty());
    assert!(
        program
            .holes
            .iter()
            .all(|hole| hole.interface == round::HoleInterface::Batch)
    );
    let replay: round::Program = syn::parse2(program.to_token_stream()).unwrap();
    assert_eq!(program, replay);
    round::contract::check(&replay).unwrap();
}

fn mutual() -> round::Program {
    let source = syn::parse_quote! {
        struct Mutual;
        relation E(x:i32,y:i32) = (edges);
        relation A(x:i32,y:i32);
        relation B(x:i32,y:i32);
        output A, B, E;
        A(*x,*y) :- E(x,y);
        A(*x,*z) :- A(x,y), B(y,z);
        B(*x,*y) :- A(x,y);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    compile(&cq_datalog_storage::compile(&incremental).unwrap()).unwrap()
}

#[test]
fn publication_permutations_and_loop_forms_are_checked_records() {
    let source = mutual();
    let mut target = source.clone();
    let stratum = &mut target.context.strata[0];
    assert_eq!(stratum.members.len(), 2);
    stratum.publication.reverse();
    stratum.termination.reverse();
    stratum.termination_test = syn::parse_quote!(any_delta);
    stratum.loop_form = syn::parse_quote!(loop_until_empty);
    // Full-layout maintenance may be split and permuted: all of it precedes swap.
    for publication in &mut stratum.publication {
        let full = publication.operations.remove(0);
        assert_eq!(full.kind, "full_layouts");
        for layout in full.layouts {
            publication.operations.insert(
                0,
                round::PublicationOp {
                    kind: syn::parse_quote!(full_layouts),
                    layouts: vec![layout],
                    view: None,
                },
            );
        }
        for operation in &mut publication.operations {
            operation.layouts.reverse();
        }
    }
    round::contract::check(&target).unwrap();
    round::check_rewrite(&source, &target).unwrap();
    check(&source.storage, &target).unwrap();
    let replay: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(target, replay);
    round::contract::check(&replay).unwrap();
}

#[test]
fn publication_obligations_reject_incomplete_or_stale_rounds() {
    let source = mutual();
    assert!(!source.context.delta_layouts.is_empty());
    let changes: &[fn(&mut round::Program)] = &[
        |p| {
            p.context.strata[0].publication.pop();
        },
        |p| {
            let first = p.context.strata[0].publication[0].clone();
            p.context.strata[0].publication.push(first);
        },
        |p| p.context.strata[0].publication[0].relation = usize::MAX,
        |p| {
            let first = p.context.strata[0].termination[0];
            p.context.strata[0].termination.push(first);
        },
        |p| p.context.strata[0].termination[0] = usize::MAX,
        |p| p.context.strata[0].termination_test = syn::parse_quote!(first_delta),
        |p| {
            let relation = p.context.strata[0].publication[0].relation;
            let canonical = p.context.relations[relation].providers.canonical_layout();
            for operation in &mut p.context.strata[0].publication[0].operations {
                if operation.kind == "full_layouts" {
                    operation.layouts.retain(|&layout| layout != canonical);
                }
            }
        },
        |p| {
            for member in &mut p.context.strata[0].publication {
                member
                    .operations
                    .retain(|operation| operation.kind != "delta_swap");
            }
        },
        |p| {
            for member in &mut p.context.strata[0].publication {
                member
                    .operations
                    .retain(|operation| operation.kind != "delta_rebuild");
            }
        },
        |p| {
            for member in &mut p.context.strata[0].publication {
                member
                    .operations
                    .retain(|operation| operation.kind != "full_layouts");
            }
        },
        |p| p.context.strata[0].publication[0].operations.reverse(),
        |p| {
            let operation = p.context.strata[0].publication[0].operations[0].clone();
            p.context.strata[0].publication[0]
                .operations
                .push(operation);
        },
        |p| p.context.strata[0].publication[0].operations[0].kind = syn::parse_quote!(if_nonempty),
        |p| {
            let operation = p.context.strata[0]
                .publication
                .iter_mut()
                .flat_map(|member| &mut member.operations)
                .find(|operation| operation.kind == "delta_rebuild")
                .unwrap();
            operation.layouts.push(operation.layouts[0]);
        },
        |p| {
            let operation = p.context.strata[0]
                .publication
                .iter_mut()
                .flat_map(|member| &mut member.operations)
                .find(|operation| operation.kind == "delta_rebuild")
                .unwrap();
            operation.layouts[0] = usize::MAX;
        },
        |p| {
            let operation = p.context.strata[0]
                .publication
                .iter_mut()
                .flat_map(|member| &mut member.operations)
                .find(|operation| operation.kind == "delta_swap")
                .unwrap();
            operation.layouts.push(0);
        },
        |p| p.context.outputs[2].conversion = syn::parse_quote!(borrowed_cloned_into_iter),
        |p| {
            p.context.relations[1].providers.next =
                syn::parse_quote!(@unrecorded as UnrecordedProvider)
        },
        |p| p.context.relations[1].providers.canonical = Some(usize::MAX),
        |p| p.context.layouts[0].provider = syn::parse_quote!(@unrecorded as UnrecordedProvider),
        |p| p.context.layouts[0].maintenance = syn::parse_quote!(never),
        |p| {
            p.context.delta_layouts[0].provider =
                syn::parse_quote!(@unrecorded as UnrecordedProvider)
        },
        |p| p.context.delta_layouts[0].maintenance = syn::parse_quote!(when_nonempty),
    ];
    for (index, change) in changes.iter().enumerate() {
        let mut target = source.clone();
        change(&mut target);
        assert!(
            round::contract::check(&target).is_err(),
            "publication mutation {index}"
        );
        assert!(
            round::check_rewrite(&source, &target).is_err(),
            "rewrite mutation {index}"
        );
    }
}

#[test]
fn later_direct_delta_remains_a_whole_delta_input() {
    let mut storage = mutual().storage;
    let declarations = &storage.incremental.strata.source.declarations;
    let mut changed = false;
    for read in &mut storage.reads {
        if read.kind == "delta" && read.position > 0 {
            let layout = &storage.delta_layouts[read.index];
            let relation = declarations
                .iter()
                .position(|declaration| declaration.name == layout.relation)
                .unwrap();
            read.kind = syn::parse_quote!(direct);
            read.index = relation;
            read.columns = (0..declarations[relation].arity()).collect();
            changed = true;
        }
    }
    assert!(changed);
    storage.rebind_demands();
    storage::contract::check(&storage).unwrap();
    let target = compile(&storage).unwrap();
    check(&storage, &target).unwrap();
    for read in storage
        .reads
        .iter()
        .filter(|read| read.kind == "direct" && read.position > 0)
    {
        let rule = target
            .context
            .strata
            .iter()
            .flat_map(|stratum| &stratum.steps)
            .find(|rule| rule.variant == read.variant)
            .unwrap();
        let round::cq::BodyItem::Positive { atom } =
            &target.holes[rule.hole].cq.query.body[read.position]
        else {
            panic!("direct delta occurrence must remain positive");
        };
        assert_eq!(
            Some(&atom.relation),
            target.context.relations[read.index].delta.as_ref()
        );
    }
    let replay: round::Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(replay, target);
}

#[test]
fn execution_records_have_authored_lossless_grammar() {
    for mode in [quote!([]), quote!([per_task])] {
        let execution: round::Execution = syn::parse2(quote! {
            hole { 0 }
            occurrence { 0 }
            binding { task_rows }
            strategy { rayon_sharded }
            self_dedup { #mode }
        })
        .unwrap();
        assert_eq!(
            syn::parse2::<round::Execution>(execution.to_token_stream()).unwrap(),
            execution
        );
    }
    let publication: round::Publication = syn::parse_quote! {
        relation { 2 }
        operations { [
            { kind { full_layouts } layouts { [{ 3 } { 1 }] } view { [] } }
            { kind { view_layouts } layouts { [{ 4 }] } view { [5] } }
            { kind { delta_swap } layouts { [] } view { [] } }
            { kind { view_swap } layouts { [] } view { [5] } }
            { kind { delta_rebuild } layouts { [{ 0 }] } view { [] } }
        ] }
    };
    assert_eq!(publication.relation, 2);
    assert_eq!(publication.operations[0].layouts, [3, 1]);
    assert_eq!(publication.operations[1].view, Some(5));
    assert_eq!(publication.operations[2].kind, "delta_swap");
    assert_eq!(
        syn::parse2::<round::Publication>(publication.to_token_stream()).unwrap(),
        publication
    );
    let output: round::Output = syn::parse_quote! {
        relation { 1 }
        conversion { owned_into_iter }
    };
    assert_eq!(
        syn::parse2::<round::Output>(output.to_token_stream()).unwrap(),
        output
    );
    assert!(
        syn::parse2::<round::Publication>(quote! {
            relation { 2 } operations { [{ kind { delta_swap } layouts { [] } extra { 0 } }] }
        })
        .is_err()
    );
    assert!(
        syn::parse2::<round::Output>(quote! {
            relation { 1 } conversion { owned_into_iter unexpected }
        })
        .is_err()
    );
}

#[test]
fn canonical_consumers_have_exact_owners_and_context() {
    let target = compile(&source()).unwrap();
    for (index, relation) in target.context.relations.iter().enumerate() {
        let expected: Vec<_> = target
            .context
            .strata
            .iter()
            .flat_map(|s| s.seeds.iter().chain(&s.steps))
            .filter(|r| r.head == index)
            .map(|r| r.hole)
            .collect();
        assert_eq!(relation.admit, expected);
    }
    for hole in &target.holes {
        assert!(hole.facts.consumer_canonical);
        let packet: cq_stage::Context =
            syn::parse2(hole.pipeline.passes[hole.lower].arguments.clone()).unwrap();
        assert_eq!(packet, hole.facts);
    }
    let changes: &[fn(&mut round::Program)] = &[
        |p| p.context.relations[1].admit.clear(),
        |p| {
            let hole = p.context.relations[1].admit[0];
            p.context.relations[1].admit.push(hole);
        },
        |p| {
            let hole = p.context.relations[1].admit[0];
            p.context.relations[0].admit.push(hole);
        },
        |p| p.context.relations[1].admit[0] = usize::MAX,
        |p| p.holes[0].facts.consumer_canonical = false,
        |p| p.holes[0].cq.declarations[0].value = Some(syn::parse_quote!(= (unproved_rows))),
    ];
    for (index, change) in changes.iter().enumerate() {
        let mut changed = target.clone();
        change(&mut changed);
        for hole in &mut changed.holes {
            hole.pipeline.passes[hole.lower].arguments = hole.facts.to_token_stream();
        }
        assert!(
            round::contract::check(&changed).is_err(),
            "owner/fact mutation {index}"
        );
    }
    let mut changed = target.clone();
    let hole = &mut changed.holes[0];
    hole.pipeline.passes[hole.lower].arguments = quote!();
    assert!(round::contract::check(&changed).is_err());
}

#[test]
fn custom_lower_aliases_require_an_explicit_role() {
    let storage = source();
    let queue = quote!(cq = pipeline { custom::physical, ::mini_linq::passes::translate_pull };);
    assert!(compile_with(&storage, queue.clone()).is_err());
    let target = compile_with(&storage, quote!(#queue lower = 0;)).unwrap();
    assert!(target.holes.iter().all(|hole| hole.lower == 0));
    for arguments in [
        quote!(#queue lower = 7;),
        quote!(#queue lower = 0; lower = 0;),
        quote!(cq = pipeline { lower, lower, ::mini_linq::passes::translate_pull };),
    ] {
        assert!(compile_with(&storage, arguments).is_err());
    }
}

#[test]
fn scan_correspondence_accepts_an_unwrapped_read_and_rejects_wrong_sources() {
    let storage = source();
    let original = compile(&storage).unwrap();
    let component = original
        .context
        .strata
        .iter()
        .position(|s| !s.seeds.is_empty())
        .unwrap();
    let rule = original.context.strata[component].seeds[0].clone();
    let scan = rule.scan.as_ref().unwrap();
    let (name, host) = match scan.source {
        round::InputSource::Layout(index) => {
            let layout = &original.context.layouts[index];
            (layout.name.clone(), layout.host.clone())
        }
        round::InputSource::Delta(index) => {
            let relation = &original.context.relations[index];
            (
                relation.delta.clone().unwrap(),
                relation.delta_host.clone().unwrap(),
            )
        }
        round::InputSource::DeltaLayout(index) => {
            let layout = &original.context.delta_layouts[index];
            (layout.name.clone(), layout.host.clone())
        }
    };
    let mut alternative = original.clone();
    alternative.context.strata[component].seeds[0].scan = None;
    let hole = &mut alternative.holes[rule.hole];
    let round::cq::BodyItem::Positive { atom } = &mut hole.cq.query.body[0] else {
        panic!()
    };
    atom.relation = name.clone();
    let declaration = hole
        .cq
        .declarations
        .iter_mut()
        .find(|d| d.name == scan.binding)
        .unwrap();
    declaration.name = name.clone();
    declaration.value = Some(syn::parse_quote!(= (&#host)));
    hole.rename_host_evidence(&scan.binding, &name);
    check(&storage, &alternative).unwrap();
    let mut invalid = original.clone();
    invalid.context.strata[component].seeds[0]
        .scan
        .as_mut()
        .unwrap()
        .source = round::InputSource::Layout(usize::MAX);
    assert!(check(&storage, &invalid).is_err());
    let mut invalid = original.clone();
    invalid.context.strata[component].seeds[0]
        .scan
        .as_mut()
        .unwrap()
        .source = round::InputSource::Delta(rule.head);
    assert!(check(&storage, &invalid).is_err());
}

/// `R(x,1)` and `R(x,x)` become views of the recursive R; T reads both later.
fn views() -> (storage::Program, round::Program) {
    let source = syn::parse_quote! {
        struct Q;
        relation E(x:i32,y:i32) = (e);
        relation R(x:i32,y:i32);
        relation T(x:i32);
        output R, T;
        R(*x,*y) :- E(x,y);
        R(*x,*z) :- R(x,1), E(x,z);
        R(*x,*z) :- R(x,y), E(y,z);
        T(*y) :- E(x,y), R(x,1);
        T(*x) :- R(x,x);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let strata = cq_datalog_specialize::compile(&strata).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&incremental).unwrap();
    let round = compile(&storage).unwrap();
    (storage, round)
}

#[test]
fn views_are_maintained_exactly_once_inside_their_base_transaction() {
    let (storage, original) = views();
    check(&storage, &original).unwrap();
    let reparsed: round::Program = syn::parse2(original.to_token_stream()).unwrap();
    assert_eq!(reparsed, original);
    let context = &original.context;
    let view_relations: Vec<_> = (0..context.relations.len())
        .filter(|&relation| context.view(relation).is_some())
        .collect();
    assert_eq!(view_relations.len(), 2);
    // The base R's transaction maintains both views; no view is a member,
    // has a transaction of its own, or is waited on by termination.
    let (stratum, publication) = context
        .strata
        .iter()
        .enumerate()
        .find_map(|(s, stratum)| {
            stratum
                .publication
                .iter()
                .position(|p| p.operations.iter().any(|op| op.view.is_some()))
                .map(|p| (s, p))
        })
        .unwrap();
    let transaction = &context.strata[stratum].publication[publication];
    assert_eq!(context.views_of(transaction.relation), view_relations);
    for stratum in &context.strata {
        assert!(view_relations.iter().all(|view| !stratum.members.contains(view)
            && !stratum.termination.contains(view)
            && stratum.publication.iter().all(|p| p.relation != *view)));
    }
    let kinds: Vec<_> = transaction
        .operations
        .iter()
        .map(|op| (op.kind.to_string(), op.view.is_some()))
        .collect();
    let position = |kind: &str| kinds.iter().position(|(k, _)| k == kind).unwrap();
    assert!(position("full_layouts") < position("view_layouts"));
    assert!(position("view_layouts") < position("delta_swap"));
    assert!(position("delta_swap") < position("view_swap"));
    assert_eq!(kinds.iter().filter(|(k, _)| k == "view_swap").count(), 2);
    assert!(kinds.iter().all(|(kind, view)| kind.starts_with("view_") == *view));
    let other = (0..context.strata.len()).find(|&s| s != stratum).unwrap();
    let index_of = |p: &round::Program, kind: &str| {
        p.context.strata[stratum].publication[publication]
            .operations
            .iter()
            .position(|op| op.kind == kind)
            .unwrap()
    };
    let mutations: Vec<Box<dyn Fn(&mut round::Program)>> = vec![
        // A missing view maintenance.
        Box::new(move |p| {
            let index = index_of(p, "view_layouts");
            p.context.strata[stratum].publication[publication].operations.remove(index);
        }),
        Box::new(move |p| {
            let index = index_of(p, "view_swap");
            p.context.strata[stratum].publication[publication].operations.remove(index);
        }),
        // View maintenance outside its base's transaction.
        Box::new(move |p| {
            let index = index_of(p, "view_layouts");
            let op = p.context.strata[stratum].publication[publication].operations.remove(index);
            p.context.strata[other].publication[0].operations.push(op);
        }),
        Box::new(move |p| {
            let index = index_of(p, "view_layouts");
            let op = p.context.strata[stratum].publication[publication].operations[index].clone();
            p.context.strata[other].publication[0].operations.insert(1, op);
        }),
        // A view maintained twice.
        Box::new(move |p| {
            let index = index_of(p, "view_layouts");
            let operations = &mut p.context.strata[stratum].publication[publication].operations;
            operations.insert(index, operations[index].clone());
        }),
        // View maintenance before the base's admitted rows are published.
        Box::new(move |p| {
            let index = index_of(p, "view_layouts");
            let operations = &mut p.context.strata[stratum].publication[publication].operations;
            let op = operations.remove(index);
            operations.insert(0, op);
        }),
        Box::new(move |p| {
            let index = index_of(p, "view_swap");
            let swap = index_of(p, "delta_swap");
            let operations = &mut p.context.strata[stratum].publication[publication].operations;
            let op = operations.remove(index);
            operations.insert(swap, op);
        }),
        // A view operation that does not name its view.
        Box::new(move |p| {
            let index = index_of(p, "view_swap");
            p.context.strata[stratum].publication[publication].operations[index].view = None;
        }),
        // A view publishing on its own or waited on by termination.
        Box::new(move |p| {
            let view = p.context.strata[stratum].publication[publication].operations
                [index_of(p, "view_swap")]
                .view
                .unwrap();
            p.context.strata[stratum].termination.push(view);
        }),
        Box::new(move |p| {
            let view = p.context.strata[stratum].publication[publication].operations
                [index_of(p, "view_swap")]
                .view
                .unwrap();
            p.context.strata[stratum].publication.push(round::Publication {
                relation: view,
                operations: vec![round::PublicationOp {
                    kind: syn::parse_quote!(delta_swap),
                    layouts: Vec::new(),
                    view: None,
                }],
            });
        }),
        // The Round copy of the views differs from Storage's.
        Box::new(|p| {
            p.context.views.pop();
        }),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(round::contract::check(&changed).is_err(), "mutation {index}");
    }
}

/// `F(1)` is a zero-column view of the input F; `M(1,3)` one of the recursive
/// M, read at the delta position of one variant and at full in another.
fn guards() -> (storage::Program, round::Program) {
    let source = syn::parse_quote! {
        struct Q;
        relation F(f:i32) = (f);
        relation E(x:i32,y:i32) = (e);
        relation M(k:i32,x:i32);
        relation R(x:i32);
        output R;
        R(*x) :- F((1_i32)), E(x,_);
        R(*y) :- R(x), E(x,y);
        M((1_i32), *x) :- R(x), E(x,_);
        R(*y) :- M((1_i32), (3_i32)), E(y,_);
        R(*y) :- M((1_i32), (3_i32)), R(x), E(x,y);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let strata = cq_datalog_specialize::compile(&strata).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&incremental).unwrap();
    let round = compile(&storage).unwrap();
    (storage, round)
}

/// The rule holes of `round` with their variants' guards, in stratum order.
fn guarded(round: &round::Program) -> Vec<(bool, usize, Vec<round::HoleGuard>)> {
    round
        .context
        .strata
        .iter()
        .flat_map(|stratum| {
            stratum
                .seeds
                .iter()
                .map(|rule| (false, rule))
                .chain(stratum.steps.iter().map(|rule| (true, rule)))
        })
        .filter(|(_, rule)| !rule.guards.is_empty())
        .map(|(step, rule)| (step, rule.hole, rule.guards.clone()))
        .collect()
}

#[test]
fn zero_column_views_become_hole_guards_with_no_layouts_or_cq_input() {
    let (storage, original) = guards();
    check(&storage, &original).unwrap();
    let reparsed: round::Program = syn::parse2(original.to_token_stream()).unwrap();
    assert_eq!(reparsed, original);
    let context = &original.context;
    let zero: Vec<_> = (0..context.relations.len())
        .filter(|&relation| {
            context.view(relation).is_some() && context.relations[relation].declaration.arity() == 0
        })
        .collect();
    assert_eq!(zero.len(), 2);
    // Storage: no layout of a zero-column view, one guard read per occurrence.
    assert!(
        storage
            .layouts
            .iter()
            .chain(&storage.delta_layouts)
            .all(|layout| storage.incremental.strata.source.view(&layout.relation).is_none_or(
                |view| !view.columns().is_empty()
            ))
    );
    let guard_reads: Vec<_> = storage
        .reads
        .iter()
        .filter_map(|read| storage::guard_read(&read.kind).map(|delta| (read.index, delta)))
        .collect();
    assert!(guard_reads.iter().all(|(relation, _)| zero.contains(relation)));
    // Round: every guard names a zero-column view. `M(1,3)` is the delta in
    // two variants and full in the third, `F(1)` full in its seed.
    let holes = guarded(&original);
    let all: Vec<_> = holes.iter().flat_map(|(_, _, guards)| guards.clone()).collect();
    assert_eq!(all.len(), guard_reads.len());
    assert_eq!(all.len(), 4);
    assert!(all.iter().all(|guard| zero.contains(&guard.relation)));
    assert_eq!(all.iter().filter(|guard| guard.delta).count(), 2);
    assert!(holes.iter().all(|(step, _, guards)| *step || guards.iter().all(|guard| !guard.delta)));
    // No hole's CQ reads or declares a zero-column view.
    let names: Vec<_> = zero
        .iter()
        .map(|&view| context.relations[view].declaration.name.to_string())
        .collect();
    for hole in &original.holes {
        let text = hole.cq.to_token_stream().to_string();
        assert!(names.iter().all(|name| !text.contains(name.as_str())), "{text}");
    }
}

#[test]
fn round_checker_rejects_missing_duplicated_misflagged_and_unremoved_guards() {
    let (storage, original) = guards();
    let holes = guarded(&original);
    fn locate(p: &mut round::Program, hole: usize) -> &mut round::RuleHole {
        p.context
            .strata
            .iter_mut()
            .flat_map(|stratum| stratum.seeds.iter_mut().chain(stratum.steps.iter_mut()))
            .find(|rule| rule.hole == hole)
            .unwrap()
    }
    let (_, delta_hole, _) = holes.iter().find(|(_, _, g)| g.iter().any(|g| g.delta)).unwrap().clone();
    let (_, full_hole, _) = holes.iter().find(|(_, _, g)| g.iter().all(|g| !g.delta)).unwrap().clone();
    let guard_mutations: Vec<(&str, Box<dyn Fn(&mut round::Program)>)> = vec![
        ("missing", Box::new(move |p| locate(p, full_hole).guards.clear())),
        (
            "duplicated",
            Box::new(move |p| {
                let rule = locate(p, full_hole);
                rule.guards.push(rule.guards[0].clone());
            }),
        ),
        ("delta flag set", Box::new(move |p| locate(p, full_hole).guards[0].delta = true)),
        ("delta flag cleared", Box::new(move |p| locate(p, delta_hole).guards[0].delta = false)),
        (
            "other view",
            Box::new(move |p| {
                let rule = locate(p, full_hole);
                rule.guards[0].relation = rule.head;
            }),
        ),
    ];
    for (name, mutate) in &guard_mutations {
        let mut changed = original.clone();
        mutate(&mut changed);
        let error = check(&storage, &changed).expect_err(name).to_string();
        assert!(error.contains("DL-ViewGuard"), "{name}: {error}");
    }
    // The guard's atom kept in the hole's CQ (guard still recorded).
    let mut unremoved = original.clone();
    let view = original.context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps))
        .find(|rule| rule.hole == full_hole)
        .unwrap()
        .guards[0]
        .relation;
    let name = original.context.relations[view].declaration.name.clone();
    unremoved.holes[full_hole]
        .cq
        .query
        .body
        .push(syn::parse_quote!(#name()));
    assert!(check(&storage, &unremoved).is_err());
    // A view occurrence removed without its guard and recorded twice for the same hole.
    let mut swapped = original.clone();
    let rule = locate(&mut swapped, delta_hole);
    rule.guards.insert(0, rule.guards[0].clone());
    assert!(check(&storage, &swapped).is_err());
}

#[test]
fn storage_checker_rejects_guard_reads_that_differ_from_their_occurrence() {
    let (original, _) = guards();
    let index = original
        .reads
        .iter()
        .position(|read| storage::guard_read(&read.kind) == Some(true))
        .unwrap();
    let mutations: Vec<Box<dyn Fn(&mut storage::Program)>> = vec![
        Box::new(move |p| p.reads[index].kind = storage::guard_kind(false)),
        Box::new(move |p| p.reads[index].kind = syn::parse_quote!(direct)),
        Box::new(move |p| p.reads[index].index += 1),
        Box::new(move |p| p.reads[index].columns.push(0)),
        Box::new(|p| {
            let full = p.reads.iter().position(|read| read.kind == "full").unwrap();
            let view = p.reads.iter().find(|read| storage::guard_read(&read.kind).is_some()).unwrap().index;
            let relation = p.incremental.strata.source.declarations[view].name.clone();
            let mut layout = p.layouts[p.reads[full].index].clone();
            layout.relation = relation;
            p.layouts.push(layout);
        }),
    ];
    for (number, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(storage::contract::check(&changed).is_err(), "mutation {number}");
    }
}

/// The recursive rule hoists `y != 3` into `R(x, y) where y != 3` (an IDB
/// base) and `E(x, y) where x != 3`; the seed-only rule keeps `x > 0`.
fn predicate_views() -> (storage::Program, round::Program) {
    let source = syn::parse_quote! {
        struct Q;
        relation E(x:i32,y:i32) = (e);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- E(x,y), where x > 0;
        R(*x,*z) :- R(x,y), R(y,w), E(w,z), where x != 3, where z != 3;
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let strata = cq_datalog_specialize::compile(&strata).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&incremental).unwrap();
    let round = compile(&storage).unwrap();
    (storage, round)
}

#[test]
fn filtered_views_get_view_holes_over_their_base_delta_and_loads_over_its_canonical_layout() {
    let (storage, original) = predicate_views();
    check(&storage, &original).unwrap();
    let reparsed: round::Program = syn::parse2(original.to_token_stream()).unwrap();
    assert_eq!(reparsed, original);
    let context = &original.context;
    let position = |name: &str| {
        context.relations.iter().position(|relation| relation.declaration.name == name).unwrap()
    };
    let (e, r) = (position("E"), position("R"));
    let views: Vec<usize> = context.views.iter().map(|view| position(&view.name.to_string())).collect();
    assert_eq!(views.len(), 2);
    let base = |view: usize| context.view(view).unwrap().1;
    assert_eq!(views.iter().map(|&view| base(view)).collect::<Vec<_>>(), [r, e]);
    // Only the IDB base R is a member: its view has a stratum view hole
    // over R's delta; the EDB view has none.
    let holes: Vec<_> = context.strata.iter().flat_map(|stratum| &stratum.view_holes).collect();
    assert_eq!(holes.len(), 1);
    assert_eq!(holes[0].view, views[0]);
    assert_eq!(holes[0].scan.source, round::InputSource::Delta(r));
    let stratum = context.strata.iter().find(|stratum| !stratum.view_holes.is_empty()).unwrap();
    assert!(stratum.members.contains(&r));
    // Every filtered view has a load over its base's canonical layout.
    assert_eq!(context.view_loads.iter().map(|load| load.view).collect::<Vec<_>>(), views);
    for load in &context.view_loads {
        let canonical = context.relations[base(load.view)].providers.canonical.unwrap();
        assert_eq!(load.scan.source, round::InputSource::Layout(canonical));
    }
    // A view hole scans its binding, filters by the view's predicate and
    // projects the view's columns; it is no rule or key hole and owns no admission.
    for entry in holes.iter().copied().chain(&context.view_loads) {
        let cq = &original.holes[entry.hole].cq;
        let cq_lang_datalog_round::cq::BodyItem::Positive { atom } = &cq.query.body[0] else {
            panic!("view hole scans first")
        };
        assert_eq!(atom.relation, entry.scan.binding);
        assert_eq!(cq.query.body.len(), 2);
        assert_eq!(cq.query.head.args.len(), 2);
        assert_eq!(cq.declarations.len(), 2);
        assert!(original.holes[entry.hole].planning.is_none());
        assert!(context.relations.iter().all(|relation| !relation.admit.contains(&entry.hole)));
        assert!(context.strata.iter().all(|stratum| {
            stratum.keys.iter().all(|key| key.hole != entry.hole)
                && stratum.seeds.iter().chain(&stratum.steps).all(|rule| rule.hole != entry.hole)
        }));
    }
    let hole = holes[0].hole;
    let load = context.view_loads[0].hole;
    let mutations: Vec<Box<dyn Fn(&mut round::Program)>> = vec![
        // A missing view hole or view load.
        Box::new(|p| p.context.strata.iter_mut().for_each(|stratum| stratum.view_holes.clear())),
        Box::new(|p| {
            p.context.view_loads.pop();
        }),
        // A stratum view hole scanning its base's full state, or a load its delta.
        Box::new(move |p| {
            let canonical = p.context.relations[r].providers.canonical.unwrap();
            for stratum in &mut p.context.strata {
                for entry in &mut stratum.view_holes {
                    entry.scan.source = round::InputSource::Layout(canonical);
                }
            }
        }),
        Box::new(move |p| p.context.view_loads[1].scan.source = round::InputSource::Delta(r)),
        // Loads out of view order.
        Box::new(|p| p.context.view_loads.swap(0, 1)),
        // A hole that drops the view's predicate.
        Box::new(move |p| {
            p.holes[hole].cq.query.body.pop();
        }),
        Box::new(move |p| {
            p.holes[load].cq.query.body.pop();
        }),
        // A view hole also claimed by its base's admission.
        Box::new(move |p| p.context.relations[r].admit.push(hole)),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(round::contract::check(&changed).is_err(), "mutation {index}");
    }
}
