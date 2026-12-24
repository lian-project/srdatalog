use crate::{print, storage};
use quote::{ToTokens, quote};

fn program() -> cq_lang_datalog_round::Program {
    program_with_symbols(syn::parse_quote!(i32), quote!())
}

pub(crate) fn program_with_symbols(
    ty: syn::Type,
    symbols: proc_macro2::TokenStream,
) -> cq_lang_datalog_round::Program {
    program_with_orders(ty, symbols, false)
}

fn program_with_orders(
    ty: syn::Type,
    symbols: proc_macro2::TokenStream,
    extra_order: bool,
) -> cq_lang_datalog_round::Program {
    let mut host = cq_datalog_storage::compile(&syn::parse_quote! {
        struct Paths;
        relation Edge(x:#ty,y:#ty) = (edges);
        relation Reach(x:#ty,y:#ty);
        output Reach;
        Reach(*x,*y) :- Edge(x,y);
        Reach(*x,*z) :- Reach(x,y), Edge(y,z);
        strata { component [Reach]; }
        seminaive { scheme seminaive_covering;
            driver DeltaFirst;
            delta Reach = ReachChanges;
            variant 0 seed { Reach(*x,*y) :- Edge(x,y); }
            variant 1 delta 0 { Reach(*x,*z) :- ReachChanges(x,y), Edge(y,z); }
        }
    })
    .unwrap();
    if extra_order {
        let mut extra = host.layouts[host.providers[1].canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].clone();
        extra.columns.reverse();
        host.layouts.push(extra.clone());
        extra.maintenance = syn::parse_quote!(replace_each_run);
        host.delta_layouts.push(extra);
    }
    let device = storage::compile_with(&host, symbols).unwrap();
    let mut pipeline = cq_datalog_fork::default_pipeline();
    let terminal = pipeline.passes.last_mut().unwrap();
    terminal.path = syn::parse_quote!(::cq_gpu_sequence::translate_arena);
    // Printer contract tests splice tokens only; actual stage execution belongs
    // to the CUDA oracle using the fully configured Structures/Sequence queue.
    pipeline.passes.insert(
        pipeline.passes.len() - 1,
        syn::parse_quote!(::cq_gpu_datalog::bind_inputs),
    );
    let binding = pipeline.passes.len() - 2;
    let round = cq_datalog_fork::compile_with(
        &device,
        quote!(
            cq = #pipeline;
            lower = 2;
            terminals = [::cq_gpu_sequence::translate_arena => batch];
        ),
    )
    .unwrap();
    crate::bindings::compile_with(&round, quote!(binding = #binding)).unwrap()
}
#[test]
fn arena_provenance_preserves_the_source_query_for_seeds_and_steps() {
    let p = program();
    let printed = print::compile(&p).unwrap().to_token_stream().to_string();
    for rule in p.context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps)) {
        let label = print::version_label(&p, rule.variant, rule.head);
        let variant = &p.storage.seminaive.variants[rule.variant];
        let source = &p.storage.seminaive.strata.source.rules[variant.rule];
        let origin = format!("rule `{label}`: `{}`", source.to_token_stream());
        assert!(printed.contains(&quote!(#origin).to_string()), "missing {origin}");
    }
}

#[test]
fn union_project_certificate_is_bound_to_the_rule_and_its_head_positions() {
    let mut p = program();
    let inputs = crate::bindings::input_providers(&p).unwrap();
    let s = &p.context.strata[0];
    let r = &s.steps[0];
    let certified = crate::union_project::plans(&p, &inputs);
    assert_eq!(certified.len(), 1, "only the recursive composition is a union");
    let mut plan = certified[&r.hole].clone();
    assert!(plan.witness_second && plan.group_first);
    let terminal = p.holes[r.hole].pipeline.passes.last_mut().unwrap();
    let record: crate::bindings::Terminal = syn::parse2(terminal.arguments.clone()).unwrap();
    assert_eq!(record.union(), Some(&plan));
    let ordinary = record.arena;
    plan.group_first = false;
    terminal.arguments = quote!(#plan #ordinary);
    assert!(crate::bindings::check(&p).is_err(), "transposed head must be rejected");
}

#[test]
fn union_project_rejects_residual_predicates_and_nonendpoint_heads() {
    let mut p = program();
    let inputs = crate::bindings::input_providers(&p).unwrap();
    let r = p.context.strata[0].steps[0].clone();
    let original = p.holes[r.hole].cq.query.clone();
    for bad in [syn::parse_quote!(*y), syn::parse_quote!(*x + 1), syn::parse_quote!(*z)] {
        p.holes[r.hole].cq.query.head.args[0] = bad;
        assert!(crate::union_project::UnionProject::recognize(&p, &r, &inputs).is_none());
    }
    p.holes[r.hole].cq.query = original;
    p.holes[r.hole].cq.query.body.push(syn::parse_quote!(where x != z));
    assert!(crate::union_project::UnionProject::recognize(&p, &r, &inputs).is_none());
}


#[test]
fn shared_join_prefix_marker_cannot_merge_seed_and_step_across_publication() {
    let mut p = program_with_symbols(syn::parse_quote!(u32), quote!());
    for h in &mut p.holes {
        let pass = h.pipeline.passes.last_mut().unwrap();
        let arena = &pass.arguments;
        pass.arguments = quote!(round_shared(0,2); #arena);
    }
    assert!(crate::bindings::check(&p).unwrap_err().to_string().contains("SharedJoinPrefix"));
}

#[test]
fn packed_word_names_are_stable_and_distinguish_column_tuples() {
    let mut names = std::collections::BTreeSet::new();
    // DOOP mixes symbol IDs and integer columns at several arities.
    for text in [
        "()", "(u32,)", "(u32,u32)", "(u32,u32,u32)",
        "(u32,u32,u32,u32)", "(u32,u32,u32,u32,u32)",
        "(i32,)", "(i32,u32)", "(u32,i32)", "(u32,i32,u32)",
        "(u32,u32,i32)",
    ] {
        let tuple: syn::TypeTuple = syn::parse_str(text).unwrap();
        let first = storage::word_type(&tuple.elems).unwrap();
        let reparsed: syn::TypeTuple = syn::parse2(tuple.to_token_stream()).unwrap();
        assert_eq!(first, storage::word_type(&reparsed.elems).unwrap());
        assert!(names.insert(first.to_token_stream().to_string()));
        let types = tuple.elems.iter().collect::<Vec<_>>();
        assert!(names.insert(storage::layout_type(&types).to_token_stream().to_string()));
    }
    let compact: syn::Type = syn::parse_str("types::Symbol<u32>").unwrap();
    let spaced: syn::Type = syn::parse_str("types :: Symbol < u32 >").unwrap();
    assert_eq!(storage::word_type([&compact]).unwrap(), storage::word_type([&spaced]).unwrap());
}

#[test]
fn printer_defines_each_packed_type_once_before_holes() {
    let program = program();
    let printed = print::compile(&program).unwrap();
    let syn::Expr::Block(block) = &printed else { panic!("expected generated block") };
    let mut names = std::collections::BTreeSet::new();
    let mut layout_definitions = 0;
    let mut saw_hole = false;
    for statement in &block.block.stmts {
        match statement {
            syn::Stmt::Item(syn::Item::Type(item)) => {
                assert!(!saw_hole, "aliases must be visible to every hole");
                assert!(names.insert(item.ident.to_string()), "duplicate alias");
                if item.ident.to_string().starts_with("__cq_gpu_layout_type_") {
                    assert!(item.ty.to_token_stream().to_string().contains("RadixLayout"));
                    layout_definitions += 1;
                }
            }
            syn::Stmt::Item(syn::Item::Fn(_)) => saw_hole = true,
            _ => {}
        }
    }
    let device = program.storage.device.as_ref().unwrap();
    for word in device.relations.iter().map(|record| &record.word).chain(
        device.layouts.iter().chain(&device.delta_layouts).chain(&device.negations)
            .map(|record| &record.word),
    ) {
        assert!(names.contains(&word.to_token_stream().to_string()));
    }
    assert!(saw_hole);
    let text = printed.to_token_stream().to_string();
    let words = names.iter().filter(|name| name.starts_with("__cq_gpu_word_")).count();
    assert_eq!(text.matches("WordWidth").count(), words);
    assert_eq!(layout_definitions, names.len() - words);
}

#[test]
fn printer_rejects_undefined_word_aliases_in_records_and_holes() {
    let mut changed = program();
    changed.storage.device.as_mut().unwrap().relations[0].word =
        syn::parse_quote!(__cq_gpu_word_undefined);
    assert!(print::compile(&changed).unwrap_err().to_string().contains("undefined GPU packed-type alias"));

    let mut changed = program();
    changed.holes[0].pipeline.passes[0].arguments = quote!((__cq_gpu_word_undefined));
    assert!(print::compile(&changed).unwrap_err().to_string().contains("undefined GPU packed-type alias"));

    let mut changed = program();
    changed.holes[0].pipeline.passes[0].arguments = quote!((__cq_gpu_layout_type_undefined));
    assert!(print::compile(&changed).unwrap_err().to_string().contains("undefined GPU packed-type alias"));
}

#[test]
fn physical_full_states_keep_logical_hosts_without_duplicate_backing_locals() {
    let program = program();
    let states = storage::FullStates::build(&program.storage).unwrap();
    let printed = print::compile(&program).unwrap().to_token_stream().to_string();
    let mut aliases = 0;
    for (index, layout) in program.context.layouts.iter().enumerate() {
        let owner = states.owner(index);
        let state = format!("__cq_gpu_layout_{index}");
        if owner == index {
            assert!(printed.contains(&format!("mut {state} ,")));
        } else {
            aliases += 1;
            assert!(!printed.split_whitespace().any(|token| token == state));
            let source = &program.context.layouts[owner].host;
            let host = &layout.host;
            assert!(printed.contains(&quote!(#host = #source.clone()).to_string()));
        }
    }
    assert!(aliases > 0, "fixture must exercise physical full-state sharing");
}

#[test]
fn device_round_preserves_delta_driver_and_source_permutation_facts() {
    let round = program();
    assert_eq!(
        round.storage.seminaive.driver,
        cq_lang_datalog_round::seminaive::DriverPolicy::DeltaFirst,
    );
    for stratum in &round.context.strata {
        for rule in stratum.seeds.iter().chain(&stratum.steps) {
            let variant = &round.storage.seminaive.variants[rule.variant];
            let hole = &round.holes[rule.hole];
            let facts = hole.planning.as_ref().unwrap();
            assert_eq!(facts.driver, round.storage.seminaive.driver);
            assert_eq!(facts.delta, variant.delta);
            assert_eq!(facts.permutation, variant.order);
            assert_eq!(facts.shared_demand, None);
        }
    }
    let parsed: cq_lang_datalog_round::Program = syn::parse2(round.to_token_stream()).unwrap();
    assert_eq!(parsed, round);
}

#[test]
fn device_input_packets_record_shared_construction_and_reject_unrequested_statistics() {
    struct Packet {
        providers: cq_lang_structures::Providers,
        inputs: Vec<(syn::Ident, cq_lang_structures::Provider)>,
    }
    impl syn::parse::Parse for Packet {
        fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
            let providers = input.parse()?;
            let mut inputs = Vec::new();
            while !input.is_empty() {
                let name = input.parse()?;
                input.parse::<syn::Token![=>]>()?;
                let provider = input.parse()?;
                input.parse::<syn::Token![;]>()?;
                inputs.push((name, provider));
            }
            Ok(Self { providers, inputs })
        }
    }
    let program = program();
    let mut checked = 0;
    for (index, hole) in program.holes.iter().enumerate() {
        let owner = hole.binding.unwrap();
        let mut packet: Packet =
            syn::parse2(hole.pipeline.passes[owner].arguments.clone()).unwrap();
        for (_, provider) in &packet.inputs {
            let declared = packet.providers.get(&provider.token).unwrap().instance();
            assert_eq!(provider.construction, declared.construction);
            assert_eq!(provider.construction, cq_lang_structures::stats::Construction::Ordinary);
            assert_eq!(
                syn::parse2::<cq_lang_structures::Provider>(quote!(#provider)).unwrap(),
                *provider,
            );
            checked += 1;
        }
        if let Some((_, provider)) = packet.inputs.first_mut() {
            provider.construction = cq_lang_structures::stats::Construction::Statistics(
                cq_lang_structures::stats::BuildDemand { rows: true, max_group: false },
            );
            let declarations = &packet.providers;
            let entries = packet.inputs.iter().map(|(name, provider)| quote!(#name => #provider;));
            let mut forged = program.clone();
            forged.holes[index].pipeline.passes[owner].arguments = quote!(#declarations #(#entries)*);
            assert!(crate::bindings::check(&forged).is_err());
        }
    }
    assert!(checked > 0);
}

#[test]
fn negative_device_bindings_preserve_fork_declarations() {
    let host = cq_datalog_storage::compile(&syn::parse_quote! {
        struct Negative;
        relation Edge(x:i16,y:i16) = (edges);
        relation Blocked(x:i16) = (blocked);
        relation Result(x:i16,y:i16);
        output Result;
        Result(*x,*y) :- Edge(x,y), !Blocked(x);
        strata { component [Result]; }
        seminaive { scheme seminaive_covering;
            delta Result = ResultChanges;
            variant 0 seed { Result(*x,*y) :- Edge(x,y), !Blocked(x); }
        }
    })
    .unwrap();
    let mut device = storage::compile(&host).unwrap();
    let records = device.device.as_mut().unwrap();
    for record in records.layouts.iter_mut()
        .chain(&mut records.delta_layouts).chain(&mut records.negations)
    {
        let word = &record.word;
        record.active_bits = syn::parse_quote!(<#word as ::gpu_relational_runtime::Word>::BITS);
        let state = &record.state;
        let active_bits = &record.active_bits;
        let (ratio, radix_bits, merge_tile_rows, block_threads) = (
            record.ratio, record.radix_bits, record.merge_tile_rows, record.block_threads,
        );
        record.state_init = syn::parse_quote!(<#state>::new_set(
            __cq_gpu_pool.clone(),
            ::gpu_relational_runtime::RadixDirectoryRunParams {
                ratio: #ratio, radix_bits: #radix_bits,
                merge_tile_rows: #merge_tile_rows, block_threads: #block_threads
            }, #active_bits
        )?);
    }
    storage::check(&host, &device).unwrap();
    let mut pipeline = cq_datalog_fork::default_pipeline();
    pipeline.passes.last_mut().unwrap().path =
        syn::parse_quote!(::cq_gpu_sequence::translate_arena);
    pipeline.passes.insert(
        pipeline.passes.len() - 1,
        syn::parse_quote!(::cq_gpu_datalog::bind_inputs),
    );
    let binding = pipeline.passes.len() - 2;
    let round = cq_datalog_fork::compile_with(
        &device,
        quote!(
            cq = #pipeline;
            lower = 2;
            terminals = [::cq_gpu_sequence::translate_arena => batch];
        ),
    )
    .unwrap();
    let bound = crate::bindings::compile_with(&round, quote!(binding = #binding, head_cursor)).unwrap();
    cq_lang_datalog_round::check_storage(&device, &bound).unwrap();
    for (before, after) in round.holes.iter().zip(&bound.holes) {
        assert_eq!(before.cq.declarations, after.cq.declarations);
    }
    let key = &bound.context.strata[0].keys[0];
    assert!(!crate::bindings::head_argument(&bound.holes[key.hole]));
    let mut bad_key = bound.clone();
    bad_key.holes[key.hole].pipeline.passes.last_mut().unwrap().arguments =
        quote!(head; &mut *__cq_gpu_arena);
    assert!(crate::bindings::check(&bad_key).is_err());
    assert_eq!(key.provider.token, storage::RADIX_RELATION);
    let consumer = &bound.holes[bound.context.strata[0].seeds[0].hole];
    let declaration = consumer
        .cq
        .declarations
        .iter()
        .find(|declaration| declaration.name == key.name)
        .unwrap();
    assert!(
        declaration.hosts.is_empty(),
        "device inputs do not declare CPU host reads"
    );
    let syn::Expr::Block(printed) = print::compile(&bound).unwrap() else { panic!("expected generated block") };
    let key_function = quote::format_ident!("__cq_gpu_hole_{}", key.hole);
    assert!(printed.block.stmts.iter().any(|stmt| matches!(stmt, syn::Stmt::Item(syn::Item::Fn(f))
        if f.sig.ident == key_function && f.sig.output == syn::parse_quote!(-> ::gpu_relational_runtime::CandidateBatch))),
        "immediate key-set consumers cannot park at a later rule cut");
    let records = bound.storage.device.as_ref().unwrap();
    for record in records.layouts.iter()
        .chain(&records.delta_layouts).chain(&records.negations)
    {
        let word = &record.word;
        let expected: syn::Expr =
            syn::parse_quote!(<#word as ::gpu_relational_runtime::Word>::BITS);
        assert_eq!(record.active_bits, expected);
    }

    // The correspondence checker must still reject a fabricated host capability.
    let mut forged = bound.clone();
    let consumer = &mut forged.holes[bound.context.strata[0].seeds[0].hole];
    let declaration = consumer
        .cq
        .declarations
        .iter_mut()
        .find(|declaration| declaration.name == key.name)
        .unwrap();
    let column = &declaration.columns[0].name;
    declaration
        .hosts
        .push(syn::parse_quote!(host [#column] reads [membership]));
    assert!(cq_lang_datalog_round::check_storage(&device, &forged).is_err());
}

#[test]
fn tc_emits_resident_waves_admission_and_publication() {
    let program = program();
    let source = print::compile(&program)
        .unwrap()
        .to_token_stream()
        .to_string();
    assert!(source.contains("append_sorted"));
    assert!(source.contains("RadixLayout"));
    assert!(source.contains("RadixDirectoryRun"));
    assert!(source.contains("RadixDirectoryRunParams"));
    assert!(source.contains("radix_bits"));
    assert!(source.contains("with_sorted"));
    assert!(source.contains(". republish (&"));
    assert!(source.contains("while"));
    assert!(source.contains("translate_arena"));
    assert_eq!(source.matches("Rows :: rows").count(), 1);
    // The parked lease retains its hole; validation never guesses a hint.
    for hole in 0..program.holes.len() {
        assert_eq!(
            source.matches(&quote!(.hole(#hole)).to_string()).count(), 1,
            "each hole must retain its own previous-capacity reservation"
        );
    }
    assert!(!source.contains("synchronize"));
    assert_eq!(
        source.matches("release_at_stratum_boundary").count(),
        program.context.strata.len()
    );
    assert_eq!(
        source.matches("release_cached_scratch").count(),
        program.context.strata.len()
    );
    // Unused pool storage is trimmed between strata, not after the last one.
    assert_eq!(
        source.matches("release_unused").count(),
        program.context.strata.len() - 1
    );
    assert!(source.contains("std :: mem :: drop"));
}

#[test]
fn rejects_host_observers_and_timing() {
    let mut observed = program();
    observed.storage.seminaive.strata.source.observer = Some(syn::parse_quote!(observer));
    observed.context.observer = Some(syn::parse_quote!(observer));
    assert!(
        print::compile(&observed)
            .unwrap_err()
            .to_string()
            .contains("observer")
    );
    let mut timed = program();
    timed.policy.timing = syn::parse_quote!(phases);
    assert!(
        print::compile(&timed)
            .unwrap_err()
            .to_string()
            .contains("timing")
    );
}

#[test]
fn rejects_hole_chunking_policy() {
    let mut program = program();
    program.schedule = program.schedule.clone().with_policy(
        0,
        cq_lang_datalog_round::schedule::HolePolicy {
            phase: syn::parse_quote!(step),
            index: 0,
            grain: Some(64),
            inline_below: None,
        },
    );
    assert!(
        print::compile(&program)
            .unwrap_err()
            .to_string()
            .contains("grain")
    );
}

#[test]
fn key_sets_and_layouts_print_recorded_device_records() {
    let program = program();
    let device = program.storage.device.as_ref().unwrap();
    let source = print::compile(&program)
        .unwrap()
        .to_token_stream()
        .to_string();
    for record in device.layouts.iter().chain(&device.delta_layouts) {
        assert!(source.contains(&record.state_init.to_token_stream().to_string()));
        assert!(source.contains(&record.init.to_token_stream().to_string()));
    }
    for record in &device.relations {
        assert!(source.contains(&record.packing.to_token_stream().to_string()));
    }
    for relation in &program.context.relations {
        if let Some(delta) = &relation.delta_host {
            assert!(source.contains(&quote!(#delta = ).to_string()));
        }
    }
}

#[test]
fn admitted_orders_are_printed_once_per_publication_and_reused() {
    let program = program_with_orders(syn::parse_quote!(i32), quote!(), true);
    let device = program.storage.device.as_ref().unwrap();
    let source = print::compile(&program).unwrap().to_token_stream().to_string();
    assert!(source.contains("new_set"));
    for (relation, record) in device.relations.iter().enumerate() {
        let sites = source.matches(&format!("let __cq_gpu_admitted_{relation}_0 =")).count();
        for order in 1..record.admitted_orders.len() {
            assert_eq!(
                source.matches(&format!("let __cq_gpu_admitted_{relation}_{order} =")).count(),
                sites,
                "an admitted order is constructed once, not once per consumer",
            );
        }
    }
    assert!(source.contains("trace_work"));
}

#[test]
fn printer_rejects_tampered_device_facts() {
    let source = program();
    let changes: &[fn(&mut cq_lang_datalog_storage::DeviceStorage)] = &[
        |device| device.layouts[0].ratio += 1,
        |device| device.layouts[0].offset = syn::parse_quote!(u32),
        |device| device.layouts[0].construction = syn::parse_quote!(occurrences),
        |device| device.layouts[0].read = syn::parse_quote!(item_range),
        |device| device.layouts[0].radix_bits = 33,
        |device| device.layouts[0].radix_bits = 1,
        |device| device.layouts[0].merge_tile_rows = 0,
        |device| device.layouts[0].block_threads = 512,
        |device| device.layouts[0].permutation_threads = 128,
        |device| device.layouts[0].active_bits = syn::parse_quote!(1u32),
        |device| device.layouts[0].offset_layout = syn::parse_quote!(materialized),
        |device| device.layouts[0].item_sources = syn::parse_quote!(allocated),
        |device| device.layouts[0].admitted_order = None,
        |device| device.relations[0].admitted_orders[0].certificate = syn::parse_quote!(unchecked),
        |device| device.relations[0].output_permutation.clear(),
        |device| device.layouts[0].input.columns[0].storage = syn::parse_quote!(f32),
        |device| device.layouts[0].token = syn::parse_quote!(unknown),
    ];
    for change in changes {
        let mut target = source.clone();
        change(target.storage.device.as_mut().unwrap());
        assert!(print::compile(&target).is_err());
    }
}

#[test]
fn rejects_missing_input_binding_stage() {
    let mut program = program();
    for hole in &mut program.holes {
        hole.binding = None;
    }
    assert!(
        print::compile(&program)
            .unwrap_err()
            .to_string()
            .contains("binding invocation owner")
    );
}

#[test]
fn checked_invocations_survive_roundtrip_and_aliasing() {
    let mut program = program();
    for hole in &mut program.holes {
        let binding = hole.binding.unwrap();
        hole.pipeline.passes[binding].path = syn::parse_quote!(::consumer::resident_inputs);
    }
    let roundtrip = syn::parse2::<cq_lang_datalog_round::Program>(quote!(#program)).unwrap();
    assert_eq!(roundtrip, program);
    assert!(print::compile(&roundtrip).is_ok());
    let binding = program.holes[0].binding.unwrap();
    program.holes[0].pipeline.passes[binding].arguments = quote!();
    assert!(
        print::compile(&program)
            .unwrap_err()
            .to_string()
            .contains("declared inputs")
    );
}

#[test]
fn rejects_unrecorded_batch_arena_arguments() {
    let mut program = program();
    program.holes[0]
        .pipeline
        .passes
        .last_mut()
        .unwrap()
        .arguments = quote!();
    assert!(
        print::compile(&program)
            .unwrap_err()
            .to_string()
            .contains("arena argument")
    );
}

#[test]
fn device_bindings_preserve_scan_and_keyed_readers() {
    let (physical, source) = syn::parse::Parser::parse2(|input: syn::parse::ParseStream<'_>| {
        let physical = input.parse()?;
        let structures = cq_lang_structures::Program::parse(input, &physical)?;
        Ok((physical, structures))
    }, quote! {
        physical {
            relation Delta(x:i32,y:i32) = (&delta);
            relation Edge(y:i32,z:i32) = (&edge);
            consumer canonical;
            d = pipe rename Delta {x -> x,y -> y};
            e = pipe rename Edge {y -> y,z -> z};
            joined = pipe probe first [y] d,e;
            result = pipe project joined keep {x,z};
            return result as answer(x,z);
        }
        structures { providers { host_scan = ::core::iter::Map<_, _> { reads [], build typed }; hash_index = ::cq_storage::HashIndex<'_, _, _> { reads [exact, membership], supports [keys], build typed, join_filter, statistics_build [rows, max_group], statistics [ rows: rows occurrences exact hash_finalize stat_rows host optional build single, keys: keys distinct_keys exact hash_finalize stat_keys host optional build single, max_group: max_group max_bucket_occurrences exact hash_finalize stat_max_group host optional build single ] }; }
            d host scan = @host_scan as ::core::iter::Map<_,_> [];
            e host scan = @host_scan as ::core::iter::Map<_,_> [];
            e host result(joined) = @hash_index as ::cq_storage::HashIndex<'_,_,_> [y];
        }
    }).unwrap();
    let declaration = cq_gpu_sequence_core::providers::declaration("radix_relation");
    assert_eq!(
        declaration.facts.abi,
        Some(cq_lang_structures::provider::NativeAbi::RadixRelation)
    );
    let scalar = syn::parse_quote!(i32);
    let word = storage::word_type([&scalar, &scalar]).unwrap();
    let layout = storage::layout_type(&[&scalar, &scalar]);
    let target = crate::bind_inputs(
        &physical,
        &source,
        quote! {
            providers { #declaration }
            Delta => @radix_relation input { keys 2; columns [i32 => i32, i32 => i32] } radix { word #word; offset u64; ratio 4; radix_bits 0; merge_tile 32 } as #layout ;
            Edge => @radix_relation input { keys 2; columns [i32 => i32, i32 => i32] } radix { word #word; offset u64; ratio 4; radix_bits 0; merge_tile 32 } as #layout ;
        },
    )
    .unwrap();
    assert_eq!(target.structures.entries.len(), 3);
    for (before, after) in source
        .structures
        .entries
        .iter()
        .zip(&target.structures.entries)
    {
        let cq_lang_structures::Structure::Host { reader: before, .. } = &before.structure else {
            panic!()
        };
        let cq_lang_structures::Structure::Host { reader: after, .. } = &after.structure else {
            panic!()
        };
        assert_eq!(before, after);
    }
    let mut opaque = target.clone();
    for entry in &mut opaque.structures.entries {
        if let cq_lang_structures::Structure::Host { keyed, .. } = &mut entry.structure {
            let input = keyed.provider.input.as_ref().unwrap();
            assert_eq!(input.key_count, 2);
            assert_eq!(input.columns.len(), 2);
            keyed.provider.ty = syn::parse_quote!(OpaqueLayoutAlias);
        }
    }
    cq_lang_structures::contract::check(&physical, &opaque).unwrap();
    cq_gpu_sequence_core::runs::bind(&physical, &opaque).unwrap();
}

#[test]
fn symbols_cross_only_host_boundaries_and_keep_logical_types() {
    let program = program_with_symbols(
        syn::parse_quote!(String),
        quote!(symbols(String => TextCodec)),
    );
    let source = print::compile(&program)
        .unwrap()
        .to_token_stream()
        .to_string();
    let symbol = quote!(::gpu_relational_runtime::Symbol<String, TextCodec>);
    let encode = quote!(<(#symbol, #symbol,) as ::gpu_relational_runtime::ScalarTuple>::pack_row);
    assert_eq!(source.matches(&encode.to_string()).count(), 1);
    assert_eq!(source.matches(":: decode").count(), 2);
    assert!(source.contains("Symbol < String , TextCodec >"));
    assert!(source.contains("as :: gpu_relational_runtime :: Scalar > :: COLUMN"));
    assert!(!source.contains("as String"));
    for relation in &program.context.relations {
        assert!(
            relation
                .declaration
                .columns
                .iter()
                .all(|column| column.ty == syn::parse_quote!(String))
        );
    }
}

#[test]
fn gpu_admission_is_recorded_at_admit_and_rejects_in_plan_advice() {
    let fork = |known: proc_macro2::TokenStream| {
        let host = cq_datalog_storage::compile(&syn::parse_quote! {
            struct Flags;
            relation Edge(x:i32,y:i32) = (edges);
            relation Flag(x:i32);
            output Flag;
            // `x` binds before the last read: in_plan on the CPU route.
            Flag(*x) :- Edge(x,y), Edge(y,x);
            strata { component [Flag]; }
            seminaive { scheme seminaive_covering;
                delta Flag = FlagChanges;
                variant 0 seed #known { Flag(*x) :- Edge(x,y), Edge(y,x); }
            }
        })
        .unwrap();
        let device = storage::compile_with(&host, quote!()).unwrap();
        cq_datalog_fork::compile(&device)
    };
    let round = fork(quote!()).unwrap();
    let rule = &round.context.strata[0].seeds[0];
    assert_eq!(rule.known, cq_lang_datalog_round::Admission::Admit);
    let error = fork(quote!(known(at(level 1)))).unwrap_err().to_string();
    assert!(error.contains("GPU Datalog admission is at admit only (ADM-InPlan GPU follow-up)"));
    // A forged in-plan record is rejected (by DL-AdmitOnce before printing).
    let mut forged = program();
    forged.context.strata[0].steps[0].known = cq_lang_datalog_round::Admission::InPlan;
    assert!(print::compile(&forged).is_err());
}

// Two heads publish together by default. The second seed for A also lets us
// split its writes with B's publication or make one A producer non-replayable.
fn multihead_round(second_a: syn::Expr) -> (cq_lang_datalog_round::Program, usize) {
    let host = cq_datalog_storage::compile(&syn::parse_quote! {
        struct Pair;
        relation E(x:i32,y:i32) = (edges);
        relation A(x:i32);
        relation B(x:i32);
        output A, B;
        FirstA: A(*x) :- E(x,y);
        B(*x) :- E(x,y);
        A(#second_a) :- E(x,y);
        A(*x) :- B(x);
        B(*x) :- A(x);
        strata { component [A,B]; }
        seminaive { scheme seminaive_covering;
            delta A = RecentA;
            delta B = RecentB;
            variant 0 seed { A(*x) :- E(x,y); }
            variant 1 seed { B(*x) :- E(x,y); }
            variant 2 seed { A(#second_a) :- E(x,y); }
            variant 3 delta 0 { A(*x) :- RecentB(x); }
            variant 4 delta 0 { B(*x) :- RecentA(x); }
        }
    }).unwrap();
    let device = storage::compile(&host).unwrap();
    let mut pipeline = cq_datalog_fork::default_pipeline();
    pipeline.passes.last_mut().unwrap().path = syn::parse_quote!(::consumer::output);
    let binding = pipeline.passes.len() - 1;
    pipeline.passes.insert(binding, syn::parse_quote!(::consumer::inputs));
    let round = cq_datalog_fork::compile_with(&device, quote! {
        cq = #pipeline; lower = 2; terminals = [::consumer::output => batch];
    }).unwrap();
    (round, binding)
}

#[test]
fn bounded_set_replay_accepts_relational_guards_but_not_captures() {
    let (plan, _) = multihead_round(syn::parse_quote!(*y));
    let mut cq = plan.holes[plan.context.strata[0].seeds[0].hole].cq.clone();
    cq.query = syn::parse_quote!(Out(a,c,p) :- R(a,b,p), S(b,c,p), where a != c;);
    assert!(!crate::bindings::head_replay_safe(&cq)); // preserve grouped-head eligibility
    assert!(crate::bindings::replay_safe(&cq));
    assert!(crate::bindings::set_replay_safe(&cq));
    cq.query = syn::parse_quote!(Out(a,c,p) :- R(a,b,p), S(b,c,p), where a != captured;);
    assert!(!crate::bindings::set_replay_safe(&cq));
    cq.query = syn::parse_quote!(Out(side_effect(a),c,p) :- R(a,b,p), S(b,c,p), where a != c;);
    assert!(!crate::bindings::set_replay_safe(&cq));
}

/// GPU-ReplayProof: staged places, primitive methods and the codec are
/// replayable; a lookup only as a relational key; opaque Rust never.
#[test]
fn private_replay_proof_follows_staged_scalars_and_relational_lookups() {
    use crate::bindings::{head_replay_safe, replay_safe};
    let (plan, _) = multihead_round(syn::parse_quote!(*y));
    let mut cq = plan.holes[plan.context.strata[0].seeds[0].hole].cq.clone();
    let accepted: [cq_lang_datalog_round::cq::Query; 9] = [
        // Closed places are staged once before the first stratum.
        syn::parse_quote!(Out(*a, consts.s_NONE) :- R(a, consts.s_LOAD, p), where a != consts.s_NONE;),
        // Codec decode and intern on a staged handle, in filters, lets and the head.
        syn::parse_quote!(Out(*a, words.intern_u(words.dec_u(*b).wrapping_add(4u64))) :- R(a, b, p),
            if words.dec_u(*a) < words.dec_u(*b);),
        syn::parse_quote!(Out(*a, *n) :- R(a, b, p), let n: u32 = words.intern_u(words.dec_u(*b)), S(n, c, p);),
        // A lookup is a relational key of a positive or negated atom.
        syn::parse_quote!(Out(*a, *c) :- R(a, b, p), let k: u32 = words.lookup_u(8u64.wrapping_mul(words.dec_u(*b))), S(a, c, k);),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), !S(a, b, words.lookup_u(words.dec_u(*p)));),
        syn::parse_quote!(Out(*a, (1u32)) :- R(a, b, p), where b > 0u32, if (*a).max(*b) != 7u32;),
        syn::parse_quote!(Out(*a, ((*b) as u32)) :- R(a, b, _), let c: u64 = (*b as u64).saturating_sub(1u64), if c > 0u64;),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), S(b, c, p), where a != c;),
        // A lookup binder joined by a positive snapshot atom is pinned.
        syn::parse_quote!(Out(*k, words.dec_u(*k)) :- R(a, b, p), let k: u32 = words.lookup_u(words.dec_u(*b)), S(k, c, p);),
    ];
    for query in accepted {
        cq.query = query;
        assert!(replay_safe(&cq), "{}", quote::ToTokens::to_token_stream(&cq.query));
    }
    // Grouped heads keep their original syntactic eligibility.
    cq.query = syn::parse_quote!(Out(*a, consts.s_NONE) :- R(a, b, p););
    assert!(!head_replay_safe(&cq));
    let rejected: [cq_lang_datalog_round::cq::Query; 8] = [
        // A lookup result is published, compared, decoded or computed with.
        syn::parse_quote!(Out(*a, words.lookup_u(words.dec_u(*b))) :- R(a, b, p);),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), let k: u32 = words.lookup_u(words.dec_u(*b)), if k != 0u32;),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), let k: u32 = words.lookup_u(words.dec_u(*b)), where k != a;),
        syn::parse_quote!(Out(*a, words.dec_u(*k)) :- R(a, b, p), let k: u32 = words.lookup_u(words.dec_u(*b)), !S(a, b, k);),
        // Opaque calls, unresolved methods and codec calls on a row value.
        syn::parse_quote!(Out(side_effect(*a), *b) :- R(a, b, p);),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), if (*a).count_ones() != 0u32;),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), if a.dec_u(*b) != 0u64;),
        syn::parse_quote!(Out(*a, *b) :- R(a, b, p), if words.dec_u::<u32>(*b) != 0u64;),
    ];
    for query in rejected {
        cq.query = query;
        assert!(!replay_safe(&cq), "{}", quote::ToTokens::to_token_stream(&cq.query));
    }
}

fn printed(program: cq_lang_datalog_round::seminaive::Program) -> String {
    printed_with(program, quote!(), quote!())
}

/// Print with device storage `advice` and extra `bind_round` arguments.
fn printed_with(
    program: cq_lang_datalog_round::seminaive::Program, advice: proc_macro2::TokenStream, bind: proc_macro2::TokenStream,
) -> String {
    let host = cq_datalog_storage::compile(&program).unwrap();
    let device = storage::compile_with(&host, advice).unwrap();
    let mut pipeline = cq_datalog_fork::default_pipeline();
    pipeline.passes.last_mut().unwrap().path = syn::parse_quote!(::consumer::output);
    let binding = pipeline.passes.len() - 1;
    pipeline.passes.insert(binding, syn::parse_quote!(::consumer::inputs));
    let round = cq_datalog_fork::compile_with(&device, quote! {
        cq = #pipeline; lower = 2; terminals = [::consumer::output => batch];
    }).unwrap();
    let bound = crate::bindings::compile_with(&round, quote!(binding = #binding #bind)).unwrap();
    print::compile_with(&bound, &print::HoleHooks::default()).unwrap().to_token_stream().to_string()
}

/// GPU-WriterLanes: only grouped-head and syntactically replay-safe writers
/// fork a head's lane. A ReplayProof-only writer joins the cut only as a
/// recursive step, and not on a head whose lane holds only private writers.
#[test]
fn replay_proof_writers_join_the_cut_without_adding_lane_members() {
    let source = printed(syn::parse_quote! {
        struct Lanes;
        relation E(x:i32,y:i32) = (edges);
        relation A(x:i32,y:i32);
        relation B(x:i32,y:i32);
        output A, B;
        A(*x,*y) :- E(x,y);
        B(*x,*y) :- E(x,y), where x != y;
        A(*x,*z) :- A(x,y), E(y,z);
        A(*x,*z) :- A(x,y), E(y,z), where x != z;
        B(*x,*z) :- B(x,y), E(y,z), where x != z;
        strata { component [A,B]; }
        seminaive { scheme seminaive_covering;
            delta A = RecentA;
            delta B = RecentB;
            variant 0 seed { A(*x,*y) :- E(x,y); }
            variant 1 seed { B(*x,*y) :- E(x,y), where x != y; }
            variant 2 delta 0 { A(*x,*z) :- RecentA(x,y), E(y,z); }
            variant 3 delta 0 { A(*x,*z) :- RecentA(x,y), E(y,z), where x != z; }
            variant 4 delta 0 { B(*x,*z) :- RecentB(x,y), E(y,z), where x != z; }
        }
    });
    // A's pure writers lane A; B (constraint writers only) gets no lane.
    assert!(source.contains(&quote!(::gpu_relational_runtime::Lanes::new(&__cq_gpu_pool, 1usize)).to_string()), "{source}");
    // A's seed and both steps and B's step are private; B's constraint seed
    // (one call, no count) is not. A's constraint step joins the cut on A's
    // owner arena: it neither moves onto the lane nor leaves the cut.
    assert_eq!(source.matches(&quote!(private; &mut *__cq_gpu_arena).to_string()).count(), 4, "{source}");
    assert_eq!(source.matches(&quote!(__cq_gpu_arena_owner_1.begin_private).to_string()).count(), 1, "{source}");
    assert_eq!(source.matches(&quote!(__cq_gpu_arena_owner_1.finish_private).to_string()).count(), 1, "{source}");
}

/// Every estimate in `source`, as the reads that can grow in each part: `n` for
/// an input's rows, `0` beside the rows of a delta that joins other inputs.
fn estimates(source: &str) -> Vec<String> {
    let mut found: Vec<_> = source.match_indices(":: first_launch :: rows (& [").map(|(at, call)| {
        let mut depth = 0i32;
        let body = &source[at + call.len()..];
        let end = body.find(|c| { depth += i32::from(c == '[') - i32::from(c == ']'); depth < 0 }).unwrap();
        body[..end].split("[..]").filter_map(|part| part.split_once("& [")).map(|(_, part)| {
            part.trim().trim_end_matches(']').split(',')
                .map(|rows| if rows.contains(". len ()") { "n" } else { rows.trim().trim_end_matches("usize") })
                .collect::<Vec<_>>().join("+")
        }).collect::<Vec<_>>().join(" * ")
    }).collect();
    found.sort();
    found
}

/// `first_launch { inputs }`: a writer without a count gets room from the reads
/// that can add rows. Parts that share no variable multiply. A computed value
/// joins the parts it links, an equality its two sides; a value that is only
/// returned, a negated atom or a constant joins nothing. A step's part grows
/// from its delta.
#[test]
fn first_launches_are_sized_by_the_reads_that_can_grow() {
    let source = printed(syn::parse_quote! {
        struct Room;
        relation E(x:i32,y:i32) = (edges);
        relation G(x:i32,y:i32) = (graphs);
        relation N(x:i32) = (nodes);
        relation Copy(x:i32);
        relation Join(x:i32,z:i32);
        relation Product(x:i32,g:i32);
        relation Linked(x:i32,g:i32);
        relation Path(x:i32,y:i32);
        relation Far(x:i32,g:i32);
        relation Sum(x:i32,g:i32,s:i32);
        relation Same(x:i32,g:i32);
        output Copy, Join, Product, Linked, Path, Far, Sum, Same;
        Copy(*x) :- N(x);
        Join(*x,*z) :- E(x,y), G(y,z);
        Product(*x,*g) :- N(x), G(g,7), !E(x,g);
        Linked(*x,*g) :- N(x), let y: i32 = *x + 1, G(g,y);
        Path(*x,*y) :- E(x,y);
        Path(*x,*z) :- Path(x,y), E(y,z);
        Far(*x,*g) :- E(x,g);
        Far(*x,*g) :- Far(x,_), N(g);
        Sum(*x,*g,*s) :- N(x), G(g,8), let s: i32 = *x + *g;
        Same(*x,*g) :- N(x), G(g,y), where x == y;
        strata { component [Copy]; component [Join]; component [Product]; component [Linked]; component [Path];
            component [Far]; component [Sum]; component [Same]; }
        seminaive { scheme seminaive_covering;
            delta Copy = RecentCopy; delta Join = RecentJoin; delta Product = RecentProduct;
            delta Linked = RecentLinked; delta Path = RecentPath; delta Far = RecentFar;
            delta Sum = RecentSum; delta Same = RecentSame;
            variant 0 seed { Copy(*x) :- N(x); }
            variant 1 seed { Join(*x,*z) :- E(x,y), G(y,z); }
            variant 2 seed { Product(*x,*g) :- N(x), G(g,7), !E(x,g); }
            variant 3 seed { Linked(*x,*g) :- N(x), let y: i32 = *x + 1, G(g,y); }
            variant 4 seed { Path(*x,*y) :- E(x,y); }
            variant 5 delta 0 { Path(*x,*z) :- RecentPath(x,y), E(y,z); }
            variant 6 seed { Far(*x,*g) :- E(x,g); }
            variant 7 delta 0 { Far(*x,*g) :- RecentFar(x,_), N(g); }
            variant 8 seed { Sum(*x,*g,*s) :- N(x), G(g,8), let s: i32 = *x + *g; }
            variant 9 seed { Same(*x,*g) :- N(x), G(g,y), where x == y; }
        }
    });
    let expected = [
        "n", "n", "n", "n", // Copy, the keys of !E, and the seeds of Path and Far
        "n * n", "n * n", "n * n", // Product, Sum, and the step of Far
        "n+0", // the step of Path: its delta joined with an input
        "n+n", "n+n", "n+n", // Join, Linked and Same
    ];
    assert_eq!(estimates(&source), expected, "{source}");
}

/// The recorded DL-Fanout decides which reads count: with a key on `T`, a node
/// has one type and the join returns at most one row per node.
#[test]
fn a_recorded_key_bounds_a_first_launch() {
    let estimate = |evidence: proc_macro2::TokenStream| estimates(&printed(syn::parse_quote! {
        struct Keyed;
        relation N(x:i32) = (nodes);
        relation T(x:i32,t:i32) = (types);
        relation Typed(x:i32,t:i32);
        #evidence
        output Typed;
        Typed(*x,*t) :- N(x), T(x,t);
        strata { component [Typed]; }
        seminaive { scheme seminaive_covering;
            delta Typed = RecentTyped;
            variant 0 seed { Typed(*x,*t) :- N(x), T(x,t); }
        }
    }));
    assert_eq!(estimate(quote!()), ["n+n"]);
    assert_eq!(estimate(quote!(evidence from "test: T has one t per x" { key T [x]; })), ["n"]);
}

/// `A` starts `B`, and only `B` lets the step of `A` run.
fn late_program() -> cq_lang_datalog_round::seminaive::Program {
    syn::parse_quote! {
        struct Late;
        relation E(x:i32,y:i32) = (edges);
        relation A(x:i32,y:i32);
        relation B(x:i32,y:i32);
        output A, B;
        A(*x,*y) :- E(x,y), !E(y,x);
        B(*x,*z) :- A(x,y), E(y,z);
        A(*x,*z) :- B(x,y), E(y,z);
        A(*x,*z) :- A(x,y), E(z,y);
        strata { component [A,B]; }
        seminaive { scheme seminaive_covering;
            delta A = RecentA; delta B = RecentB;
            variant 0 seed { A(*x,*y) :- E(x,y), !E(y,x); }
            variant 1 delta 0 { B(*x,*z) :- RecentA(x,y), E(y,z); }
            variant 2 delta 0 { A(*x,*z) :- RecentB(x,y), E(y,z); }
            variant 3 delta 0 { A(*x,*z) :- RecentA(x,y), E(z,y); }
        }
    }
}

/// The text between the first `from` in `source` and the next `to`.
fn between<'a>(source: &'a str, from: &str, to: &str) -> &'a str {
    let rest = &source[source.find(from).unwrap_or_else(|| panic!("no `{from}` in {source}"))..];
    &rest[..rest.find(to).unwrap_or_else(|| panic!("no `{to}` after `{from}` in {source}"))]
}

/// A private writer asks for room when it is live for the first time, in
/// whatever round that is, on the arena it then writes to, and before it opens
/// its lease. The recorded policy can refuse all of it.
#[test]
fn a_late_private_writer_gets_room_and_the_policy_can_refuse_it() {
    let source = printed(late_program());
    // One flag per writer, declared before the rounds that share it.
    let waiting = source.find("let mut __cq_gpu_step_waiting = :: gpu_datalog_runtime :: first_launch :: Waiting :: new (3usize").unwrap();
    assert!(waiting < source.find("while").unwrap(), "{source}");
    for writer in 0..3 {
        // `if live && first(k) { reserve(index, &mut ARENA, ..) } ARENA.begin_private(..)`
        let first = format!("& & __cq_gpu_step_waiting . first ({writer}usize) {{").replace("& &", "&&");
        let asked = between(&source, &first, "begin_private");
        let guard = source[..source.find(&first).unwrap()].rsplit("if ").next().unwrap();
        assert!(guard.trim().starts_with("__cq_gpu_enabled_"), "a writer without input keeps waiting: {guard}");
        let arena = between(asked, "& mut __cq_gpu_arena", ",").trim_start_matches("& mut ").trim().to_owned();
        assert!(asked.trim_end().ends_with(&format!("{arena} .")), "room and lease differ: {asked}");
    }
    // Each epoch that can give room settles it after its publications.
    assert!(source.contains("__cq_gpu_step_waiting . settle") && source.contains("__cq_gpu_seed_waiting . settle"), "{source}");

    let refused = printed_with(late_program(), quote!(first_launch(count)), quote!());
    assert!(!refused.contains("first_launch") && !refused.contains("_waiting"), "{refused}");
}

/// Writers of a grouped head share one cursor. The head asks when any live
/// writer is new, for the rows of all live ones, before it opens its lease.
#[test]
fn a_late_writer_of_a_grouped_head_gets_room_beside_the_others() {
    let source = printed_with(late_program(), quote!(), quote!(, head_cursor));
    // `A` has two step writers. No `||` may skip the flag of the second one.
    let asked = between(&source, "let mut __cq_gpu_new_1 = false", "begin_head");
    let step = &source[source.find("__cq_gpu_new_1 |= __cq_gpu_step_waiting").unwrap()..];
    let step = &step[..step.find("begin_head").unwrap()];
    assert_eq!(step.matches("__cq_gpu_new_1 |= __cq_gpu_step_waiting . first").count(), 2, "{step}");
    assert_eq!(step.matches(":: first_launch :: rows").count(), 2, "{step}");
    assert_eq!(step.matches("__cq_gpu_step_waiting . reserve").count(), 1, "{step}");
    assert!(step.contains("if __cq_gpu_new_1 {"), "{step}");
    for room in [asked, step] {
        let arena = between(room, "& mut __cq_gpu_arena", ",").trim_start_matches("& mut ").trim().to_owned();
        assert!(room.trim_end().ends_with(&format!("{arena} .")), "room and lease differ: {room}");
    }
}

/// The small-round shortcut admits directly from the lease of a head's only
/// writer. It must look on the arena that writer runs on, lane or owner.
#[test]
fn small_admission_reads_the_arena_that_holds_the_lease() {
    let arena = |step: proc_macro2::TokenStream| {
        let source = printed(syn::parse_quote! {
            struct Small;
            relation E(x:i32,y:i32) = (edges);
            relation A(x:i32,y:i32);
            output A;
            A(*x,*y) :- E(x,y);
            A(*x,*z) :- A(x,y), E(y,z) #step;
            strata { component [A]; }
            seminaive { scheme seminaive_covering;
                delta A = RecentA;
                variant 0 seed { A(*x,*y) :- E(x,y); }
                variant 1 delta 0 { A(*x,*z) :- RecentA(x,y), E(y,z) #step; }
            }
        });
        // A private writer that must run again takes back what its first
        // attempt admitted: a missed intermediate store looks like few rows.
        let relaunched = source.matches(". is_none () { __cq_cut_output = None ;").count();
        assert_eq!(relaunched, source.matches("finish_private").count(), "{source}");
        assert!(relaunched != 0, "{source}");
        // The seed's call comes first, then the recursive step's.
        let step = source.split("try_admit_writer (").nth(2).unwrap();
        step.split(',').nth(1).unwrap().trim().to_owned()
    };
    assert_eq!(arena(quote!()), "& __cq_gpu_arena_1");
    // A step with a predicate stays on the owner arena beside the seed's lane.
    assert_eq!(arena(quote!(, where x != z)), "& __cq_gpu_arena_owner_1");
}

#[test]
fn grouped_abi_is_explicit_checked_per_head_and_per_phase() {
    use crate::bindings::{check, compile_with, head_argument};
    let (round, binding) = multihead_round(syn::parse_quote!(*y));
    let legacy = compile_with(&round, quote!(binding = #binding)).unwrap();
    assert!(!legacy.holes.iter().any(head_argument));
    let grouped = compile_with(&round, quote!(binding = #binding, head_cursor)).unwrap();
    if std::env::var_os("CQ_EXPANSION_COUNTERS").is_some() {
        assert_eq!(grouped, legacy);
        return;
    }
    assert!(grouped.holes.iter().all(head_argument));
    let grouped: cq_lang_datalog_round::Program = syn::parse2(quote!(#grouped)).unwrap();
    let a = grouped.context.strata[0].seeds[0].head;
    let a_seeds: Vec<_> = grouped.context.strata[0].seeds.iter()
        .filter(|rule| rule.head == a).map(|rule| rule.hole).collect();
    assert_eq!(a_seeds.len(), 2);
    let mut mixed = grouped.clone();
    for (i, &hole) in a_seeds.iter().enumerate() {
        mixed.holes[hole].pipeline.passes.last_mut().unwrap().arguments = quote!(&mut *__cq_gpu_arena);
        if i == 0 { assert!(check(&mixed).is_err()); }
    }
    // Explicit legacy is legal even when the whole head could use a cursor.
    check(&mixed).unwrap();
    let source = print::compile(&grouped).unwrap().to_token_stream().to_string();
    assert_eq!(source.matches("EpochCut :: new").count(), 2);
    assert_eq!(source.matches(". read ()").count(), 2);
    assert_eq!(source.matches(". begin_head (").count(), 4);
    assert_eq!(source.matches(". finish_head (").count(), 4);
    assert_eq!(source.matches(". retry_head (").count(), 4);
    assert_eq!(source.matches("if __cq_gpu_trace_rounds { __cq_gpu_head_replays += 1").count(), 4);
    assert_eq!(source.matches(". clear ()").count(), 4);
    assert_eq!(source.matches(". trace_head_count ()").count(), grouped.holes.len());
    // Each macro queue appears in a standalone item, not at both call sites.
    assert_eq!(source.matches("consumer :: output").count(), grouped.holes.len());
    assert!(source.contains(". active ("));
    assert!(source.contains("if let Some (__cq_gpu_batch)"));
    assert!(source.contains("else if __cq_gpu_trace_memory || :: gpu_relational_runtime :: trace_kernels ()"));
    assert!(source.contains("checked_sub (* __cq_gpu_last)"));
    // The seed group's first read precedes every retry. All retry call sites
    // retain the original wave order and occur before the first admission.
    let (_, retry) = source.split_once("__cq_gpu_seed_group_0 . read ()").unwrap();
    let (mut retry, _) = retry.split_once(". admit_batches_in (").unwrap();
    for wave in grouped.schedule.strata[0].waves.iter().filter(|w| w.phase == "seed") {
        for &i in &wave.holes {
            let hole = grouped.context.strata[0].seeds[i].hole;
            let function = format!("__cq_gpu_launch_{hole} (");
            retry = retry.split_once(function.as_str()).unwrap().1;
        }
    }
    let mixed_source = print::compile(&mixed).unwrap().to_token_stream().to_string();
    assert_eq!(mixed_source.matches("begin_private").count(), a_seeds.len());
    assert_eq!(mixed_source.matches("finish_private").count(), a_seeds.len());
    assert_eq!(mixed_source.matches(". read ()").count(), 2);
    // Private candidates are appended only after validation, at their original
    // bag positions, regardless of which writers needed an immediate replay.
    let (_, published) = mixed_source.split_once("__cq_gpu_seed_group_0 . read ()").unwrap();
    let (published, _) = published.split_once(". admit_batches_in (").unwrap();
    let mut remaining = published;
    for &hole in &a_seeds {
        remaining = remaining.split_once(&format!(". push (__cq_gpu_result_{hole} . expect")).unwrap().1;
    }
    assert_eq!(mixed_source.matches("consumer :: output").count(), mixed.holes.len());
}

#[test]
fn legacy_version_keeps_its_whole_head_legacy_without_disabling_other_heads_or_phases() {
    use crate::bindings::{compile_with, head_argument};
    let (round, binding) = multihead_round(syn::parse_quote!(*y));
    let enabled = std::env::var_os("CQ_EXPANSION_COUNTERS").is_none();
    let unknown = compile_with(&round, quote!(binding = #binding, head_cursor, legacy("Typo@seed")));
    assert!(unknown.unwrap_err().to_string().contains("names no rule version"));
    let bound = compile_with(&round, quote!(binding = #binding, head_cursor, legacy("FirstA@seed"))).unwrap();
    let stratum = &bound.context.strata[0];
    let first = stratum.seeds.iter().find(|rule| {
        print::version_label(&bound, rule.variant, rule.head) == "FirstA@seed"
    }).unwrap();
    for rule in &stratum.seeds {
        assert_eq!(head_argument(&bound.holes[rule.hole]), enabled && rule.head != first.head);
    }
    for rule in &stratum.steps {
        assert_eq!(head_argument(&bound.holes[rule.hole]), enabled);
    }

    let printed = print::compile_with(&bound, &print::HoleHooks::default()).unwrap();
    let syn::Expr::Block(block) = printed else { panic!("expected generated block") };
    for (i, hole) in bound.holes.iter().enumerate() {
        let name = quote::format_ident!("__cq_gpu_hole_{}", i);
        let signature = block.block.stmts.iter().find_map(|stmt| match stmt {
            syn::Stmt::Item(syn::Item::Fn(item)) if item.sig.ident == name => Some(&item.sig),
            _ => None,
        });
        let expected: syn::ReturnType = if head_argument(hole) || (enabled && crate::bindings::replay_safe(&hole.cq)) {
            syn::parse_quote!(-> ::core::option::Option<::gpu_relational_runtime::CandidateBatch>)
        } else {
            syn::parse_quote!(-> ::gpu_relational_runtime::CandidateBatch)
        };
        assert_eq!(signature.unwrap().output, expected);
    }
}

#[test]
fn grouped_abi_rejects_cross_epoch_replay_and_arbitrary_expressions() {
    use crate::bindings::{check, compile_with, head_argument};
    let (mut round, binding) = multihead_round(syn::parse_quote!(*y));
    let seeds = &round.context.strata[0].seeds;
    let a = seeds[0].head;
    let a_indices: Vec<_> = seeds.iter().enumerate().filter(|(_, r)| r.head == a)
        .map(|(i, _)| i).collect();
    let b_index = seeds.iter().position(|r| r.head != a).unwrap();
    let mut waves = vec![
        cq_lang_datalog_round::schedule::Wave { phase: syn::parse_quote!(seed), holes: vec![a_indices[0], b_index] },
        cq_lang_datalog_round::schedule::Wave { phase: syn::parse_quote!(seed), holes: vec![a_indices[1]] },
    ];
    waves.extend(round.schedule.strata[0].waves.iter().filter(|w| w.phase == "step").cloned());
    round.schedule = round.schedule.with_stratum_waves(0, waves, &round.context);
    for (source, binding, opaque) in [
        (round, binding, false),
        { let (p, b) = multihead_round(syn::parse_quote!(next_id(*y))); (p, b, true) },
        { let (p, b) = multihead_round(syn::parse_quote!(*y + local_offset)); (p, b, false) },
    ] {
        let bound = compile_with(&source, quote!(binding = #binding, head_cursor)).unwrap();
        let mut forged = bound.clone();
        let enabled = std::env::var_os("CQ_EXPANSION_COUNTERS").is_none();
        for rule in &bound.context.strata[0].seeds {
            assert_eq!(head_argument(&bound.holes[rule.hole]), enabled && rule.head != a);
            forged.holes[rule.hole].pipeline.passes.last_mut().unwrap().arguments = quote!(head; &mut *__cq_gpu_arena);
        }
        assert!(check(&forged).is_err());
        // The step-phase writes to A read a different, stable epoch.
        for rule in &bound.context.strata[0].steps {
            assert_eq!(head_argument(&bound.holes[rule.hole]), enabled);
        }
        if opaque {
            let error = print::compile(&bound).unwrap_err().to_string();
            assert!(error.contains("next_id") && error.contains("rule `A`"), "{error}");
        } else {
            print::compile(&bound).unwrap();
        }
    }
}

#[test]
fn indexed_scheduling_addresses_only_its_variant_and_rejects_conflicting_aliases() {
    let (round, binding) = multihead_round(syn::parse_quote!(*y));
    let bound = crate::bindings::compile_with(&round, quote!(binding = #binding)).unwrap();
    let mut hooks = print::HoleHooks::default();
    hooks.balance_expansions.insert("#0".into());
    let code = print::compile_with(&bound, &hooks).unwrap().to_token_stream().to_string();
    assert_eq!(code.matches("balance_expansions ;").count(), 1);
    hooks.balance_expansions.clear();
    hooks.resume_passes.insert("#0".into(), 2);
    hooks.resume_passes.insert("FirstA@seed".into(), 3);
    assert!(print::compile_with(&bound, &hooks).unwrap_err().to_string().contains("duplicate resume_passes"));
}

#[test]
fn resume_passes_prefix_only_their_terminal_and_preserve_the_arena_abi() {
    let (round, binding) = multihead_round(syn::parse_quote!(*y));
    for head in [false, true] {
        let args = if head { quote!(binding = #binding, head_cursor) } else { quote!(binding = #binding) };
        let bound = crate::bindings::compile_with(&round, args).unwrap();
        let mut hooks = print::HoleHooks::default();
        hooks.resume_passes.insert("FirstA@seed".into(), 2);
        let source = print::compile_with(&bound, &hooks).unwrap().to_token_stream().to_string();
        // Without the removed observer hook, the replay-safe non-head writer is private.
        let expected = if !head {
            quote!(resume_passes; private; &mut *__cq_gpu_arena)
        } else if std::env::var_os("CQ_EXPANSION_COUNTERS").is_none() {
            quote!(resume_passes; head; &mut *__cq_gpu_arena)
        } else {
            quote!(resume_passes; &mut *__cq_gpu_arena)
        };
        assert_eq!(source.matches("resume_passes ;").count(), 1);
        assert!(source.contains(&expected.to_string()));
    }
    let bound = crate::bindings::compile_with(&round, quote!(binding = #binding)).unwrap();
    let mut hooks = print::HoleHooks::default();
    hooks.resume_passes.insert("FirstA@seed".into(), 3);
    let source = print::compile_with(&bound, &hooks).unwrap().to_token_stream().to_string();
    assert_eq!(source.matches("resume_passes (3) ;").count(), 1);
    assert!(!source.contains("resume_passes ;"));
}

#[test]
fn resume_passes_reject_unknown_versions() {
    let (round, binding) = multihead_round(syn::parse_quote!(*y));
    let bound = crate::bindings::compile_with(&round, quote!(binding = #binding)).unwrap();
    let mut hooks = print::HoleHooks::default();
    hooks.resume_passes.insert("Typo@0".into(), 2);
    assert!(print::compile_with(&bound, &hooks).unwrap_err().to_string().contains("`Typo@0` names no rule version"));
}

/// DL-Specialize output carried through device storage, Fork and bindings.
/// `R(x, consts.k)` is a constant view of an IDB whose fixed column has a
/// codec; `E(1u32, y)` a literal view of an EDB; `R(x, x)` (optional) a
/// view with a repeat.
pub(crate) fn view_program(repeat: bool) -> syn::Result<cq_lang_datalog_round::Program> {
    let host = view_storage(repeat)?;
    let device = storage::compile_with(&host, quote!(symbols(Tok => TokCodec)))?;
    let mut pipeline = cq_datalog_fork::default_pipeline();
    let terminal = pipeline.passes.last_mut().unwrap();
    terminal.path = syn::parse_quote!(::cq_gpu_sequence::translate_arena);
    pipeline.passes.insert(pipeline.passes.len() - 1, syn::parse_quote!(::cq_gpu_datalog::bind_inputs));
    let binding = pipeline.passes.len() - 2;
    let round = cq_datalog_fork::compile_with(&device, quote!(
        cq = #pipeline;
        lower = 2;
        terminals = [::cq_gpu_sequence::translate_arena => batch];
    ))?;
    crate::bindings::compile_with(&round, quote!(binding = #binding))
}

/// The generic Storage program of [`view_program`], before device storage.
pub(crate) fn view_storage(repeat: bool) -> syn::Result<cq_lang_datalog_storage::Program> {
    // `Q(a, a)` is a repeat view of a recursive IDB (its delta is read
    // directly); `P(x, x, consts.k)` mixes a repeat and a codec constant on
    // an input.
    let (relations, outputs, repeat) = if repeat {
        (quote!(relation P(a:u32,b:u32,c:Tok) = (p); relation Q(a:u32,b:u32);),
         quote!(, Q),
         quote!(
            Q(*a,*b) :- P(a,b,_);
            Q(*a,*c) :- Q(a,a), P(a,c,_);
            T(*x) :- P(x,x,consts.k);
         ))
    } else {
        (quote!(), quote!(), quote!())
    };
    let source = syn::parse2(quote! {
        struct Views;
        relation E(x:u32,y:Tok) = (e);
        relation R(x:u32,y:Tok);
        relation T(x:u32);
        #relations
        output R, T #outputs;
        R(*x,*y) :- E(x,y);
        R(*z,*y) :- R(z,consts.k), E(z,y);
        T(*z) :- E(1u32,y), R(z,y);
        #repeat
    })?;
    let strata = cq_datalog_stratify::compile(&source)?;
    let strata = cq_datalog_specialize::compile(&strata)?;
    let seminaive = cq_datalog_seminaive::compile(&strata)?;
    cq_datalog_storage::compile(&seminaive)
}

fn view_relation(program: &cq_lang_datalog_round::Program, base: &str) -> usize {
    let context = &program.context;
    (0..context.relations.len())
        .find(|&r| context.view(r).is_some_and(|(view, _)| view.base == base && view.repeats().is_empty()))
        .unwrap()
}

#[test]
fn constant_view_inputs_carry_staged_fixed_values_with_the_base_codec() {
    let program = view_program(false).unwrap();
    let context = &program.context;
    let inputs = crate::bindings::input_providers(&program).unwrap();
    let staged = crate::rule_inputs::Inputs::stage(&program).unwrap();
    for (base, codec) in [("R", Some(quote!(TokCodec))), ("E", None)] {
        let view = view_relation(&program, base);
        let (definition, _) = context.view(view).unwrap();
        let fixed = staged.fixed(&definition.name.to_string()).unwrap().to_vec();
        // Its full layouts alias their base's provider; a directly read
        // delta aliases the P-first R delta layout's.
        let mut reads = Vec::new();
        for (index, layout) in context.layouts.iter().enumerate().filter(|(_, l)| l.relation == view) {
            let base = storage::subtree(&program.storage.layouts[index]).unwrap();
            assert_eq!(layout.provider, context.layouts[base].provider);
            reads.push(layout.name.clone());
        }
        if let Some(base) = storage::direct_base(&program.storage, view) {
            assert_eq!(context.relations[view].providers.delta, context.delta_layouts[base].provider);
            reads.push(context.relations[view].delta.clone().unwrap());
        }
        assert!(!reads.is_empty());
        for name in reads {
            let provider = &inputs[&name.to_string()];
            assert_eq!(provider.token, storage::RADIX_RELATION);
            let input = provider.input.as_ref().unwrap();
            assert_eq!(input.fixed.len(), 1);
            assert_eq!(input.key_count, input.columns.len());
            assert_eq!(input.columns.len(), definition.columns().len());
            assert_eq!(input.fixed[0].value, fixed[0]);
            assert_eq!(input.fixed[0].column.codec.as_ref().map(|c| c.to_token_stream().to_string()),
                codec.as_ref().map(ToString::to_string));
        }
        match codec {
            // A codec operand is a staged slot, listed among the encoded operands.
            Some(_) => {
                let value = fixed[0].to_token_stream().to_string();
                assert!(value.contains("rule_input") && value.ends_with(". 0"), "{value}");
            }
            None => assert_eq!(fixed[0], syn::parse_quote!(1u32)),
        }
    }
    // Every hole reading the codec view lists the operand as encoded and
    // runs in the closure form that sees the staged local.
    let printed = print::compile(&program).unwrap().to_token_stream().to_string();
    let view = view_relation(&program, "R");
    let (definition, _) = context.view(view).unwrap();
    let operand = staged.fixed(&definition.name.to_string()).unwrap()[0].to_token_stream().to_string();
    assert!(printed.contains(&format!("encoded [({operand} , Tok , TokCodec ,")), "{printed}");
    let slot = operand.trim_end_matches(". 0").trim().to_owned();
    assert!(printed.contains(&format!("let {slot} =")));
}

#[test]
fn subtree_views_publish_no_device_work_and_alias_after_their_base() {
    let program = view_program(false).unwrap();
    let context = &program.context;
    let printed = print::compile(&program).unwrap().to_token_stream().to_string();
    assert!(!printed.contains("unreachable"));
    let full_states = storage::FullStates::build(&program.storage).unwrap();
    for view in (0..context.relations.len()).filter(|&r| context.view(r).is_some()) {
        for (index, layout) in context.layouts.iter().enumerate().filter(|(_, l)| l.relation == view) {
            let base = storage::subtree(&program.storage.layouts[index]).unwrap();
            assert_eq!(full_states.owner(index), full_states.owner(base));
            let host = &layout.host;
            // No state, packing or append of its own: only host clones.
            assert!(!printed.contains(&format!("__cq_gpu_layout_{index} ")));
            let source = &context.layouts[full_states.owner(base)].host;
            let clone = quote!(#host = #source.clone();).to_string();
            assert!(printed.contains(&clone), "{clone}");
        }
        for (index, layout) in context.delta_layouts.iter().enumerate().filter(|(_, l)| l.relation == view) {
            let base = storage::subtree(&program.storage.delta_layouts[index]).unwrap();
            let (host, source) = (&layout.host, &context.delta_layouts[base].host);
            assert!(printed.contains(&quote!(#host = #source.clone();).to_string()));
            assert!(!printed.contains(&format!("__cq_gpu_delta_layout_{index} ")));
        }
        if let Some(base) = storage::direct_base(&program.storage, view) {
            let delta = context.relations[view].delta_host.as_ref().unwrap();
            let source = &context.delta_layouts[base].host;
            assert!(printed.contains(&quote!(#delta = #source.clone();).to_string()));
        }
    }
    // Inside R's transaction the view clones follow the base's delta rebuild.
    let r = context.view(view_relation(&program, "R")).unwrap().1;
    let publication = context.strata.iter().flat_map(|s| &s.publication).find(|p| p.relation == r).unwrap();
    let code = print::publication_code_for_tests(&program, &full_states, publication).to_string();
    let rebuild = code.rfind("with_sorted").unwrap();
    let alias = code.rfind(". clone () ;").unwrap();
    assert!(rebuild < alias);
}

#[test]
fn filtered_views_project_their_base_fresh_rows_in_its_transaction() {
    let program = view_program(true).unwrap();
    let context = &program.context;
    let filtered: Vec<usize> = (0..context.relations.len())
        .filter(|&r| storage::filtered_view(&program.storage, r)).collect();
    assert_eq!(filtered.len(), 2);
    let printed = print::compile(&program).unwrap().to_token_stream().to_string();
    let inputs = crate::bindings::input_providers(&program).unwrap();
    for &view in &filtered {
        let (_, base) = context.view(view).unwrap();
        // Its own records: no subtree, no fixed prefix, a sorter state.
        for (index, layout) in context.layouts.iter().enumerate().filter(|(_, l)| l.relation == view) {
            assert!(storage::subtree(&program.storage.layouts[index]).is_none());
            assert!(inputs[&layout.name.to_string()].input.as_ref().unwrap().fixed.is_empty());
            // Appended from the view's own admitted order, like a relation's.
            let record = &program.storage.device.as_ref().unwrap().layouts[index];
            let run = format!("__cq_gpu_admitted_{view}_{}", record.admitted_order.unwrap());
            assert!(printed.contains(&format!("let {run} =")), "{run}");
        }
        let sorter = format!("let __cq_gpu_view_sorter_{view} :");
        assert!(printed.contains(&sorter), "{sorter}");
        // GPU-ViewHole: the view's fresh rows are its view hole's answer,
        // concatenated in the view packing and sorted known-unique, unless
        // the base's fresh batch is empty.
        let load = context.view_loads.iter().find(|e| e.view == view).unwrap();
        let canonical = context.relations[base].providers.canonical.unwrap();
        assert_eq!(load.scan.source, cq_lang_datalog_round::InputSource::Layout(canonical));
        let bind = format!("let {} = & {} ;", load.scan.binding, context.layouts[canonical].host);
        let sort = format!("__cq_gpu_view_sorter_{view} . sort_known_unique (& buffer , buffer . len ())");
        let skip = format!("let __cq_gpu_fresh_{view} = if __cq_gpu_fresh_{base} . is_empty ()");
        let concatenate = format!("(__cq_gpu_pool . clone () , & __cq_gpu_packing_{view} , & [batch])");
        let (sorts, skips) = (printed.matches(&sort).count(), printed.matches(&skip).count());
        assert_eq!(sorts, skips);
        assert_eq!(printed.matches(&concatenate).count(), sorts);
        // Once at load for an input; once per publication site (seed, step) otherwise.
        if context.relations[base].declaration.value.is_some() {
            assert_eq!(sorts, 1, "{sort}");
            assert_eq!(printed.matches(&bind).count(), 1, "{bind}");
        } else {
            assert!(sorts >= 1, "{sort}");
            let delta = context.strata.iter().flat_map(|s| &s.view_holes).find(|e| e.view == view).unwrap();
            let bind = format!("let {} = & {} ;", delta.scan.binding, context.relations[base].delta_host.as_ref().unwrap());
            assert!(printed.contains(&bind), "{bind}");
        }
    }
    // The mixed view of the input P stages its codec constant for its hole.
    let p = filtered.iter().copied().find(|&v| !context.view(v).unwrap().0.constants().is_empty()).unwrap();
    let slot = crate::rule_inputs::Inputs::stage(&program).unwrap().fixed(&context.view(p).unwrap().0.name.to_string()).unwrap()[0]
        .to_token_stream().to_string().trim_end_matches(". 0").trim().to_owned();
    // Input constants are staged before the inputs load.
    assert!(printed.find(&format!("let {slot} =")).unwrap() < printed.find("edb/input").unwrap());
    // Within Q's transaction the view hole follows Q's own publication and
    // maintains the view's full layouts and direct delta from one batch.
    let q = filtered.iter().copied().find(|&v| context.view(v).unwrap().0.constants().is_empty()).unwrap();
    let base = context.view(q).unwrap().1;
    let publication = context.strata.iter().flat_map(|s| &s.publication).find(|p| p.relation == base).unwrap();
    let full_states = storage::FullStates::build(&program.storage).unwrap();
    let code = print::publication_code_for_tests(&program, &full_states, publication).to_string();
    let entry = context.strata.iter().flat_map(|s| &s.view_holes).find(|e| e.view == q).unwrap();
    let invocation = format!("__cq_gpu_hole_{} (", entry.hole);
    let hole = code.find(&invocation).unwrap();
    assert!(code.find("republish").unwrap() < hole);
    let delta = context.relations[q].delta_host.as_ref().unwrap();
    let swap = code.find(&format!("{delta} = {delta} . with_sorted")).unwrap();
    assert!(hole < swap);
    assert_eq!(code.matches(&invocation).count(), 1);
    assert_eq!(code.matches("sort_known_unique").count(), 1);
}

/// DL-ViewGuard through device storage, Fork, bindings and GPU print: `F(1)`
/// is a zero-column view of an input, `M(1, 2)` (optional) one of a derived
/// relation.
fn guard_program(idb: bool) -> syn::Result<cq_lang_datalog_round::Program> {
    let derived = idb.then(|| quote! {
        M((1u32), *x) :- R(x);
        R(*y) :- M((1u32), (2u32)), E(y, _);
    });
    bound_program(quote! {
        struct Guards;
        relation F(f:u32) = (f);
        relation E(x:u32,y:u32) = (e);
        relation M(k:u32,x:u32);
        relation R(x:u32);
        output R;
        R(*x) :- F((1u32)), E(x, _);
        R(*y) :- R(x), E(x, y);
        #derived
    })
}

#[test]
fn closure_does_not_displace_binary_union_or_ignore_residual_predicates() {
    let p = program_with_symbols(syn::parse_quote!(u32), quote!());
    assert!(crate::bitvector_closure::plan(&p, 0, true).is_none());
    assert!(crate::bitvector_closure::plan(&p, 0, false).is_some());
    for (tail, eligible) in [(quote!(), true), (quote!(, where k != y), false)] {
        let p = bound_program(quote! {
            struct Propagate;
            relation Start(k:u32,x:u32) = (seeds);
            relation E(x:u32,y:u32) = (edges);
            relation Stop(k:u32,x:u32) = (stops);
            relation R(k:u32,x:u32);
            output R;
            R(*k,*x) :- Start(k,x);
            R(*k,*y) :- R(k,x), E(x,y), !Stop(k,y) #tail;
        }).unwrap();
        assert_eq!(crate::bitvector_closure::plan(&p, 0, true).is_some(), eligible);
        let step = p.context.strata[0].steps[0].variant;
        let replay = |variant| print::compile_with(&p, &print::HoleHooks {
            recursion: Some(print::Recursion::Adaptive([variant].into())),
            ..Default::default()
        });
        assert!(replay(p.context.strata[0].seeds[0].variant).unwrap_err().to_string().contains("adaptive recursion"));
        if eligible {
            replay(step).unwrap();
        } else {
            assert!(replay(step).unwrap_err().to_string().contains("adaptive recursion"));
        }
    }
}

/// DL-PointerJumping: only key evidence on the edge's source column proposes
/// the closure. Pinning rounds removes it; pinning bit-vector closure keeps
/// the sweep as a fallback. Only a relation that nothing else reads skips the sort.
#[test]
fn key_evidence_proposes_pointer_jumping_and_only_a_returned_relation_skips_the_sort() {
    let ancestors = |evidence: proc_macro2::TokenStream, read: bool| {
        let (declared, returned, reader) = if read {
            (quote!(relation Deep(n:u32);), quote!(, Deep), quote!(Deep(*n) :- Strict(n, _);))
        } else {
            (quote!(), quote!(), quote!())
        };
        bound_program(quote! {
            struct Ancestors;
            relation Parent(n:u32,d:u32) = (edges);
            relation Strict(n:u32,d:u32);
            #declared
            #evidence
            output Strict #returned;
            Strict(*n,*d) :- Parent(n,d);
            Strict(*n,*d) :- Strict(n,p), Parent(p,d);
            #reader
        }).unwrap()
    };
    let key = |column: proc_macro2::TokenStream| quote!(evidence from "test: one row per column" { key Parent [#column]; });
    let code = |p: &cq_lang_datalog_round::Program, recursion| {
        print::compile_with(p, &print::HoleHooks { recursion, ..Default::default() }).unwrap().to_token_stream().to_string()
    };
    let calls = |code: &str| ["pointer_jumping :: closure", "pointer_jumping :: download", "pointer_jumping :: sorted", "bitvector_closure :: closure"]
        .map(|call| code.matches(call).count());

    // Without evidence, or with a key on the target column, nothing is proposed.
    for evidence in [quote!(), key(quote!(d))] {
        let p = ancestors(evidence, false);
        assert!(crate::bitvector_closure::plan(&p, 0, true).is_none());
        assert_eq!(calls(&code(&p, None)), [0, 0, 0, 0]);
    }
    let p = ancestors(key(quote!(n)), false);
    let plan = crate::bitvector_closure::plan(&p, 0, true).unwrap();
    assert!(plan.pointer_jumping.is_some() && plan.sweep.is_none() && plan.unread);
    // Returned only: the rows cross the output boundary unsorted.
    assert_eq!(calls(&code(&p, None)), [1, 1, 0, 0]);
    assert_eq!(calls(&code(&p, Some(print::Recursion::Rounds))), [0, 0, 0, 0]);
    assert_eq!(calls(&code(&p, Some(print::Recursion::BitvectorClosure))), [1, 1, 0, 1]);
    let step = p.context.strata[0].steps[0].variant;
    assert_eq!(calls(&code(&p, Some(print::Recursion::Adaptive([step].into())))), [1, 1, 0, 0]);
    // A later reader needs an ordinary sorted run.
    let read = ancestors(key(quote!(n)), true);
    assert!(!crate::bitvector_closure::plan(&read, 0, true).unwrap().unread);
    assert_eq!(calls(&code(&read, None)), [1, 0, 1, 0]);
}

fn bound_program(source: proc_macro2::TokenStream) -> syn::Result<cq_lang_datalog_round::Program> {
    let source = syn::parse2(source)?;
    let strata = cq_datalog_stratify::compile(&source)?;
    let strata = cq_datalog_specialize::compile(&strata)?;
    let seminaive = cq_datalog_seminaive::compile(&strata)?;
    let host = cq_datalog_storage::compile(&seminaive)?;
    let device = storage::compile(&host)?;
    let mut pipeline = cq_datalog_fork::default_pipeline();
    let terminal = pipeline.passes.last_mut().unwrap();
    terminal.path = syn::parse_quote!(::cq_gpu_sequence::translate_arena);
    pipeline.passes.insert(pipeline.passes.len() - 1, syn::parse_quote!(::cq_gpu_datalog::bind_inputs));
    let binding = pipeline.passes.len() - 2;
    let round = cq_datalog_fork::compile_with(&device, quote!(
        cq = #pipeline;
        lower = 2;
        terminals = [::cq_gpu_sequence::translate_arena => batch];
    ))?;
    crate::bindings::compile_with(&round, quote!(binding = #binding))
}

#[test]
fn shared_and_union_certificates_are_exclusive_on_replay() {
    let p = bound_program(quote! {
        struct Branches;
        relation A(x:u32,y:u32) = (a);
        relation B(y:u32,z:u32) = (b);
        relation C(z:u32,w:u32) = (c);
        relation R(x:u32,w:u32);
        output R;
        Forward: R(x,w) :- A(x,y), B(y,z), C(z,w);
        Reverse: R(t,p) :- A(p,q), B(q,r), C(r,t);
        Short: R(x,z) :- A(x,y), B(y,z);
    }).unwrap();
    let mut replay: cq_lang_datalog_round::Program = syn::parse2(quote!(#p)).unwrap();
    let checked = crate::bindings::checked(&replay).unwrap();
    let group = &checked.shared.values().next().unwrap()[0];
    assert_eq!(group.holes().collect::<Vec<_>>(), [0, 1]);
    assert!(checked.terminals[2].union().is_some());
    let terminal = replay.holes[2].pipeline.passes.last_mut().unwrap();
    let original = terminal.arguments.clone();
    terminal.arguments = quote!(round_shared(0,2); #original);
    assert!(crate::bindings::check(&replay).is_err(), "two certificates on one hole");
    replay.holes[2].pipeline.passes.last_mut().unwrap().arguments = checked.terminals[2].arena.clone();
    assert!(crate::bindings::check(&replay).is_err(), "missing required union certificate");
}

#[test]
fn cycle_replay_requires_an_unscheduled_producer_and_matching_step() {
    if std::env::var_os("CQ_EXPANSION_COUNTERS").is_some() { return; }
    let p = bound_program(quote! {
        struct Diagonal;
        relation Input(x:u32,y:u32) = (edges);
        relation Arc(x:u32,y:u32);
        relation Walk(x:u32,y:u32);
        relation OnCycle(x:u32);
        output OnCycle;
        Arc(*x,*y) :- Input(x,y);
        Walk(*x,*y) :- Arc(x,y);
        Walk(*x,*z) :- Walk(x,y), Arc(y,z);
        OnCycle(*x) :- Walk(x,x);
    }).unwrap();
    let producer = p.context.strata.iter().find(|s| !s.steps.is_empty()).unwrap();
    let step = producer.steps[0].variant;
    let seed = producer.seeds[0].variant;
    let replay = |variant| print::HoleHooks {
        recursion: Some(print::Recursion::Adaptive([variant].into())),
        ..Default::default()
    };
    print::compile_with(&p, &replay(step)).unwrap();
    assert!(print::compile_with(&p, &replay(seed)).unwrap_err().to_string().contains("adaptive recursion"));
    for scheduled in [seed, step] {
        let mut hooks = replay(step);
        hooks.balance_expansions.insert(format!("#{scheduled}"));
        assert!(print::compile_with(&p, &hooks).unwrap_err().to_string().contains("adaptive recursion"));
    }
}

#[test]
fn edb_zero_column_views_gate_holes_with_a_load_time_flag() {
    let program = guard_program(false).unwrap();
    let guarded: Vec<_> = program.context.strata.iter()
        .flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps))
        .filter(|rule| !rule.guards.is_empty())
        .collect();
    assert_eq!(guarded.len(), 1);
    let guard = &guarded[0].guards[0];
    assert!(!guard.delta);
    let flag = cq_datalog_print::guard_full(guard.relation).to_string();
    let printed = print::compile(&program).unwrap().to_token_stream().to_string();
    // The flag is bound once from the input's host rows and gates the hole.
    assert_eq!(printed.matches(&format!("let ({flag} ,)")).count(), 1, "{printed}");
    assert!(printed.contains("Rows :: rows (host) . any"), "{printed}");
    assert!(printed.contains(&format!("true && {flag}")), "{printed}");
}

#[test]
fn derived_zero_column_views_are_rejected_on_the_gpu() {
    let error = guard_program(true).unwrap_err().to_string();
    assert!(
        error.contains("DL-ViewGuard: zero-column views of derived relations need a device count on GPU"),
        "{error}"
    );
}
