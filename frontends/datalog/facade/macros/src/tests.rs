use super::*;
use cq_datalog_configuration::passes::{hoist_invariants, seminaive_arguments, invariant_arguments, no_arguments};
use quote::{ToTokens, quote};

#[test]
fn formula_slots_choose_only_guarded_programs_for_the_requested_target() {
    let call = quote!(cpu, oracle.reach; app::run(eval,) pipeline {} struct Q;);
    let chosen = planned(call.clone(), |slot| {
        (slot == "oracle.reach").then_some(("cpu",
            "pipeline { stratify = ::cq_datalog::passes::stratify(source_hash(\"key\")); }"))
    }).unwrap();
    assert_eq!(chosen.to_string(), quote!(app::run! { eval, pipeline {
        stratify = ::cq_datalog::passes::stratify(source_hash("key"));
    } struct Q; }).to_string());
    assert_eq!(planned(call.clone(), |_| None).unwrap().to_string(),
        quote!(app::run! { eval, pipeline {} struct Q; }).to_string());
    assert!(planned(call.clone(), |_| Some(("cpu", "pipeline {}"))).is_err());
    assert!(planned(call, |_| Some(("gpu", "pipeline {}"))).is_err());
}

#[test]
fn formula_slots_bind_only_declared_callbacks_in_repeated_templates() {
    let template = quote! {
        $(other::run!($name, pipeline {});
          app::run!($name, pipeline { round = [$pass]; });)*
    };
    let mut slots = [quote!(scope.$tag)].into();
    let target = syn::parse_quote!(cpu);
    let callback = syn::parse_quote!(app::run);
    let bound = bind_template(template.clone(), &callback, &target, &mut slots).unwrap();
    assert_eq!(bound.to_string(), quote! {
        $(other::run!($name, pipeline {});
          cq_datalog::with_plan!(cpu, scope.$tag; app::run($name,) pipeline { round = [$pass]; });)*
    }.to_string());
    assert!(bind_template(template, &callback, &target, &mut slots).is_err());
}

fn source() -> proc_macro2::TokenStream {
    quote! {
        observe = (watch);
        struct Q;
        relation E(x:i32) = (input);
        relation R(x:i32);
        output R;
        R(*x) :- E(x);
    }
}

#[test]
fn entry_starts_surface_expansion_before_parsing_source() {
    let source = source();
    let expanded = expand(source.clone()).unwrap();
    let mut configuration = DatalogConfiguration::default();
    if cfg!(feature = "hoist-invariants") {
        configuration
            .seminaive
            .get_or_insert_with(|| syn::parse_quote!(::cq_datalog::passes::seminaive))
            .arguments
            .extend(quote!(hoist_invariants;));
    }
    let expected = configuration
        .resolve(DatalogConfiguration::defaults())
        .unwrap()
        .start(source)
        .unwrap();
    assert_eq!(expanded.to_string(), expected.to_string());
    assert!(expanded.to_string().contains("surface_if_let !"));
    assert!(expanded.to_string().contains("observe = (watch)"));
}

#[test]
fn configured_surface_gets_opaque_args_and_remaining_datalog_queue() {
    let source = source();
    let expanded = expand(quote! {
        pipeline {
            surface = [custom_surface(opaque(tokens))];
            cq = pipeline { plan = planner(no_reduce); };
        };
        #source
    })
    .unwrap()
    .to_string();
    assert!(expanded.starts_with("custom_surface !"));
    assert!(expanded.contains("arguments { opaque (tokens) }"));
    assert!(expanded.contains("planner (no_reduce)"));
    assert!(expanded.contains("cq_datalog :: passes :: stratify"));
}

#[test]
fn direct_protocol_rejects_wrong_authored_stage_and_missing_terminal() {
    let source = source();
    let wrong_stage =
        cq_stage::pass::<cq_lang_datalog_strata::Program, cq_lang_datalog_seminaive::Program>(
            quote!(pipeline {}; #source),
            |source, _| cq_datalog_seminaive::compile(source),
        );
    assert!(wrong_stage.to_string().contains("compile_error"));
    let missing_terminal = cq_stage::pass::<
        cq_lang_datalog_source::Program,
        cq_lang_datalog_strata::Program,
    >(quote!(pipeline {}; #source), |source, _| {
        let target = cq_datalog_stratify::compile(source)?;
        cq_datalog_stratify::check(source, &target)?;
        Ok(target)
    });
    assert!(missing_terminal.to_string().contains("compile_error"));
}

#[test]
fn default_pass_arguments_are_not_silently_ignored() {
    assert!(no_arguments(quote!()).is_ok());
    assert!(no_arguments(quote!(unexpected)).is_err());
    assert!(expand(quote!(pipeline { plan = planner; } struct Q;)).is_err());
}

#[test]
fn seminaive_driver_advice_is_explicit_and_composes_with_invariants() {
    use cq_datalog_seminaive::DriverPolicy;
    use syn::parse::Parser;
    let parsed = |tokens| {
        let arguments = seminaive_arguments.parse2(tokens).unwrap();
        (arguments.hoist, arguments.driver)
    };
    assert_eq!(parsed(quote!()), (false, DriverPolicy::WrittenOrder));
    assert_eq!(
        parsed(quote!(driver(delta_first); hoist_invariants;)),
        (true, DriverPolicy::DeltaFirst)
    );
    assert_eq!(
        parsed(quote!(hoist_invariants; driver(written_order);)),
        (true, DriverPolicy::WrittenOrder)
    );
    let planned = seminaive_arguments
        .parse2(quote!(
            driver(delta_first); plan(Cast, order(S@3, R)); plan(Step, delta(T@2), order(T@2, R));
        ))
        .unwrap();
    assert_eq!(planned.plans.len(), 2);
    assert_eq!(planned.plans[0].delta, None);
    assert_eq!(planned.plans[0].order[0].occurrence, Some(3));
    assert_eq!(planned.plans[1].delta.as_ref().unwrap().occurrence, Some(2));
    for invalid in [
        quote!(driver(unknown);),
        quote!(driver(delta_first, written_order);),
        quote!(driver(delta_first); driver(written_order);),
        quote!(hoist_invariants; hoist_invariants;),
        quote!(plan(Cast, order());),
        quote!(plan(Cast, delta(T@2));),
        quote!(plan(Cast, order(R), order(S));),
        quote!(plan(order(R));),
    ] {
        assert!(seminaive_arguments.parse2(invalid).is_err());
    }
}

#[test]
fn difference_advice_parses_difference_only_and_rejects_conflicts() {
    use cq_datalog_seminaive::Difference;
    use syn::parse::Parser;
    let planned = seminaive_arguments
        .parse2(quote!(
            plan(Cast, difference(at_merge));
            plan(Step, delta(T@2), order(T@2, R), difference(at(level 2)));
            plan(Join, order(R, S), min_driven(R, S), difference(at(level 1)));
        ))
        .unwrap();
    assert!(planned.plans[0].order.is_empty());
    assert_eq!(planned.plans[0].difference, Some(Difference::AtMerge));
    assert_eq!(planned.plans[1].difference, Some(Difference::At(2)));
    assert_eq!(planned.plans[2].difference, Some(Difference::At(1)));
    assert_eq!(planned.plans[2].min_driven.len(), 1);
    for invalid in [
        quote!(plan(Cast, difference(at_merge), difference(at_merge));),
        quote!(plan(Cast, difference(at_merge), difference(at(level 1)));),
        quote!(plan(Cast, difference(at(level 0)));),
        quote!(plan(Cast, difference(at(2)));),
        quote!(plan(Cast, difference(somewhere));),
        quote!(plan(Cast, min_driven(R, S), difference(at_merge));),
        quote!(plan(Cast,);),
    ] {
        assert!(seminaive_arguments.parse2(invalid).is_err());
    }
}

#[test]
fn invariant_arguments_reach_the_seminaive_pass() {
    use syn::parse::Parser;
    assert!(!invariant_arguments.parse2(quote!()).unwrap());
    assert!(
        invariant_arguments
            .parse2(quote!(hoist_invariants;))
            .unwrap()
    );
    assert!(invariant_arguments.parse2(quote!(unexpected;)).is_err());
    let source = source();
    let expanded = expand(quote! {
        arguments { hoist_invariants; };
        #source
    })
    .unwrap()
    .to_string();
    assert!(expanded.contains("seminaive (hoist_invariants ;)"));
}

#[test]
fn fork_rejects_an_incompatible_cq_terminal_printer() {
    let source: cq_lang_datalog_source::Program = syn::parse2(source()).unwrap();
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let seminaive = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&seminaive).unwrap();
    let config: DatalogConfiguration = syn::parse_quote! { pipeline {
        cq = pipeline { print = incompatible::push; };
    } };
    let queue = config.resolve(DatalogConfiguration::defaults()).unwrap();
    let fork = queue
        .passes
        .iter()
        .find(|pass| pass.path.segments.last().unwrap().ident == "fork")
        .unwrap();
    assert!(cq_datalog_fork::compile_with(&storage, fork.arguments.clone()).is_err());
}

#[test]
fn configuration_records_the_alias_declaration_for_independent_round_checks() {
    let source: cq_lang_datalog_source::Program = syn::parse2(source()).unwrap();
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let seminaive = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&seminaive).unwrap();
    let config: DatalogConfiguration = syn::parse_quote! { pipeline {
        terminals = [crate::alias::pull => pull, ::other::push => push];
        cq = pipeline { print = crate::alias::pull; };
    } };
    let queue = config.resolve(DatalogConfiguration::defaults()).unwrap();
    let fork = queue
        .passes
        .iter()
        .find(|pass| pass.path.segments.last().unwrap().ident == "fork")
        .unwrap();
    let target = cq_datalog_fork::compile_with(&storage, fork.arguments.clone()).unwrap();
    let replay: cq_lang_datalog_round::Program = syn::parse2(quote!(#target)).unwrap();
    assert_eq!(replay, target);
    cq_lang_datalog_round::contract::check(&replay).unwrap();
    let mut unlisted = replay.clone();
    unlisted.holes[0].pipeline.passes.last_mut().unwrap().path =
        syn::parse_quote!(crate::unlisted::pull);
    assert!(cq_lang_datalog_round::contract::check(&unlisted).is_err());
    let mut push = replay;
    push.holes[0].interface = cq_lang_datalog_round::HoleInterface::Push;
    assert!(cq_lang_datalog_round::contract::check(&push).is_err());
    let unlisted: DatalogConfiguration = syn::parse_quote! { pipeline {
        cq = pipeline { print = crate::alias::pull; };
    } };
    let queue = unlisted.resolve(DatalogConfiguration::defaults()).unwrap();
    let fork = queue
        .passes
        .iter()
        .find(|pass| pass.path.segments.last().unwrap().ident == "fork")
        .unwrap();
    assert!(cq_datalog_fork::compile_with(&storage, fork.arguments.clone()).is_err());
}

#[test]
fn configuration_records_batch_terminal_through_fork() {
    let source: cq_lang_datalog_source::Program = syn::parse2(source()).unwrap();
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let seminaive = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&seminaive).unwrap();
    let config: DatalogConfiguration = syn::parse_quote! { pipeline {
        terminals = [::cq_gpu_sequence::translate_arena => batch];
        cq = pipeline { print = ::cq_gpu_sequence::translate_arena; };
    } };
    let queue = config.resolve(DatalogConfiguration::defaults()).unwrap();
    let fork = queue
        .passes
        .iter()
        .find(|pass| pass.path.segments.last().unwrap().ident == "fork")
        .unwrap();
    let target = cq_datalog_fork::compile_with(&storage, fork.arguments.clone()).unwrap();
    assert!(!target.holes.is_empty());
    assert!(
        target
            .holes
            .iter()
            .all(|hole| hole.interface == cq_lang_datalog_round::HoleInterface::Batch)
    );
    let replay: cq_lang_datalog_round::Program = syn::parse2(quote!(#target)).unwrap();
    assert_eq!(target, replay);
}

#[test]
fn seminaive_accepts_step_and_min_driven_advice() {
    use syn::parse::Parser;
    let parsed = seminaive_arguments
        .parse2(quote!(
            plan(Step, order(R@0, S@1(y), S@1, T@2), min_driven(S@1, T@2));
            plan(Step, delta(R@0), order(R@0, T@2, S@1));
        ))
        .unwrap();
    assert_eq!(parsed.plans.len(), 2);
    assert_eq!(parsed.plans[0].order[1].columns.as_ref().unwrap()[0], "y");
    assert_eq!(parsed.plans[0].min_driven[0].len(), 2);
    assert_eq!(parsed.plans[1].delta.as_ref().unwrap().occurrence, Some(0));
}

#[test]
fn specialization_runs_after_stratify_and_after_hoisting() {
    let expanded = expand(source()).unwrap().to_string();
    assert!(expanded.contains("cq_datalog :: passes :: specialize"));
    let source: cq_lang_datalog_source::Program = syn::parse_quote! {
        struct Hoisted;
        relation Seed(x:i32,y:i32) = (seed);
        relation Edge(k:u8,x:i32,y:i32) = (edges);
        relation Block(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(*x,*y) :- Seed(x,y);
        Reach(*x,*z) :- Reach(x,y), Edge(1u8,y,z), !Block(z);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let specialized = cq_datalog_specialize::compile(&strata).unwrap();
    assert_eq!(specialized.source.views.len(), 1);
    let expected = cq_datalog_specialize::compile(
        &cq_datalog_stratify::invariants::compile(&strata).unwrap(),
    )
    .unwrap();
    let hoisted = hoist_invariants(&specialized).unwrap();
    assert_eq!(hoisted, expected);
    assert_eq!(hoisted.source.invariants.len(), 1);
    assert_eq!(hoist_invariants(&strata).unwrap(), cq_datalog_stratify::invariants::compile(&strata).unwrap());
}

/// Expand a `datalog!` invocation as rustc does, one default pass macro at a
/// time, and return the Round the printer receives.
fn macro_round(entry: proc_macro2::TokenStream) -> cq_lang_datalog_round::Program {
    let mut expansion = expand(entry).unwrap();
    loop {
        let invocation: syn::Macro = syn::parse2(expansion.clone())
            .unwrap_or_else(|error| panic!("{error}: {}", expansion.to_string().chars().take(2000).collect::<String>()));
        let path = invocation.path.to_token_stream().to_string();
        let packet = invocation.tokens;
        expansion = match path.as_str() {
            ":: cq_datalog :: passes :: surface_if_let" => surface_if_let_tokens(packet),
            ":: cq_datalog :: passes :: stratify" => stratify_tokens(packet),
            ":: cq_datalog :: passes :: specialize" => specialize_tokens(packet),
            ":: cq_datalog :: passes :: seminaive" => seminaive_tokens(packet),
            ":: cq_datalog :: passes :: storage" => storage_tokens(packet),
            ":: cq_datalog :: passes :: fork" => fork_tokens(packet),
            ":: cq_datalog :: passes :: print_rounds" => {
                let printer = |input: ParseStream<'_>| -> syn::Result<cq_lang_datalog_round::Program> {
                    for keyword in ["arguments", "context"] {
                        if input.fork().parse::<syn::Ident>().is_ok_and(|ident| ident == keyword) {
                            input.parse::<syn::Ident>()?;
                            input.parse::<proc_macro2::Group>()?;
                            input.parse::<Token![;]>()?;
                        }
                    }
                    input.parse::<cq_stage::Pipeline>()?;
                    input.parse::<Token![;]>()?;
                    input.parse()
                };
                return syn::parse::Parser::parse2(printer, packet).unwrap();
            }
            other => panic!("unexpected pass macro {other}"),
        };
    }
}

/// The in-process Round of `compile_round` is the macro path's Round.
fn same_round(configuration: proc_macro2::TokenStream, source: proc_macro2::TokenStream) {
    let by_macro = macro_round(quote!(#configuration #source));
    let entry: DatalogConfiguration = if configuration.is_empty() { DatalogConfiguration::default() } else { syn::parse2(configuration).unwrap() };
    let pipeline = entry.resolve_entry(false).unwrap();
    let in_process = cq_datalog_configuration::compile_round(&pipeline, source).unwrap();
    assert_eq!(in_process.to_token_stream().to_string(), by_macro.to_token_stream().to_string());
    assert!(in_process == by_macro);
}

/// The body of the `datalog!` invocation in `file`, without its pipeline slot
/// (`pipeline { $($pipeline)* }` of an engine macro).
fn datalog_body(file: &str) -> proc_macro2::TokenStream {
    use proc_macro2::TokenTree;
    fn find(tokens: proc_macro2::TokenStream) -> Option<proc_macro2::TokenStream> {
        let tokens: Vec<_> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            if let (TokenTree::Ident(name), Some(TokenTree::Punct(bang)), Some(TokenTree::Group(body))) = (token, tokens.get(at + 1), tokens.get(at + 2))
                && name == "datalog" && bang.as_char() == '!' {
                return Some(body.stream());
            }
            if let TokenTree::Group(group) = token && let Some(found) = find(group.stream()) {
                return Some(found);
            }
        }
        None
    }
    let body: Vec<_> = find(file.parse().unwrap()).expect("a datalog! invocation").into_iter().collect();
    assert!(matches!(&body[0], TokenTree::Ident(pipeline) if pipeline == "pipeline"));
    body.into_iter().skip(2).collect()
}

#[test]
fn in_process_round_is_the_macro_round_of_a_hoisted_predicate_view() {
    let source = quote! {
        struct Hoisted;
        relation E(x:i32,y:i32) = (e);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- E(x,y), where x > 0;
        R(*x,*z) :- R(x,y), E(y,z), where y != 3;
    };
    same_round(quote!(), source.clone());
    same_round(quote!(pipeline { seminaive = ::cq_datalog::passes::seminaive(driver(delta_first);); }), source);
}

#[test]
fn in_process_round_is_the_macro_round_of_doop() {
    // doop/engines/mini: `doop_engine!(run, pipeline {})`, the default pipeline.
    same_round(quote!(), datalog_body(include_str!("../../../../../applications/doop/shared/src/mini_engine.rs")));
}

/// Full ddisasm's sequential engine (`ddisasm-full/src/lib.rs`, feature `seq`).
#[test]
fn in_process_round_is_the_macro_round_of_full_ddisasm() {
    same_round(
        quote!(pipeline { seminaive = ::cq_datalog::passes::seminaive(driver(delta_first);); }),
        datalog_body(include_str!("../../../../../applications/ddisasm-full/src/generated.rs")),
    );
}

#[test]
fn in_process_rounds_run_only_default_passes() {
    let configuration: DatalogConfiguration = syn::parse_quote!(pipeline {
        storage_rewrites = [::custom::rewrite(argument)];
    });
    let pipeline = configuration.resolve_entry(false).unwrap();
    let error = cq_datalog_configuration::compile_round(&pipeline, source()).unwrap_err();
    assert!(error.to_string().contains(":: custom :: rewrite"), "{error}");
}

/// cq-cost's advised compile is the macro path's Round under the same
/// `plan(..)` advice (`driver(delta_first)`, the bridge's driver here).
fn same_advised_round(source: proc_macro2::TokenStream, advice: proc_macro2::TokenStream) {
    use cq_cost::export;
    use cq_cost_model::record;
    let configuration = record::Configuration {
        compiler_hash: record::sha256("macro-path advice identity"),
        target: record::Target::Cpu,
        invocation: "advised compile against the macro path".into(),
    };
    let input = export::compile_datalog_with_driver(
        &source.to_string(), configuration, cq_datalog_seminaive::DriverPolicy::DeltaFirst,
    ).unwrap();
    let plans: cq_cost::cost::advice::AdviceList = syn::parse2(advice.clone()).unwrap();
    assert!(!plans.0.is_empty());
    let bridged = cq_cost::cost::advice::compile_datalog_advice(&input, &plans.0).unwrap();
    let by_macro = macro_round(quote! {
        pipeline { seminaive = ::cq_datalog::passes::seminaive(driver(delta_first); #advice); }
        #source
    });
    assert_eq!(bridged.to_token_stream().to_string(), by_macro.to_token_stream().to_string());
    assert!(bridged == by_macro);
    // The advice took effect: the unadvised Round differs.
    let unadvised = macro_round(quote! {
        pipeline { seminaive = ::cq_datalog::passes::seminaive(driver(delta_first);); }
        #source
    });
    assert!(unadvised != by_macro);
}

#[test]
fn advised_rounds_are_the_macro_rounds_of_a_hoisted_predicate_view() {
    same_advised_round(
        quote! {
            struct Hoisted;
            relation E(x:i32,y:i32) = (e);
            relation R(x:i32,y:i32);
            output R;
            Seed: R(*x,*y) :- E(x,y), where x > 0;
            Step: R(*x,*z) :- R(x,y), E(y,z), where y != 3;
        },
        quote!(plan(Step, delta(R@0), order(E@1, R@0));),
    );
}

/// The measured full-ddisasm directive of `5c0404dd` (L1387's relocation load).
#[test]
fn advised_rounds_are_the_macro_rounds_of_full_ddisasm() {
    same_advised_round(
        datalog_body(include_str!("../../../../../applications/ddisasm-full/src/generated.rs")),
        quote!(plan(L1387_value_reg, delta(r_def_used_for_address), order(r_symbolic_expr_from_relocation, r_defined_symbol, r_simple_data_access_pattern, r_arch_memory_access, r_def_used_for_address));),
    );
}
