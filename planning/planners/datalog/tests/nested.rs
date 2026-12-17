use cq_cost::export::CheckInput;
use cq_cost_model::record::{self, Configuration, Target};
use cq_datalog_schedules::{host, library, relational::Realization};
use cq_lang_datalog_round::{self as round, Program};
use cq_schedule::symbolic::Bindings;
use cq_stage::Language;
use quote::{ToTokens, quote};

fn cpu() -> Configuration {
    Configuration {
        compiler_hash: record::sha256("registered host prefix test"),
        target: Target::Cpu,
        invocation: "nested schedule".into(),
    }
}

#[test]
fn closure_exports_the_same_valuations_through_fused_and_split_planners() {
    let source = "
        struct Closure;
        relation Edge(x:i32,y:i32) = (edges);
        relation Blocked(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Seed: Reach(*x,*y) :- Edge(x,y), where x > 0, !Blocked(x);
        Transitive: Reach(*x,*z) :- Reach(x,y), Reach(y,z), where x != 3;
    ";
    let pipeline = cq_datalog_configuration::DatalogConfiguration::default()
        .resolve_entry(false)
        .unwrap();
    let mut program = cq_datalog_configuration::compile_round(
        &pipeline, syn::parse_str(source).unwrap(),
    ).unwrap();
    let compiler = host::compiler().unwrap();
    let fused = host::export(&compiler, source, &program, cpu()).unwrap();
    fused.check().unwrap();
    assert!(fused.holes.iter().any(|h| matches!(h.origin, record::Origin::View { .. })));
    assert!(fused.holes.iter().any(|h| matches!(h.origin, record::Origin::NegativeKey { .. })));
    assert_eq!(fused, cq_cost::export::compile_datalog(source, cpu()).unwrap());

    for hole in &mut program.holes {
        let plan = hole.plan.unwrap();
        hole.pipeline.passes[plan].path = syn::parse_quote!(::mini_linq::passes::prefix_valuation);
        hole.pipeline.passes.insert(
            plan + 1,
            syn::parse_quote!(::cq_datalog::passes::lower_valuation),
        );
        hole.lower += 1;
    }
    let split = host::export(&compiler, source, &program, cpu()).unwrap();
    split.check().unwrap();
    assert_eq!(split.holes, fused.holes);
    assert_ne!(split.input_hash, fused.input_hash);

    // A key hole has no rule advice to expose a misplaced planning slot
    // through option parsing. The typed Ordering still has exactly one owner.
    let key = split.holes.iter()
        .position(|h| matches!(h.origin, record::Origin::NegativeKey { .. })).unwrap();
    let owner = program.holes[key].plan.unwrap();
    program.holes[key].plan = Some(owner + 1);
    assert!(host::export(&compiler, source, &program, cpu()).unwrap_err().to_string()
        .contains("did not report a checked valuation"));
    program.holes[key].plan = Some(owner);

    program.holes[0].plan = None;
    assert!(host::export(&compiler, source, &program, cpu()).unwrap_err().to_string()
        .contains("no planning invocation"));
}

const PATHS: &str = "
    struct Paths;
    relation Edge(x:i32,y:i32) = (edges);
    relation Reach(x:i32,y:i32);
    output Reach;
    Seed: Reach(*x,*y) :- Edge(x,y);
    Extend: Reach(*x,*z) :- Reach(x,y), Edge(y,z);
";

const DEVICE_GRAPH: &str = "fn(src) {
    d <- surface_if_let(src);
    s <- stratify(d);
    v <- specialize(s);
    i <- incremental[driver(delta_first);](v);
    l <- storage(i);
    ordered <- canonical[ordered](l);
    device <- device_storage[ratio(8)](ordered);
    rounds <- fork[
        cq = pipeline {
            ::mini_linq::passes::plan,
            ::mini_linq::passes::index_demands,
            ::mini_linq::passes::lower,
            ::cq_gpu_sequence::capture_constants,
            ::mini_linq::passes::select,
            ::cq_gpu_datalog::bind_inputs,
            ::cq_gpu_sequence::bind_runs,
            ::cq_gpu_sequence::select_catalog,
            ::mini_linq::passes::represent,
            ::cq_gpu_sequence::stage,
            ::mini_linq::passes::sequence,
            ::cq_gpu_sequence::decompose,
            ::cq_gpu_sequence::machine_grade,
            ::cq_gpu_sequence::translate_arena
        };
        plan = 0;
        lower = 2;
        terminals = [::cq_gpu_sequence::translate_arena => batch];
    ](device);
    bound <- bind_round[binding = ::cq_gpu_datalog::bind_inputs, head_cursor](rounds);
    return bound;
}";

const PARALLEL_GRAPH: &str = "fn(src) {
    d <- surface_if_let(src);
    s <- stratify(d);
    v <- specialize(s);
    i <- incremental[driver(delta_first);](v);
    l <- storage(i);
    keyed <- hasher[keyed](l);
    shards <- shard_storage[layouts(sharded)](keyed);
    rounds <- fork(shards);
    waves <- schedule[by_head, grain(32)](rounds);
    scans <- scan_policy[[{ variant { 1 } grain { 7 } inline_below { 9 } }]](waves);
    tasks <- partition[threshold = 17, grain = 5](scans);
    return tasks;
}";

#[test]
fn device_export_checks_the_recorded_binding_and_only_interprets_the_prefix() {
    let compiler = std::rc::Rc::new(host::compiler().unwrap());
    let lib = cq_datalog_schedules::with_compiler(compiler.clone()).unwrap();
    let build = lib.compile_graph::<proc_macro2::TokenStream, Program, _>((), DEVICE_GRAPH).unwrap();
    let mut program = build(PATHS.parse().unwrap()).unwrap();
    let export = |p: &Program| host::export(&compiler, PATHS, p, Configuration { target: Target::Gpu, ..cpu() });
    let input = export(&program).unwrap();
    input.check().unwrap();
    let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { unreachable!() };
    let recorded: Program = syn::parse_str(round).unwrap();
    cq_gpu_datalog_core::bindings::check(&recorded).unwrap();
    assert_eq!(recorded, program);
    assert!(host::export(&compiler, PATHS, &program, cpu()).is_err());

    let child = "fn(r) { z <- rule::physical[Seed, seed, fn(x) { return x; }](r); return z; }";
    let project = lib.search::<_, Program, _>((), child, || Ok(recorded.clone())).unwrap();
    assert!(project.replay(&Bindings::new()).unwrap_err().to_string().contains("host rule"));

    let slot = program.holes[0].binding.unwrap();
    program.holes[0].binding = Some(slot + 1);
    assert!(export(&program).unwrap_err().to_string().contains("binding invocation"));
    program.holes[0].binding = None;
    assert!(export(&program).unwrap_err().to_string().contains("missing GPU binding"));
    program.holes[0].binding = Some(slot);
    let plan = program.holes[0].plan.unwrap();
    program.holes[0].pipeline.passes[plan].path = syn::parse_quote!(other::plan);
    assert!(export(&program).unwrap_err().to_string().contains("unregistered compiler step"));
}

#[test]
fn parallel_export_observes_partitioned_scans_not_the_serial_queue() {
    let compiler = std::rc::Rc::new(host::compiler().unwrap());
    let lib = cq_datalog_schedules::with_compiler(compiler.clone()).unwrap();
    let build = lib.compile_graph::<proc_macro2::TokenStream, cq_datalog_partition::ShardedProgram, _>(
        (), PARALLEL_GRAPH,
    ).unwrap();
    let mut program = build(PATHS.parse().unwrap()).unwrap().round;
    let export = |p: &Program| host::export(&compiler, PATHS, p, Configuration { target: Target::CpuPar, ..cpu() });
    let input = export(&program).unwrap();
    input.check().unwrap();
    assert!(!program.execution.is_empty());
    for task in &program.execution {
        let normal: round::cq::Program = syn::parse_str(&input.holes[task.hole].normalized_cq).unwrap();
        assert!(normal.declarations.iter().any(|decl| decl.name == task.binding));
    }
    assert!(host::export(&compiler, PATHS, &program, cpu()).is_err());
    assert!(host::export(&compiler, PATHS, &program, Configuration { target: Target::Gpu, ..cpu() }).is_err());
    let hole = &mut program.holes[0];
    hole.binding = Some(hole.lower + 1);
    assert!(export(&program).unwrap_err().to_string().contains("cannot have a device binding"));
}

// DDisasm-inspired live-variable and definition propagation across strata.
fn analysis() -> Program {
    let build = library()
        .unwrap()
        .compile_graph::<proc_macro2::TokenStream, Program, _>(
            (),
            "fn(src) { d <- surface_if_let(src); s <- stratify(d); v <- specialize(s);
         i <- incremental[driver(delta_first);](v); l <- storage(i); r <- fork(l); return r; }",
        )
        .unwrap();
    build(quote! {
        struct DefUse;
        relation Next(b:u32,c:u32) = (next);
        relation Killed(b:u32,v:u32) = (killed);
        relation Use(b:u32,p:u32,v:u32) = (uses);
        relation Last(b:u32,d:u32,v:u32) = (last);
        relation Live(b:u32,v:u32,q:u32);
        relation Prior(p:u32,b:u32,v:u32);
        relation DefUseAt(d:u32,v:u32,p:u32);
        output DefUseAt;
        Start: Live(*b,*v,*p) :- Use(b,p,v);
        Propagate: Live(*b,*v,*p) :- Next(b,c), Live(c,v,p), !Killed(b,v);
        Follow: Prior(*p,*c,*v) :- Use(b,p,v), Next(b,c), Live(c,v,_);
        Def: DefUseAt(*d,*v,*p) :- Last(b,d,v), Live(b,v,p);
        L1003: DefUseAt(*d,*v,*q) :- Prior(p,b,v), DefUseAt(d,v,p), Live(b,v,q);
    })
    .unwrap()
}

const NESTED: &str = "fn(r) {
    v <- rule::structures[L1003, delta(DefUseAt), access <- {default, buffered}; match access {
        default => { fn(x) { return x; } }
        buffered => { fn(x) { y <- cq::lookahead[batch(32)](x); return y; } }
    }](r);
    return v;
}";

#[test]
fn region_lowers_physical_to_the_same_checked_structures_residual() {
    use cq_stage_schedule::RegionInput;
    use cq_lang_structures::physical::Program as Physical;
    use cq_schedule::contract::Pass;

    let mut compiler = host::compiler().unwrap();
    compiler.region::<Physical, host::StructuresBoundary>("selection").unwrap();
    compiler.region::<cq_lang_ix::ra::Program, host::PhysicalBoundary>("early").unwrap();
    assert!(compiler.region::<Physical, host::PhysicalBoundary>("invalid").is_err());
    let mut lib = cq_datalog_schedules::with_compiler(compiler).unwrap();
    lib.pass::<RegionInput<Physical>, Realization, (), _>("select_for_rule", |_, args| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        Ok(|_: &(), _: &mut ()| {
            Ok(Pass::checked(
                |_, input: &RegionInput<Physical>| Ok(input.program.check()?),
                |input, _| {
                    let (p, s) = cq_structure_selection::compile_with_consumer(
                        &input.program, Default::default(), input.consumer.as_ref(),
                    )?;
                    Ok(Realization::new(p, s))
                },
                |_, _, result| Ok(result.check()?),
            ))
        })
    }).unwrap();
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("To schedule **across** stages").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0;
    let parent = analysis();
    let run = |source, receipt: &Bindings| {
        lib.search::<_, Program, _>((), source, || Ok(parent.clone())).unwrap().replay(receipt)
    };
    let reference = run(NESTED, &[("access".into(), "buffered".into())].into()).unwrap();
    assert_ne!(reference, parent);
    let selected = run(graph, &Bindings::new()).unwrap();
    assert_eq!(selected, reference);
    assert_eq!(selected.to_token_stream().to_string(), reference.to_token_stream().to_string());
    let wrong = graph.replace("rule::selection", "rule::early");
    assert!(lib.search::<Program, Program, _>((), &wrong, || panic!("link first")).is_err());
}

#[test]
fn ranking_sees_the_whole_round_and_replay_changes_just_the_selected_version() {
    let lib = library().unwrap();
    let parent = analysis();
    let search = || {
        lib.search::<_, Program, _>((), NESTED, || Ok(parent.clone()))
            .unwrap()
    };
    let mut visits = 0;
    let (receipt, chosen) = search()
        .select(&Bindings::new(), |result| {
            visits += 1;
            round::check_rewrite(&parent, result)?;
            Ok(result == &parent) // prefer a changed implementation, independent of arm names
        })
        .unwrap();
    assert_eq!(visits, 2);
    assert_eq!(receipt["access"], "buffered");
    assert_eq!(search().replay(&receipt).unwrap(), chosen);
    assert_eq!(
        search()
            .replay(&[("access".into(), "default".into())].into())
            .unwrap(),
        parent
    );
    let updates: Vec<_> = chosen
        .holes
        .iter()
        .zip(&parent.holes)
        .filter(|(x, y)| x != y)
        .collect();
    assert_eq!(updates.len(), 1);
    let (after, before) = updates[0];
    let facts = before.planning.as_ref().unwrap();
    assert_eq!(facts.rule, "L1003");
    assert_eq!(facts.delta, Some(1));
    assert_eq!(after.planning, before.planning);
    assert_eq!(after.cq, before.cq);
    assert!(search().replay(&Bindings::new()).is_err());
    let printed = chosen.to_token_stream();
    let loaded = syn::parse2::<Program>(printed).unwrap();
    let reenter = "fn(r) { z <- rule::structures[L1003, delta(DefUseAt), fn(x) { return x; }](r); return z; }";
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), reenter, || Ok(p.clone()))
            .unwrap()
            .replay(&Bindings::new())
    };
    assert_eq!(replay(&loaded).unwrap(), loaded);
    let mut stale = loaded;
    let pass = stale
        .holes
        .iter_mut()
        .flat_map(|h| &mut h.pipeline.passes)
        .find(|op| op.path == syn::parse_quote!(::cq_datalog::passes::restore_structures))
        .unwrap();
    pass.arguments = quote!("old";);
    assert!(
        replay(&stale)
            .unwrap_err()
            .to_string()
            .contains("changed since scheduling")
    );
}

#[test]
fn dependent_provider_search_replays_both_boundaries_and_rejects_stale_physical() {
    let lib = library().unwrap();
    let parent = analysis();
    let graph = "fn(r) {
        p <- rule::physical[L1003, delta(DefUseAt@1), fn(x) {
            y <- cq::materialize(x); return y;
        }](r);
        z <- rule::structures[L1003, delta(DefUseAt), index <- {default, runs}; match index {
            default => { fn(x) { return x; } }
            runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
        }](p);
        return z;
    }";
    let search = || {
        lib.search::<_, Program, _>((), graph, || Ok(parent.clone()))
            .unwrap()
    };
    let mut candidates = Vec::new();
    let (pins, best) = search()
        .select(&Bindings::new(), |candidate| {
            round::check_rewrite(&parent, candidate)?;
            candidates.push(candidate.clone());
            Ok(candidate
                .holes
                .iter()
                .map(|h| h.pipeline.passes.len())
                .sum::<usize>())
        })
        .unwrap();
    assert_eq!(candidates.len(), 2);
    assert_ne!(candidates[0], candidates[1]);
    assert_eq!(search().replay(&pins).unwrap(), best);
    let chosen = search()
        .replay(&[("index".into(), "runs".into())].into())
        .unwrap();
    let mut loaded = syn::parse2::<Program>(chosen.to_token_stream()).unwrap();
    let reenter = "fn(r) { z <- rule::structures[L1003, delta(DefUseAt), fn(x) { return x; }](r); return z; }";
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), reenter, || Ok(p.clone()))
            .unwrap()
            .replay(&Bindings::new())
    };
    assert_eq!(replay(&loaded).unwrap(), loaded);
    let pass = loaded
        .holes
        .iter_mut()
        .flat_map(|h| &mut h.pipeline.passes)
        .find(|op| op.path == syn::parse_quote!(::cq_datalog::passes::restore_physical))
        .unwrap();
    pass.arguments = quote!("stale";);
    assert!(
        replay(&loaded)
            .unwrap_err()
            .to_string()
            .contains("Physical input changed")
    );
}

#[test]
fn one_parameter_can_control_two_boundaries_without_cross_products() {
    let parent = analysis();
    let lib = library().unwrap();
    let program = "policy <- {native, local};
        fn(r) {
            p <- rule::physical[L1003, delta(DefUseAt), match policy {
                native => { fn(x) { return x; } }
                local => { fn(x) { y <- cq::materialize(x); return y; } }
            }](r);
            z <- rule::structures[L1003, delta(DefUseAt), match policy {
                native => { fn(x) { return x; } }
                local => {
                    layout <- {ordinary, runs};
                    match layout {
                        ordinary => { fn(x) { return x; } }
                        runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
                    }
                }
            }](p);
            return z;
        }";
    let space = || {
        lib.search::<_, Program, _>((), program, || Ok(parent.clone()))
            .unwrap()
    };
    let mut results = Vec::new();
    space()
        .select(&Bindings::new(), |p| {
            results.push(p.clone());
            Ok(())
        })
        .unwrap();
    let native = Bindings::from([("policy".into(), "native".into())]);
    let local = Bindings::from([("policy".into(), "local".into())]);
    let runs = Bindings::from([("layout".into(), "runs".into())]);
    let (receipt, selected) = space().select(&runs, |_| Ok(())).unwrap();
    assert_eq!(receipt["policy"], "local");
    assert_eq!(space().replay(&native).unwrap(), parent);
    assert_eq!(space().replay(&receipt).unwrap(), selected);
    assert!(space().replay(&local).is_err());
    let mut extra = native;
    extra.extend(runs);
    assert!(space().replay(&extra).is_err());
    assert_eq!(results.len(), 3);
    assert!(results.contains(&parent) && results.contains(&selected));
    assert_ne!(selected, parent);
    assert_eq!(
        results
            .iter()
            .filter(|p| **p != parent && **p != selected)
            .count(),
        1
    );
}

#[test]
fn compiler_links_by_checked_ports_not_the_position_or_last_identifier() {
    use cq_datalog_schedules::with_compiler;
    use round::cq;
    let mut parent = analysis();
    let hole = parent
        .holes
        .iter()
        .position(|h| h.planning.as_ref().is_some_and(|p| p.rule == "L1003"))
        .unwrap();
    let h = &mut parent.holes[hole];
    h.pipeline
        .passes
        .insert(0, syn::parse_quote!(::mini_linq::passes::observe_cq));
    h.plan = h.plan.map(|i| i + 1);
    h.lower += 1;
    parent.check().unwrap();
    let mut custom = host::compiler().unwrap();
    let observe = |x: &cq::Program, args, _: &mut cq_stage_schedule::Context| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        Ok(x.clone())
    };
    let path: syn::Path = syn::parse_quote!(::mini_linq::passes::observe_cq);
    custom.stages.step(path.clone(), observe).unwrap();
    assert!(custom.stages.step(path, observe).is_err());
    let lib = with_compiler(custom).unwrap();
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), NESTED, || Ok(p.clone()))
            .unwrap()
            .replay(&[("access".into(), "buffered".into())].into())
    };
    let scheduled = replay(&parent).unwrap();
    assert_ne!(scheduled, parent);
    assert_eq!(scheduled.holes[hole].lower, parent.holes[hole].lower);
    parent.holes[hole].pipeline.passes[0] = syn::parse_quote!(other::observe_cq);
    assert!(
        replay(&parent)
            .unwrap_err()
            .to_string()
            .contains("unregistered compiler step")
    );
    parent.holes[hole].pipeline.passes[0] = syn::parse_quote!(::mini_linq::passes::select);
    assert!(
        replay(&parent)
            .unwrap_err()
            .to_string()
            .contains("input type mismatch")
    );
}

#[test]
fn selected_prefix_controls_storage_and_final_coverage() {
    use cq_datalog_configuration::passes;
    use cq_datalog_schedules::with_compiler;
    use round::{cq, demands};
    let mut compiler = host::compiler().unwrap();
    // The two application implementations choose opposite join orders.
    // Both lower through MiniLinq's actual checked CQ / VO / RA passes.
    for (path, reverse) in [
        (syn::parse_quote!(app::forward), false),
        (syn::parse_quote!(app::backward), true),
    ] {
        compiler.stages.step(path, move |source: &cq::Program, args, ctx| {
            let mut atoms: Vec<_> = source.query.body.iter().enumerate().filter_map(|(i, item)| {
                let cq::BodyItem::Positive { atom } = item else { return None };
                let name = &atom.relation;
                let pos = syn::Index::from(i);
                Some(quote!(#name @ #pos))
            }).collect();
            if reverse { atoms.reverse(); }
            let opts = syn::parse2(quote!(no_reduce, order(#(#atoms),*), #args))?;
            let (cq, vo) = cq_planning::prefix_valuation(source, &opts)?;
            let input = passes::Ordering::new(cq, vo);
            let mut planning = None;
            let algebra = passes::lower_valuation(&input, quote!(), &mut planning)?;
            ctx.report(|| demands::from_algebra(
                &algebra, &input.cq, &input.valuation, &planning.as_ref().unwrap().steps,
            ))?;
            ctx.planning = planning;
            ctx.report(|| Ok(input))?;
            Ok(algebra)
        }).unwrap();
    }
    compiler.stages.step(syn::parse_quote!(app::unreported), |source: &cq::Program, args, _| {
        cq_planning::compile_prefix(source, &syn::parse2(args)?)
    }).unwrap();
    let compiler = std::rc::Rc::new(compiler);
    let lib = with_compiler(std::rc::Rc::clone(&compiler)).unwrap();
    let input: round::incremental::source::Program = syn::parse_quote! {
        struct Joins;
        relation Left(a:i32) = (left);
        relation Pair(a:i32,b:i32) = (pairs);
        relation Right(b:i32) = (right);
        relation Out(a:i32,b:i32);
        output Out;
        First: Out(*a,*b) :- Left(a), Pair(a,b), Right(b);
        Second: Out(*a,*b) :- Left(a), Pair(a,b), Right(b);
    };
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Lookup requirements of a selected join").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0;
    let run = |graph| lib.compile_graph::<_, Program, _>((), graph).unwrap()(input.clone());
    let result = run(graph).unwrap();
    let source = input.to_token_stream().to_string();
    let export = |program: &Program| host::export(&compiler, &source, program, cpu());
    let mixed = export(&result).unwrap();
    mixed.check().unwrap();
    let mut invalid = result.clone();
    let second = &mut invalid.holes[1];
    let plan = second.plan.unwrap();
    second.pipeline.passes[plan].path = syn::parse_quote!(unknown::backward);
    assert!(export(&invalid).unwrap_err().to_string().contains("unregistered compiler step"));
    invalid.holes[1].pipeline.passes[plan].path = syn::parse_quote!(app::unreported);
    assert!(export(&invalid).unwrap_err().to_string().contains("did not report a checked valuation"));
    for (variant, key) in [(0, 0), (1, 1)] {
        let demand = result.storage.demands.iter()
            .find(|d| d.variant == variant && d.relation == "Pair").unwrap();
        assert_eq!(demand.columns, [key]);
        assert_eq!(result.storage.layouts[demand.index].columns[0], key);
    }
    let changed = graph.replacen("app::backward", "app::forward", 1);
    assert!(run(&changed).unwrap_err().to_string().contains("CK-DL-LookupDemand"));
    let unknown = graph.replace("app::backward", "unknown::backward");
    assert!(run(&unknown).unwrap_err().to_string().contains("unregistered compiler step"));
    let missing = graph.replace("app::backward", "app::unreported");
    assert!(run(&missing).unwrap_err().to_string().contains("did not report lookup"));

    // Price the joint result: the same Pair access in both rules shares
    // one layout. Neither compiler step needs to know the other's order.
    let shared = graph.replace("app::backward", "app::forward");
    let alternatives = format!("order <- {{mixed, shared}}; match order {{
        mixed => {{ {graph} }} shared => {{ {shared} }}
    }}");
    let search = || lib.search::<_, Program, _>((), &alternatives, || Ok(input.clone())).unwrap();
    let price = |p: &Program| Ok(p.storage.layouts.iter().filter(|l| l.relation == "Pair").count());
    let (receipt, winner) = search().select(&Bindings::new(), price).unwrap();
    assert_eq!(receipt["order"], "shared");
    assert_eq!(price(&winner).unwrap(), 1);
    let shared = export(&winner).unwrap();
    // Fork may also rename layouts; compare actual source read order,
    // not just different serialized identifiers.
    let forward = |hole: &record::Hole| {
        hole.occurrences[0].vo_steps[0] < hole.occurrences[2].vo_steps[0]
    };
    assert!(forward(&mixed.holes[0]));
    assert!(!forward(&mixed.holes[1]));
    assert!(forward(&shared.holes[1]));
    assert_ne!(mixed.holes[1].checked_vo, shared.holes[1].checked_vo);
    assert_eq!(price(&result).unwrap(), 2);
    assert_eq!(search().replay(&receipt).unwrap(), winner);
    let forced = Bindings::from([("order".into(), "mixed".into())]);
    assert_eq!(search().select(&forced, price).unwrap().1, result);
}

#[test]
fn child_is_typed_when_linked_and_checked_against_its_parent_when_run() {
    let mut lib = library().unwrap();
    let wrong = NESTED.replace("cq::lookahead[batch(32)]", "specialize");
    assert!(
        lib.search::<Program, Program, _>((), &wrong, || panic!("not linked"))
            .is_err()
    );
    let parent = analysis();
    for invalid in [
        "L1003, seed",
        "Missing, seed",
        "L1003, delta(Live)",
        "L1003, delta(DefUseAt@0)",
    ] {
        let graph = NESTED.replace("L1003, delta(DefUseAt)", invalid);
        assert!(
            lib.search::<_, Program, _>((), &graph, || Ok(parent.clone()))
                .unwrap()
                .replay(&[("access".into(), "default".into())].into())
                .is_err(),
            "{invalid}"
        );
    }
    // Even an independently registered optimizer that returns a well-formed
    // but unrelated realization cannot change the calling query's Physical.
    lib.optimization::<Realization, Realization, ()>("foreign", |_, _| {
        Ok(cq_schedule::contract::Optimization::checked(
            |_, source: &Realization| Ok(source.check()?),
            |_, _, _| {
                let physical: cq_lang_structures::physical::Program = syn::parse_quote!(physical {
                    relation Other(a:i64); r = pipe rename Other {a -> z};
                    result = let canon project r keep {z}; return result as answer(z);
                });
                cq_schedule::symbolic::Search::pure(physical)
            },
            |_, _, physical| Ok(physical.check()?),
            |physical, _| {
                let annotations = cq_structure_selection::compile(&physical)?;
                Ok(Realization::new(physical, annotations))
            },
            |_, _, _, other| Ok(other.check()?),
        ))
    })
    .unwrap();
    let graph = NESTED.replace("cq::lookahead[batch(32)]", "foreign");
    assert!(
        lib.search::<_, Program, _>((), &graph, || Ok(parent.clone()))
            .unwrap()
            .replay(&[("access".into(), "buffered".into())].into())
            .is_err()
    );
}
