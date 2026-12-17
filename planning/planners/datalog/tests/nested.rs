use cq_datalog_schedules::{library, relational::Realization};
use cq_lang_datalog_round::{self as round, Program};
use cq_schedule::symbolic::Bindings;
use cq_stage::Language;
use quote::{ToTokens, quote};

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
    use cq_datalog_schedules::{compiler, with_compiler};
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
    let mut custom = compiler::host().unwrap();
    let observe = |x: &cq::Program, args, _: &mut compiler::Context| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        Ok(x.clone())
    };
    let path: syn::Path = syn::parse_quote!(::mini_linq::passes::observe_cq);
    custom.step(path.clone(), observe).unwrap();
    assert!(custom.step(path, observe).is_err());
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
    lib.optimization::<Realization, Realization, (), _>("foreign", |_, _| {
        Ok(|_: &(), _: Realization| {
            let physical = syn::parse_quote!(physical {
                relation Other(a:i64); r = pipe rename Other {a -> z};
                result = let canon project r keep {z}; return result as answer(z);
            });
            let annotations = cq_structure_selection::compile(&physical).unwrap();
            let other = Realization::new(physical, annotations);
            other.check().unwrap();
            cq_schedule::symbolic::Search::pure(other)
        })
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
