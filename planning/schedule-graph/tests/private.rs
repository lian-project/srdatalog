//! Graph.PackedRows, with no dependency on a compiler or cost model.
use cq_schedule::{
    contract::{Optimization, Pass},
    symbolic::{Bindings, Error},
};
use cq_schedule_graph::Library;
use std::fmt::Write;
use syn::parse::{ParseStream, Parser};

struct Batch(bool, Vec<u8>);
struct Rows(Vec<u8>);
struct Chunks(usize, usize);
#[derive(Debug, PartialEq)]
struct Packed(bool, usize, usize);

fn reject(msg: &str) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), msg)
}

fn library() -> syn::Result<Library> {
    let mut package = Library::<()>::default();
    package.constant("first", true)?;
    package.constant("last", false)?;
    package.pass::<Rows, Chunks, usize, _>("layout", |names, args| {
        let first = *names.value::<bool>(args)?;
        Ok(move |_: &usize, _: &mut ()| {
            Ok(Pass::checked(
                |&goal, rows: &Rows| {
                    if rows.0.len() != goal {
                        return Err(reject("wrong count"));
                    }
                    Ok(())
                },
                move |rows, _| {
                    let n = rows.0.len();
                    Ok(if first { Chunks(n, 0) } else { Chunks(0, n) })
                },
                |&goal, _, chunks| {
                    if chunks.0 + chunks.1 != goal {
                        return Err(reject("lost rows"));
                    }
                    Ok(())
                },
            ))
        })
    })?;
    package.optimization::<Batch, Packed, (bool, usize)>("pack", |names, args| {
        let child = (|p: ParseStream| names.subgraph::<Rows, Chunks, usize>(p)).parse2(args)?;
        Ok(Optimization::nested(
            |&goal, Batch(tag, rows)| {
                if (tag, rows.len()) != goal {
                    return Err(reject("wrong batch"));
                }
                Ok((rows.len(), rows, tag))
            },
            move |count, rows: Vec<u8>| child(count, Box::new(move || Ok(Rows(rows.clone())))),
            |_, &tag, Chunks(head, tail)| Ok((Packed(tag, head, tail), head)),
            |_, &tag, &head, packed| {
                if head == 0 || tag != packed.0 {
                    return Err(reject("invalid head"));
                }
                Ok(())
            },
        ))
    })?;
    let mut lib = Library::default();
    lib.install("rows", package)?;
    Ok(lib)
}

#[test]
fn lowering_a_private_layout_requires_the_selected_split_and_sole_owner() -> syn::Result<()> {
    use cq_schedule_graph::Backend;
    use std::rc::Rc;

    struct Sink;
    impl Backend for Sink {
        type Error = syn::Error;
        type Context<'a> = [u8];
        type Goal = ();
        type Plan = Chunks;
        type Program = usize;
        type Output = Vec<u8>;
        const GOAL: () = ();
        const GRAPH: &'static str = "fn(layout) { n <- prefix(layout); return n; }";

        fn check(n: &usize, plan: &Chunks) -> syn::Result<()> {
            if *n != plan.0 { return Err(reject("wrong split")); }
            Ok(())
        }
        fn emit(rows: &[u8], plan: Chunks, n: usize) -> syn::Result<Vec<u8>> {
            if plan.0.checked_add(plan.1) != Some(rows.len()) {
                return Err(reject("wrong extent"));
            }
            Ok(rows[..n].to_vec())
        }
    }

    let mut lib = Library::<()>::default();
    for (name, prefix) in [("prefix", true), ("suffix", false)] {
        lib.pass::<Rc<Chunks>, usize, (), _>(name, move |_, args| {
            syn::parse2::<syn::parse::Nothing>(args)?;
            Ok(move |_: &(), _: &mut ()| Ok(Pass::checked(
                |_, plan: &Rc<Chunks>| Ok(plan.0 + plan.1),
                move |plan, _| Ok(if prefix { plan.0 } else { plan.1 }),
                |_, total, n| if n <= total { Ok(()) } else { Err(reject("bad split")) },
            )))
        })?;
    }
    let lower = lib.compile_backend::<Sink>(Sink::GRAPH)?;
    let rows = &[1, 2, 3][..];
    let plan = Rc::new(Chunks(2, 1));
    assert!(lower(rows, Rc::clone(&plan)).unwrap_err().to_string().contains("retained"));
    assert_eq!(lower(rows, plan)?, [1, 2]);
    let wrong = lib.compile_backend::<Sink>(&Sink::GRAPH.replace("prefix", "suffix"))?;
    assert!(wrong(rows, Rc::new(Chunks(2, 1))).unwrap_err().to_string().contains("wrong split"));
    Ok(())
}

#[test]
fn total_maps_use_evaluated_keys_and_domain_order() -> syn::Result<()> {
    let mut lib = Library::<()>::default();
    for (name, key) in [("a", 0u8), ("b", 1), ("c", 2), ("alias", 1), ("other", 3)] {
        lib.constant(name, key)?;
    }
    lib.constant("on", true)?;
    lib.constant("off", false)?;
    let names = lib.names("test", &[]);
    let table = |text: &str| names.table::<_, bool, _>(text.parse().unwrap(), [0u8, 1, 2]);
    assert_eq!(table("c => off, a => on, alias => on")?, [true, true, false]);
    for invalid in [
        "a => on, b => off, alias => on",
        "a => on, b => off, other => on",
        "a => on, b => off",
        "a => on, b => off, c => a",
    ] {
        assert!(table(invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn constructors_resolve_nested_terms_in_their_own_package() -> syn::Result<()> {
    let mut caller = Library::<()>::default();
    caller.constant("seed", 3u32)?;
    caller.constructor("step", |names, args| Ok(names.evaluate::<u32>(args)? + 1))?;
    let mut other = Library::default();
    other.constant("seed", 5u32)?;
    other.constructor("step", |names, args| Ok(names.evaluate::<u32>(args)? * 2))?;
    other.constructor("number", |_, args| {
        syn::parse2::<syn::LitInt>(args)?.base10_parse::<u32>()
    })?;
    let mut lib = Library::default();
    lib.constant("seed", 99u32)?;
    lib.install("caller", caller)?;
    lib.install("other", other)?;
    let names = lib.names("caller::op", &[]);
    let eval = |source: &str| names.evaluate::<u32>(source.parse().unwrap());
    assert_eq!(eval("step(seed)")?, 4);
    assert_eq!(eval("other::step(step(seed))")?, 20);
    assert_eq!(eval("other::step(caller::step(seed))")?, 8);
    assert_eq!(eval("step(other::number(41))")?, 42);
    assert!(eval("number(41)").is_err());
    Ok(())
}

#[test]
fn constructors_are_checked_before_elaboration() -> syn::Result<()> {
    let mut lib = Library::<()>::default();
    lib.constant("seed", 3u32)?;
    lib.constructor::<u32>("fail", |_, _| panic!("invalid call was elaborated"))?;
    assert!(lib.constant("fail", false).is_err());
    assert!(lib.constructor("seed", |_, _| Ok(true)).is_err());
    assert!(lib.extension("fail").is_err());
    let names = lib.names("op", &[]);
    for source in ["seed", "fail()"] {
        let err = names.evaluate::<bool>(source.parse().unwrap()).unwrap_err();
        assert!(err.to_string().contains("has type u32, expected bool"));
    }
    for source in [
        "", "seed()", "seed x", "fail", "fail[]", "fail{}", "fail()()", "fail() x", "missing()",
    ] {
        assert!(
            names.evaluate::<u32>(source.parse().unwrap()).is_err(),
            "{source}"
        );
    }
    assert!(names.value::<u32>("fail()".parse().unwrap()).is_err());
    Ok(())
}

#[test]
fn constructor_subgraphs_inherit_enclosing_parameters() -> syn::Result<()> {
    use cq_schedule::symbolic::{Expression, Search};
    use std::rc::Rc;

    type Run = Rc<dyn Fn() -> Search<'static, Chunks, syn::Error>>;
    let mut lib = library()?;
    lib.constructor::<Run>("run", |names, args| {
        let child = (|p: ParseStream| names.subgraph::<Rows, Chunks, usize>(p)).parse2(args)?;
        Ok(Rc::new(move || child(1, Box::new(|| Ok(Rows(vec![0]))))))
    })?;
    let program = (|p: ParseStream| {
        cq_schedule_graph::parameters(p, &[], |scope| {
            let run = lib.names("op", scope).evaluate::<Run>(p.parse()?)?;
            Ok(Expression::<_, syn::Error>::generate(move || Ok(run.clone())))
        })
    })
    .parse_str(
        "placement <- {a,b}; run(match placement {
            a => { fn(r) { c <- rows::layout[first](r); return c; } }
            b => { fn(r) { c <- rows::layout[last](r); return c; } }
        })",
    )?
    .reusable();
    for (label, expected) in [("a", (1, 0)), ("b", (0, 1))] {
        let receipt = Bindings::from([("placement".into(), label.into())]);
        let Chunks(head, tail) = program().bind(|run| run()).replay(&receipt).unwrap();
        assert_eq!((head, tail), expected);
    }
    Ok(())
}

#[test]
fn guide_graph_replays_the_checked_child_trace() {
    let graph = include_str!("../../../doc/pipeline.md")
        .split_once("### Compiler-independent graphs")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let lib = library().unwrap();
    let bad = graph.replace("b <- rows::layout[last](r); return b;", "return r;");
    assert!(
        lib.search::<Batch, Packed, _>((true, 1usize), &bad, || panic!("before linking"))
            .is_err()
    );
    let mut proof = String::from(
        "From Stdlib Require Import List.\nFrom Calculus Require Graph Symbolic.\nImport ListNotations.\n",
    );
    for tag in [false, true] {
        for n in 0..=3usize {
            let run = || {
                lib.search::<_, Packed, _>((tag, n), graph, || Ok(Batch(tag, vec![0; n])))
                    .unwrap()
            };
            for (index, label) in ["first", "last"].into_iter().enumerate() {
                let receipt = Bindings::from([("placement".into(), label.into())]);
                let result = run().replay(&receipt);
                let expected = if n > 0 && index == 0 {
                    let packed = result.unwrap();
                    assert_eq!(packed, Packed(tag, n, 0));
                    let (actual, selected) = run().select(&receipt, |x| Ok(x.2)).unwrap();
                    assert_eq!(actual, receipt);
                    assert_eq!(selected, packed);
                    format!("Some (({}, ({}, {})), [0])", packed.0, packed.1, packed.2)
                } else {
                    assert!(
                        matches!(result, Err(Error::Evaluation(e)) if e.to_string() == "invalid head")
                    );
                    assert!(
                        run()
                            .select::<usize>(&receipt, |_| panic!("priced rejected parent"))
                            .is_err()
                    );
                    "None".into()
                };
                writeln!(proof, "Example packed_{tag}_{n}_{index} : Symbolic.resolve _ (@Graph.propose _ _ _ _ _ Graph.PackedRows.pack ({tag},{n}) ({tag}, repeat 0 {n})) [(0,{index})] = {expected}. Proof. reflexivity. Qed.").unwrap();
            }
        }
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_GRAPH") {
        std::fs::write(path, proof).unwrap();
    }
}
