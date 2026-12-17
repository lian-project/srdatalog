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
