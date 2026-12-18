use cq_schedule::{
    contract::Optimization,
    policy::{Mode, PlanError, plan, plan_with_receipt},
    symbolic::{Bindings, Error, Expression, Search},
};
use cq_schedule_graph::{Backend, Library};
use std::{cell::Cell, rc::Rc};

// Fill twelve cells. The planner chooses a row length; the compiler unrolls
// a private vector loop into stores, none of which may cross a row boundary.
struct Row(usize);
struct Fill;

fn reject(message: &str) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), message)
}

impl Backend for Fill {
    type Error = syn::Error;
    type Context<'a> = Cell<usize>;
    type Goal = usize;
    type Plan = Row;
    type Program = Vec<usize>;
    type Output = (usize, Vec<usize>);
    const GOAL: usize = 12;
    const GRAPH: &'static str = "fn(row) { stores <- unroll(row); return stores; }";

    fn check(stores: &Vec<usize>, row: &Row) -> syn::Result<()> {
        if stores.iter().any(|&width| width == 0 || row.0 % width != 0) {
            return Err(reject("store crosses a row"));
        }
        Ok(())
    }

    fn emit(calls: &Cell<usize>, row: Row, stores: Vec<usize>) -> syn::Result<Self::Output> {
        calls.set(calls.get() + 1);
        Ok((row.0, stores))
    }
}

fn library() -> syn::Result<Library> {
    struct Loop {
        lanes: usize,
        trips: usize,
    }

    let mut lib = Library::<()>::default();
    lib.optimization::<Rc<Row>, Vec<usize>, usize>("unroll", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(Optimization::checked(
            |_, row: &Rc<Row>| Ok(row.0),
            |&cells, row, _| {
                let arms = [1usize, 2, 4]
                    .into_iter()
                    .filter(|&lanes| lanes <= row.0)
                    .map(|lanes| {
                        let body = Expression::generate(move || {
                            Ok(Loop {
                                lanes,
                                trips: cells / lanes,
                            })
                        });
                        (lanes.to_string(), body)
                    })
                    .collect();
                Expression::choose("lanes".into(), arms).unwrap().into()
            },
            |_, &width, body| {
                if body.lanes > width {
                    return Err(reject("vector exceeds row length"));
                }
                Ok(body.lanes * body.trips)
            },
            |body, _| Ok(vec![body.lanes; body.trips]),
            |cells, _, extent, stores| {
                if extent != cells || stores.iter().sum::<usize>() != *extent {
                    return Err(reject("incomplete fill"));
                }
                Ok(())
            },
        ))
    })?;
    Ok(lib)
}

fn rows<'a>() -> Search<'a, Rc<Row>, syn::Error> {
    Expression::choose(
        "row".into(),
        [2usize, 4]
            .into_iter()
            .map(|n| {
                let row = Expression::generate(move || Ok(Rc::new(Row(n))));
                (n.to_string(), row)
            })
            .collect(),
    )
    .unwrap()
    .into()
}

#[test]
fn row_and_vector_loop_share_one_budget_and_receipt() -> syn::Result<()> {
    let lib = library()?;
    let graph = include_str!("../../../doc/pipeline.md")
        .split_once("### Searching backend implementations")
        .unwrap().1.split_once("```text\n")
        .unwrap().1.split_once("```").unwrap().0;
    let compile = lib.search_backend::<Fill>(graph)?;
    let calls = Cell::new(0);
    let run = |pins, mode| {
        let replay = matches!(mode, Mode::Replay(_));
        plan_with_receipt(
            rows().bind(|row| compile(row)).constrain(pins),
            mode,
            |_| Ok(true),
            |packet| {
                assert!(!replay, "repriced the saved program");
                Ok(packet.plan().0 + packet.program().len())
            },
            |packet| packet.emit(&calls),
            |(row, stores)| (row, stores),
        )
    };
    // Two loop choices for row 2, three for row 4. Never emit a partial winner.
    let limited = run(Bindings::new(), Mode::Search { limit: 4 });
    assert!(matches!(limited, Err(PlanError::Limit(4))));
    assert_eq!(calls.get(), 0);

    let pins = Bindings::from([("row".into(), "4".into()), ("lanes".into(), "2".into())]);
    let (_, manual) = run(pins, Mode::Search { limit: 1 }).unwrap();
    assert_eq!(manual, (4, vec![2; 6]));
    assert_eq!(calls.get(), 1);

    let (receipt, best) = run(Bindings::new(), Mode::Search { limit: 5 }).unwrap();
    assert_eq!(best, (4, vec![4; 3]));
    assert_eq!(receipt.bindings["row"], "4");
    assert_eq!(receipt.bindings["lanes"], "4");
    assert_eq!(calls.get(), 2);
    let (_, replayed) = run(Bindings::new(), Mode::Replay(receipt)).unwrap();
    assert_eq!(replayed, best);
    assert_eq!(calls.get(), 3);
    Ok(())
}

#[test]
fn valid_extent_is_not_a_certificate_for_the_row_or_ownership() -> syn::Result<()> {
    let lib = library()?;
    let compile = lib.search_backend::<Fill>(Fill::GRAPH)?;
    let calls = Cell::new(0);
    let pair = Bindings::from([("lanes".into(), "2".into())]);
    for mode in [Mode::Search { limit: 1 }, Mode::Replay(pair.clone())] {
        let invalid = plan(
            compile(Rc::new(Row(3))).constrain(pair.clone()),
            mode,
            |_| panic!("assessed a crossing store"),
            |_| -> syn::Result<usize> { panic!("priced a crossing store") },
            |packet| packet.emit(&calls),
        );
        assert!(matches!(invalid, Err(PlanError::Search(Error::Evaluation(e)))
            if e.to_string() == "store crosses a row"));
    }

    let alias = Rc::new(Row(2));
    let retained = plan(
        compile(Rc::clone(&alias)).constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |packet| Ok(packet.program().len()),
        |packet| packet.emit(&calls),
    );
    assert!(matches!(retained, Err(PlanError::Residual(e)) if e.to_string().contains("retained")));
    assert_eq!(Rc::strong_count(&alias), 1);
    assert_eq!(calls.get(), 0);
    Ok(())
}
