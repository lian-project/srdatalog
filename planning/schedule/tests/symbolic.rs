use cq_schedule::symbolic::{Bindings, Error, Expression, Search};
use std::cell::Cell;

fn bindings(pairs: &[(&str, &str)]) -> Bindings {
    pairs.iter().map(|&(k, v)| (k.into(), v.into())).collect()
}

type Expr<T> = Expression<'static, T, &'static str>;
fn value<T: Copy + 'static>(x: T) -> Expr<T> {
    Expression::generate(move || Ok(x))
}
fn layout() -> Expr<u32> {
    Expr::choose(
        "storage".into(),
        vec![
            ("heap".into(), value(20)),
            (
                "runs".into(),
                Expr::choose(
                    "runs::fanout".into(),
                    vec![("four".into(), value(4)), ("two".into(), value(2))],
                )
                .unwrap(),
            ),
        ],
    )
    .unwrap()
}
fn scans() -> Expr<bool> {
    Expr::choose(
        "scan".into(),
        vec![
            ("reverse".into(), value(false)),
            ("forward".into(), value(true)),
        ],
    )
    .unwrap()
}

#[test]
fn lazy_parameter_visits_only_matching_prefixes_and_respects_the_global_limit() {
    use cq_schedule::policy::{self, Mode, PlanError};
    use std::ops::ControlFlow::*;
    let visits = Cell::new(0);
    let tree = || {
        Search::<u32, &str>::trie("path".into(), (0, 0), |(depth, n)| {
            visits.set(visits.get() + 1);
            if depth == 24 {
                Break(n)
            } else {
                Continue(vec![
                    ("a".into(), (depth + 1, n * 2)),
                    ("b".into(), (depth + 1, n * 2 + 1)),
                ])
            }
        })
    };
    let last = bindings(&[("path", &"b".repeat(24))]);
    assert_eq!(tree().replay(&last), Ok((1 << 24) - 1));
    assert_eq!(visits.get(), 25);
    visits.set(0);
    let result = policy::plan(
        tree().constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |n| Ok(*n),
        |_| -> Result<(), _> { panic!("published a partial minimum") },
    );
    assert!(matches!(result, Err(PlanError::Limit(2))));
    assert!(visits.get() < 32);
    for bad in ["a", &"b".repeat(25), "c"] {
        assert!(tree().replay(&bindings(&[("path", bad)])).is_err());
    }
}

#[test]
fn lazy_labels_can_prefix_another_label_but_not_duplicate_it() {
    use std::ops::ControlFlow::*;
    let make = |nested| {
        Search::<_, &str>::trie("name".into(), 0, move |n| match n {
            0 => Continue(vec![("inline(".into(), 1), ("inline".into(), 2)]),
            1 => Continue(vec![("x)".into(), 3)]),
            2 if nested => Continue(vec![("(x)".into(), 4)]),
            _ => Break(n),
        })
    };
    let pin = bindings(&[("name", "inline(x)")]);
    assert_eq!(make(false).replay(&pin), Ok(3));
    assert_eq!(make(false).replay(&bindings(&[("name", "inline")])), Ok(2));
    assert!(matches!(make(true).replay(&pin), Err(Error::Binding(_))));
    assert!(matches!(
        make(false).bind(|_| make(false)).replay(&pin),
        Err(Error::Binding(_))
    ));
}

#[test]
fn conditional_product_and_nonprefix_pins() {
    let p = layout()
        .pair(scans())
        .then(|(n, forward)| Ok(if forward { n } else { n * 3 }));
    let space = p.constrain(Bindings::new()).unwrap();
    let results: Vec<_> = space
        .candidates()
        .map(|b| space.replay(&b).unwrap())
        .collect();
    assert_eq!(results, [20, 60, 4, 12, 2, 6]);
    let pin = bindings(&[("runs::fanout", "two")]);
    let pinned = layout().pair(scans()).constrain(pin).unwrap();
    let chosen = pinned
        .select(pinned.candidates(), |(_, forward)| Ok(*forward))
        .unwrap();
    assert_eq!(
        chosen.0,
        bindings(&[
            ("storage", "runs"),
            ("runs::fanout", "two"),
            ("scan", "reverse")
        ])
    );
    assert_eq!(chosen.1, (2, false));
    assert!(
        pinned
            .replay(&bindings(&[("storage", "heap"), ("scan", "reverse")]))
            .is_err()
    );
    assert!(
        layout()
            .constrain(bindings(&[("storage", "heap"), ("runs::fanout", "four")]))
            .is_err()
    );
}

#[test]
fn proposals_cannot_skip_validation_or_break_ties_by_order() {
    let space = layout().constrain(Bindings::new()).unwrap();
    let all: Vec<_> = space.candidates().collect();
    let a = space.select(all.iter().cloned(), |_| Ok(1)).unwrap();
    let b = space.select(all.into_iter().rev(), |_| Ok(1)).unwrap();
    assert_eq!(a, b);
    assert_eq!(space.replay(&a.0).unwrap(), a.1);
    let reordered = Expr::choose(
        "storage".into(),
        vec![
            (
                "runs".into(),
                Expr::choose(
                    "runs::fanout".into(),
                    vec![("two".into(), value(2)), ("four".into(), value(4))],
                )
                .unwrap(),
            ),
            ("heap".into(), value(20)),
        ],
    )
    .unwrap()
    .constrain(Bindings::new())
    .unwrap();
    for key in space.candidates() {
        assert_eq!(reordered.replay(&key), space.replay(&key));
    }
    let calls = Cell::new(0);
    for bad in [
        Bindings::new(),
        bindings(&[("storage", "runs")]),
        bindings(&[("storage", "gone")]),
        bindings(&[("storage", "heap"), ("runs::fanout", "two")]),
        bindings(&[("storage", "heap"), ("other", "typo")]),
    ] {
        assert!(matches!(
            space.select([bad], |_| {
                calls.set(calls.get() + 1);
                Ok(0)
            }),
            Err(Error::Binding(_))
        ));
    }
    assert_eq!(calls.get(), 0);
    assert!(space.select([], |_| Ok(0)).is_err());
    assert!(layout().pair(layout()).constrain(Bindings::new()).is_err());
    assert!(layout().constrain(bindings(&[("absent", "two")])).is_err());
    assert!(
        Expr::choose(
            "k".into(),
            vec![("a".into(), value(1)), ("a".into(), value(2))]
        )
        .is_err()
    );
}

#[test]
fn dependent_receipts_are_exact_and_search_is_not_greedy() {
    let starts = Cell::new(0);
    let plans = || {
        layout().bind(|n| {
            starts.set(starts.get() + 1);
            if n == 20 {
                Search::pure(20)
            } else {
                Search::from(scans().then(move |forward| Ok(if forward { n * 10 } else { 10 - n })))
            }
        })
    };
    let mut scored = Vec::new();
    let (best, cost) = plans()
        .select(&Bindings::new(), |v| {
            scored.push(*v);
            Ok(*v)
        })
        .unwrap();
    assert_eq!(scored, [20, 40, 6, 20, 8]);
    assert_eq!(starts.get(), 3);
    assert_eq!(cost, 6);
    assert_eq!(
        best,
        bindings(&[
            ("storage", "runs"),
            ("runs::fanout", "four"),
            ("scan", "reverse")
        ])
    );
    assert_eq!(plans().replay(&best), Ok(cost));
    assert_eq!(starts.get(), 4);
    let (pinned, _) = plans()
        .select(&bindings(&[("scan", "forward")]), |v| Ok(*v))
        .unwrap();
    assert_eq!(pinned["runs::fanout"], "two");
    for receipt in [
        bindings(&[("storage", "heap"), ("scan", "forward")]),
        bindings(&[("storage", "runs"), ("runs::fanout", "two")]),
        bindings(&[("scan", "reverse"), ("runs::fanout", "four")]),
        bindings(&[("storage", "heap"), ("typo", "two")]),
    ] {
        assert!(matches!(plans().replay(&receipt), Err(Error::Binding(_))));
    }
    let invalid = bindings(&[("scan", "absent")]);
    assert!(matches!(
        plans().select(&invalid, |_| -> Result<u8, _> {
            panic!("priced a path missing its pin")
        }),
        Err(Error::Binding(_))
    ));
}

#[test]
fn binds_preserve_receipts_and_propagate_errors() {
    fn next(n: u32) -> Search<'static, u32, &'static str> {
        scans()
            .then(move |forward| Ok(if forward { n } else { n + 1 }))
            .into()
    }
    fn finish(n: u32) -> Search<'static, u32, &'static str> {
        Search::lift(if n == 3 {
            Err("failed check")
        } else {
            Ok(n * 10)
        })
    }
    let static_space = layout().pair(scans()).constrain(Bindings::new()).unwrap();
    for b in static_space.candidates() {
        let (n, _) = static_space.replay(&b).unwrap();
        let scan = bindings(&[("scan", &b["scan"])]);
        assert_eq!(
            Search::pure(n).bind(next).replay(&scan),
            next(n).replay(&scan)
        );
        let p = || layout().bind(next);
        assert_eq!(p().bind(Search::pure).replay(&b), p().replay(&b));
        assert_eq!(
            p().bind(finish).replay(&b),
            layout().bind(|n| next(n).bind(finish)).replay(&b)
        );
    }
    assert_eq!(
        layout()
            .bind(next)
            .bind(finish)
            .select(&Bindings::new(), |n| Ok(*n)),
        Err(Error::Evaluation("failed check"))
    );
    assert!(matches!(
        layout()
            .bind(|_| layout().into())
            .select(&Bindings::new(), |x| Ok(*x)),
        Err(Error::Binding(_))
    ));
    let winner = layout()
        .bind(next)
        .select(&Bindings::new(), |_| Ok(0))
        .unwrap();
    // The canonical receipt order is independent of depth-first traversal.
    assert_eq!(winner.0, static_space.candidates().min().unwrap());
}

#[test]
fn scoped_setup_and_continuation_failures_reach_the_caller() {
    let message = String::from("setup failed");
    let failed = Search::<(), _>::scoped(|scope| scope.run(Search::lift(Err(message.as_str()))));
    assert_eq!(
        failed.then(|_| -> Result<(), _> { panic!("ran after setup failure") })
            .replay(&Bindings::new()),
        Err(Error::Evaluation("setup failed"))
    );
    let invalid = Search::<(), &str>::scoped(|scope| scope.run(Search::invalid("bad link")));
    assert_eq!(
        invalid.replay(&bindings(&[("unlinked", "arm")])),
        Err(Error::Binding("bad link".into()))
    );
    let choices = Search::scoped(|scope| scope.run(scans().into()));
    assert_eq!(
        choices.select(&Bindings::new(), |_| Err::<u32, _>("failed price")),
        Err(Error::Evaluation("failed price"))
    );
}

#[test]
fn an_inactive_key_can_be_consumed_by_a_later_computation() {
    let plans = || {
        layout().bind(|size| {
            if size == 20 {
                Expr::choose("runs::fanout".into(), vec![("eight".into(), value(8))])
                    .unwrap()
                    .into()
            } else {
                Search::pure(size)
            }
        })
    };
    let mut scored = Vec::new();
    let winner = plans()
        .select(&Bindings::new(), |n| {
            scored.push(*n);
            Ok(std::cmp::Reverse(*n))
        })
        .unwrap();
    assert_eq!(scored, [8, 4, 2]);
    let exact = bindings(&[("storage", "heap"), ("runs::fanout", "eight")]);
    assert_eq!(winner, (exact.clone(), 8));
    assert_eq!(plans().replay(&exact), Ok(8));
    let pins = bindings(&[("runs::fanout", "eight")]);
    assert_eq!(plans().select(&pins, |_| Ok(())), Ok(winner));
    assert!(
        plans()
            .replay(&bindings(&[("storage", "runs"), ("runs::fanout", "eight")]))
            .is_err()
    );
}

#[test]
fn disjoint_domains_share_a_receipt_key_without_leaking_pins() {
    let build = || {
        Expr::choose(
            "outer".into(),
            vec![
                (
                    "a".into(),
                    Expr::choose(
                        "inner".into(),
                        vec![("shared".into(), value(1)), ("left".into(), value(2))],
                    )
                    .unwrap(),
                ),
                (
                    "b".into(),
                    Expr::choose(
                        "inner".into(),
                        vec![("shared".into(), value(3)), ("right".into(), value(4))],
                    )
                    .unwrap(),
                ),
                ("c".into(), value(5)),
            ],
        )
        .unwrap()
    };
    let pins = bindings(&[("inner", "shared")]);
    let space = build().constrain(pins.clone()).unwrap();
    let offered: Vec<_> = space
        .candidates()
        .map(|b| space.replay(&b).unwrap())
        .collect();
    assert_eq!(offered, [1, 3]);
    assert!(space.replay(&bindings(&[("outer", "c")])).is_err());
    let mut seen = Vec::new();
    let (receipt, selected) = Search::from(build())
        .select(&pins, |n| {
            seen.push(*n);
            Ok(std::cmp::Reverse(*n))
        })
        .unwrap();
    assert_eq!(seen, offered);
    assert_eq!(selected, 3);
    assert_eq!(Search::from(build()).replay(&receipt), Ok(3));
    let left = build().constrain(bindings(&[("inner", "left")])).unwrap();
    assert_eq!(
        left.candidates().collect::<Vec<_>>(),
        [bindings(&[("outer", "a"), ("inner", "left")])]
    );
    assert!(
        build()
            .constrain(bindings(&[("outer", "b"), ("inner", "left")]))
            .is_err()
    );
}

#[test]
fn checked_outcomes_are_restricted_before_ranking() {
    fn plans() -> Expr<u32> {
        Expr::choose(
            "mode".into(),
            vec![
                ("a".into(), Expression::generate(|| Err("bad prefix"))),
                (
                    "b".into(),
                    Expr::choose(
                        "width".into(),
                        vec![("one".into(), value(1)), ("two".into(), value(2))],
                    )
                    .unwrap(),
                ),
            ],
        )
        .unwrap()
    }
    let pins = bindings(&[("width", "two")]);
    let space = plans().constrain(pins.clone()).unwrap();
    let expected = space.select(space.candidates(), |n| Ok(*n)).unwrap();
    assert_eq!(expected.1, 2);
    let search = || plans().bind(Search::pure);
    assert_eq!(search().select(&pins, |n| Ok(*n)), Ok(expected.clone()));
    assert_eq!(search().replay(&expected.0), Ok(2));
    assert_eq!(
        search().select(&Bindings::new(), |n| Ok(*n)),
        Err(Error::Evaluation("bad prefix"))
    );
    assert_eq!(
        search().replay(&bindings(&[("mode", "a")])),
        Err(Error::Evaluation("bad prefix"))
    );
    assert!(matches!(
        search().replay(&bindings(&[("mode", "a"), ("width", "two")])),
        Err(Error::Binding(_))
    ));
    let never = |_: &u32| -> Result<u32, &'static str> { panic!("ineligible plan priced") };
    assert_eq!(search().select_where(&pins, |_| Ok(false), never), Ok(None));
    assert_eq!(search().validate(&expected.0, |n| Ok(*n == 2)), Ok(Some(2)));
    assert_eq!(search().validate(&expected.0, |_| Ok(false)), Ok(None));
    assert_eq!(
        search().validate(&expected.0, |_| Err("broken constraint")),
        Err(Error::Evaluation("broken constraint"))
    );
    assert_eq!(
        search().validate(&bindings(&[("mode", "a")]), |_| panic!("checked failure")),
        Err(Error::Evaluation("bad prefix"))
    );
    assert!(matches!(
        search().validate(&pins, |_| panic!("checked incomplete receipt")),
        Err(Error::Binding(_))
    ));
    assert_eq!(
        search().select_where(&pins, |_| Err("broken constraint"), never),
        Err(Error::Evaluation("broken constraint"))
    );
    assert_eq!(
        search().select(&pins, |_| Err::<u32, _>("broken price")),
        Err(Error::Evaluation("broken price"))
    );
}

#[test]
fn checked_failures_are_not_discarded_by_ranking() {
    let plans = layout()
        .then(|n| if n == 2 { Err("unsupported") } else { Ok(n) })
        .constrain(Bindings::new())
        .unwrap();
    assert_eq!(
        plans.select(plans.candidates(), |n| Ok(*n)),
        Err(Error::Evaluation("unsupported"))
    );
    let only = plans
        .select(plans.candidates().take(1), |n| Ok(*n))
        .unwrap();
    assert_eq!(only.1, 20);
    assert_eq!(
        plans.select([only.0], |_| Err::<u32, _>("missing measurement")),
        Err(Error::Evaluation("missing measurement"))
    );
}
