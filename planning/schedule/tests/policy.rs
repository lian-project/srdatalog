use cq_schedule::{
    policy::{Alternatives, Mode, PlanError, Progress, Residualize, Work, anytime, plan, plan_with_receipt},
    symbolic::{Bindings, Error, Expression, Search, Space},
};
use std::{cell::Cell, fmt::Write};

/// An independent backend. Two probes can share the cost of a single
/// build. Choosing each probe locally would instead pay 6 + 6 for scans.
#[test]
fn dependent_shared_cost_and_checked_arithmetic() {
    let choices = || Alternatives::new(false).extend([true]);
    let pairs = choices().bind(|first| choices().map(move |second| (first, second)));
    let work = |probe| {
        if probe {
            Work::local(1).require("index")
        } else {
            Work::local(6)
        }
    };
    let best = pairs.select(|&(a, b)| work(a).combine(work(b)).quote(|_| Some(8)));
    assert_eq!(
        (best.value, best.incumbent_cost, best.cost),
        ((true, true), Some(12), Some(10))
    );
    assert_eq!(work(true).quote(|_| None), None);
    assert_eq!(
        Work::local(u64::MAX)
            .combine(work(false))
            .quote(|_| Some(0)),
        None
    );
    assert_eq!(Work::local(u64::MAX).require(0).quote(|_| Some(1)), None);
    let pinned = choices()
        .pin(Some(true))
        .select(|&probe| work(probe).quote(|_| None));
    assert!(pinned.value);
    let rejected = choices().try_select::<u64, _>(|&x| if x { Err("bad offer") } else { Ok(None) });
    assert_eq!(rejected.err(), Some("bad offer"));
}

#[test]
fn named_offers_require_a_stable_injective_label() {
    let choices = || Alternatives::new(1).extend([2, 1]);
    assert!(choices().named::<()>("slot".into(), |_| "same".into()).is_err());
    let mut next = 0;
    assert!(choices().named::<()>("slot".into(), |_| {
        next += 1;
        next.to_string()
    }).is_err());
    assert!(choices().named::<()>("".into(), ToString::to_string).is_err());
    assert!(choices().pin(Some(3)).named::<()>("slot".into(), |_| String::new()).is_err());
    let single = choices().pin(Some(3)).named::<()>("slot".into(), ToString::to_string).unwrap();
    let replay = |x| Search::from(single).replay(&x);
    assert!(matches!(replay([("slot".into(), "3".into())].into()), Err(Error::Binding(_))));
}

struct Width(usize);
impl Residualize for Width {
    type Error = &'static str;
    type Output = u8;
    fn residualize(self) -> Result<u8, Self::Error> {
        if self.0 != 32 {
            return Err("unrepresentable width");
        }
        Ok((self.0 * 2) as u8)
    }
}

fn sizes<'a>() -> Expression<'a, Width, &'static str> {
    Expression::choose(
        "size".into(),
        [8, 32]
            .into_iter()
            .map(|n: usize| (n.to_string(), Expression::generate(move || Ok(Width(n)))))
            .collect(),
    )
    .unwrap()
}

fn widths(pin: Option<usize>) -> Space<'static, Width, &'static str> {
    let pins = pin
        .into_iter()
        .map(|n| ("size".into(), n.to_string()))
        .collect();
    sizes().constrain(pins).unwrap()
}

fn branches<'a>() -> Search<'a, Width, &'static str> {
    Expression::choose(
        "strategy".into(),
        vec![
            ("fixed".into(), Expression::generate(|| Ok(false))),
            ("tuned".into(), Expression::generate(|| Ok(true))),
        ],
    )
    .unwrap()
    .bind(|tuned| {
        if tuned {
            sizes().into()
        } else {
            Search::pure(Width(4))
        }
    })
}

#[test]
fn failure_and_limit_are_not_fallbacks() {
    let limited = plan(
        widths(None),
        Mode::Search { limit: 1 },
        |_| panic!("checked before limit"),
        |_| Ok(0),
        |_| panic!("emitted"),
    );
    assert_eq!(limited, Err::<(Bindings, ()), _>(PlanError::Limit(1)));
    let rejected = plan(
        widths(None),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |w| Ok(w.0),
        Residualize::residualize,
    );
    assert_eq!(rejected, Err(PlanError::Residual("unrepresentable width")));
    let failed = plan(
        widths(None),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |w| {
            if w.0 == 32 { Err("unpriced") } else { Ok(0) }
        },
        Residualize::residualize,
    );
    assert_eq!(
        failed,
        Err(PlanError::Search(Error::Evaluation("unpriced")))
    );
    let stale = plan(
        widths(Some(32)),
        Mode::Replay(Bindings::new()),
        |_| panic!("checked a stale receipt"),
        |_| Ok(0),
        Residualize::residualize,
    );
    assert!(matches!(stale, Err(PlanError::Search(Error::Binding(_)))));
}

#[test]
fn eligibility_precedes_pricing_and_emission_in_both_modes() {
    let (receipt, byte) = plan(
        widths(None),
        Mode::Search { limit: 2 },
        |w| Ok(w.0 >= 16),
        |w| {
            assert_eq!(w.0, 32);
            Ok(w.0)
        },
        Residualize::residualize,
    )
    .unwrap();
    assert_eq!(byte, 64);
    for mode in [Mode::Search { limit: 2 }, Mode::Replay(receipt.clone())] {
        let rejected = plan(
            widths(None),
            mode,
            |w| Ok(w.0 < 8),
            |_| -> Result<usize, _> { panic!("priced rejected plan") },
            |_| -> Result<u8, _> { panic!("emitted rejected plan") },
        );
        assert_eq!(rejected, Err(PlanError::Empty));
    }
    for mode in [Mode::Search { limit: 2 }, Mode::Replay(receipt)] {
        let failed = plan(
            widths(None),
            mode,
            |_| Err("missing capacity"),
            |_| -> Result<usize, _> { panic!("priced after error") },
            |_| -> Result<u8, _> { panic!("emitted after error") },
        );
        assert_eq!(failed, Err(PlanError::Search(Error::Evaluation("missing capacity"))));
    }
}

#[test]
fn dependent_budget_counts_only_matching_terminals_before_assessment() {
    let visited = Cell::new(0);
    let checked = Cell::new(0);
    let mut priced = 0;
    let limited = plan(
        branches()
            .then(|w| {
                visited.set(visited.get() + 1);
                Ok(w)
            })
            .constrain(Bindings::new()),
        Mode::Search { limit: 1 },
        |w| {
            checked.set(checked.get() + 1);
            Ok(w.0 == 4)
        },
        |w| {
            assert_eq!(w.0, 4);
            priced += 1;
            Ok(0)
        },
        |_| -> Result<(), _> { panic!("emitted a partial winner") },
    );
    assert_eq!(limited, Err(PlanError::Limit(1)));
    assert_eq!((visited.get(), checked.get(), priced), (2, 1, 1));

    let rejected = plan(
        branches().constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(false),
        |_| -> Result<(), _> { panic!("priced a rejected plan") },
        Residualize::residualize,
    );
    assert_eq!(rejected, Err(PlanError::Limit(2)));

    let pins = Bindings::from([("size".into(), "32".into())]);
    let (receipt, byte) = plan(
        branches()
            .then(|w| if w.0 == 4 { Err("fixed failed") } else { Ok(w) })
            .constrain(pins),
        Mode::Search { limit: 1 },
        |_| Ok(true),
        |w| Ok(w.0),
        Residualize::residualize,
    )
    .unwrap();
    assert_eq!(byte, 64);
    assert_eq!(receipt["strategy"], "tuned");
    assert_eq!(receipt["size"], "32");

    let absent = plan(
        branches().constrain(Bindings::from([("size".into(), "7".into())])),
        Mode::Search { limit: 0 },
        |_| panic!("checked a path missing the pin"),
        |_| Ok(0),
        Residualize::residualize,
    );
    assert_eq!(absent, Err(PlanError::Empty));
}

#[test]
fn anytime_stops_without_forcing_an_overflow_witness() {
    for limit in 0..=4 {
        let visited = Cell::new(0);
        let result = anytime(
            branches().then(|w| {
                visited.set(visited.get() + 1);
                Ok(w)
            }).constrain(Bindings::new()),
            limit,
            |w| Ok(w.0 > 4),
            |w| { assert_ne!(w.0, 4); Ok(w.0) },
            |w| Ok(w.0),
        ).unwrap();
        assert_eq!(visited.get(), limit.min(3));
        assert_eq!(result.complete, limit > 3);
        if limit < 2 {
            assert_eq!(result.incumbent, None);
        } else {
            let (b, width) = result.incumbent.unwrap();
            assert_eq!(width, if limit == 2 { 32 } else { 8 });
            assert_eq!(branches().replay(&b).unwrap().0, width);
        }
    }
    let empty = anytime(widths(None), 3, |_| Ok(false), |_| Ok(0), Residualize::residualize);
    assert_eq!(empty, Ok(Progress { complete: true, incumbent: None }));
    for limit in 0..=3 {
        let result = anytime(widths(None), limit, |_| Ok(true), |_| Ok(0), |w| Ok(w.0)).unwrap();
        assert_eq!(result.complete, limit > 2);
        // Host proposals visit canonical label order: "32" before "8".
        assert_eq!(result.incumbent.map(|(_, w)| w), (limit > 0).then_some(32));
    }
}

#[test]
fn anytime_never_falls_back_after_a_reached_error() {
    let invalid = || sizes().bind(|w| {
        if w.0 == 8 { Search::invalid("broken domain") } else { Search::pure(w) }
    }).constrain(Bindings::new());
    let first = anytime(invalid(), 1, |_| Ok(true), |_| Ok(0), |w| Ok(w.0)).unwrap();
    assert_eq!(first.incumbent.unwrap().1, 32);
    let reached = anytime(invalid(), 2, |_| Ok(true), |_| Ok(0), |w| Ok(w.0));
    assert_eq!(reached, Err(PlanError::Search(Error::Binding("broken domain".into()))));
    let failed = anytime(widths(None), 2, |_| Ok(true),
        |w| if w.0 == 8 { Err("price") } else { Ok(0) }, |w| Ok(w.0));
    assert_eq!(failed, Err(PlanError::Search(Error::Evaluation("price"))));
    let failed = anytime(widths(None), 2,
        |w| if w.0 == 8 { Err("predicate") } else { Ok(true) }, |_| Ok(0), |w| Ok(w.0));
    assert_eq!(failed, Err(PlanError::Search(Error::Evaluation("predicate"))));
    let failed = anytime(widths(None), 2, |_| Ok(true), |w| Ok(w.0), Residualize::residualize);
    assert_eq!(failed, Err(PlanError::Residual("unrepresentable width")));
}

#[test]
fn scoped_choices_share_the_outer_budget_and_receipt() {
    let prepared = Cell::new(0);
    let visited = Cell::new(0);
    let build = || {
        let prepared = &prepared;
        let visited = &visited;
        sizes().bind(move |Width(n)| {
            Search::scoped(move |scope| {
                prepared.set(prepared.get() + 1);
                let widths = [n, n * 2, n * 4];
                let scale = Expression::choose(
                    "scale".into(),
                    (0..widths.len())
                        .map(|i| (i.to_string(), Expression::generate(move || Ok(i))))
                        .collect(),
                )
                .unwrap();
                let choices = scale.then(|i| {
                    visited.set(visited.get() + 1);
                    Ok(widths[i])
                });
                scope.run(choices.into())
            })
        })
    };
    let limited = plan(
        build().constrain(Bindings::new()),
        Mode::Search { limit: 1 },
        |_| Ok(true),
        |&width| Ok(width),
        |_| -> Result<(), _> { panic!("emitted a partial winner") },
    );
    assert_eq!(limited, Err(PlanError::Limit(1)));
    // The second leaf hits the limit, skipping both its sibling and the next parent.
    assert_eq!((prepared.get(), visited.get()), (1, 2));

    let pins = Bindings::from([("scale".into(), "2".into())]);
    let (receipt, width) = build().select(&pins, |&w| Ok(w)).unwrap();
    assert_eq!(width, 32);
    assert_eq!(receipt["size"], "8");
    assert_eq!(receipt["scale"], "2");
    assert_eq!((prepared.get(), visited.get()), (3, 4));
    assert_eq!(build().replay(&receipt), Ok(width));
    assert_eq!((prepared.get(), visited.get()), (4, 5));
    assert!(matches!(build().replay(&pins), Err(Error::Binding(_))));
}

#[test]
fn dependent_failure_precedence_and_rejection() {
    for (limit, expected) in [
        (0, PlanError::Limit(0)),
        (1, PlanError::Search(Error::Evaluation("failed check"))),
    ] {
        let failed = plan(
            branches()
                .then(|_| Err::<Width, _>("failed check"))
                .constrain(Bindings::new()),
            Mode::Search { limit },
            |_| panic!("checked a failed outcome"),
            |_| Ok(0),
            Residualize::residualize,
        );
        assert_eq!(failed, Err(expected));
    }

    let unpriced = plan(
        branches().constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |w| if w.0 == 4 { Ok(0) } else { Err("unpriced") },
        |_| -> Result<(), _> { panic!("emitted an earlier winner") },
    );
    assert_eq!(unpriced, Err(PlanError::Search(Error::Evaluation("unpriced"))));

    let invalid = plan(
        Search::<Width, _>::invalid("bad link")
            .constrain(Bindings::from([("missing".into(), "arm".into())])),
        Mode::Search { limit: 0 },
        |_| Ok(true),
        |_| Ok(0),
        Residualize::residualize,
    );
    assert_eq!(invalid, Err(PlanError::Search(Error::Binding("bad link".into()))));

    let receipt = Bindings::from([("strategy".into(), "fixed".into())]);
    for mode in [Mode::Search { limit: 3 }, Mode::Replay(receipt.clone())] {
        let rejected = plan(
            branches().constrain(Bindings::new()),
            mode,
            |_| Ok(false),
            |_| -> Result<(), _> { panic!("priced a rejected plan") },
            Residualize::residualize,
        );
        assert_eq!(rejected, Err(PlanError::Empty));
    }
    for mode in [Mode::Search { limit: 1 }, Mode::Replay(receipt)] {
        let failed = plan(
            branches().constrain(Bindings::new()),
            mode,
            |_| Err("missing capacity"),
            |_| -> Result<(), _> { panic!("priced after error") },
            Residualize::residualize,
        );
        assert_eq!(failed, Err(PlanError::Search(Error::Evaluation("missing capacity"))));
    }
}

#[test]
fn dependent_tie_replays_exactly_under_pins_without_repricing() {
    let visits = Cell::new(0);
    let bytes = Cell::new(0);
    let build = || {
        branches().then(|w| {
            visits.set(visits.get() + 1);
            Ok(w)
        })
    };
    let emit = |width: Width| {
        bytes.set(bytes.get() + 1);
        width.residualize()
    };
    // The first visited leaf is fixed, but "size" sorts before "strategy".
    let (receipt, byte) = plan(
        build().constrain(Bindings::new()),
        Mode::Search { limit: 3 },
        |_| Ok(true),
        |_| Ok(0),
        emit,
    )
    .unwrap();
    assert_eq!((byte, visits.get(), bytes.get()), (64, 3, 1));
    let pins = Bindings::from([("size".into(), "32".into())]);
    let replay = |pins, receipt| {
        plan(
            build().constrain(pins),
            Mode::Replay(receipt),
            |w| Ok(w.0 == 32),
            |_| -> Result<(), _> { panic!("replay priced a plan") },
            emit,
        )
    };
    assert_eq!(replay(pins.clone(), receipt.clone()), Ok((receipt.clone(), byte)));
    assert_eq!((visits.get(), bytes.get()), (4, 2));

    let conflict = Bindings::from([("size".into(), "8".into())]);
    let mut surplus = receipt.clone();
    surplus.insert("unknown".into(), "value".into());
    for result in [
        replay(conflict, receipt),
        replay(pins.clone(), surplus),
        replay(pins.clone(), pins),
    ] {
        assert!(matches!(result, Err(PlanError::Search(Error::Binding(_)))));
    }
    assert_eq!(bytes.get(), 2);
}

#[test]
fn replay_checks_both_identities_without_repricing() {
    let emit = |w: Width| {
        let input = w.0;
        Ok((input, w.residualize()?))
    };
    let (receipt, output) = plan_with_receipt(
        branches().constrain(Bindings::new()),
        Mode::Search { limit: 3 },
        |_| Ok(true),
        |w| Ok(32 - w.0),
        emit,
        |(width, byte)| (width, byte),
    )
    .unwrap();
    assert_eq!(output, (32, 64));
    let replay = |saved| {
        plan_with_receipt(
            branches().constrain(Bindings::new()),
            Mode::Replay(saved),
            |w| Ok(w.0 == 32),
            |_| -> Result<(), _> { panic!("repriced on replay") },
            emit,
            |(width, byte)| (width, byte),
        )
    };
    assert_eq!(replay(receipt.clone()), Ok((receipt.clone(), output)));

    let mut forged = receipt;
    forged.residual = 63;
    assert_eq!(replay(forged.clone()), Err(PlanError::ResidualMismatch));
    forged.input = 8;
    assert_eq!(replay(forged), Err(PlanError::InputMismatch));
}

#[test]
fn planning_correspondence() {
    let mut proof = String::from(
        "From Stdlib Require Import List.\nFrom Calculus Require Planning.\nImport ListNotations.\n",
    );
    for (i, offers) in [vec![3, 3], vec![2, 1, 2], vec![1, 2, 3, 1]].into_iter().enumerate() {
        let family = Alternatives::new(offers[0]).extend(offers[1..].iter().copied());
        let space = family.named::<()>("7".into(), ToString::to_string).unwrap()
            .constrain(Bindings::new()).unwrap();
        let rows: Vec<_> = space.candidates().map(|b| {
            let value = space.replay(&b).unwrap();
            assert!(offers.contains(&value));
            let path = b.iter().map(|(k, v)| format!("({k},{v})")).collect::<Vec<_>>().join(";");
            format!("([{path}],{value})")
        }).collect();
        let mut domain = offers;
        domain.sort_unstable();
        domain.dedup();
        assert_eq!(rows.len(), domain.len());
        let xs = format!("{domain:?}").replace(',', ";");
        writeln!(proof, "Example named_{i} : Parameters.paths (Planning.named 7 (fun x => x) (fun x => x) {xs}) = [{}]. Proof. reflexivity. Qed.", rows.join(";")).unwrap();
    }
    // Pass the *raw* offers, including collisions, to the executable model.
    // 0 denotes the empty identifier. Positive one-digit names preserve
    // Rust's lexical order without asking Rocq to model UTF-8 strings.
    for (case, (site, pairs)) in [
        (7, vec![(3, 2), (3, 2)]),
        (7, vec![(2, 4), (1, 2), (2, 4)]),
        (7, vec![(1, 2), (2, 3), (1, 4)]),
        (7, vec![(1, 2), (2, 2)]),
        (0, vec![(1, 2)]),
        (7, vec![(1, 0)]),
        (7, vec![(1, 1), (2, 0)]),
        (7, vec![(1, 3), (2, 1), (3, 2), (1, 3)]),
    ].into_iter().enumerate() {
        let name = |n: usize| if n == 0 { String::new() } else { n.to_string() };
        let mut labels = pairs.iter().map(|&(_, label)| name(label));
        let offers = Alternatives::new(pairs[0].0).extend(pairs[1..].iter().map(|&(v, _)| v));
        let actual = match offers.named::<()>(name(site), |_| labels.next().unwrap()) {
            Err(_) => "None".to_string(),
            Ok(family) => {
                let space = family.constrain(Bindings::new()).unwrap();
                let rows = space.candidates().map(|b| {
                    let path = b.iter().map(|(k, v)| format!("({k},{v})")).collect::<Vec<_>>().join(";");
                    format!("([{path}],{})", space.replay(&b).unwrap())
                }).collect::<Vec<_>>().join(";");
                format!("Some [{rows}]")
            }
        };
        let suffix = pairs[1..].iter().map(|p| format!("{p:?}")).collect::<Vec<_>>().join(";");
        writeln!(proof, "Example offers_{case} : Planning.named_rows {site} {:?} [{suffix}] = {actual}. Proof. vm_compute. reflexivity. Qed.", pairs[0]).unwrap();
    }
    let dependent = Alternatives::new(1)
        .extend([2])
        .bind(|n| Alternatives::new(10 * n).extend([10 * n + 1]))
        .into_iter()
        .collect::<Vec<_>>();
    assert_eq!(dependent, [10, 11, 20, 21]);
    writeln!(
        proof,
        "Example dependent : Planning.dependent = {}. Proof. reflexivity. Qed.",
        format!("{dependent:?}").replace(',', ";")
    )
    .unwrap();
    for key in 0..=2 {
        let total = Work::local(3)
            .require(1)
            .require(1)
            .combine(Work::local(7).require(key))
            .quote(|k| Some(k + 1))
            .unwrap();
        assert_eq!(total, if key == 1 { 12 } else { 13 + key });
        writeln!(proof, "Example bill_{key} : Planning.bill [(3,[1;1]);(7,[{key}])] = {total}. Proof. reflexivity. Qed.").unwrap();
    }
    let costs = [None, Some(0), Some(1), Some(2)];
    for case in 0usize..64 {
        let prices = [costs[case % 4], costs[case / 4 % 4], costs[case / 16]];
        let best = Alternatives::new(0).extend([1, 2]).select(|&id| prices[id]);
        let expected = match prices[0] {
            None => 0,
            Some(_) => (0..3)
                .filter(|&id| prices[id].is_some())
                .min_by_key(|&id| prices[id])
                .unwrap(),
        };
        assert_eq!(best.value, expected);
        let [a, b, c] = prices.map(|p| p.map_or_else(|| "None".into(), |n| format!("Some {n}")));
        writeln!(proof, "Example ranked_{case} : Planning.winner (0,{a}) [(1,{b});(2,{c})] = {}. Proof. reflexivity. Qed.", best.value).unwrap();
    }
    for pin in [None, Some(8), Some(32)] {
        let result = plan(
            widths(pin),
            Mode::Search { limit: 2 },
            |_| Ok(true),
            |w| Ok(20usize.div_ceil(w.0)),
            Residualize::residualize,
        );
        let out = match result {
            Ok((receipt, byte)) => {
                assert_ne!(pin, Some(8));
                let replayed = plan(
                    widths(None),
                    Mode::Replay(receipt),
                    |_| Ok(true),
                    |_| -> Result<usize, _> { panic!("reranked") },
                    Residualize::residualize,
                )
                .unwrap();
                assert_eq!((byte, replayed.1), (64, 64));
                format!("(Some {byte})")
            }
            Err(PlanError::Residual(_)) if pin == Some(8) => "None".to_string(),
            other => panic!("unexpected publication: {other:?}"),
        };
        let pins = pin.map_or_else(|| "[]".into(), |n| format!("[(0,{n})]"));
        writeln!(proof, "Example emitted_{} : Planning.publish {pins} = inl (Some {out}). Proof. reflexivity. Qed.", pin.unwrap_or(0)).unwrap();
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_PLANNING") {
        std::fs::write(path, proof).unwrap();
    }
}
