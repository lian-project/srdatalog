use cq_schedule::{
    contract::Observation,
    policy::{Alternatives, Work},
};
use std::{cell::Cell, fmt::Write, rc::Rc};

// Two joins on one snapshot. Offers 0..4 deliver unordered rows; the
// ordered alternatives also permit a free streaming continuation.
fn work(id: u8) -> Work<u8> {
    match id {
        0 => Work::local(6),
        1 => Work::local(1).require(0),
        2 | 4 => Work::local(3).require(0),
        3 => Work::local(1).require(0).require(0),
        5 => Work::local(0).require(1),
        _ => unreachable!(),
    }
}

fn suffixes(ordered: bool) -> [u8; 2] {
    if ordered { [2, 3] } else { [0, 1] }
}

fn extra(id: u8) -> Work<u8> {
    match id {
        0 | 1 => work(id),
        2 => Work::local(1).require(1),
        3 => Work::local(0),
        _ => unreachable!(),
    }
}

fn analysis() -> Observation<u8, (bool, Work<u8>), u8, u8> {
    let read = Observation::checked(
        |_, &id: &u8| if id == 8 { Err(1) } else { Ok(id) },
        |_, _, &id| if id == 7 { Err(2) } else { Ok(()) },
    );
    let ordered = Observation::checked(
        |&goal, &id| Ok(id >= goal),
        |_, &id, _| if id == 6 { Err(3) } else { Ok(()) },
    );
    let requirements = Observation::checked(|_, &id| Ok(work(id)), |_, _, _| Ok(()));
    read.then(ordered).pair(requirements)
}

#[test]
fn failed_checks_never_run_the_next_consumer_or_publish_an_incumbent() {
    let observe = analysis();
    for (id, error) in [(8, 1), (7, 2), (6, 3)] {
        let result = Alternatives::new(0)
            .extend([1, id, 9])
            .select_with_shared_work(
                |p| observe.run(&4, p),
                |_| Alternatives::new(((), Work::local(0))),
                |_| Some(8),
            );
        assert!(matches!(result, Err(e) if e == error));
    }
    let calls = Rc::new(Cell::new(0));
    let counted = Rc::clone(&calls);
    let consumer = Observation::checked(
        move |_, _: &(bool, Work<u8>)| {
            counted.set(counted.get() + 1);
            Ok(())
        },
        |_, _, _| Err(4),
    );
    let check = observe.then(consumer);
    assert_eq!(check.run(&4, &7), Err(2));
    assert_eq!(calls.get(), 0);
    assert_eq!(check.run(&4, &0), Err(4));
    assert_eq!(calls.get(), 1);
}

#[test]
fn only_extra_builds_need_prices_and_arithmetic_never_wraps() {
    assert_eq!(
        work(1).strictly_dominates(&work(2), |_| panic!("common")),
        Some(true)
    );
    assert_eq!(work(1).strictly_dominates(&work(0), |_| None), None);
    assert_eq!(
        work(1).strictly_dominates(&work(0), |_| Some(5)),
        Some(false)
    );
    assert_eq!(
        work(1).strictly_dominates(&work(0), |_| Some(u64::MAX)),
        None
    );
    let overflow = Work::local(u64::MAX).combine(Work::local(1));
    assert_eq!(overflow.strictly_dominates(&work(2), |_| Some(0)), None);
    assert_eq!(work(1).strictly_dominates(&overflow, |_| Some(0)), None);
    let result = Alternatives::new(0)
        .extend([1])
        .select_with_shared_work(
            |&id| Ok::<_, ()>((id, Work::<u8>::local(1))),
            |&id| Alternatives::new((id, Work::local(if id == 0 { u64::MAX } else { 0 }))),
            |_| None,
        )
        .unwrap();
    assert_eq!((result.value, result.cost), ((0, 0), None));
}

#[test]
fn compare_retained_prefixes_and_winners() {
    let observe = analysis();
    let output = std::env::var_os("CQ_ROCQ_PRUNING");
    let mut proof = String::from(
        r#"From Stdlib Require Import List PeanoNat Bool.
From Calculus Require Import Planning ObservationDemand Pruning.
Import ListNotations.
Definition read_id (i : nat) : nat + nat :=
  if i =? 8 then inr 1 else if i =? 7 then inr 2 else inl i.
Definition ordered (i : nat) : bool + nat := if i =? 6 then inr 3 else inl (4 <=? i).
Definition view (i : nat) := 4 <=? i.
Definition work (i : nat) : Work nat := match i with
  | 0 => (6,[]) | 1 => (1,[0]) | 3 => (1,[0;0]) | 5 => (0,[1]) | _ => (3,[0]) end.
Definition obs := obs_pair (obs_then read_id ordered) (fun i => inl (work i)).
Definition suffix (b : bool) := if b then [2;3] else [0;1].
Definition extra (i : nat) : Work nat := match i with
  | 0 => (6,[]) | 1 => (1,[0]) | 2 => (1,[1]) | _ => (0,[]) end.
Definition run (limit : nat) (fee : nat -> nat) (known : nat -> bool) (ids : list nat) :=
  let kept := prune (test Nat.eq_dec fee known limit Bool.bool_dec view work) [] ids in
  let candidates := flat_map (completions view suffix) kept in
  let price := amount Nat.eq_dec fee known limit work extra in
  let best := scan Nat.ltb price (hd (0,0) candidates) (tl candidates) in
  (kept, best, price best, price (hd (0,0) candidates)).
"#,
    );
    for id in 0..=8 {
        let expected = match observe.run(&4, &id) {
            Ok((ordered, _)) => format!("inl ({ordered}, work {id})"),
            Err(e) => format!("inr {e}"),
        };
        writeln!(
            proof,
            "Example obs_{id} : obs {id} = {expected}. Proof. reflexivity. Qed."
        )
        .unwrap();
    }

    let mut n = 0;
    for ids in [
        vec![0, 1, 2, 3],
        vec![1, 0, 2, 3],
        vec![0, 1, 2, 4, 5],
        vec![2, 1, 3, 4, 0],
        vec![5],
        vec![0, 4],
    ] {
        for build in [None, Some(0), Some(5), Some(8), Some(12)] {
            for (second, limit) in [(None, 64), (Some(10), 64), (None, 10), (Some(10), 12)] {
                // Shift every prefix by the same amount to exercise real
                // u64 overflow against a small natural bound in Rocq.
                let offset = u64::MAX - limit;
                let shift = |w: Work<u8>| w.combine(Work::local(offset));
                let fee = |&k: &u8| if k == 0 { build } else { second };
                let plans = || Alternatives::new(ids[0]).extend(ids[1..].iter().copied());
                let exhaustive = plans()
                    .bind(|i| {
                        let [a, b] = suffixes(i >= 4);
                        Alternatives::new((i, a)).extend([(i, b)])
                    })
                    .select(|&(i, j)| shift(work(i)).combine(extra(j)).quote(fee));
                let current = Cell::new(0);
                let kept = std::cell::RefCell::new(Vec::new());
                let best = plans()
                    .select_with_shared_work(
                        |p| {
                            current.set(*p);
                            observe.run(&4, p).map(|(order, w)| (order, shift(w)))
                        },
                        |&ordered| {
                            kept.borrow_mut().push(current.get());
                            let [a, b] = suffixes(ordered);
                            Alternatives::new((a, extra(a))).extend([(b, extra(b))])
                        },
                        fee,
                    )
                    .unwrap();
                let kept = kept.into_inner();
                assert_eq!(
                    (best.value, best.cost, best.incumbent_cost),
                    (exhaustive.value, exhaustive.cost, exhaustive.incumbent_cost)
                );
                let cost = best.cost.map(|c| c - offset);
                let incumbent = best.incumbent_cost.map(|c| c - offset);
                if ids == [0, 1, 2, 3] && build == Some(8) && limit >= 12 {
                    assert_eq!(kept, [0, 1, 3]);
                    assert_eq!((best.value, cost), ((1, 1), Some(10)));
                }
                if ids == [0, 1, 2, 4, 5] && build == Some(8) {
                    assert!(kept.contains(&4));
                }
                if ids == [0, 4] && build == Some(8) && second.is_none() && limit >= 12 {
                    // The first ordered completion is unpriced, the next wins.
                    assert_eq!((best.value, cost), ((4, 3), Some(11)));
                }
                let list = |v: &[u8]| format!("{v:?}").replace(',', ";");
                let price =
                    |v: Option<u64>| v.map_or_else(|| "None".into(), |n| format!("Some {n}"));
                writeln!(proof, "Example result_{n} : run {limit} (fun k => if k =? 0 then {} else {}) (fun k => if k =? 0 then {} else {}) {} = ({}, {:?}, {}, {}). Proof. vm_compute. reflexivity. Qed.",
                    build.unwrap_or_default(), second.unwrap_or_default(), build.is_some(), second.is_some(),
                    list(&ids), list(&kept), best.value, price(cost), price(incumbent)).unwrap();
                n += 1;
            }
        }
    }
    if let Some(path) = output {
        std::fs::write(path, proof).unwrap();
    }
}
