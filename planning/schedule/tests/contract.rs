use cq_schedule::{
    contract::{Optimization, Pass},
    symbolic::{Bindings, Error, Expression, Search},
};
use std::cell::Cell;
use std::rc::Rc;

struct Sorted(Vec<i32>);

#[test]
fn rejected_representations_never_reach_the_consumer() {
    // A sorted representation is valid here only when its keys remain
    // distinct. A negative key is outside the input language.
    let order = Pass::<Vec<i32>, Sorted, usize, &str>::checked(
        |&limit, keys| {
            if keys.len() > limit {
                Err("capacity")
            } else {
                Ok(keys.len())
            }
        },
        |mut keys, _| {
            if keys.iter().any(|k| *k < 0) {
                return Err("negative key");
            }
            keys.sort_unstable();
            Ok(Sorted(keys))
        },
        |_, &len, result| {
            if result.0.len() == len && result.0.windows(2).all(|p| p[0] < p[1]) {
                Ok(())
            } else {
                Err("not a strict order")
            }
        },
    );
    let reads = Rc::new(Cell::new(0));
    let counter = reads.clone();
    let largest = Pass::<Sorted, i32, usize, &str>::checked(
        move |_, keys| {
            counter.set(counter.get() + 1);
            keys.0.first().copied().ok_or("empty")
        },
        |Sorted(mut keys), _| keys.pop().ok_or("empty"),
        |_, min, max| {
            if max >= min {
                Ok(())
            } else {
                Err("inverted interval")
            }
        },
    );
    let program = order.then(largest);
    assert_eq!(program.run(&1, vec![-1, 0]), Err("capacity"));
    assert_eq!(program.run(&2, vec![-1, 0]), Err("negative key"));
    assert_eq!(program.run(&2, vec![9, 9]), Err("not a strict order"));
    assert_eq!(reads.get(), 0);
    assert_eq!(program.run(&2, vec![]), Err("empty"));
    assert_eq!(program.run(&3, vec![7, 1, 4]), Ok(7));
}

#[test]
fn rejected_alternatives_cannot_be_priced_or_replayed() {
    // Both arms are well-formed. One lowers to an output that violates
    // its advertised alignment. Replaying the other must not invoke it.
    let op = Optimization::<u32, u32, u32, &str>::checked(
        |&alignment, &input| if alignment == 0 { Err("zero alignment") } else { Ok(input) },
        |_, input, _| {
            Expression::choose("layout".into(), vec![
                ("aligned".into(), Expression::generate(move || Ok(input))),
                ("stale".into(), Expression::generate(move || Ok(input + 1))),
            ]).unwrap().into()
        },
        |&alignment, _, _| Ok(alignment),
        |value, _| Ok(value),
        |_, _, alignment, value| if value % alignment == 0 { Ok(()) } else { Err("misaligned") },
    );
    let good = Bindings::from([("layout".into(), "aligned".into())]);
    let bad = Bindings::from([("layout".into(), "stale".into())]);
    assert_eq!(op.run(&4, 8).replay(&good), Ok(8));
    assert_eq!(op.run(&4, 8).replay(&bad), Err(Error::Evaluation("misaligned")));
    let mut priced = vec![];
    let selected = op.run(&4, 8).select(&Bindings::new(), |&x| {
        priced.push(x);
        Ok(x)
    });
    assert_eq!(selected, Err(Error::Evaluation("misaligned")));
    assert_eq!(priced, [8]);
    assert!(matches!(op.run(&0, 8).replay(&bad), Err(Error::Binding(e)) if e == "zero alignment"));
}

#[test]
fn nested_partition_replays_only_checked_parent_offsets() {
    // A slot is reserved for the header. The child only schedules payload
    // rows, unaware of the parent stream's base offset.
    struct Stream {
        base: usize,
        rows: usize,
    }
    struct Width(usize);
    struct Rows(usize);
    struct Chunks(Vec<usize>);
    #[derive(Debug, PartialEq, Eq)]
    struct Ends(Vec<usize>);

    let op = Optimization::<Stream, Ends, usize, &str>::nested(
        |&slots, stream| {
            if slots < 2 {
                return Err("no payload slots");
            }
            Ok((Width(slots - 1), Rows(stream.rows), stream))
        },
        |Width(width), Rows(n)| {
            let split = move |step: usize| Expression::generate(move || {
                Ok(Chunks((0..n).step_by(step).map(|i| step.min(n - i)).collect()))
            });
            let sizes = Expression::choose("child.width".into(), vec![
                ("full".into(), split(width)),
                ("single".into(), split(1)),
            ]).unwrap();
            Expression::choose("child.layout".into(), vec![
                ("split".into(), sizes),
                ("whole".into(), Expression::generate(move || Ok(Chunks(vec![n])))),
                ("truncate".into(), Expression::generate(move || Ok(Chunks(vec![width; n / width])))),
            ]).unwrap().into()
        },
        |&slots, stream, Chunks(mut sizes)| {
            let mut end = stream.base;
            let mut total = 0;
            for size in &mut sizes {
                if *size >= slots {
                    return Err("chunk overlaps header");
                }
                total += *size;
                end += *size;
                *size = end;
            }
            Ok((Ends(sizes), total))
        },
        |_, stream, &total, Ends(ends)| {
            if total != stream.rows
                || ends.last().copied().unwrap_or(stream.base) != stream.base + total
            {
                return Err("incomplete stream");
            }
            Ok(())
        },
    );

    let run = |slots| op.run(&slots, Stream { base: 10, rows: 5 });
    let split = Bindings::from([("child.layout".into(), "split".into())]);
    let (best, plan) = run(3).select(&split, |ends| Ok(ends.0.len())).unwrap();
    assert_eq!(best["child.width"], "full");
    assert_eq!(plan, Ends(vec![12, 14, 15]));

    let pin = Bindings::from([("child.width".into(), "single".into())]);
    let (receipt, plan) = run(3).select(&pin, |ends| Ok(ends.0.len())).unwrap();
    assert_eq!(receipt["child.layout"], "split");
    assert_eq!(plan, Ends(vec![11, 12, 13, 14, 15]));
    assert_eq!(run(3).replay(&receipt), Ok(plan));
    assert!(matches!(run(3).replay(&pin), Err(Error::Binding(_))));
    assert!(matches!(run(1).replay(&receipt), Err(Error::Binding(e)) if e == "no payload slots"));

    for (layout, error) in [("whole", "chunk overlaps header"), ("truncate", "incomplete stream")] {
        let rejected = Bindings::from([("child.layout".into(), layout.into())]);
        assert_eq!(run(3).replay(&rejected), Err(Error::Evaluation(error)));
        assert_eq!(
            run(3).select::<usize>(&rejected, |_| panic!("priced a rejected parent")),
            Err(Error::Evaluation(error)),
        );
    }
}

#[test]
fn lowering_preserves_the_checked_partition() {
    use std::fmt::Write;

    // Optimization.check_chunks. Proposed chunks and what the lowerer
    // actually emits are distinct, even if they flatten to the same visits.
    type Chunks = Vec<Vec<u32>>;
    struct Input {
        visits: Rc<Vec<u32>>,
        proposed: Chunks,
        actual: Chunks,
    }
    let op = Optimization::<Input, Chunks, usize, &str>::checked(
        |_, input| Ok(Rc::clone(&input.visits)),
        |_, input, _| Search::pure((input.proposed, input.actual)),
        |&limit, visits, (chunks, _)| {
            if chunks.iter().any(Vec::is_empty) || !chunks.iter().flatten().eq(visits.iter()) {
                return Err("invalid partition");
            }
            let sizes: Vec<_> = chunks.iter().map(Vec::len).collect();
            if sizes.iter().any(|&n| n > limit) {
                return Err("too wide");
            }
            Ok(sizes)
        },
        |(_, actual), _| Ok(actual),
        |_, visits, sizes, actual| {
            if actual.iter().flatten().eq(visits.iter()) && actual.iter().map(Vec::len).eq(sizes.iter().copied()) {
                Ok(())
            } else {
                Err("changed partition")
            }
        },
    );
    let mut proof = String::from("From Stdlib Require Import List.\nFrom Calculus Require Optimization.\nImport ListNotations.\n");
    let narrow = vec![vec![2], vec![1, 2]];
    let wide = vec![vec![2, 1, 2]];
    for (i, (capacity, input, proposed, actual, expected)) in [
        (0, vec![], vec![], vec![], Ok(0)),
        (0, vec![2], vec![vec![2]], vec![vec![2]], Err("too wide")),
        (2, vec![2,1,2], narrow.clone(), narrow.clone(), Ok(2)),
        (2, vec![2,1,2], wide.clone(), narrow.clone(), Err("too wide")),
        (3, vec![2,1,2], wide.clone(), wide.clone(), Ok(3)),
        (3, vec![2,1,2], narrow.clone(), wide, Err("changed partition")),
        (3, vec![2,1,2], narrow.clone(), vec![vec![1], vec![2,2]], Err("changed partition")),
        (3, vec![2,1,2], vec![vec![2], vec![], vec![1,2]], narrow.clone(), Err("invalid partition")),
        (3, vec![2,2,1], narrow.clone(), narrow.clone(), Err("invalid partition")),
        (3, vec![2,1], vec![vec![2]], narrow, Err("invalid partition")),
    ].into_iter().enumerate() {
        let args = format!("{capacity} {input:?} {proposed:?} {actual:?}").replace(',', ";");
        let search = op.run(&capacity, Input { visits: Rc::new(input), proposed, actual });
        let observed = search.replay(&Bindings::new()).map(|v| v.iter().map(Vec::len).max().unwrap_or(0));
        assert_eq!(observed, expected.map_err(Error::Evaluation));
        let result = observed.map_or("None".to_string(), |n| format!("Some {n}"));
        writeln!(proof, "Example chunks_{i} : Optimization.check_chunks {args} = {result}. Proof. reflexivity. Qed.").unwrap();
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_OPTIMIZATION") {
        std::fs::write(path, proof).unwrap();
    }
}
