use cq_schedule::contract::Pass;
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
