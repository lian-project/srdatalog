//! Two independently supplied theories of ordered dataflow. The producer
//! offers a sorted prefix; the consumer chooses what it needs, not vice versa.
use cq_schedule::{Derivation as D, Either, Extend, Rejection, Theory, replay, select};

struct Runs;
struct Merge;

type Key = &'static [u8];

impl Theory for Runs {
    type Rule = (Key, usize);
    type Goal = Key;
    type Artifact = usize;
    type Error = &'static str;
    fn premises(&self, _: &Key, _: &Self::Rule) -> Result<Vec<Key>, Self::Error> {
        Ok(vec![])
    }
    fn conclude(
        &self,
        goal: &Key,
        (order, work): &Self::Rule,
        _: Vec<usize>,
    ) -> Result<usize, Self::Error> {
        if !order.starts_with(goal) {
            return Err("unsatisfied prefix");
        }
        Ok(*work)
    }
}

impl Theory for Merge {
    type Rule = (Key, Key);
    type Goal = Key;
    type Artifact = usize;
    type Error = &'static str;
    fn premises(&self, goal: &Key, (left, right): &Self::Rule) -> Result<Vec<Key>, Self::Error> {
        if !left.starts_with(goal) || left.len() != right.len() {
            return Err("invalid merge keys");
        }
        Ok(vec![left, right])
    }
    fn conclude(
        &self,
        _: &Key,
        _: &Self::Rule,
        children: Vec<usize>,
    ) -> Result<usize, Self::Error> {
        Ok(children[0] + children[1])
    }
}

#[test]
fn extension_preserves_rejections_and_checks_each_consumers_obligations() {
    let runs = D::leaf((&[1, 0][..], 5));
    let theory = Extend(Runs, Merge);
    let left = runs.clone().map(Either::Left);
    for goal in [&[0][..], &[1][..]] {
        assert_eq!(replay(&Runs, &goal, &runs), replay(&theory, &goal, &left));
    }
    let mut merge = D {
        rule: Either::Right((&[1][..], &[0][..])),
        children: vec![left.clone()],
    };
    let key: Key = &[1];
    assert_eq!(
        replay(&theory, &key, &merge),
        Err(Rejection::Arity {
            expected: 2,
            actual: 1
        })
    );
    merge.children.push(left.clone());
    assert_eq!(
        replay(&theory, &key, &merge),
        Err(Rejection::Rule("unsatisfied prefix"))
    );
    merge.children[1] = D::leaf(Either::Left((&[0][..], 2)));
    let expensive = D::leaf(Either::Left((key, 9)));
    let (proof, cost) = select(&theory, &key, [expensive, merge.clone()], |n| Ok((n, n)))
        .unwrap()
        .unwrap();
    assert_eq!(proof, merge);
    assert_eq!(cost, 7);
    merge.children.push(left);
    assert_eq!(
        replay(&theory, &key, &merge),
        Err(Rejection::Arity {
            expected: 2,
            actual: 3
        })
    );
}
