//! Maintain only destinations, but recompute with every original witness.
use cq_datalog_test_passes::{eval_source, maintenance};
use std::collections::HashSet;

type Pair = (u32, u32);
type Nodes = HashSet<(u32,)>;
type State = (Nodes, HashSet<Pair>, Nodes);

fn destinations(rows: &HashSet<Pair>) -> Nodes {
    rows.iter().map(|&(_, y)| (y,)).collect()
}

fn update(
    factored: bool,
    (old_0, old_1, old_2): &State,
    batch_0: &[(u32,)],
    batch_1: &[(u32,)],
    batch_2: &[Pair],
) -> (State, Nodes) {
    // Origin cannot survive the batch projection. Its removal must leave
    // dense state slots, independent of both incoming and temporary order.
    macro_rules! run {
        ($($cut:tt)*) => {{
            let (used_cut, (even, edges, odd, answer)) = maintenance! {
                100000,
                stored {
                    D(y) :- Even(_,y);
                    Origin(x) :- Even(x,_);
                    E(x,y) :- Edge(x,y);
                    F(y) :- Odd(_,y);
                }
                incoming { F(y) :- Odd(_,y); D(y) :- Even(_,y); E(x,y) :- Edge(x,y); }
                temporary { $($cut)* }
                query { Q(y) :- Even(_,y); Q(y) :- Odd(_,y); }
                struct Alternating;
                relation Edge(x:u32,y:u32) = (original_edges);
                relation Even(x:u32,y:u32);
                relation Odd(x:u32,y:u32);
                output Even, Odd;
                Odd(x,z) :- Even(x,y), Edge(y,z);
                Even(x,z) :- Odd(x,y), Edge(y,z);
            };
            assert_eq!(used_cut, factored);
            ((even.collect(), edges.collect(), odd.collect()), answer.collect())
        }};
    }
    if factored {
        run!(Back(y,x) :- Edge(x,y); F(y) :- Odd(_,y); D(y) :- Even(_,y);)
    } else {
        run!()
    }
}

fn inferred_update(
    (old_1, old_0, old_2): &State,
    batch_0: &[(u32,)],
    batch_1: &[(u32,)],
    batch_2: &[Pair],
) -> (State, Nodes) {
    let (_, (edges, even, odd, answer)) = maintenance! {
        100000,
        incoming { F(y) :- Odd(_,y); D(y) :- Even(_,y); E(x,y) :- Edge(x,y); }
        temporary {}
        query { Q(y) :- Even(_,y); Q(y) :- Odd(_,y); }
        struct Alternating;
        relation Edge(x:u32,y:u32) = (original_edges);
        relation Even(x:u32,y:u32);
        relation Odd(x:u32,y:u32);
        output Even, Odd;
        Odd(x,z) :- Even(x,y), Edge(y,z);
        Even(x,z) :- Odd(x,y), Edge(y,z);
    };
    ((even.collect(), edges.collect(), odd.collect()), answer.collect())
}

#[test]
fn proposition_is_the_presence_of_a_unit_tuple() {
    let mut previous: Vec<((),)> = Vec::new();
    for (new, expected) in [(false, false), (true, true), (false, true)] {
        let old_0 = &previous;
        let batch_0 = new.then_some(((),)).into_iter().collect::<Vec<_>>();
        let (_, (state, answer)) = maintenance! {
            1000, stored { Seen() :- Edge(_,_); }
            incoming { Present() :- Edge(_,_); } temporary {}
            query { Exists() :- Edge(_,_); }
            struct Nonempty;
            relation Edge(x:u32,y:u32) = (original_edges);
            relation Reach(x:u32);
            output Reach;
            Reach(x) :- Edge(x,_);
        };
        let rows = expected.then_some(((),)).into_iter().collect::<Vec<_>>();
        let next = state.collect();
        assert_eq!(answer.collect::<Vec<_>>(), rows);
        previous = next;
        assert_eq!(previous, rows);
    }
}

#[test]
fn projected_mutual_recursion_matches_full_recomputation_after_every_batch() {
    // Each producer reads the other parity. Keep both states observable:
    // even if a destination is already in Answer, it may acquire a new parity.
    let history: &[(&[Pair], &[Pair], &[Pair])] = &[
        (&[], &[], &[]),
        (&[], &[], &[(1, 2), (2, 3), (3, 4), (8, 9)]),
        (&[], &[(90, 1), (91, 1)], &[]),
        (&[], &[(90, 1), (91, 1)], &[]),
        (&[], &[], &[]),
        (&[(92, 7)], &[], &[(4, 5), (5, 6), (7, 8)]),
        (&[], &[], &[(4, 2), (4, 2)]),
        (&[(92, 7)], &[(93, 1)], &[(4, 2)]),
        (&[], &[], &[]),
    ];
    let mut direct = State::default();
    let mut factored = State::default();
    let mut inferred = State::default();
    let mut odd_seeds = HashSet::new();
    let mut even_seeds = HashSet::new();
    let mut edges = HashSet::new();
    for (step, &(odd, even, batch_edges)) in history.iter().enumerate() {
        odd_seeds.extend(odd.iter().copied());
        even_seeds.extend(even.iter().copied());
        edges.extend(batch_edges.iter().copied());
        let (full_even, full_odd) = eval_source! {
            struct Recompute;
            relation Edge(x:u32,y:u32) = (&edges);
            relation EvenSeed(x:u32,y:u32) = (&even_seeds);
            relation OddSeed(x:u32,y:u32) = (&odd_seeds);
            relation Even(x:u32,y:u32);
            relation Odd(x:u32,y:u32);
            output Even, Odd;
            Even(x,y) :- EvenSeed(x,y);
            Odd(x,y) :- OddSeed(x,y);
            Odd(x,z) :- Even(x,y), Edge(y,z);
            Even(x,z) :- Odd(x,y), Edge(y,z);
        };
        let expected_even = destinations(&full_even);
        let expected_odd = destinations(&full_odd);
        let expected_answer = &expected_even | &expected_odd;
        let batch_odd: Vec<_> = odd.iter().map(|&(_, y)| (y,)).collect();
        let batch_even: Vec<_> = even.iter().map(|&(_, y)| (y,)).collect();
        let (next, answer) = inferred_update(&inferred, &batch_odd, &batch_even, batch_edges);
        assert_eq!(
            (&next.0, &next.1, &next.2, &answer),
            (&expected_even, &edges, &expected_odd, &expected_answer),
            "inferred state after batch {step}"
        );
        inferred = next;
        for (cut, state) in [(false, &mut direct), (true, &mut factored)] {
            let (next, answer) = update(cut, state, &batch_odd, &batch_even, batch_edges);
            assert_eq!(
                (&next.0, &next.1, &next.2, &answer),
                (&expected_even, &edges, &expected_odd, &expected_answer),
                "batch {step}, factored={cut}"
            );
            *state = next;
        }
    }
}
