//! GPU-CountedStore and GPU-PartialReplay end to end (R11Counted §3): holes
//! whose intermediate stores feed only range providers publish them counted,
//! without a count readback. Recursive relations grow fourfold per round, past
//! every counted capacity (half again the last miss), so intermediate
//! dispatches miss and their holes replay from the short store, both in the
//! immediate terminal and at the epoch cut. Outputs are compared against a CPU
//! evaluation: empty, light and heavy inputs.
use std::collections::{BTreeMap, BTreeSet};

struct Answer {
    reach: BTreeSet<u32>,
    kind: BTreeSet<(u32, u32)>,
    odd: BTreeSet<u32>,
    both: BTreeSet<(u32, u32)>,
}

/// Children `4x+1..4x+4` below `limit`, each reached by two kinds.
fn edges(starts: u32, limit: u32) -> Vec<(u32, u32, u32)> {
    let mut edges = Vec::new();
    let mut frontier: Vec<u32> = (0..starts).collect();
    while let Some(x) = frontier.pop() {
        for c in 1..=4u32 {
            let Some(y) = x.checked_mul(4).map(|y| y + c).filter(|&y| y < limit) else { continue };
            edges.push((x, y, c % 3));
            edges.push((x, y, (c + 1) % 3));
            frontier.push(y);
        }
    }
    edges
}

// Two bindings: grouped head cursors (head terminals; the counted path does
// not reach them yet) and ordinary private/immediate terminals, the binding
// whose holes publish counted stores in production (ddisasm-full).
macro_rules! evaluate_with { ($name:ident, $($binding:tt)*) => {
fn $name(start: &Vec<(u32,)>, edge: &Vec<(u32, u32, u32)>) -> Answer {
    let (reach, kind, odd, both) = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
            storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                sequence = ::mini_linq::passes::sequence;
                decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
                stage = ::cq_gpu_sequence::stage;
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round($($binding)*)];
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct CountedReplay;
        relation Start(x: u32) = (start);
        relation Edge(x: u32, y: u32, k: u32) = (edge);
        relation Reach(x: u32);
        relation Kind(x: u32, k: u32);
        relation Odd(x: u32);
        relation Both(x: u32, k: u32);
        output Reach, Kind, Odd, Both;
        Reach(*x) :- Start(x);
        Reach(*y) :- Reach(x), Edge(x, y, _);
        Kind(*y, *k) :- Reach(x), Edge(x, y, k);
        // A recursive delta joined with projections of growing relations.
        Odd(*x) :- Kind(x, _), Reach(x), Edge(x, _, (1u32));
        // A constant filter and a wildcard over a growing relation.
        Both(*x, *k) :- Kind(x, k), Kind(x, (2u32)), Reach(x);
    };
    Answer {
        reach: reach.map(|(x,)| x).collect(),
        kind: kind.collect(),
        odd: odd.map(|(x,)| x).collect(),
        both: both.collect(),
    }
}
} }
evaluate_with!(evaluate, binding = 5, head_cursor);
evaluate_with!(evaluate_plain, binding = 5);

// A single root overflows both the initial witness lease and the direct
// projectors' bootstrap. More than 2^16 distinct unary keys force collisions.
// The second wave repeats earlier projections and introduces a fresh pair.
#[test]
fn shared_projections_keep_zero_collisions_and_replayed_rows() {
    let seed = vec![(100_000u32,)];
    let mut edge: Vec<_> = (0..70_000u32).map(|y| (100_000u32, y, 0u32)).collect();
    edge.extend([(0, 0, 0), (1, 1, 0), (2, 1, 1), (3, 70_000, 1), (4, 70_000, 1)]);
    let (reach, seen) = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
            storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                sequence = ::mini_linq::passes::sequence;
                decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
                stage = ::cq_gpu_sequence::stage;
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct SharedProjection;
        relation Seed(x: u32) = (&seed);
        relation Edge(x: u32, y: u32, k: u32) = (&edge);
        relation Reach(x: u32);
        relation Seen(y: u32, k: u32);
        output Reach, Seen;
        Reach(*x) :- Seed(x);
        Reach(*y) :- Reach(x), Edge(x, y, k);
        Seen(*y, *k) :- Reach(x), Edge(x, y, k);
        Reach(*k) :- Seen(y, k);
    };
    let mut reach: Vec<_> = reach.collect();
    reach.sort_unstable();
    assert_eq!(reach, (0..=70_000).chain([100_000]).map(|x| (x,)).collect::<Vec<_>>());
    let mut seen: Vec<_> = seen.collect();
    seen.sort_unstable();
    let expected: BTreeSet<_> = edge.iter().map(|&(_, y, k)| (y, k)).collect();
    assert!(seen.into_iter().eq(expected));
}

// Under both recorded policies for a writer that has no count yet.
macro_rules! late_writer { ($name:ident, $policy:ident $(, $cursor:ident)?) => {
fn $name(start: &Vec<(u32,)>, edge: &Vec<(u32, u32)>, gate: &Vec<(u32,)>, wide: &Vec<(u32, u32)>) -> [Vec<(u32, u32)>; 2] {
    let (first, late) = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
            storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage(first_launch($policy))];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                sequence = ::mini_linq::passes::sequence;
                decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
                stage = ::cq_gpu_sequence::stage;
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round(binding = 5 $(, $cursor)?)];
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct LateWriter;
        relation Start(x: u32) = (start);
        relation Edge(x: u32, y: u32) = (edge);
        relation Gate(x: u32) = (gate);
        relation Wide(x: u32, y: u32) = (wide);
        relation First(x: u32);
        relation Mid(x: u32);
        relation Late(x: u32, y: u32);
        output First, Late;
        First(*x) :- Start(x);
        First(*y) :- First(x), Edge(x, y);
        Mid(*x) :- First(x), Gate(x);
        Late(*x, *y) :- Mid(x), Wide(x, y);
        First(*x) :- Late(x, (7u32));
    };
    let mut rows = [first.map(|(x,)| (x, x)).collect::<Vec<_>>(), late.collect()];
    rows.iter_mut().for_each(|rows| rows.sort_unstable());
    rows
}
} }
late_writer!(late_with_room, inputs);
late_writer!(late_counting, count);
late_writer!(late_grouped_with_room, inputs, head_cursor);
late_writer!(late_grouped_counting, count, head_cursor);

/// `Mid` is empty until `First` reaches 3, so `Late` has no input before the
/// fourth round. Both policies return the same rows, whether its result fits
/// the room or outgrows it. Room saves readbacks: a launch that only counts is
/// read back and launched again.
#[test]
fn a_writer_that_starts_late_launches_once_when_it_has_room() {
    let start = vec![(1u32,)];
    let edge = vec![(1u32, 2u32), (2, 3), (3, 4)];
    let gate = vec![(3u32,)];
    for rows in [5_000u32, 1_200_000] {
        let wide: Vec<_> = (0..rows).map(|y| (3u32, y)).collect();
        for [with_room, counting] in [[late_with_room, late_counting], [late_grouped_with_room, late_grouped_counting]] {
            let [room, count] = [with_room, counting].map(|evaluate| {
                let before = gpu_relational_runtime::readback_count();
                let [first, late] = evaluate(&start, &edge, &gate, &wide);
                assert_eq!(first, [(1, 1), (2, 2), (3, 3), (4, 4)]);
                assert_eq!(late, wide);
                gpu_relational_runtime::readback_count() - before
            });
            assert!(room < count, "{room} readbacks with room, {count} without ({rows} rows)");
        }
    }
}

fn expected(starts: u32, edge: &[(u32, u32, u32)]) -> Answer {
    let mut children: BTreeMap<u32, Vec<(u32, u32)>> = BTreeMap::new();
    for &(x, y, k) in edge {
        children.entry(x).or_default().push((y, k));
    }
    let mut reach = BTreeSet::new();
    let mut frontier: Vec<u32> = (0..starts).collect();
    while let Some(x) = frontier.pop() {
        if reach.insert(x) {
            frontier.extend(children.get(&x).into_iter().flatten().map(|&(y, _)| y));
        }
    }
    let kind: BTreeSet<(u32, u32)> = reach.iter()
        .flat_map(|x| children.get(x).into_iter().flatten().copied())
        .collect();
    let odd = reach.iter().copied()
        .filter(|x| kind.range((*x, 0)..=(*x, u32::MAX)).next().is_some())
        .filter(|x| children.get(x).is_some_and(|c| c.iter().any(|&(_, k)| k == 1)))
        .collect();
    let both = kind.iter().copied()
        .filter(|&(x, _)| kind.contains(&(x, 2)) && reach.contains(&x))
        .collect();
    Answer { reach, kind, odd, both }
}

type Evaluate = fn(&Vec<(u32,)>, &Vec<(u32, u32, u32)>) -> Answer;

fn check(evaluate: Evaluate, starts: u32, depth: u32) {
    let limit = 1u32 << (2 * depth + 2);
    let edge = edges(starts, limit);
    let start: Vec<(u32,)> = (0..starts).map(|x| (x,)).collect();
    let answer = evaluate(&start, &edge);
    let expected = expected(starts, &edge);
    assert_eq!(answer.reach, expected.reach, "reach starts={starts} depth={depth}");
    assert_eq!(answer.kind, expected.kind, "kind starts={starts} depth={depth}");
    assert_eq!(answer.odd, expected.odd, "odd starts={starts} depth={depth}");
    assert_eq!(answer.both, expected.both, "both starts={starts} depth={depth}");
}

#[test]
fn counted_intermediate_stores_replay_from_their_miss_empty_light_and_heavy() {
    for evaluate in [evaluate as Evaluate, evaluate_plain] {
        check(evaluate, 0, 6); // empty: no store is ever live
        check(evaluate, 1, 1); // light: every store within the minimum counted capacity
        check(evaluate, 16, 7); // heavy: fourfold growth per round, intermediate misses
    }
}
