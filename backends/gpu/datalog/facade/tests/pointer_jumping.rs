//! DL-PointerJumping against a host oracle. Key evidence only proposes the
//! closure: every case states whether the runtime may take it, and the answer
//! is the same set either way. One test, so the process-wide decline count is
//! read without another closure running beside it.
use std::collections::{BTreeMap, BTreeSet};

type Pair = (u32, u32);

macro_rules! reach {
    ($seeds:expr, $edges:expr, {$($declare:tt)*}, [$($outputs:ident),+], {$($reader:tt)*} $(, $mode:ident)?) => {
        cq_datalog::datalog! {
            pipeline {
                seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
                storage_rewrites = [::cq_gpu_datalog::device_storage];
                cq = pipeline {
                    physical = [::cq_gpu_sequence::capture_constants];
                    structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs];
                    sequence = ::mini_linq::passes::sequence;
                    stage = ::cq_gpu_sequence::stage;
                    decompose = [::cq_gpu_sequence::decompose];
                    grade = ::cq_gpu_sequence::machine_grade;
                    print = ::cq_gpu_sequence::translate_arena;
                };
                terminals = [::cq_gpu_sequence::translate_arena => batch];
                round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
                print = ::cq_gpu_datalog::print_rounds $(($mode))?;
            }
            struct Paths;
            relation Seed(k:u32,x:u32) = ($seeds);
            relation Edge(x:u32,y:u32) = ($edges);
            relation Reach(k:u32,x:u32);
            $($declare)*
            evidence from "test: true or false as each case states" { key Edge [x]; }
            output $($outputs),+;
            Reach(*k,*x) :- Seed(k,x);
            Reach(*k,*y) :- Reach(k,x), Edge(x,y);
            $($reader)*
        }
    };
}

/// `Reach` is only returned: its rows leave the device unsorted.
fn returned(seeds: &[Pair], edges: &[Pair]) -> Vec<Pair> {
    reach!(seeds, edges, {}, [Reach], {}).collect()
}

/// `Reach` is read again: its rows are published as a sorted run first.
fn read(seeds: &[Pair], edges: &[Pair]) -> (Vec<Pair>, Vec<u32>) {
    let (reach, seen) = reach!(seeds, edges, { relation Seen(x:u32); }, [Reach, Seen], { Seen(*x) :- Reach(_, x); });
    (reach.collect(), seen.map(|(x,)| x).collect())
}

fn oracle(seeds: &[Pair], edges: &[Pair]) -> BTreeSet<Pair> {
    let mut successors = BTreeMap::<u32, Vec<u32>>::new();
    for &(x, y) in edges {
        successors.entry(x).or_default().push(y);
    }
    let mut reached: BTreeSet<Pair> = seeds.iter().copied().collect();
    let mut pending: Vec<Pair> = reached.iter().copied().collect();
    while let Some((k, x)) = pending.pop() {
        for &y in successors.get(&x).into_iter().flatten() {
            if reached.insert((k, y)) {
                pending.push((k, y));
            }
        }
    }
    reached
}

/// Every row once, whichever way the rows were produced.
fn check(case: &str, seeds: &[Pair], edges: &[Pair], declined: usize) {
    let expected: Vec<Pair> = oracle(seeds, edges).into_iter().collect();
    let points: Vec<u32> = expected.iter().map(|&(_, x)| x).collect::<BTreeSet<_>>().into_iter().collect();
    let before = gpu_datalog_runtime::bitvector_closure::declines();
    let mut rows = returned(seeds, edges);
    rows.sort_unstable();
    assert_eq!(rows, expected, "{case}: returned");
    assert_eq!(gpu_datalog_runtime::bitvector_closure::declines() - before, declined, "{case}: returned");
    let (mut rows, mut seen) = read(seeds, edges);
    rows.sort_unstable();
    seen.sort_unstable();
    assert_eq!(rows, expected, "{case}: read");
    assert_eq!(seen, points, "{case}: read");
    assert_eq!(gpu_datalog_runtime::bitvector_closure::declines() - before, 2 * declined, "{case}: read");
    let count: usize = reach!(seeds, edges, {}, [Reach], {}, counts);
    assert_eq!(count, expected.len(), "{case}: count returned");
    let counts: (usize, usize) = reach!(seeds, edges, { relation Seen(x:u32); }, [Reach, Seen],
        { Seen(*x) :- Reach(_, x); }, counts);
    assert_eq!(counts, (expected.len(), points.len()), "{case}: count published");
}

#[test]
fn forests_are_jumped_and_every_other_graph_keeps_its_rounds() {
    // A forest of 97 trees over 6,000 points whose parents precede them in
    // no code order, and one key per point.
    let parent = |i: u32| (i.wrapping_mul(2_654_435_761) >> 7) % i;
    let forest: Vec<Pair> = (1..6000).filter(|i| i % 62 != 0).map(|i| (i, parent(i))).collect();
    let every: Vec<Pair> = (0..6000).map(|i| (i, i)).collect();
    check("forest", &every, &forest, 0);

    // Paths far longer than one lane stride and one doubling of 32.
    let chain: Vec<Pair> = (0..4500).map(|i| (i, i + 1)).collect();
    let starts: Vec<Pair> = (0..=4500).map(|i| (i, i)).collect();
    check("chain", &starts, &chain, 0);

    // Codes away from zero, and a window of the keys only.
    let shifted: Vec<Pair> = chain.iter().map(|&(x, y)| (x + 70_000, y + 70_000)).collect();
    let window: Vec<Pair> = (1000..1200).map(|i| (i, i + 70_000)).collect();
    check("shifted window", &window, &shifted, 0);

    // One key starts in two trees: distinct roots, still disjoint paths.
    let two: Vec<Pair> = (0..40).map(|i| (i, i + 1)).chain((100..140).map(|i| (i, i + 1))).collect();
    check("two trees of one key", &[(7, 3), (7, 105), (8, 3)], &two, 0);

    // The key evidence is false at a point no path enters.
    let mut leaf = two.clone();
    leaf.extend([(150, 5), (150, 110)]);
    check("branching outside every path", &[(7, 3), (9, 120)], &leaf, 0);

    // No edge, and no committed row.
    check("no edge", &[(1, 2), (1, 3)], &[], 0);
    check("no seed", &[], &chain, 0);

    // One key starts twice in one tree: the paths share their root.
    check("shared root", &[(7, 3), (7, 9)], &two, 1);
    check("seed on a seed's path", &[(7, 3), (7, 4)], &two, 1);

    // A committed point reaches a cycle, or is one.
    let mut cyclic = two.clone();
    cyclic.push((41, 20));
    cyclic.push((40, 41));
    check("cycle", &[(7, 3), (8, 110)], &cyclic, 1);
    check("self loop", &[(7, 3)], &[(3, 4), (4, 4)], 1);

    // An entered point has two successors: the evidence is false where it matters.
    let mut branching = two.clone();
    branching.push((10, 120));
    check("branching on a path", &[(7, 3)], &branching, 1);
    check("branching at a seed", &[(7, 10)], &branching, 1);

    // Point codes too sparse to index an array.
    let sparse: Vec<Pair> = (0..50).map(|i| (i * 1000, (i + 1) * 1000)).collect();
    check("sparse codes", &[(7, 0)], &sparse, 1);
}
