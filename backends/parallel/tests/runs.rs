//! Sorted-run layouts and admission independently preserve exact Round answers.
use std::collections::BTreeSet;

fn sparse_graph() -> Vec<(i32, i32)> {
    // Match the sharded-layout fixture: 2,000 nodes and a 4,500-row seed,
    // with three successors per source and several recursive publication rounds.
    let mut state = 0x5eed_u64;
    let mut edges = Vec::with_capacity(4500);
    for source in 0..1500 {
        let next_layer = (source / 500 + 1) * 500;
        let column = source % 500;
        edges.push((source, next_layer + column));
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let first = 1 + ((state >> 32) % 249) as i32;
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let second = 250 + ((state >> 32) % 250) as i32;
        edges.push((source, next_layer + (column + first) % 500));
        edges.push((source, next_layer + (column + second) % 500));
    }
    edges
}

fn assert_exact<T: Ord + std::fmt::Debug>(
    actual: impl IntoIterator<Item = T>,
    expected: &BTreeSet<T>,
    threads: usize,
    configuration: &str,
) {
    let rows: Vec<_> = actual.into_iter().collect();
    assert_eq!(
        rows.len(),
        expected.len(),
        "duplicate or missing rows: {configuration}/{threads}",
    );
    assert_eq!(
        &rows.into_iter().collect::<BTreeSet<_>>(),
        expected,
        "{configuration}/{threads}",
    );
}

macro_rules! configurations {
    ($check:ident) => {
        $check!(whole; layouts(runs));
        $check!(by_head; layouts(runs));
        $check!(asynchronous; layouts(runs));
        $check!(whole; layouts(sharded));
        $check!(by_head; layouts(sharded));
        $check!(asynchronous; layouts(sharded));
    };
}

macro_rules! closure {
    ($edges:expr; $($pipeline:tt)*) => {
        cq_datalog::datalog! {
            pipeline { $($pipeline)* }
            struct Closure;
            relation Edge(x:i32, y:i32) = ($edges);
            relation Reach(x:i32, y:i32);
            output Reach;
            Reach(*x, *y) :- Edge(x, y);
            Reach(*x, *z) :- Reach(x, y), Reach(y, z);
        }
    };
}

#[test]
fn recursive_keyed_joins_match_round_on_2000_node_sparse_graph() {
    let edges = sparse_graph();
    let expected: BTreeSet<_> = closure!(&edges;
        print = cq_datalog_test_passes::eval_round;
    )
    .into_iter()
    .collect();
    for threads in [1, 4, 8] {
        rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap().install(|| {
            macro_rules! check {
                ($schedule:ident; $($storage:tt)*) => {
                    assert_exact(closure!(&edges;
                        fork = cq_datalog::passes::fork(timing = none;);
                        storage_rewrites = [cq_datalog_parallel::shard_storage($($storage)*)];
                        round = [cq_datalog_schedule::schedule($schedule), cq_datalog_parallel::partition(threshold = 0, grain = 128)];
                        print = cq_datalog_parallel::print_rounds;
                    ), &expected, threads, stringify!($schedule; $($storage)*));
                };
            }
            configurations!(check);
        });
    }
}

#[test]
fn mixed_runs_and_sharded_admission_in_recursive_join() {
    let edges = vec![(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)];
    // Both paths through the diamond propose (0, 3), then (0, 4).
    let expected = BTreeSet::from([
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    ]);
    for threads in [1, 4] {
        rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap().install(|| {
            let (reach, answer) = cq_datalog::datalog! {
                pipeline {
                    fork = cq_datalog::passes::fork(timing = none;);
                    storage_rewrites = [cq_datalog_parallel::shard_storage(layouts([Reach => runs, Answer => sharded]))];
                    round = [cq_datalog_schedule::schedule(whole), cq_datalog_parallel::partition(threshold = 0, grain = 1)];
                    print = cq_datalog_parallel::print_rounds;
                }
                struct Mixed;
                relation Edge(x:i32, y:i32) = (&edges);
                relation Reach(x:i32, y:i32);
                relation Answer(x:i32, y:i32);
                output Reach, Answer;
                Reach(*x, *y) :- Edge(x, y);
                Reach(*x, *z) :- Reach(x, y), Answer(y, z);
                Answer(*x, *y) :- Reach(x, y);
            };
            assert_exact(reach, &expected, threads, "Reach/runs");
            assert_exact(answer, &expected, threads, "Answer/sharded");
        });
    }
}

#[test]
fn keyed_three_member_scc_matches_round() {
    let edges = sparse_graph();
    macro_rules! run {
        ($($pipeline:tt)*) => {
            cq_datalog::datalog! {
                pipeline { $($pipeline)* }
                struct Cycle;
                relation Edge(x:i32, y:i32) = (&edges);
                relation A(x:i32, y:i32);
                relation B(x:i32, y:i32);
                relation C(x:i32, y:i32);
                output A, B, C;
                A(*x, *y) :- Edge(x, y);
                A(*x, *z) :- C(x, y), B(y, z);
                B(*x, *y) :- A(x, y);
                C(*x, *y) :- B(x, y);
            }
        };
    }
    let (a, b, c) = run!(print = cq_datalog_test_passes::eval_round;);
    let expected = (
        a.into_iter().collect::<BTreeSet<_>>(),
        b.into_iter().collect::<BTreeSet<_>>(),
        c.into_iter().collect::<BTreeSet<_>>(),
    );
    for threads in [1, 4, 8] {
        rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap().install(|| {
            macro_rules! check {
                ($schedule:ident; $($storage:tt)*) => {{
                    let (a, b, c) = run!(
                        fork = cq_datalog::passes::fork(timing = none;);
                        storage_rewrites = [cq_datalog_parallel::shard_storage($($storage)*)];
                        round = [cq_datalog_schedule::schedule($schedule), cq_datalog_parallel::partition(threshold = 0, grain = 128)];
                        print = cq_datalog_parallel::print_rounds;
                    );
                    let configuration = stringify!($schedule; $($storage)*);
                    assert_exact(a, &expected.0, threads, configuration);
                    assert_exact(b, &expected.1, threads, configuration);
                    assert_exact(c, &expected.2, threads, configuration);
                }};
            }
            configurations!(check);
        });
    }
}
