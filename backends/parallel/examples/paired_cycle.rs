//! cargo run --release --locked -p cq-datalog-parallel --example paired_cycle
//! Use default features for end-to-end timings (including layouts and output).
//! The queries use the CodeQL host benchmark's delta-first and sharding policies.
//! To inspect selection, run `cargo +nightly rustc --release --locked
//! -p cq-datalog-parallel --example paired_cycle -- -Zunpretty=expanded`.
//! Only the two `*_members` functions should call `cq_storage::cycle`.
use std::time::{Duration, Instant};

type Edge = (u32, u32);
type Query = fn(&[Edge]) -> Vec<u32>;

// The ordinary-round control uses a constant-true seed predicate. The checked
// shortcut requires a single bare atom. No observer, extra output, changed
// join order, or per-edge runtime test is needed.
macro_rules! query {
    ($name:ident, [$($guard:tt)*], [$($pipeline:tt)*]) => {
        fn $name(edges: &[Edge]) -> Vec<u32> {
            let result = cq_datalog::datalog! {
                pipeline {
                    incremental = ::cq_datalog::passes::incremental(driver(delta_first););
                    $($pipeline)*
                }
                struct Diagonal;
                relation Arc(x:u32,y:u32) = (edges);
                relation Walk(x:u32,y:u32);
                relation Member(x:u32);
                output Member;
                Walk(*x,*y) :- Arc(x,y) $($guard)*;
                Walk(*x,*z) :- Walk(x,y), Arc(y,z);
                Member(*x) :- Walk(x,x);
            };
            result.map(|(x,)| x).collect()
        }
    };
}

macro_rules! pair {
    ($rounds:ident, $members:ident; $($pipeline:tt)*) => {
        query!($rounds, [, if true], [$($pipeline)*]);
        query!($members, [], [$($pipeline)*]);
    };
}

pair!(serial_rounds, serial_members;);
pair!(rayon_rounds, rayon_members;
    storage_rewrites = [cq_datalog_parallel::shard_storage(layouts(sharded))];
    round = [cq_datalog_parallel::partition(threshold = 64)];
    print = cq_datalog_parallel::print_rounds;
);

fn measure(backend: &str, case: &str, edges: &[Edge], expected: &[u32], queries: [Query; 2]) {
    // Match the GPU cases and pair order. Warm both paths, then alternate
    // which goes first. Time generated execution through output collection;
    // pool entry, sorting and exact verification are outside the timer.
    const PAIRS: usize = 6;
    let mut samples = [[Duration::ZERO; PAIRS]; 2];
    for pair in 0..=PAIRS {
        for index in [1 - pair % 2, pair % 2] {
            let start = Instant::now();
            let mut rows = queries[index](edges);
            let elapsed = start.elapsed();
            rows.sort_unstable();
            assert_eq!(rows, expected, "{backend} {case} pair {pair} variant {index}");
            if pair != 0 {
                samples[index][pair - 1] = elapsed;
            }
        }
    }
    let [rounds, members] = samples.map(|mut times| {
        times.sort_unstable();
        (times[PAIRS / 2 - 1] + times[PAIRS / 2]).as_secs_f64() * 500_000.0
    });
    println!(
        "{backend}\t{case}\t{rounds:.2}\t{members:.2}\t{:.2}",
        rounds / members
    );
}

fn main() {
    let cases: [(&str, Vec<Edge>, Vec<u32>); 4] = [
        ("chain", (0..512).map(|x| (x, x + 1)).collect(), vec![]),
        (
            "ring",
            (0..512).map(|x| (x, (x + 1) % 512)).collect(),
            (0..512).collect(),
        ),
        ("star", (1..8192).map(|x| (0, x)).collect(), vec![]),
        (
            "islands",
            (0..4096).map(|x| (x, (x & !3) | ((x + 1) & 3))).collect(),
            (0..4096).collect(),
        ),
    ];
    println!("backend\tcase\trounds_us\tmembers_us\tspeedup");
    for (case, edges, expected) in &cases {
        measure(
            "serial",
            case,
            edges,
            expected,
            [serial_rounds, serial_members],
        );
    }
    for (workers, backend) in [(1, "rayon1"), (4, "rayon4")] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap();
        pool.install(|| {
            for (case, edges, expected) in &cases {
                measure(backend, case, edges, expected, [rayon_rounds, rayon_members]);
            }
        });
    }
}
