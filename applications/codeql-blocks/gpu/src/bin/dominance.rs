//! Dominance.qll:71,79: strict transitive closure of the CodeQL immediate
//! dominator or post-dominator relation. Input columns are (node, parent).
#![recursion_limit = "2048"]
#![allow(non_snake_case, unused_variables)]
use datalog_codeql_blocks::{
    Result,
    dominance::{Edge, load, verify, verify_ordered, windows},
};
use std::{env, path::Path};

mod forest;

macro_rules! closure {
    ($name:ident, {$($decl:tt)*}, {$($rules:tt)*}) => {
        mod $name {
            use super::Edge;
            pub fn run(input: Vec<Edge>) -> Vec<Edge> {
                let pairs = cq_datalog::datalog! {
                    pipeline {
                        incremental = ::cq_datalog::passes::incremental(driver(delta_first););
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
                    struct StrictDom;
                    relation Parent(n:u32,d:u32) = (input);
                    relation Strict(n:u32,d:u32);
                    $($decl)*
                    output Strict;
                    $($rules)*
                };
                pairs.collect()
            }
        }
    };
}

closure!(linear, {}, {
    Strict(n,d) :- Parent(n,d);
    Strict(n,d) :- Strict(n,p), Parent(p,d);
});

// Any positive path length has the unique form 8k + r, 1 <= r <= 8.
// Seed lengths 1..8 before recursion. Every step then extends each delta
// row by eight via the small edge index, without expanding all anchors in
// a single final join. Multiple paths to one ancestor still count once.
closure!(seeded, {
    relation Two(n:u32,d:u32);
    relation Four(n:u32,d:u32);
    relation Eight(n:u32,d:u32);
    relation UpToTwo(n:u32,d:u32);
    relation UpToFour(n:u32,d:u32);
}, {
    Two(n,d) :- Parent(n,p), Parent(p,d);
    Four(n,d) :- Two(n,p), Two(p,d);
    Eight(n,d) :- Four(n,p), Four(p,d);
    UpToTwo(n,d) :- Parent(n,d);
    UpToTwo(n,d) :- Two(n,d);
    UpToFour(n,d) :- UpToTwo(n,d);
    UpToFour(n,d) :- Two(n,p), UpToTwo(p,d);
    Strict(n,d) :- UpToFour(n,d);
    Strict(n,d) :- Four(n,p), UpToFour(p,d);
    Strict(n,d) :- Strict(n,p), Eight(p,d);
});

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let plan = args.first().and_then(|s| s.to_str());
    let mut plans: Vec<(&str, fn(Vec<Edge>) -> Vec<Edge>)> = match plan {
        Some("linear") => vec![("linear", linear::run)],
        Some("seeded") => vec![("seeded", seeded::run)],
        Some("both") => vec![("linear", linear::run), ("seeded", seeded::run)],
        Some("forest") => vec![("forest", seeded::run)],
        _ => return Err("usage: dominance linear|seeded|both|forest FILE.u32 ...".into()),
    };
    if args.len() < 2 {
        return Err("expected at least one component file".into());
    }
    let pool = gpu_datalog_runtime::thread_pool()?;
    let mut forest = (plan == Some("forest"))
        .then(|| forest::Plan::new(pool))
        .transpose()?;
    for file in &args[1..] {
        let path = Path::new(file);
        let input = load(path)?;
        let ranges = windows(path, &input)?;
        let segmented = ranges.len() > 1;
        if segmented && forest.is_none() {
            return Err("oversized components require the forest plan".into());
        }
        for &(name, run) in &plans {
            eprintln!("plan\t{name}\t{}\t{}", path.display(), input.len());
            let mut len = 0usize;
            for sources in &ranges {
                if let Some(plan) = &mut forest {
                    if let Some(pairs) = plan.run(&input, sources.clone())? {
                        len += pairs.len();
                        verify_ordered(&input, pairs, sources.clone())?;
                        continue;
                    }
                    if segmented {
                        return Err("non-forest component exceeds the batch budget".into());
                    }
                    eprintln!("fallback\tseeded");
                }
                let pairs = run(input.clone());
                len += pairs.len();
                verify(&input, pairs, sources.clone())?;
            }
            eprintln!("exact\t{name}\t{len}");
        }
        plans.reverse();
    }
    Ok(())
}
