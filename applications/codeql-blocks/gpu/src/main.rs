//! codeql-blocks-gpu ENCODED_DIR linear|stride|contract|all [REPS]
//! GPU_DATALOG_PHASES=1 emits synchronized setup, fixpoint and output times.
use codeql_blocks_gpu::{Output, contract, linear, stride};
use datalog_codeql_blocks::{Graph, Result, load};
use std::{env, path::Path};

fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let usage = "usage: codeql-blocks-gpu ENCODED_DIR linear|stride|contract|all [REPS]";
    if !(3..=4).contains(&args.len()) {
        return Err(usage.into());
    }
    let dir = Path::new(&args[1]);
    let count: std::num::NonZeroUsize = args.get(3).map_or("1", String::as_str).parse()?;
    let mut plans: Vec<(&str, fn(&Graph) -> Output)> = match args[2].as_str() {
        "linear" => vec![("linear", linear::run_borrowed)],
        "stride" => vec![("stride", stride::run_borrowed)],
        "contract" => vec![("contract", contract::run_borrowed)],
        "all" => vec![
            ("linear", linear::run_borrowed),
            ("stride", stride::run_borrowed),
            ("contract", contract::run_borrowed),
        ],
        _ => return Err(usage.into()),
    };
    let graph = load(dir)?;
    eprintln!(
        "nodes={} extended={} adapted={} roots={} bodies={} handlers={}",
        graph.nodes.len(),
        graph.extended.len(),
        graph.adapted.len(),
        graph.roots.len(),
        graph.bodies.len(),
        graph.handlers.len()
    );
    let _pool = gpu_relational_runtime::thread_pool()?;
    #[cfg(feature = "counts")]
    let mut baseline = None;
    for rep in 0..count.get() {
        for &(name, run) in &plans {
            eprintln!("plan\t{name}\t{rep}");
            let out = run(&graph);
            #[cfg(feature = "counts")]
            {
                for (relation, rows) in &out {
                    eprintln!("count\t{relation}\t{rows}");
                }
                let (first, expected) = baseline.get_or_insert((name, out));
                if out != *expected {
                    return Err(format!(
                        "{name} rep {rep}: counts differ from {first} rep 0: {out:?} vs {expected:?}"
                    )
                    .into());
                }
            }
            #[cfg(not(feature = "counts"))]
            if rep == 0 {
                datalog_codeql_blocks::verify(dir, out)?;
            }
        }
        plans.rotate_left(1);
    }
    Ok(())
}
