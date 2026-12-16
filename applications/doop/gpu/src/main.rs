use std::{path::PathBuf, time::Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut directory = PathBuf::from("/tmp/doop-data/cassandra");
    let mut gpu_only = false;
    for argument in std::env::args_os().skip(1) {
        if argument == "--gpu-only" {
            gpu_only = true;
        } else {
            directory = PathBuf::from(argument);
        }
    }

    // `--gpu-only` loads once and skips the CPU reference and comparison, so a
    // timeout bounds the GPU evaluation alone; set GPU_DATALOG_PHASES=1 for the
    // setup / fixpoint / output split.
    let load = Instant::now();
    if gpu_only {
        gpu_relational_runtime::phases::preparation_since(load);
    }
    let gpu_facts = gpu_relational_runtime::load_during_init(|| {
        let facts = doop_shared::Facts::load_for_gpu(&directory)?;
        eprintln!("load_seconds\t{:.6}", load.elapsed().as_secs_f64());
        std::io::Result::Ok(facts)
    })?;
    let mini_facts = if gpu_only {
        None
    } else {
        Some(doop_shared::Facts::load(&directory)?)
    };
    // The pool is ready on this thread. Evaluation still excludes context
    // creation and includes transfers, layout construction and output decoding.
    let reference = mini_facts.map(|facts| {
        let start = Instant::now();
        let expected = doop_mini::run(facts);
        (expected, start.elapsed())
    });
    let start = Instant::now();
    let mut actual = doop_gpu::run(gpu_facts);
    let gpu_elapsed = start.elapsed();
    println!("dataset\t{}", directory.display());
    if let Some(path) = std::env::var_os("BENCH_CHECK_WITNESS") {
        let started = Instant::now();
        let policy = bench_check::Policy::from_env(0)?;
        bench_check::write_witness(&PathBuf::from(path), &actual.witness(policy))?;
        eprintln!("phase\tbench_check_witness\tdone\t{:.6}", started.elapsed().as_secs_f64());
    }
    if gpu_only && std::env::var_os("BENCH_CHECK_REFERENCE").is_some() {
        return Err("reference export requires ordinary full mode".into());
    }
    let Some((mut expected, mini_elapsed)) = reference else {
        println!("comparison\tskipped (--gpu-only)");
        println!("gpu_evaluation_seconds\t{:.6}", gpu_elapsed.as_secs_f64());
        actual.print_sizes();
        return Ok(());
    };
    expected
        .compare(&mut actual)
        .map_err(|error| format!("GPU versus mini exact comparison failed: {error}"))?;
    if let Some(path) = std::env::var_os("BENCH_CHECK_REFERENCE") {
        bench_check::write_witness(&PathBuf::from(path), &expected.witness(bench_check::Policy::full()))?;
    }
    println!("comparison\texact full-tuple sets, all 26 outputs");
    println!("mini_evaluation_seconds\t{:.6}", mini_elapsed.as_secs_f64());
    println!("gpu_evaluation_seconds\t{:.6}", gpu_elapsed.as_secs_f64());
    println!(
        "timing_scope\tGPU includes upload, layout construction, execution, download; excludes fact loading and CUDA context creation; GPU_DATALOG_PHASES=1 splits setup/fixpoint/output"
    );
    actual.print_sizes();
    Ok(())
}
