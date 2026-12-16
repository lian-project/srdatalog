//! `polonius-gpu DATA [--variant V[,V...]] [--repeat N] [--gpu-only] [--digests REFERENCE.tsv] [--write-digests OUT.tsv]`
//!
//! Default mode also evaluates `polonius-mini` (same variant, delta-first) and
//! compares all 22 complete IDB tuple sets. `--gpu-only` skips it, so a timeout
//! bounds the GPU run alone; `--digests` checks the GPU results against a
//! reference digest file. Several variants with `--repeat N` run interleaved
//! (`a,b,a,b,…`) on one loaded input, each run checked; every run prints a
//! `run` line on stdout and stderr before its results.
use polonius_shared::{Bodies, Facts, check_digests, read_digests, write_digests};
use std::{path::PathBuf, time::Instant};

const USAGE: &str = "usage: polonius-gpu DATA [--variant V[,V...]] [--repeat N] [--gpu-only] [--digests REFERENCE.tsv] [--write-digests OUT.tsv]";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let directory = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut gpu_only = false;
    let mut reference = None;
    let mut output = None;
    let mut variants = String::from("guarded");
    let mut repeat = 1usize;
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("missing value for {arg:?}"));
        match arg.to_str() {
            Some("--gpu-only") => gpu_only = true,
            Some("--digests") => reference = Some(PathBuf::from(value()?)),
            Some("--write-digests") => output = Some(PathBuf::from(value()?)),
            Some("--variant") => variants = value()?.to_string_lossy().into_owned(),
            Some("--repeat") => repeat = value()?.to_string_lossy().parse()?,
            _ => return Err(format!("unknown argument {arg:?}\n{USAGE}").into()),
        }
    }
    let selected = variants
        .split(',')
        .map(|variant| {
            polonius_gpu::select(variant).map(|(run, rules)| (variant, run, rules)).ok_or_else(|| {
                let known: Vec<_> = polonius_gpu::VARIANTS.iter().map(|(name, _, _)| *name).collect();
                format!("unknown variant {variant}; known: {known:?}")
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let start = Instant::now();
    let facts = Facts::load(&directory)?;
    let bodies = Bodies::load(&directory, &facts)?;
    println!("dataset\t{}", directory.display());
    println!("load_seconds\t{:.6}", start.elapsed().as_secs_f64());
    println!("edb_rows\t{}", facts.rows());
    let expected_digests = reference.as_ref().map(|path| read_digests(path)).transpose()?;
    // CUDA context creation is outside the evaluation time; upload, layout
    // construction, fixpoint, download and output collection are inside.
    let _pool = gpu_relational_runtime::thread_pool()?;
    for round in 0..repeat {
        for &(variant, run, rules) in &selected {
            println!("run\t{round}\t{variant}");
            eprintln!("run\t{round}\t{variant}");
            println!("variant\t{variant}");
            let (input, input_bodies) = (facts.clone(), bodies.clone());
            let start = Instant::now();
            let mut actual = run(input, input_bodies);
            let gpu_elapsed = start.elapsed();
            println!("gpu_evaluation_seconds\t{:.6}", gpu_elapsed.as_secs_f64());
            println!(
                "timing_scope\tGPU includes upload, layout construction, fixpoint, download; excludes fact loading, CUDA context creation and checks; GPU_DATALOG_PHASES=1 splits setup/fixpoint/output"
            );
            let duplicates = actual.normalize();
            if !duplicates.is_empty() {
                return Err(format!("GPU output relations with duplicate rows: {duplicates:?}").into());
            }
            let digests = actual.digests();
            for digest in &digests {
                println!("{}\t{}\t{}", digest.relation, digest.count, digest.sha256);
            }
            if let Some(path) = &output {
                write_digests(path, &digests)?;
            }
            if let (Some(path), Some(expected)) = (&reference, &expected_digests) {
                let compared = check_digests(&digests, expected)
                    .map_err(|error| format!("GPU digest mismatch ({variant}) against {}:\n{error}", path.display()))?;
                println!("digest_comparison\texact: {compared} relations equal {}", path.display());
            }
            if gpu_only {
                println!("comparison\tmini skipped (--gpu-only)");
                continue;
            }
            let start = Instant::now();
            let mut expected = polonius_mini::select(rules, "delta-first").expect("same rules")(facts.clone(), bodies.clone());
            println!("mini_evaluation_seconds\t{:.6}", start.elapsed().as_secs_f64());
            expected
                .compare(&mut actual)
                .map_err(|error| format!("GPU versus mini exact comparison failed:\n{error}"))?;
            println!("comparison\texact full-tuple sets, all 22 outputs versus polonius-mini");
        }
    }
    Ok(())
}
