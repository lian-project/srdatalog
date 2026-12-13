//! `polonius-mini DATA [--variant guarded|ordered|linear] [--driver written|delta-first|planned-<dataset>]
//!  [--digests REFERENCE.tsv] [--write-digests OUT.tsv]`
//!
//! Evaluates one program variant on a body directory (`<rel>.facts`) or a
//! batched DB (`<rel>.u32le`) and checks every IDB relation against a
//! reference digest file.
use polonius_shared::{Bodies, Facts, check_digests, read_digests, write_digests};
use std::{path::PathBuf, time::Instant};

const USAGE: &str = "usage: polonius-mini DATA [--variant guarded|ordered|linear] [--driver written|delta-first|planned-<dataset>] [--digests REFERENCE.tsv] [--write-digests OUT.tsv]";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let directory = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut reference = None;
    let mut output = None;
    let mut variant = String::from("guarded");
    let mut driver = String::from("delta-first");
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("missing value for {arg:?}"));
        match arg.to_str() {
            Some("--digests") => reference = Some(PathBuf::from(value()?)),
            Some("--write-digests") => output = Some(PathBuf::from(value()?)),
            Some("--variant") => variant = value()?.to_string_lossy().into_owned(),
            Some("--driver") => driver = value()?.to_string_lossy().into_owned(),
            _ => return Err(format!("unknown argument {arg:?}\n{USAGE}").into()),
        }
    }
    let run = polonius_mini::select(&variant, &driver)
        .ok_or_else(|| format!("unknown variant/driver {variant}/{driver}; known: {:?}", polonius_mini::RUNS))?;
    let start = Instant::now();
    let facts = Facts::load(&directory)?;
    let bodies = Bodies::load(&directory, &facts)?;
    println!("dataset\t{}", directory.display());
    println!("load_seconds\t{:.6}", start.elapsed().as_secs_f64());
    println!("edb_rows\t{}", facts.rows());
    println!("variant\t{variant}");
    println!("driver\t{driver}");
    let start = Instant::now();
    let mut results = run(facts, bodies);
    let elapsed = start.elapsed();
    println!("mini_evaluation_seconds\t{:.6}", elapsed.as_secs_f64());
    println!("vm_hwm_kib\t{}", vm_hwm_kib());
    println!(
        "timing_scope\tinput binding, fixpoint and output collection; excludes fact parsing and digests"
    );
    let duplicates = results.normalize();
    if !duplicates.is_empty() {
        return Err(format!("output relations with duplicate rows: {duplicates:?}").into());
    }
    let digests = results.digests();
    for digest in &digests {
        println!("{}\t{}\t{}", digest.relation, digest.count, digest.sha256);
    }
    if let Some(path) = output {
        write_digests(&path, &digests)?;
    }
    if let Some(path) = reference {
        let compared = check_digests(&digests, &read_digests(&path)?)
            .map_err(|error| format!("digest mismatch against {}:\n{error}", path.display()))?;
        println!("comparison\texact: {compared} relations equal {}", path.display());
    }
    Ok(())
}

fn vm_hwm_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find_map(|line| line.strip_prefix("VmHWM:"))
                .and_then(|value| value.trim().trim_end_matches("kB").trim().parse().ok())
        })
        .unwrap_or(0)
}
