fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let plan = args.first().and_then(|s| s.to_str());
    #[cfg(cq_whole_graph)]
    let mut plans: Vec<(&str, fn(Vec<Edge>) -> Vec<Edge>)> = match plan {
        Some("linear") => vec![("linear", linear::run)],
        Some("seeded") => vec![("seeded", seeded::run)],
        Some("both") => vec![("linear", linear::run), ("seeded", seeded::run)],
        _ => return Err("usage: dominance linear|seeded|both FILE.u32 ...".into()),
    };
    #[cfg(not(cq_whole_graph))]
    type Generated = fn(Vec<Edge>, u32, u32) -> Vec<Edge>;
    #[cfg(not(cq_whole_graph))]
    let mut plans: Vec<(&str, Generated)> = match plan {
        Some("linear") => vec![("linear", linear::run)],
        Some("seeded") => vec![("seeded", seeded::run)],
        Some("both") => vec![("linear", linear::run), ("seeded", seeded::run)],
        _ => return Err("usage: dominance linear|seeded|both FILE.u32 ...".into()),
    };
    if args.len() < 2 {
        return Err("expected at least one component file".into());
    }
    let _pool = gpu_relational_runtime::thread_pool()?;
    for file in &args[1..] {
        let path = Path::new(file);
        let input = load(path)?;
        let ranges = windows(path, &input)?;
        // The whole-graph control has no seed range, so it must fit one batch.
        #[cfg(cq_whole_graph)]
        let [sources] = ranges.as_slice() else {
            return Err("oversized components require the windowed build".into());
        };
        #[cfg(cq_whole_graph)]
        for &(name, run) in &plans {
            eprintln!("plan\t{name}\t{}\t{}", path.display(), input.len());
            let pairs = run(input.clone());
            let len = pairs.len();
            verify_paths(&input, pairs, sources.clone())?;
            eprintln!("exact\t{name}\t{len}");
        }
        #[cfg(not(cq_whole_graph))]
        for &(name, run) in &plans {
            let mut len = 0usize;
            let mut elapsed = std::time::Duration::ZERO;
            for sources in &ranges {
                let lo = u32::try_from(sources.start)?;
                let hi = u32::try_from(sources.end)?;
                let start = std::time::Instant::now();
                let pairs = run(input.clone(), lo, hi);
                elapsed += start.elapsed();
                len += pairs.len();
                verify_paths(&input, pairs, sources.clone())?;
            }
            eprintln!(
                "verified\tgenerated\t{name}\t{}\tedges={}\twindows={}\tpairs={len}\teval_s={:.6}",
                path.display(),
                input.len(),
                ranges.len(),
                elapsed.as_secs_f64()
            );
            eprintln!("exact\t{name}\t{len}");
        }
        plans.reverse();
    }
    Ok(())
}
