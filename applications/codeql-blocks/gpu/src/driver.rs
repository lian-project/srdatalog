fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let plan = args.first().and_then(|s| s.to_str());
    #[cfg(cq_whole_graph)]
    let mut plans: Vec<(&str, fn(Vec<Edge>) -> Vec<Edge>)> = match plan {
        Some("linear") => vec![("linear", linear::run)],
        Some("seeded") => vec![("seeded", seeded::run)],
        Some("both") => vec![("linear", linear::run), ("seeded", seeded::run)],
        Some("forest") => vec![("forest", seeded::run)],
        _ => return Err("usage: dominance linear|seeded|both|forest FILE.u32 ...".into()),
    };
    #[cfg(not(cq_whole_graph))]
    type Generated = fn(Vec<Edge>, u32, u32) -> Vec<Edge>;
    #[cfg(not(cq_whole_graph))]
    let mut plans: Vec<(&str, Generated)> = match plan {
        Some("linear") => vec![("linear", linear::run)],
        Some("seeded") => vec![("seeded", seeded::run)],
        Some("both") => vec![("linear", linear::run), ("seeded", seeded::run)],
        Some("forest") => vec![("forest", seeded::run)],
        _ => return Err("usage: dominance linear|seeded|both|forest FILE.u32 ...".into()),
    };
    if args.len() < 2 {
        return Err("expected at least one component file".into());
    }
    let pool = gpu_relational_runtime::thread_pool()?;
    let mut forest = (plan == Some("forest"))
        .then(|| forest::Plan::new(pool))
        .transpose()?;
    for file in &args[1..] {
        let path = Path::new(file);
        let input = load(path)?;
        let ranges = windows(path, &input)?;
        // The whole-graph control has no seed range. Only the forest can
        // process oversized inputs; a generated fallback must fit one batch.
        #[cfg(cq_whole_graph)]
        let segmented = ranges.len() > 1;
        #[cfg(cq_whole_graph)]
        if segmented && forest.is_none() {
            return Err("oversized components require the forest plan".into());
        }
        #[cfg(cq_whole_graph)]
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
        #[cfg(not(cq_whole_graph))]
        for &(name, run) in &plans {
            let mut len = 0usize;
            let mut elapsed = std::time::Duration::ZERO;
            let mut fallback = false;
            for sources in &ranges {
                let lo = u32::try_from(sources.start)?;
                let hi = u32::try_from(sources.end)?;
                let start = std::time::Instant::now();
                if let Some(plan) = forest.as_mut().filter(|_| !fallback) {
                    if let Some(pairs) = plan.run(&input, sources.clone())? {
                        elapsed += start.elapsed();
                        len += pairs.len();
                        verify_ordered(&input, pairs, sources.clone())?;
                        continue;
                    }
                    // Eligibility depends on the full graph, never the window.
                    fallback = true;
                    eprintln!("fallback\tforest\tseeded\t{}", path.display());
                }
                let pairs = run(input.clone(), lo, hi);
                elapsed += start.elapsed();
                len += pairs.len();
                verify(&input, pairs, sources.clone())?;
            }
            let (kind, executed) = match (name, fallback) {
                ("forest", true) => ("generated-fallback", "seeded"),
                ("forest", false) => ("handwritten", "forest"),
                _ => ("generated", name),
            };
            eprintln!(
                "verified\t{kind}\t{executed}\t{}\tedges={}\twindows={}\tpairs={len}\teval_s={:.6}",
                path.display(),
                input.len(),
                ranges.len(),
                elapsed.as_secs_f64()
            );
            eprintln!("exact\t{executed}\t{len}");
        }
        plans.reverse();
    }
    Ok(())
}
