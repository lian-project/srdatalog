//! `ddisasm-full-gpu FACTS_DIR MEM_FACTS [--out DIR]`: evaluate the full
//! extraction with the GPU pipeline and write the 37 outputs as Souffle TSV
//! (compare with `applications/ddisasm-full/compare.py`).
use datalog_ddisasm_full as full;
use gpu_relational_runtime::word::DeviceDictionary;
use std::{path::PathBuf, time::Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let usage = "usage: ddisasm-full-gpu FACTS_DIR MEM_FACTS [--out DIR]";
    let facts_dir = PathBuf::from(args.next().ok_or(usage)?);
    let memory = PathBuf::from(args.next().ok_or(usage)?);
    let mut out = None;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--out") => out = Some(PathBuf::from(args.next().ok_or(usage)?)),
            _ => return Err(format!("unknown argument {arg:?}; {usage}").into()),
        }
    }
    let mut interner = full::Interner::default();
    let consts = full::Consts::new(&mut interner);
    let start = Instant::now();
    let facts = full::load(&facts_dir, &memory, &mut interner).map_err(|e| e.to_string())?;
    let (coded, words) = full::encode_inputs(facts).map_err(|e| e.to_string())?;
    println!("load_seconds\t{:.3}", start.elapsed().as_secs_f64());
    println!("static_words\t{:?}", words.static_words());
    let pool = gpu_relational_runtime::thread_pool()?;
    let resident = DeviceDictionary::upload(pool, &words)?;
    let start = Instant::now();
    let results = ddisasm_full_gpu::engine::evaluate(coded, consts, resident.handle());
    let elapsed = start.elapsed();
    println!("gpu_evaluation_seconds\t{:.3}", elapsed.as_secs_f64());
    println!("gpu_evaluation_ns\t{}", elapsed.as_nanos());
    resident.download(&words)?;
    words.check()?;
    println!("dynamic_words\t{:?}", words.dynamic_words());
    for (name, count) in full::cq_word::EVENT_NAMES.iter().zip(words.events()) {
        println!("word_{name}\t{count}");
    }
    for (name, count) in results.counts() {
        println!("count\t{name}\t{count}");
    }
    if let Some(dir) = out {
        std::fs::create_dir_all(&dir)?;
        results.write(&dir, &interner, &words).map_err(|e| e.to_string())?;
    }
    Ok(())
}
