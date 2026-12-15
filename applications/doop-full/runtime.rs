use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;
use doop_shared::interner::{IStr, res, sym};

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

fn symbol(s: &str) -> u32 {
    sym(s).code()
}

fn text(id: u32) -> std::sync::Arc<str> {
    res(IStr::from_code(id))
}

fn is_constructor(id: u32) -> bool {
    let name = text(id);
    name.contains("<init>") && !name.contains(['\r', '\n'])
}

fn cat(parts: &[u32]) -> u32 {
    let mut s = String::new();
    for &id in parts {
        s.push_str(&text(id));
    }
    symbol(&s)
}

fn run() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let facts = args.next().ok_or("usage: doop-full FACTS [OUT]")?;
    let out = args.next();
    if args.next().is_some() {
        return Err("usage: doop-full FACTS [OUT]".into());
    }
    let start = Instant::now();
    let mut data = Data::default();
    let evaluation = evaluate(&mut data, Path::new(&facts), start)?;
    eprintln!("evaluation_seconds\t{:.6}", evaluation.as_secs_f64());
    let publication = Instant::now();
    publish(&data, out.as_deref().map(Path::new))?;
    eprintln!("publication_seconds\t{:.6}", publication.elapsed().as_secs_f64());
    eprintln!("total_seconds\t{:.6}", start.elapsed().as_secs_f64());
    Ok(())
}

fn main() {
    // Large generated programs need more than the default debug thread stack.
    let result = std::thread::Builder::new().stack_size(64 << 20)
        .spawn(|| run().map_err(|e| e.to_string())).unwrap().join().unwrap();
    if let Err(e) = result {
        eprintln!("doop-full: {e}");
        std::process::exit(1);
    }
}
