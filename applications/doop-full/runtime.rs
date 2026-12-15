use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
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

// No line trimming: an empty parameter list, leading spaces and trailing
// fields are significant. Intern in input order, then canonicalize full rows.
fn load<T: Ord, const N: usize>(
    path: &Path,
    parse: impl Fn([&str; N]) -> Result<T>,
) -> Result<Vec<T>> {
    let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut reader = BufReader::new(file);
    let mut line = String::new();
    let mut rows = Vec::new();
    while reader.read_line(&mut line)? != 0 {
        let row = line.strip_suffix('\n').unwrap_or(&line);
        let mut fields = row.split('\t');
        let mut parts = [""; N];
        let bad = || format!("{}:{}: expected {N} columns", path.display(), rows.len() + 1);
        for part in &mut parts {
            *part = fields.next().ok_or_else(bad)?;
        }
        if fields.next().is_some() {
            return Err(bad().into());
        }
        let value = parse(parts).map_err(|e| format!("{}:{}: {e}", path.display(), rows.len()+1))?;
        rows.push(value);
        line.clear();
    }
    rows.sort_unstable();
    rows.dedup();
    Ok(rows)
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
    let literals = load_all(Path::new(&facts), &mut data)?;
    eprintln!("load_seconds\t{:.6}", start.elapsed().as_secs_f64());
    let evaluation = Instant::now();
    evaluate(&mut data, &literals);
    eprintln!("evaluation_seconds\t{:.6}", evaluation.elapsed().as_secs_f64());
    publish(&data, out.as_deref().map(Path::new))?;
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
