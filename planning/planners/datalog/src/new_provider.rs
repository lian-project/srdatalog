//! Project creation belongs to the CLI, not the schedule parser or registry.
use cq_cost::artifacts::publish_new;
use std::{error::Error, fs, path::Path};

pub const USAGE: &str = "cq-compile new-provider NAME [--out DIR] [--srdatalog CHECKOUT]
  Create a standalone Rust library with search, replay and a Rocq proof.
  DIR defaults to NAME. Its parent must exist; DIR must not exist.
  CHECKOUT defaults to the SRDatalog source tree used to build this binary.";

pub fn create(mut args: impl Iterator<Item = String>) -> Result<(), Box<dyn Error>> {
    let name = args.next().ok_or(USAGE)?;
    if matches!(name.as_str(), "--help" | "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let ident = name.replace('-', "_");
    if !name.starts_with(|c: char| c.is_ascii_alphabetic())
        || !ident.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || syn::parse_str::<syn::Ident>(&ident).is_err()
        || matches!(ident.as_str(), "gen" | "test" | "build" | "deps" | "examples" | "incremental"
            | "std" | "core" | "alloc" | "proc_macro" | "cq_schedule" | "cq_schedule_graph" | "syn" | "proc_macro2")
    {
        return Err("expected an unreserved Rust package name starting with an ASCII letter".into());
    }
    let (mut out, mut root) = (None, None);
    while let Some(key) = args.next() {
        let value = args.next().filter(|v| !v.starts_with("--") && !v.is_empty()).ok_or(USAGE)?;
        match key.as_str() {
            "--out" if out.is_none() => out = Some(value),
            "--srdatalog" if root.is_none() => root = Some(value),
            _ => return Err(USAGE.into()),
        }
    }
    let destination = Path::new(out.as_deref().unwrap_or(&name));
    let root = Path::new(root.as_deref().unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../../..")))
        .canonicalize()?;
    let schedule = root.join("planning/schedule");
    let graph = root.join("planning/schedule-graph");
    if !schedule.join("Cargo.toml").is_file() || !graph.join("Cargo.toml").is_file()
        || !root.join("doc/formal/proofs/calculus/ProviderV1.v").is_file()
    {
        return Err("expected an SRDatalog checkout with the provider API and proofs".into());
    }
    let manifest = format!(r#"[workspace]
resolver = "3"

[package]
name = "{name}"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
cq-schedule = {{ path = {} }}
cq-schedule-graph = {{ path = {} }}
proc-macro2 = "1"
syn = {{ version = "2", features = ["full"] }}"#, serde_json::to_string(&schedule)?, serde_json::to_string(&graph)?);
    let main = include_str!("../templates/provider/main.rs.in").replace("@crate@", &ident);
    let files = [
        ("Cargo.toml", manifest.as_str()),
        ("src/lib.rs", include_str!("../templates/provider/lib.rs")),
        ("src/main.rs", main.as_str()),
        ("schedule.dl", include_str!("../templates/provider/schedule.dl")),
        ("Provider.v", include_str!("../templates/provider/Provider.v")),
        ("Makefile", include_str!("../templates/provider/Makefile")),
        (".gitignore", "/target/"),
    ];
    // Claim the directory exclusively. Roll back only files we published,
    // never recursively remove a directory another writer might have used.
    fs::create_dir(destination).map_err(|e| format!("{}: {e}", destination.display()))?;
    let src = destination.join("src");
    if let Err(e) = fs::create_dir(&src) {
        let _ = fs::remove_dir(destination);
        return Err(e.into());
    }
    for (index, (file, contents)) in files.iter().enumerate() {
        if let Err(e) = publish_new(&destination.join(file), contents.trim_end().as_bytes()) {
            for (path, _) in &files[..index] {
                let _ = fs::remove_file(destination.join(path));
            }
            let _ = fs::remove_dir(src);
            let _ = fs::remove_dir(destination);
            return Err(e.into());
        }
    }
    println!("Created {}. In that directory run `cargo test`, `cargo run -- 7`, and `make proofs`.", destination.display());
    Ok(())
}
