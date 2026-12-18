use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const CHECKOUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../..");

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "cq-new-provider-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cq-compile"))
            .current_dir(&self.0)
            .arg("new-provider")
            .args(args)
            .output().unwrap()
    }

    fn create(&self, args: &[&str], destination: &str) {
        let output = self.run(args);
        assert!(output.status.success(), "{args:?}: {}", String::from_utf8_lossy(&output.stderr));
        let root = self.0.join(destination);
        for file in ["Cargo.toml", "src/lib.rs", "Provider.v", "Makefile"] {
            let path = root.join(file);
            assert!(path.is_file() && path.metadata().unwrap().len() > 0, "missing or empty {path:?}");
        }
    }

    fn reject(&self, args: &[&str]) {
        let output = self.run(args);
        assert!(!output.status.success(), "unexpectedly accepted {args:?}");
        assert!(!output.stderr.is_empty(), "no diagnostic for {args:?}");
    }
}

impl Drop for Fixture {
    fn drop(&mut self) { fs::remove_dir_all(&self.0).unwrap(); }
}

#[test]
fn creates_the_package_in_the_requested_directory() {
    let dir = Fixture::new();
    dir.create(&["Example-2_v"], "Example-2_v");
    fs::create_dir(dir.0.join("packages")).unwrap();
    dir.create(&["custom", "--out", "packages/plugin", "--srdatalog", CHECKOUT], "packages/plugin");
    assert!(!dir.0.join("custom").exists());
}

#[test]
fn invalid_names_are_rejected_even_with_a_valid_destination() {
    let dir = Fixture::new();
    for name in [
        "", "2bad", "_bad", "-bad", "bad.name", "bad/name", "bad name", "café",
        "type", "abstract", "gen", "build", "deps", "examples", "incremental",
    ] {
        dir.reject(&[name, "--out", "plugin"]);
        assert!(fs::read_dir(&dir.0).unwrap().next().is_none(), "left files for {name:?}");
    }
}

#[test]
fn validates_arguments_and_paths_before_writing() {
    let dir = Fixture::new();
    for args in [
        &[][..], &["--out", "plugin"], &["custom", "--out"], &["custom", "--srdatalog"],
        &["custom", "--unknown", "value"], &["custom", "--out", "one", "--out", "two"],
        &["custom", "--srdatalog", CHECKOUT, "--srdatalog", CHECKOUT],
        &["custom", "--out", "missing/plugin"], &["custom", "--srdatalog", "missing"],
        &["custom", "--out", "plugin", "--srdatalog", "."],
    ] {
        dir.reject(args);
        assert!(fs::read_dir(&dir.0).unwrap().next().is_none(), "left files for {args:?}");
    }
}

#[test]
fn refuses_existing_files_and_directories_without_modifying_them() {
    let dir = Fixture::new();
    let file = dir.0.join("custom");
    fs::write(&file, "original").unwrap();
    dir.reject(&["custom"]);
    assert_eq!(fs::read_to_string(file).unwrap(), "original");

    let dest = dir.0.join("plugin");
    fs::create_dir(&dest).unwrap();
    let args = ["model", "--out", "plugin"];
    dir.reject(&args);
    assert!(fs::read_dir(&dest).unwrap().next().is_none());

    let manifest = dest.join("Cargo.toml");
    fs::write(&manifest, "user manifest").unwrap();
    dir.reject(&args);
    assert_eq!(fs::read_to_string(manifest).unwrap(), "user manifest");
    assert_eq!(fs::read_dir(dest).unwrap().count(), 1);
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 2);
}
