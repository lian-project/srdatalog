//! A generated iterator that must execute on the host has no GPU Datalog
//! lowering. Keep the CPU engine as the semantic oracle for both forms.
use std::collections::BTreeSet;

#[test]
fn cpu_generators_and_computed_keys_preserve_their_meaning() {
    let limits = [(0u32,), (1,), (4,)];
    let keys = [(1u32,), (3,), (4,)];
    let blocked = [(2u32,)];
    let (inferred, typed) = cq_datalog::datalog! {
        struct HostBindings;
        relation Limit(n:u32) = (&limits);
        relation Key(k:u32) = (&keys);
        relation Blocked(k:u32) = (&blocked);
        relation Inferred(n:u32, k:u32);
        relation Typed(n:u32, k:u32);
        output Inferred, Typed;
        Inferred(*n, *key) :- Limit(n), for x in 0..*n, Key(x), let key = *x + 1, Key(key);
        Typed(*n, *key) :- Limit(n), for x: u32 in 0..*n, let key: u32 = *x + 1, !Blocked(key);
    };
    assert_eq!(inferred.collect::<BTreeSet<_>>(), BTreeSet::from([(4, 4)]));
    assert_eq!(typed.collect::<BTreeSet<_>>(), BTreeSet::from([(1, 1), (4, 1), (4, 3), (4, 4)]));
}

#[test]
fn gpu_macro_rejects_both_generators_at_their_origin() {
    // As in the Datalog printer's native fixture tests, use this test's
    // Cargo-built facades. No nested cargo build, device linking, or GPU run.
    let executable = std::env::current_exe().unwrap();
    let deps = executable.parent().unwrap();
    let mut rustc = std::process::Command::new(
        std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()),
    );
    rustc.args(["--edition=2024", "--crate-type=lib", "--emit=metadata",
                "--color=never", "-o", "/dev/null", "-L"])
        .arg(format!("dependency={}", deps.display()));
    for name in ["cq_datalog", "cq_gpu_datalog", "cq_gpu_sequence", "mini_linq"] {
        let prefix = format!("lib{name}-");
        let artifact = std::fs::read_dir(deps).unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "rlib")
                && path.file_name().unwrap().to_string_lossy().starts_with(&prefix))
            .max_by_key(|path| path.metadata().unwrap().modified().unwrap())
            .unwrap_or_else(|| panic!("missing Cargo artifact for {name}"));
        rustc.arg("--extern").arg(format!("{name}={}", artifact.display()));
    }
    let output = rustc.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/ui/host_generators.rs"))
        .output().unwrap();
    assert!(!output.status.success(), "GPU generator fixture unexpectedly compiled");
    let stderr = String::from_utf8(output.stderr).unwrap();
    // Match diagnostic messages, not the copy of the source in rustc's excerpt.
    for (label, clause) in [("InferredSeed", "forxin0..*n"), ("TypedSeed", "forx:u32in0..*n")] {
        assert!(stderr.lines().filter(|line| line.starts_with("error:")).any(|line| {
            let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
            compact.contains(&format!("GPUDatalogrule`{label}`"))
                && compact.contains(clause) && compact.contains("noresidentscalarlowering")
        }), "missing diagnostic for {label}: {stderr}");
    }
}
