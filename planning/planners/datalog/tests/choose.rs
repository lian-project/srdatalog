//! `cq-compile --run --choose`, as doc/pipeline.md describes it.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

/// A chain of 1000 steps, two million rows in all.
const SOURCE: &str = "struct Walk;
relation Seed(x: u32) = (seeds); relation Edge(x: u32, y: u32) = (edges);
relation Reach(x: u32);
output Reach;
Reach(x) :- Seed(x);
Reach(y) :- Reach(x), Edge(x, y);";
const GRAPH: &str =
    "fn(tokens) { src <- surface_if_let(tokens); fast <- views::strides[s](src); return fast; }";

fn profile() -> String {
    let record = |phase: &str, relation: &str, step: &str, seconds: f64, count: u64, rows: u64| {
        format!(
            "gpu_datalog_profile\tstratum=0\tphase={phase}\trelation={relation}\tstep={step}\tseconds={seconds:.6}\tcount={count}\trows={rows}\tbasis=context_wall\n"
        )
    };
    [
        "phase\tsetup\t0.1\n".to_owned(),
        record("holes", "Reach@seed#0", "", 1e-4, 2, 0),
        record("holes", "Reach@0#1", "", 0.025, 1000, 0),
        record("admit", "Reach", "admit/concatenate", 0.05, 1000, 2_000_000),
        record("publish", "Reach", "append", 0.025, 1000, 2_000_000),
    ]
    .concat()
}

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let unique = (std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let path = std::env::temp_dir().join(format!("cq-choose-{}-{}", unique.0, unique.1));
        fs::create_dir(&path).unwrap();
        for (name, text) in [
            ("query.dl", SOURCE),
            ("auto.graph", GRAPH),
            ("run.txt", &profile()),
        ] {
            fs::write(path.join(name), text).unwrap();
        }
        Self(path)
    }

    fn compile(&self, out: &str, emit: &str, options: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cq-compile"))
            .current_dir(&self.0)
            .args([
                "--source",
                "query.dl",
                "--graph",
                "auto.graph",
                "--emit",
                emit,
                "--out",
                out,
            ])
            .args(options)
            .output()
            .unwrap()
    }

    /// The chosen steps, the priced table and the written program.
    fn choose(&self, out: &str, options: &[&str]) -> (String, String, String) {
        let output = self.compile(out, "source", options);
        let table = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{options:?}: {table}");
        let chosen: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(chosen.as_object().unwrap().len(), 1);
        let steps = chosen["s.Reach.steps"].as_str().unwrap().to_owned();
        (steps, table, fs::read_to_string(self.0.join(out)).unwrap())
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn a_run_chooses_and_the_choice_replays_without_it() {
    let dir = Fixture::new();
    let edges = |program: &str| program.matches("Edge (").count();
    let (steps, table, chosen) = dir.choose("chosen.dl", &["--run", "run.txt", "--choose"]);
    assert_eq!(steps, "16");
    assert!(table.starts_with("s.Reach.steps = 16  (16 "), "{table}");
    assert!(
        table.contains(", 1 100."),
        "one step costs what was measured: {table}"
    );
    // 0 + 1 + ... + 15 steps from the seeds, then 16 in the recursive rule,
    // and the declaration.
    assert_eq!(edges(&chosen), 120 + 16 + 1);

    // The bindings alone give the same program.
    let output = dir.compile("replayed.dl", "source", &["--bind", "s.Reach.steps=16"]);
    assert!(output.status.success());
    assert_eq!(
        fs::read_to_string(dir.0.join("replayed.dl")).unwrap(),
        chosen
    );

    // A binding wins over the run, and without a run nothing is changed.
    let pinned = ["--run", "run.txt", "--choose", "--bind", "s.Reach.steps=2"];
    let (steps, _, pinned) = dir.choose("pinned.dl", &pinned);
    assert_eq!((&*steps, edges(&pinned)), ("2", 1 + 2 + 1));
    let (steps, table, same) = dir.choose("same.dl", &["--choose"]);
    assert_eq!((&*steps, &*table, edges(&same)), ("1", "", 1 + 1));
}

#[test]
fn accelerated_rounds_are_not_priced_as_single_steps() {
    for phase in ["walk", "prefix"] {
        let dir = Fixture::new();
        let report = format!("{}gpu_datalog_profile\tstratum=0\tphase={phase}\trelation=Reach\tstep=\tseconds=0.002\tcount=7\trows=0\tbasis=context_wall\n", profile());
        fs::write(dir.0.join("accelerated.txt"), report).unwrap();
        let (steps, _, unchanged) = dir.choose("same.dl", &["--run", "accelerated.txt", "--choose"]);
        assert_eq!(steps, "1");
        assert_eq!(unchanged.matches("Edge (").count(), 2);
        let (_, _, pinned) = dir.choose(
            "pinned.dl",
            &["--run", "accelerated.txt", "--choose", "--bind", "s.Reach.steps=2"],
        );
        assert_eq!(pinned.matches("Edge (").count(), 4);
    }
}

#[test]
fn open_sites_and_plan_searches_are_refused() {
    let dir = Fixture::new();
    let hash = format!("sha256:{}", "0".repeat(64));
    for (emit, options) in [
        // An open site is an error unless `--choose` closes it.
        ("source", &["--run", "run.txt"][..]),
        ("source", &["--choose", "--bind", "s.Reach.steps=3"]),
        ("source", &["--choose", "--run", "query.dl"]),
        // Whole plans are ranked by their own search.
        ("pipeline", &["--choose", "--compiler-hash", &hash]),
    ] {
        let output = dir.compile("refused.dl", emit, options);
        assert!(!output.status.success(), "accepted {options:?}");
        assert!(!output.stderr.is_empty(), "no diagnostic for {options:?}");
        assert!(
            !dir.0.join("refused.dl").exists(),
            "wrote a file for {options:?}"
        );
    }
}
