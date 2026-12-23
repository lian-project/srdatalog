use cq_cost::export;
use cq_cost_model::record::{self, Configuration, Target};
use cq_load::{stats::{ColumnSpec, DistinctMode, RelationSpec}, stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA}, stats_source::SourceOptions};
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, RelationSemantics, ScalarDomain, Source, TargetEvidence, Unit};
use quote::quote;
use std::{path::PathBuf, sync::atomic::{AtomicUsize, Ordering}};

pub(super) struct Fixture(pub(super) PathBuf);
impl Fixture {
    pub(super) fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!("cq-static-advice-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        std::fs::create_dir(&path).unwrap();
        std::fs::write(path.join("R.csv"), (0..20).map(|x| format!("{x},0\n")).collect::<String>()).unwrap();
        std::fs::write(path.join("S.csv"), "0,7\n").unwrap();
        Self(path)
    }
}
impl Drop for Fixture { fn drop(&mut self) { std::fs::remove_dir_all(&self.0).unwrap(); } }
pub(super) fn config() -> Configuration {
    Configuration { compiler_hash: record::sha256("explicit test compiler"), target: Target::Cpu, invocation: "static advice fixture".into() }
}
pub(super) fn evidence(files: &Fixture) -> DatasetEvidence {
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(), name: "cost-fixture".into(), date: "2026-11-05".into(), formulation: "cost-test".into(),
        hash_mode: ev::HASH_MODE.into(), distinct: DistinctMode::Exact, metadata: Vec::new(),
        relations: ["R", "S"].into_iter().map(|name| RelationInput {
            relation: RelationSpec { name: name.into(), semantics: RelationSemantics::Set,
                columns: ["c0", "c1"].into_iter().map(|name| ColumnSpec { name: name.into(), domain: ScalarDomain::SignedInteger }).collect(), key_sets: Vec::new() },
            path: format!("{name}.csv"), options: SourceOptions::default(), missing_as_empty: false,
        }).collect(),
    };
    let mut evidence = request.collect(&files.0).unwrap();
    let unit = |id: &str| Fact {
        id: id.into(), source: Source::Declared, claim: Claim::Equal,
        value: Some(Rational { numerator: "1".into(), denominator: "1".into() }), lower: None, upper: None,
        dataset_hash: evidence.dataset.hash.clone(), unit: Unit::DeclaredRowWork,
        provenance: Provenance { producer: "test reference policy".into(), method: "explicit h=m=1 normalized row-work policy, not hardware calibration".into(), locator: "static_advice.rs".into(), run: None, artifact_hash: None },
    };
    evidence.targets.insert("cpu".into(), TargetEvidence {
        unit: Unit::DeclaredRowWork, configuration_hash: record::sha256(serde_json::to_vec(&config()).unwrap()),
        build_per_row_h: unit("cpu.h"), merge_per_row_m: unit("cpu.m"), index_per_group_g: None, scan_per_row_s: None, partition: None,
    });
    evidence.check().unwrap();
    evidence
}
pub(super) fn program(evidence: &DatasetEvidence) -> record::PlannerInput {
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Join;
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        relation Out(c0:i64,c1:i64);
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*x,*z) :- R(x,y), S(y,z);
    }.to_string();
    export::compile_datalog(&source, config()).unwrap()
}

pub(super) const GUIDE: &str = include_str!("../../../../../doc/pipeline.md");
pub(super) fn example(heading: &str) -> &'static str {
    GUIDE
        .split_once(heading)
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("\n```")
        .unwrap()
        .0
}
