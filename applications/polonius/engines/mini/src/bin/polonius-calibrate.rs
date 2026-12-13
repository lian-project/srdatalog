//! `polonius-calibrate DATA OUT RUN_ID [--variant V] [--driver written|delta-first] [--digests REFERENCE.tsv]`
//!
//! Completed-run calibration of one program variant (`cq_cost::calibration`,
//! doc/PLANNING-REDESIGN.md "Optional completed-run calibration"), as
//! `frontends/datalog/tests/calibration_workflow.rs` does it:
//! 1. the loaded input sets are written as CSV under `OUT/input/` and their
//!    exact statistics collected (`DatasetRequest::collect`), with the declared
//!    reference row-work policy h = m = 1 for the CPU target;
//! 2. the variant's program body (`SOURCE`, the text the engine compiles) gets
//!    the evidence attached and is exported as checked planner records under
//!    the engine's driver;
//! 3. the unchanged program runs once under `calibration::measure`, which
//!    observes the degree facts of every relation and decides the advice.
//!
//! Writes `OUT/{plans.json,evidence.json}` and `OUT/calibration/{calibration.facts.json,
//! calibration.costs.json,calibration.orders.dl}`. The advice is not adopted here.
use cq_cost::{calibration, export};
use cq_cost_model::record;
use cq_evidence as ev;
use cq_load::stats::{ColumnSpec, DistinctMode, RelationSpec};
use cq_load::stats_manifest::{DatasetRequest, REQUEST_SCHEMA, RelationInput};
use cq_load::stats_source::{SourceFormat, SourceOptions};
use cq_syntax::declared_evidence::{ColumnBinding, DeclaredEvidence, EvidenceView, RelationBinding};
use polonius_shared::{Bodies, Facts, Row, check_digests, read_digests};
use quote::ToTokens;
use sha2::{Digest as _, Sha256};
use std::{path::PathBuf, time::Instant};

const USAGE: &str = "usage: polonius-calibrate DATA OUT RUN_ID [--variant guarded|ordered|linear] [--driver written|delta-first] [--digests REFERENCE.tsv]";

/// The program's input relations with their column names, in declaration order.
const INPUTS: &[(&str, &[&str])] = &[
    ("cfg_edge", &["p", "q"]),
    ("subset_base", &["a", "b", "p"]),
    ("loan_issued_at", &["o", "l", "p"]),
    ("universal_region", &["o"]),
    ("placeholder", &["o", "l"]),
    ("known_placeholder_subset_input", &["a", "b"]),
    ("loan_killed_at", &["l", "p"]),
    ("loan_invalidated_at", &["p", "l"]),
    ("var_used_at", &["v", "p"]),
    ("var_defined_at", &["v", "p"]),
    ("var_dropped_at", &["v", "p"]),
    ("use_of_var_derefs_origin", &["v", "o"]),
    ("drop_of_var_derefs_origin", &["v", "o"]),
    ("child_path", &["c", "a"]),
    ("path_is_var", &["x", "v"]),
    ("path_moved_at_base", &["x", "p"]),
    ("path_assigned_at_base", &["x", "p"]),
    ("path_accessed_at_base", &["x", "p"]),
    ("point_body", &["p", "b"]),
    ("origin_body", &["o", "b"]),
];

fn csv<R: Row>(rows: &[R]) -> Vec<u8> {
    let mut le = Vec::with_capacity(rows.len() * 4 * R::ARITY);
    for row in rows {
        row.write_le(&mut le);
    }
    let mut text = Vec::with_capacity(le.len() * 2);
    for row in le.chunks_exact(4 * R::ARITY) {
        for (index, word) in row.chunks_exact(4).enumerate() {
            if index != 0 {
                text.push(b',');
            }
            text.extend_from_slice(u32::from_le_bytes(word.try_into().unwrap()).to_string().as_bytes());
        }
        text.push(b'\n');
    }
    text
}

fn input_csv(facts: &Facts, bodies: &Bodies, relation: &str) -> Vec<u8> {
    macro_rules! pick {
        ($($field:ident),+ ; $($body_field:ident),+) => {
            match relation {
                $(stringify!($field) => csv(&facts.$field),)+
                $(stringify!($body_field) => csv(&bodies.$body_field),)+
                other => unreachable!("input {other}"),
            }
        };
    }
    pick!(cfg_edge, subset_base, loan_issued_at, universal_region, placeholder, known_placeholder_subset_input,
        loan_killed_at, loan_invalidated_at, var_used_at, var_defined_at, var_dropped_at, use_of_var_derefs_origin,
        drop_of_var_derefs_origin, child_path, path_is_var, path_moved_at_base, path_assigned_at_base,
        path_accessed_at_base; point_body, origin_body)
}

fn policy(id: &str, hash: &str) -> ev::RationalFact {
    ev::Fact {
        id: id.into(),
        source: ev::Source::Declared,
        claim: ev::Claim::Equal,
        value: Some(ev::Rational { numerator: "1".into(), denominator: "1".into() }),
        lower: None,
        upper: None,
        dataset_hash: hash.into(),
        unit: ev::Unit::DeclaredRowWork,
        provenance: ev::Provenance {
            producer: "polonius-calibrate".into(),
            method: "explicit reference policy h=m=1 (normalized row work, not measured hardware cost)".into(),
            locator: "applications/polonius/engines/mini/src/bin/polonius-calibrate.rs".into(),
            run: None,
            artifact_hash: None,
        },
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let directory = PathBuf::from(args.next().ok_or(USAGE)?);
    let out = PathBuf::from(args.next().ok_or(USAGE)?);
    let run_id = args.next().ok_or(USAGE)?.to_string_lossy().into_owned();
    let mut variant = String::from("guarded");
    let mut driver = String::from("delta-first");
    let mut reference = None;
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("missing value for {arg:?}"));
        match arg.to_str() {
            Some("--variant") => variant = value()?.to_string_lossy().into_owned(),
            Some("--driver") => driver = value()?.to_string_lossy().into_owned(),
            Some("--digests") => reference = Some(PathBuf::from(value()?)),
            _ => return Err(format!("unknown argument {arg:?}\n{USAGE}").into()),
        }
    }
    let run = polonius_mini::select(&variant, &driver).ok_or_else(|| format!("unknown variant/driver {variant}/{driver}"))?;
    let source = polonius_mini::source(&variant, &driver).unwrap();
    let policy_driver = match driver.as_str() {
        "written" => cq_datalog::incremental::DriverPolicy::WrittenOrder,
        "delta-first" => cq_datalog::incremental::DriverPolicy::DeltaFirst,
        other => return Err(format!("calibration compiles records for written or delta-first only, not {other}").into()),
    };

    let facts = Facts::load(&directory)?;
    let bodies = Bodies::load(&directory, &facts)?;
    let input = out.join("input");
    std::fs::create_dir_all(&input)?;
    let options = SourceOptions { format: SourceFormat::Csv, delimiter: b',', headers: false, trailing_delimiter: false, batch_size: 1 << 16 };
    let mut relations = Vec::new();
    for &(name, columns) in INPUTS {
        std::fs::write(input.join(format!("{name}.csv")), input_csv(&facts, &bodies, name))?;
        relations.push(RelationInput {
            relation: RelationSpec {
                name: name.into(),
                columns: columns.iter().map(|column| ColumnSpec { name: (*column).into(), domain: ev::ScalarDomain::SignedInteger }).collect(),
                semantics: ev::RelationSemantics::Set,
                key_sets: Vec::new(),
            },
            path: format!("{name}.csv"),
            options: options.clone(),
            missing_as_empty: false,
        });
    }
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(),
        name: directory.file_name().unwrap().to_string_lossy().into_owned(),
        date: "2026-11-27".into(),
        formulation: "Polonius Naive input sets as loaded by polonius-shared (sorted, deduplicated)".into(),
        hash_mode: ev::HASH_MODE.into(),
        distinct: DistinctMode::Exact,
        relations,
        metadata: Vec::new(),
    };
    let executable = std::fs::read(std::env::current_exe()?)?;
    let compiler_hash = format!("sha256:{:x}", Sha256::digest(&executable));
    let configuration = record::Configuration {
        compiler_hash,
        target: record::Target::Cpu,
        invocation: format!("polonius-mini variant {variant}, driver {driver}; explicit reference row-work policy"),
    };
    let start = Instant::now();
    let unbound = export::compile_datalog_with_driver(source, configuration.clone(), policy_driver)?;
    let mut evidence = request.collect(&input)?;
    evidence.targets.insert("cpu".into(), ev::TargetEvidence {
        unit: ev::Unit::DeclaredRowWork,
        build_per_row_h: policy("policy.h", &evidence.dataset.hash),
        merge_per_row_m: policy("policy.m", &evidence.dataset.hash),
        configuration_hash: unbound.identity.configuration_hash,
        index_per_group_g: None,
        scan_per_row_s: None, partition: None,
    });
    let mut program: cq_datalog::source::Program = syn::parse_str(source)?;
    program.declared_evidence = Some(DeclaredEvidence::from_json(
        &evidence.canonical_json()?,
        request
            .relations
            .iter()
            .map(|input| RelationBinding {
                relation: syn::parse_str(&input.relation.name).unwrap(),
                source: input.relation.name.clone(),
                view: EvidenceView::Full,
                columns: input
                    .relation
                    .columns
                    .iter()
                    .map(|column| ColumnBinding { column: syn::parse_str(&column.name).unwrap(), source: column.name.clone() })
                    .collect(),
            })
            .collect(),
    )?);
    let plans = export::compile_datalog_with_driver(&program.to_token_stream().to_string(), configuration, policy_driver)?;
    std::fs::write(out.join("plans.json"), serde_json::to_vec_pretty(&plans)?)?;
    std::fs::write(out.join("evidence.json"), serde_json::to_vec_pretty(&evidence)?)?;
    println!("records_seconds\t{:.3}", start.elapsed().as_secs_f64());

    let start = Instant::now();
    let mut result = calibration::measure(&plans, &evidence, &run_id, || run(facts, bodies))?;
    println!("calibrated_run_seconds\t{:.3}", start.elapsed().as_secs_f64());
    result.write_artifacts(&out.join("calibration"))?;
    let duplicates = result.value.normalize();
    if !duplicates.is_empty() {
        return Err(format!("output relations with duplicate rows: {duplicates:?}").into());
    }
    if let Some(path) = reference {
        let compared = check_digests(&result.value.digests(), &read_digests(&path)?)
            .map_err(|error| format!("digest mismatch against {}:\n{error}", path.display()))?;
        println!("comparison\texact: {compared} relations equal {}", path.display());
    }
    println!("advice\n{}", result.advice.advice);
    Ok(())
}
