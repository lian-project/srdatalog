//! Prepare the tiny CPU dataset for check_schedule_expansion.py with the same
//! loader and declared row-work policy as the planner's static advice tests.
use cq_cost_model::record;
use cq_evidence as ev;
use cq_load::{
    stats::{ColumnSpec, DistinctMode, RelationSpec},
    stats_manifest::{DatasetRequest, REQUEST_SCHEMA, RelationInput},
    stats_source::SourceOptions,
};
use std::{fs, path::Path};

fn main() {
    // Independent low-level reference for the schedule expansion check.
    // It is deliberately not a second planner CLI input language.
    if let Some(file) = std::env::args_os().nth(1) {
        let input = record::from_stored(&fs::read_to_string("plans.json").unwrap()).unwrap();
        let facts = ev::parse_bytes(&fs::read("facts.json").unwrap()).unwrap();
        use cq_cost::cost::formula::{
            PlanConstraints, RuleConstraints, schedule::packages::QueryExecution,
        };
        let mut data: serde_json::Value = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
        let mut constraints = PlanConstraints {
            input_hash: Some(serde_json::from_value(data["input_hash"].take()).unwrap()),
            ..Default::default()
        };
        for (variant, pin) in data["variants"].as_object_mut().unwrap() {
            let model = serde_json::from_value(pin["delivery"].take()).unwrap();
            constraints.variants.insert(
                variant.parse().unwrap(),
                RuleConstraints::one::<QueryExecution>(model),
            );
        }
        let plan = cq_cost::cost::formula::plan_constrained(
            &input,
            &facts,
            None,
            Default::default(),
            &constraints,
            |env| env.standard(),
        )
        .unwrap();
        cq_cost::artifacts::publish(Path::new("pipeline.rs"), plan.pipeline.as_bytes()).unwrap();
        cq_cost::artifacts::publish(Path::new("report.json"), &serde_json::to_vec(&plan).unwrap())
            .unwrap();
        return;
    }
    let plan = record::from_stored(&fs::read_to_string("unbound.json").unwrap()).unwrap();
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(),
        name: "chain".into(),
        date: "2026-12-16".into(),
        formulation: "transitive closure".into(),
        hash_mode: ev::HASH_MODE.into(),
        distinct: DistinctMode::Exact,
        metadata: vec![],
        relations: vec![RelationInput {
            relation: RelationSpec {
                name: "Edge".into(),
                semantics: ev::RelationSemantics::Set,
                columns: ["x", "y"]
                    .map(|name| ColumnSpec {
                        name: name.into(),
                        domain: ev::ScalarDomain::SignedInteger,
                    })
                    .into(),
                key_sets: vec![],
            },
            path: "Edge.csv".into(),
            options: SourceOptions::default(),
            missing_as_empty: false,
        }],
    };
    let mut facts = request.collect(Path::new(".")).unwrap();
    let price = |id: &str, n: u64| ev::Fact {
        id: id.into(),
        source: ev::Source::Declared,
        claim: ev::Claim::Equal,
        value: Some(ev::Rational {
            numerator: n.to_string(),
            denominator: "1".into(),
        }),
        lower: None,
        upper: None,
        dataset_hash: facts.dataset.hash.clone(),
        unit: ev::Unit::DeclaredRowWork,
        provenance: ev::Provenance {
            producer: "schedule expansion fixture".into(),
            method: "declared h=m=1, not measured hardware cost".into(),
            locator: "schedule_evidence.rs".into(),
            run: None,
            artifact_hash: None,
        },
    };
    let target = match plan.configuration.target {
        record::Target::Cpu => "cpu",
        record::Target::CpuPar => "cpu-par",
        record::Target::Gpu => "gpu",
    };
    facts.targets.insert(
        target.into(),
        ev::TargetEvidence {
            configuration_hash: plan.identity.configuration_hash,
            unit: ev::Unit::DeclaredRowWork,
            build_per_row_h: price(&format!("{target}.h"), 1),
            merge_per_row_m: price(&format!("{target}.m"), 1),
            index_per_group_g: None,
            scan_per_row_s: None,
            partition: (target != "cpu").then(|| ev::PartitionCosts {
                workers: price("workers", 4),
                phase: price("phase", 8),
                frontier_row: price("frontier", 1),
                capacity: price("capacity", 4096),
            }),
        },
    );
    fs::write("facts.json", facts.canonical_json().unwrap()).unwrap();
}
