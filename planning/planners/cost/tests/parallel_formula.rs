//! Replay the serialized recipe through the real host passes, with no Rayon
//! runtime, instead of inferring the task policy from the report.
use cq_cost::{cost::formula, export};
use cq_cost_model::record::{self, Configuration, PlannerInput, Target};
use cq_datalog_configuration::{DatalogConfiguration, passes};
use cq_datalog_partition as partition;
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, Source, Unit};
use cq_load::{
    stats::{ColumnSpec, DistinctMode, RelationSpec},
    stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA},
    stats_source::SourceOptions,
};
use quote::quote;
use std::sync::atomic::{AtomicUsize, Ordering};

fn input(phase: Option<u64>) -> (String, PlannerInput, DatasetEvidence) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!("cq-scan-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::create_dir(&root).unwrap();
    let relations = [("A", 32), ("B", 256)].into_iter().map(|(name, rows)| {
        let path = format!("{name}.csv");
        std::fs::write(root.join(&path), (0..rows).map(|x| format!("{x}\n")).collect::<String>()).unwrap();
        RelationInput {
            relation: RelationSpec {
                name: name.into(), semantics: ev::RelationSemantics::Set,
                columns: vec![ColumnSpec { name: "x".into(), domain: ev::ScalarDomain::SignedInteger }],
                key_sets: Vec::new(),
            },
            path, options: SourceOptions::default(), missing_as_empty: false,
        }
    }).collect();
    let mut evidence = DatasetRequest {
        schema: REQUEST_SCHEMA.into(), name: "scans".into(), date: "2026-12-10".into(),
        formulation: "scan-price".into(), hash_mode: ev::HASH_MODE.into(),
        distinct: DistinctMode::Exact, metadata: Vec::new(), relations,
    }.collect(&root).unwrap();
    std::fs::remove_dir_all(root).unwrap();
    let config = Configuration {
        compiler_hash: record::sha256("scan fixture"), target: Target::CpuPar,
        invocation: "scan fixture".into(),
    };
    let price = |id: &str, n: u64| Fact {
        id: id.into(), source: Source::Declared, claim: Claim::Equal,
        value: Some(Rational { numerator: n.to_string(), denominator: "1".into() }),
        lower: None, upper: None, dataset_hash: evidence.dataset.hash.clone(), unit: Unit::DeclaredRowWork,
        provenance: Provenance {
            producer: "test machine".into(), method: "declared row-work costs".into(),
            locator: "parallel_formula.rs".into(), run: None, artifact_hash: None,
        },
    };
    evidence.targets.insert("cpu-par".into(), ev::TargetEvidence {
        unit: Unit::DeclaredRowWork, configuration_hash: record::sha256(serde_json::to_vec(&config).unwrap()),
        build_per_row_h: price("build", 1), merge_per_row_m: price("merge", 1),
        index_per_group_g: None, scan_per_row_s: None,
        partition: phase.map(|n| ev::PartitionCosts {
            workers: price("workers", 4), phase: price("launch", n),
            frontier_row: price("chunk", 1), capacity: price("capacity", 4096),
        }),
    });
    let json = evidence.canonical_json().unwrap();
    let source = |binding: proc_macro2::TokenStream| quote! {
        struct Scans;
        relation A(x:i64) = (a);
        relation B(x:i64) = (b);
        relation Out(x:i64);
        #binding
        output Out;
        Small: Out(*x) :- A(x);
        Large: Out(*x) :- B(x);
    }.to_string();
    let attached = source(quote!(declared_evidence #json {
        A = "A" full [x="x"];
        B = "B" full [x="x"];
    }));
    let strata = cq_datalog_stratify::compile(&syn::parse_str(&attached).unwrap()).unwrap();
    let inc = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&inc).unwrap();
    let storage = partition::compile_storage_with(&storage, quote!(layouts(sharded))).unwrap();
    let round = cq_datalog_fork::compile(&storage).unwrap();
    let program = partition::compile_sharded_with(&round, quote!(threshold = 64)).unwrap();
    let plans = program.round.holes.iter().map(|hole| {
        let queue = hole.invocation_pipeline().unwrap();
        let opts = syn::parse2(queue.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
        cq_planning::prefix_valuation(&hole.cq, &opts).unwrap()
    }).collect::<Vec<_>>();
    let input = export::export_datalog(&attached, &program.round, &plans, config).unwrap();
    (source(quote!()), input, evidence)
}

fn replay(source: &str, pipeline: &str) -> partition::ShardedProgram {
    let recipe: DatalogConfiguration = syn::parse_str(pipeline).unwrap();
    let mut queue = recipe.resolve_entry(false).unwrap().passes.into_iter().skip(1);
    let mut args = || queue.next().unwrap().arguments;
    let strata = passes::stratify(&syn::parse_str(source).unwrap(), args()).unwrap();
    let strata = passes::specialize(&strata, args()).unwrap();
    let inc = passes::incremental(&strata, args()).unwrap();
    let storage = cq_datalog_storage::compile_with(&inc, args()).unwrap();
    let storage = partition::compile_storage_with(&storage, args()).unwrap();
    let round = cq_datalog_fork::compile_with(&storage, args()).unwrap();
    let scheduled = partition::compile_scan_policy_with(&round, args()).unwrap();
    partition::compile_sharded_with(&scheduled, args()).unwrap()
}

#[test]
fn scan_choice_tracks_target_cost_and_one_manual_pin_survives_replay() {
    for phase in [None, Some(1), Some(1000)] {
        let (plain, input, evidence) = input(phase);
        let plan = formula::plan(&input, &evidence, None, Default::default()).unwrap();
        let parallel = plan.parallel.unwrap();
        let small = &parallel.variants[&0];
        let large = &parallel.variants[&1];
        assert_eq!(small.driver_rows_per_call, Some(32));
        assert_eq!(large.driver_rows_per_call, Some(256));
        match phase {
            None => {
                assert_eq!((small.grain_size, small.sequential_threshold), (64, 64));
                assert!(large.cost.is_none());
            }
            Some(1) => {
                assert!(small.grain_size < 32 && small.sequential_threshold <= 32);
                assert!(small.cost.unwrap() < small.incumbent_cost.unwrap());
            }
            Some(_) => {
                assert!(large.sequential_threshold > 256);
                assert!(large.cost.unwrap() < large.incumbent_cost.unwrap());
            }
        }
        let tune = |id, grain_size, chunks_per_worker| {
            let mut pins = formula::PlanConstraints { input_hash: Some(input.input_hash.clone()), ..Default::default() };
            pins.variants.insert(id, formula::RuleConstraints { grain_size, chunks_per_worker, ..Default::default() });
            formula::plan_constrained(&input, &evidence, None, Default::default(), &pins, |env| env.standard())
        };
        assert!(tune(2, Some(8), None).is_err());
        assert!(tune(0, Some(0), None).is_err());
        assert!(tune(2, None, Some(2)).is_err());
        assert!(tune(0, None, Some(0)).is_err());
        let tuned = tune(0, Some(8), Some(3)).unwrap();
        let lib = formula::schedule::Library::standard().unwrap();
        let scheduled = lib.compile(&input, "rule(Small) { grain_size(8); chunks_per_worker(3); }").unwrap()
            .plan(&input, &evidence, None, Default::default()).unwrap();
        assert_eq!(scheduled.pipeline, tuned.pipeline);
        assert_eq!(scheduled.pipeline_hash, tuned.pipeline_hash);
        assert!(lib.compile(&input, "rule(Small) { chunks_per_worker(2); chunks_per_worker(3); }").is_err());
        let saved = formula::native::schedule(&input, &scheduled).unwrap();
        let (compiler, strategy) = formula::native::parse(input.configuration.target, &saved).unwrap();
        let pins = Default::default();
        let program = strategy.constrain(pins).unwrap().replay(&Default::default()).unwrap();
        let restored = formula::schedule::check(&input, &program).unwrap().plan_with(
            &input, &evidence, None, Default::default(), |env| {
                compiler.lower(&env.lowering(), formula::native::select(env)?)
            }).unwrap();
        assert_eq!(restored.pipeline, tuned.pipeline);
        let program = replay(&plain, &tuned.pipeline);
        assert_eq!(program.certificate.threshold, 64);
        assert_eq!(program.certificate.chunks[0].per_worker, 3);
        assert_eq!(program.certificate.chunks[1].per_worker, large.chunks_per_worker);
        let policies = &program.round.schedule.strata[0].policy;
        assert_eq!((policies[0].grain, policies[0].inline_below), (Some(8), Some(small.sequential_threshold)));
        assert_eq!((policies[1].grain, policies[1].inline_below), (Some(large.grain_size), Some(large.sequential_threshold)));
        assert!(tuned.parallel.unwrap().variants[&0].manual);
    }
}
