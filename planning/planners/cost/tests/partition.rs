//! THEORY-PARTITION through the planner: degree sequences in the evidence,
//! partition costs on the target, and the cuts a steady variant is decided
//! with. The statistics are exact counts over the reference run.
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

use cq_cost_model::variables;
use cq_cost::{export, cost::formula::{native::StockConstraints, schedule::{Requests, Schedule}}};
use cq_cost_model::record::{self, Configuration, Origin, PlannerInput, Target};
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, RelationSemantics, ScalarDomain, Source, TargetEvidence, Unit};
use cq_load::{stats::{ColumnSpec, DistinctMode, RelationSpec}, stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA}, stats_source::SourceOptions};

#[path = "support/fused.rs"]
mod fused;
mod support;
use support::{Database, Program, Rows, atom, rule, Var};

fn config() -> Configuration {
    Configuration { compiler_hash: record::sha256("partition fixture"), target: Target::Cpu, invocation: "partition fixture".into() }
}

fn rational(id: &str, value: u64, dataset: &str) -> Fact<Rational> {
    Fact {
        id: id.into(), source: Source::Declared, claim: Claim::Equal,
        value: Some(Rational { numerator: value.to_string(), denominator: "1".into() }), lower: None, upper: None,
        dataset_hash: dataset.into(), unit: Unit::DeclaredRowWork,
        provenance: Provenance { producer: "test machine".into(), method: "declared constants".into(), locator: "partition.rs".into(), run: None, artifact_hash: None },
    }
}

/// Exact evidence of the inputs, and a target that divides work over 284
/// workers, a phase costing 1,000 rows and a frontier row one.
fn profiled(program: &Program, inputs: &Database) -> DatasetEvidence {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!("cq-partition-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::create_dir(&root).unwrap();
    for (name, _) in &program.inputs {
        let text: String = inputs[name].iter().map(|row| row.iter().map(i64::to_string).collect::<Vec<_>>().join(",") + "\n").collect();
        std::fs::write(root.join(format!("{name}.csv")), text).unwrap();
    }
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(), name: "partition".into(), date: "2026-12-06".into(), formulation: "cost-test".into(),
        hash_mode: ev::HASH_MODE.into(), distinct: DistinctMode::Exact, metadata: Vec::new(),
        relations: program.inputs.iter().map(|(name, arity)| RelationInput {
            relation: RelationSpec { name: (*name).into(), semantics: RelationSemantics::Set,
                columns: (0..*arity).map(|c| ColumnSpec { name: format!("c{c}"), domain: ScalarDomain::SignedInteger }).collect(), key_sets: Vec::new() },
            path: format!("{name}.csv"), options: SourceOptions::default(), missing_as_empty: false,
        }).collect(),
    };
    let mut evidence = request.collect(&root).unwrap();
    std::fs::remove_dir_all(&root).unwrap();
    let dataset = evidence.dataset.hash.clone();
    evidence.targets.insert("cpu".into(), TargetEvidence {
        unit: Unit::DeclaredRowWork, configuration_hash: record::sha256(serde_json::to_vec(&config()).unwrap()),
        build_per_row_h: rational("cpu.h", 1, &dataset), merge_per_row_m: rational("cpu.m", 1, &dataset), index_per_group_g: None, scan_per_row_s: None,
        partition: Some(ev::PartitionCosts {
            workers: rational("cpu.workers", 284, &dataset), phase: rational("cpu.phase", 1_000, &dataset),
            frontier_row: rational("cpu.frontier", 1, &dataset), capacity: rational("cpu.capacity", 1 << 30, &dataset),
        }),
    });
    evidence.check().unwrap();
    evidence
}

fn planned(program: &Program, evidence: &DatasetEvidence) -> PlannerInput {
    export::compile_datalog(&planned_source(program, evidence), config()).unwrap()
}

fn planned_source(program: &Program, evidence: &DatasetEvidence) -> String {
    let bindings: String = program.inputs.iter().map(|(name, arity)| format!("{name} = \"{name}\" full [{}];",
        (0..*arity).map(|c| format!("c{c}=\"c{c}\"")).collect::<Vec<_>>().join(","))).collect();
    let json = evidence.canonical_json().unwrap();
    let attachment = format!("declared_evidence {} {{ {bindings} }}\n", quote::quote!(#json));
    program.source_with(&attachment)
}

// Exercise the GPU host passes without requiring the CUDA runtime.
fn device_round(source: &str, program: cq_datalog_configuration::DatalogConfiguration) -> syn::Result<cq_lang_datalog_round::Program> {
    use cq_datalog_configuration::passes;
    let queue = program.resolve_entry(false)?;
    let mut passes = queue.passes.into_iter().skip(1);
    let mut args = || passes.next().unwrap().arguments;
    let strata = passes::stratify(&syn::parse_str(source)?, args())?;
    let strata = passes::specialize(&strata, args())?;
    let inc = passes::seminaive(&strata, args())?;
    let storage = cq_datalog_storage::compile_with(&inc, args())?;
    let storage = cq_datalog_optimizations::canonical(&storage, args())?;
    let device = cq_gpu_datalog_core::storage::compile_with(&storage, args())?;
    let round = cq_datalog_fork::compile_with(&device, args())?;
    cq_gpu_datalog_core::bindings::compile_with(&round, args())
}

fn gpu_input(p: &Program, db: &Database) -> (PlannerInput, DatasetEvidence, String) {
    gpu_input_with(p, db, |s| s.replace("i64", "i32"))
}

fn gpu_input_with(p: &Program, db: &Database, source_text: impl Fn(String) -> String) -> (PlannerInput, DatasetEvidence, String) {
    gpu_fixture(p, db, source_text, |_| {})
}

fn gpu_fixture(
    p: &Program, db: &Database, source_text: impl Fn(String) -> String,
    configure: impl FnOnce(&mut cq_datalog_configuration::DatalogConfiguration),
) -> (PlannerInput, DatasetEvidence, String) {
    use cq_datalog_configuration::DatalogConfiguration;
    let mut evidence = profiled(p, db);
    let config = Configuration { target: Target::Gpu, ..config() };
    let mut target = evidence.targets.remove("cpu").unwrap();
    target.configuration_hash = record::sha256(serde_json::to_vec(&config).unwrap());
    evidence.targets.insert("gpu".into(), target);
    let source = source_text(planned_source(p, &evidence));
    let plain = source_text(p.source());
    let mut seed: DatalogConfiguration = syn::parse_quote!(pipeline {
        seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
        storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage(ratio(8))];
        cq = pipeline {
            physical = [::cq_gpu_sequence::capture_constants];
            structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
            stage = ::cq_gpu_sequence::stage;
            sequence = ::mini_linq::passes::sequence;
            decompose = [::cq_gpu_sequence::decompose];
            grade = ::cq_gpu_sequence::machine_grade;
            print = ::cq_gpu_sequence::translate_arena;
        };
        terminals = [::cq_gpu_sequence::translate_arena => batch];
        round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
        print = ::cq_gpu_datalog::print_rounds;
    });
    configure(&mut seed);
    let round = device_round(&source, seed).unwrap();
    let plans = round.holes.iter().map(|hole| {
        let queue = hole.invocation_pipeline().unwrap();
        let opts = syn::parse2(queue.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
        cq_planning::prefix_valuation(&hole.cq, &opts).unwrap()
    }).collect::<Vec<_>>();
    let input = export::export_datalog(&source, &round, &plans, config).unwrap();
    (input, evidence, plain)
}

/// Device storage records how a first launch gets its room. A plan keeps it.
#[test]
fn a_plan_keeps_the_recorded_first_launch_policy() {
    use cq_cost::cost::formula::schedule::Library;
    let p = program();
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])), ("E", Rows::from([vec![1, 2]])), ("F", Rows::from([vec![2, 3]])),
    ]);
    for policy in ["inputs", "count"] {
        let (input, evidence, plain) = gpu_fixture(&p, &db, |s| s.replace("i64", "i32"), |seed| {
            let policy = syn::Ident::new(policy, proc_macro2::Span::call_site());
            seed.storage_rewrites.as_mut().unwrap()[1] =
                syn::parse_quote!(::cq_gpu_datalog::device_storage(ratio(8), first_launch(#policy)));
        });
        #[cfg(feature = "device-replay")]
        cq_cost::cost::formula::native::Compiler::standard(Target::Gpu).unwrap().check_incumbent(&input).unwrap();
        let plan = Library::standard().unwrap().compile(&input, "").unwrap()
            .plan(&input, &evidence, None, Default::default()).unwrap();
        let round = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
        assert_eq!(round.storage.device.unwrap().scratch.first_launch, policy);
    }
}

#[test]
fn split_device_root_is_required_and_emitted_once() {
    use cq_cost::cost::formula::{self, schedule::Library};
    let mut p = program();
    p.rules[1].1[2] = atom("F", &[Var("a"), Var("c")]);
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1], vec![2, 1]])),
        ("E", Rows::from([vec![1, 2]])),
        ("F", Rows::from([vec![0, 3], vec![2, 4]])),
    ]);
    let (input, evidence, plain) = gpu_fixture(&p, &db, |s| s.replace("i64", "i32"), |seed| {
        seed.seminaive.as_mut().unwrap().arguments.extend(quote::quote!(factorize_deltas(rejoin_payload, 1);));
    });
    #[cfg(feature = "device-replay")]
    formula::native::Compiler::standard(Target::Gpu).unwrap().check_incumbent(&input).unwrap();
    let lib = Library::standard().unwrap();
    let plan = |text| lib.compile(&input, text)?.plan(&input, &evidence, None, Default::default());
    let selected = plan("").unwrap();
    assert!(selected.stock().unwrap().scheduling[&1].factor_root);
    let replay = device_round(&plain, syn::parse_str(&selected.pipeline).unwrap()).unwrap();
    assert!(replay.storage.seminaive.variants[1].rejoin_payload);
    assert_eq!(plan("recursive { require factor_root == true; }").unwrap().pipeline, selected.pipeline);
    let error = plan("recursive { require factor_root == false; }").err().unwrap();
    assert!(error.0.contains("split delta"), "{error}");
}

#[cfg(feature = "device-replay")]
#[test]
fn joint_gpu_replays_only_stock_settings() {
    use cq_cost::selection::{self, Mode};
    use cq_schedule::symbolic::Search;
    let p = program();
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])),
        ("E", Rows::from([vec![1, 2]])),
        ("F", Rows::from([vec![2, 3]])),
    ]);
    let plan = |input, evidence: &DatasetEvidence| selection::plan_exports(
        Target::Gpu, Search::pure(input), evidence, None, Default::default(), "",
        Default::default(), Mode::Search { limit: 1 },
    );
    let (input, evidence, plain) = gpu_input(&p, &db);
    let (selected, _) = plan(input, &evidence).unwrap();
    let replay = device_round(&plain, syn::parse_str(&selected.pipeline).unwrap()).unwrap();
    assert_eq!(replay.storage.device.unwrap().ratio, 8);

    // Still a checked batch Round, but its incumbent already requests a
    // non-default root placement that stock replay would silently discard.
    let (changed, evidence, _) = gpu_fixture(&p, &db, |s| s.replace("i64", "i32"), |seed| {
        seed.cq.as_mut().unwrap().decompose.push(syn::parse_quote!(::cq_gpu_sequence::roots(spread)));
    });
    let failure = plan(changed, &evidence).err().expect("accepted changed GPU route");
    assert!(failure.to_string().contains("incumbent"), "{failure}");
}

#[cfg(feature = "device-replay")]
#[test]
fn device_search_keeps_unpriced_offers_and_replays_the_joint_winner() {
    use cq_cost::cost::formula::{
        device::{self, DeviceChoice}, native::{self, Gpu, PlanSearch}, schedule::{Library, packages::SizeRatio},
    };
    use cq_schedule::{policy, symbolic::Search};
    use cq_schedule_graph::Backend;

    let p = program();
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])),
        ("E", Rows::from([vec![1, 2]])),
        ("F", Rows::from([vec![2, 3]])),
    ]);
    let (input, evidence, plain) = gpu_input(&p, &db);
    let mut rules = Library::standard().unwrap();
    let mut extension = Library::default();
    extension.offer::<SizeRatio>(|_, key| Ok(if key == "R" { vec![3, 4, 3] } else { vec![] }));
    rules.install("lab", extension).unwrap();
    let builder = PlanSearch::<Gpu>::new(&native::device_operations().unwrap(), Gpu::GRAPH).unwrap()
        .with_plans(|env| device::plans(env, |choice| match choice {
            DeviceChoice::Rule(1) => Some("step".into()),
            DeviceChoice::Maintenance("R") => Some("runs".into()),
            _ => None,
        }));
    let plans = |source| builder.search(
        Search::pure(input.clone()), &evidence, None, Default::default(), &rules, rules.strategy(source).unwrap(),
    );
    let manual = "recursive { require factor_root == false; }";
    let mut seen = Vec::new();
    let (bindings, (_, winner)) = policy::plan(
        plans(manual).constrain(Default::default()), policy::Mode::Search { limit: 8 },
        |_| Ok(true), |candidate| {
            let plan = candidate.plan();
            let owner = &plan.maintenance["R"];
            assert!(owner.cost.is_none());
            if owner.ratio == 3 {
                assert!(!owner.basis.starts_with("recorded"));
            }
            let pair = (owner.ratio, plan.scheduling[&1].distribute_roots);
            seen.push(pair);
            // Neither the incumbent ratio nor the local root preference wins.
            Ok(pair != (3, false))
        }, native::Candidate::emit,
    ).unwrap();
    seen.sort_unstable();
    assert_eq!(seen, [(2,false), (2,true), (3,false), (3,true), (4,false), (4,true), (8,false), (8,true)]);
    assert_eq!(bindings["runs"], "ratio_3");
    assert!(!winner.details().get::<native::StockReport>().unwrap().scheduling[&1].distribute_roots);
    let replay = device_round(&plain, std::rc::Rc::unwrap_or_clone(winner.assembly.program)).unwrap();
    assert_eq!(replay.storage.device.unwrap().relations[p.index("R")].ratio, Some(3));
    let restored = plans(manual).replay(&bindings).unwrap();
    assert_eq!(restored.plan().maintenance["R"].ratio, 3);
    assert!(restored.program().overrides.contains(&1));

    // A manual ratio need not be in any family. Resume passes require dynamic root tiles,
    // so neither selected coordinate should require a receipt entry now.
    let pinned = "require size_ratio(R) == 5; recursive { require factor_root == false; require expansion_strategy == resume_passes(3); }";
    let fixed = plans(pinned).replay(&Default::default()).unwrap();
    assert_eq!(fixed.plan().maintenance["R"].ratio, 5);
    assert_eq!(fixed.plan().maintenance["R"].basis, "pinned");
    assert!(fixed.plan().scheduling[&1].distribute_roots);
    assert_eq!(fixed.program().expansion.resume_passes, [(1, 3)]);
    assert!(plans(pinned).replay(&bindings).is_err());
    let conflict = "require size_ratio(R) == 5; recursive { require factor_root == false; require expansion_strategy == resume_passes(3); require distribute_roots == false; }";
    let failure = plans(conflict).replay(&Default::default()).err().unwrap();
    assert!(failure.to_string().contains("resume passes require dynamic root tiles"), "{failure}");
}

fn diagonal() -> (Program, Database) {
    let (x, y, z) = (Var("x"), Var("y"), Var("z"));
    let p = Program {
        inputs: vec![("E", 2)],
        derived: vec![("P", 2), ("C", 1)],
        rules: vec![
            rule(atom("P", &[x,y]), &[atom("E", &[x,y])]),
            rule(atom("P", &[x,z]), &[atom("P", &[x,y]), atom("E", &[y,z])]),
            rule(atom("C", &[x]), &[atom("P", &[x,x])]),
        ],
    };
    let db = Database::from([("E", Rows::from([vec![0,1], vec![1,0], vec![1,2]]))]);
    (p, db)
}

#[cfg(feature = "device-replay")]
#[test]
fn diagonal_search_depends_on_the_chosen_factor_and_both_writers() {
    use cq_cost::cost::formula::{
        Recursion, device::{self, DeviceChoice}, native::{self, Gpu, PlanSearch}, schedule::Library,
    };
    use cq_schedule::symbolic::Search;
    use cq_schedule_graph::Backend;

    let (p, db) = diagonal();
    let (input, evidence, _) = gpu_input_with(&p, &db, |s| {
        // FactorRoot needs a bare payload variable used only in the head.
        s.replace("i64", "u32").replace("output P, C;", "output C;").replace("P(*x, *z)", "P(x, z)")
    });
    let rules = Library::standard().unwrap();
    let builder = PlanSearch::<Gpu>::new(&native::device_operations().unwrap(), Gpu::GRAPH).unwrap()
        .with_plans(|env| device::plans(env, |choice| match choice {
            DeviceChoice::Rule(1) => Some("step".into()),
            DeviceChoice::Cycle(1) => Some("closure".into()),
            _ => None,
        }));
    let plans = |extra: &str| {
        let manual = format!("recursive {{ require join_order == [P,E]; require split_levels == false; require distribute_roots == true; }} {extra}");
        builder.search(Search::pure(input.clone()), &evidence, None, Default::default(),
            &rules, rules.strategy(&manual).unwrap())
    };
    let mut observed = Vec::new();
    let (mut receipt, winner) = plans("").select(&Default::default(), |candidate| {
        let rule = &candidate.plan().scheduling[&1];
        observed.push((rule.factor_root, rule.recursion.unwrap()));
        Ok(!rule.factor_root)
    }).unwrap();
    assert_eq!(observed.len(), 3);
    assert!(observed.contains(&(false, Recursion::Rounds)));
    assert!(observed.contains(&(false, Recursion::CycleMembers)));
    assert!(observed.contains(&(true, Recursion::Rounds)));
    assert_eq!(winner.program().expansion.factors, [1]);
    assert!(!receipt.contains_key("closure"));
    receipt.insert("closure".into(), "cycle_members".into());
    assert!(plans("").replay(&receipt).is_err());

    let ordinary = "recursive { require factor_root == false; }";
    let closure = BTreeMap::from([("closure".into(), "cycle_members".into())]);
    let cycle = plans(ordinary).replay(&closure).unwrap();
    assert_eq!(cycle.plan().adaptive, [1]);
    assert_eq!(cycle.plan().scheduling[&1].recursion, Some(Recursion::CycleMembers));
    for extra in ["seed { require split_levels == true; }", "require recursion == rounds;"] {
        let pinned = format!("{ordinary} {extra}");
        assert!(plans(&pinned).replay(&closure).is_err());
        let fallback = plans(&pinned).replay(&Default::default()).unwrap();
        assert_eq!(fallback.plan().scheduling[&1].recursion, Some(Recursion::Rounds));
        assert!(fallback.plan().adaptive.is_empty());
    }
    let invalid = plans("seed { require factor_root == true; }").select(&Default::default(), |_| Ok(())).err().unwrap();
    assert!(invalid.to_string().contains("ineligible factor root"), "{invalid}");
}

#[test]
fn private_diagonal_requires_both_writers_and_preserves_the_rounds_control() {
    use cq_cost::cost::formula::{self, Recursion, PlanConstraints, RuleConstraints};
    let (p, db) = diagonal();
    let (input, evidence, plain) = gpu_input_with(&p, &db, |s| {
        s.replace("i64", "u32").replace("output P, C;", "output C;")
    });
    let plan = formula::gpu(&input, &evidence, None).unwrap();
    let replay = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
    let cycle = cq_lang_datalog_round::cycle::recognize(&replay, 0).unwrap();
    assert_eq!(plan.stock().unwrap().scheduling[&cycle.paths.step.variant].recursion, Some(Recursion::CycleMembers));
    let saved = formula::native::schedule(&input, &plan).unwrap();
    let (compiler, strategy) = formula::native::parse(input.configuration.target, &saved).unwrap();
    let program = strategy.constrain(Default::default()).unwrap().replay(&Default::default()).unwrap();
    let restored = formula::schedule::check(&input, &program).unwrap().plan_with(
        &input, &evidence, None, Default::default(), |env| {
            compiler.lower(&env.lowering(), formula::native::select(env)?)
        }).unwrap();
    assert_eq!(restored.pipeline, plan.pipeline);
    for pin in [None, Some(0), Some(1)] {
        let mut requests = Requests::default();
        match pin {
            None => requests.require::<StockConstraints>().sweep = Some(false),
            Some(v) => { requests.require::<PlanConstraints>().variants.insert(v, RuleConstraints::one::<formula::schedule::packages::SplitLevels>(true)); }
        }
        let fallback = Schedule::from_requests(&input, requests).unwrap()
            .plan(&input, &evidence, None, Default::default()).unwrap();
        assert_eq!(fallback.stock().unwrap().scheduling[&cycle.paths.step.variant].recursion, Some(Recursion::Rounds));
        assert_ne!(fallback.pipeline_hash, plan.pipeline_hash);
    }
}

/// DL-PointerJumping: only key evidence on the edge's source column makes an
/// unguarded step adaptive, and the rounds control still keeps rounds.
#[test]
fn key_evidence_on_the_edge_source_selects_the_adaptive_driver() {
    use cq_cost::cost::formula::{self, Recursion};
    let (x, y, z) = (Var("x"), Var("y"), Var("z"));
    let p = Program {
        inputs: vec![("E", 2)],
        derived: vec![("P", 2)],
        rules: vec![
            rule(atom("P", &[x,y]), &[atom("E", &[x,y])]),
            rule(atom("P", &[x,z]), &[atom("P", &[x,y]), atom("E", &[y,z])]),
        ],
    };
    let db = Database::from([("E", (0..8).map(|i| vec![i, i + 1]).collect())]);
    // Key evidence precedes the dataset attachment and the outputs.
    let source = |key: Option<&'static str>| move |text: String| {
        let text = text.replace("i64", "u32");
        let Some(column) = key else { return text };
        let at = text.find("declared_evidence").or_else(|| text.find("output ")).unwrap();
        format!("{}evidence from \"test: one row per {column}\" {{ key E [{column}]; }}\n{}", &text[..at], &text[at..])
    };
    for (key, expected) in [(None, Recursion::Rounds), (Some("c1"), Recursion::Rounds), (Some("c0"), Recursion::Adaptive)] {
        let (input, evidence, plain) = gpu_input_with(&p, &db, source(key));
        let plan = formula::gpu(&input, &evidence, None).unwrap();
        let replay = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
        let shape = cq_lang_datalog_round::propagation::recognize(&replay, 0).unwrap();
        assert_eq!(shape.functional(&replay), key == Some("c0"));
        assert_eq!(plan.stock().unwrap().scheduling[&shape.variant].recursion, Some(expected));
        let rounds = recursion(&input, &evidence, Some(false));
        assert_eq!(rounds.stock().unwrap().scheduling[&shape.variant].recursion, Some(Recursion::Rounds));
    }
}

fn recursion(input: &PlannerInput, evidence: &DatasetEvidence, pin: Option<bool>) -> cq_cost::cost::formula::PhysicalPlan {
    let mut requests = Requests::default();
    requests.require::<StockConstraints>().sweep = pin;
    let result = Schedule::from_requests(input, requests).unwrap()
        .plan(input, evidence, None, Default::default()).unwrap();
    assert_eq!(result.tuning.details.get::<StockConstraints>().unwrap().sweep, pin);
    result
}

fn guarded() -> (PlannerInput, DatasetEvidence, String) {
    let mut p = program();
    p.rules[1] = rule(atom("R", &[Var("a"), Var("c")]), &[
        atom("R", &[Var("a"), Var("b")]),
        atom("E", &[Var("b"), Var("c")]),
        atom("F", &[Var("c"), Var("a")]),
    ]);
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])),
        ("E", (1..8).map(|i| vec![i, i + 1]).collect()),
        ("F", (1..8).map(|i| vec![i + 1, 0]).collect()),
    ]);
    gpu_input(&p, &db)
}

#[cfg(feature = "device-replay")]
#[test]
fn offered_rules_keep_coupled_fields_and_bind_the_driver_after_expansion() {
    use cq_cost::cost::formula::{
        ExpansionPolicy, Recursion, device::{self, DeviceChoice, Expansion, RuleCandidate},
        native::{self, Gpu, PlanSearch}, schedule::Library,
    };
    use cq_schedule::symbolic::Search;
    use cq_schedule_graph::Backend;

    let (input, evidence, plain) = guarded();
    let mut library = Library::standard().unwrap();
    let mut application = Library::default();
    application.offer::<Expansion>(|_, &v| {
        let split = Expansion { factor_root: false, split_levels: true, pool: ExpansionPolicy::Shared };
        let frontier = Expansion { split_levels: false, pool: ExpansionPolicy::ResumePasses(3), ..split };
        Ok(if v == 1 { vec![split, frontier, split] } else { vec![] })
    });
    application.offer::<RuleCandidate>(|_, &v| {
        let small = RuleCandidate {
            expansion: Expansion { factor_root: false, split_levels: false, pool: ExpansionPolicy::Private },
            recursion: Some(Recursion::Rounds), reserve_previous: false, tile_roots_dynamically: false,
        };
        Ok(if v == 1 { vec![small, small] } else { vec![] })
    });
    library.install("lab", application).unwrap();
    let builder = PlanSearch::<Gpu>::new(&native::device_operations().unwrap(), Gpu::GRAPH).unwrap()
        .with_plans(|env| device::plans(env, |choice| {
            (choice == DeviceChoice::Rule(1)).then(|| "step".into())
        }));
    let plans = |extra: &str| {
        let source = format!("recursive {{ require factor_root == false; }} {extra}");
        builder.search(Search::pure(input.clone()), &evidence, None, Default::default(),
            &library, library.strategy(&source).unwrap())
    };
    let mut seen = Vec::new();
    let (receipt, winner) = plans("").select(&Default::default(), |candidate| {
        let plan = candidate.plan();
        let step = &plan.scheduling[&1];
        let driver = step.recursion.unwrap();
        assert_eq!(plan.order, [0, 1]);
        if driver == Recursion::Adaptive {
            assert_eq!(plan.adaptive, [1]);
        } else {
            assert!(plan.adaptive.is_empty());
        }
        seen.push((step.expansion_pool, step.split_levels, driver, step.reserve_previous_output, step.distribute_roots));
        Ok(step.reserve_previous_output)
    }).unwrap();
    // Stock and the split admit two placements each; the resumable plan admits
    // one. The complete offer must not create a product of its fields.
    assert_eq!(seen.len(), 6);
    assert!(seen.contains(&(ExpansionPolicy::ResumePasses(3), false, Recursion::Rounds, true, true)));
    for tile_roots_dynamically in [true, false] {
        assert!(seen.contains(&(ExpansionPolicy::Private, false, Recursion::Adaptive, true, tile_roots_dynamically)));
        assert!(seen.contains(&(ExpansionPolicy::Shared, true, Recursion::Rounds, true, tile_roots_dynamically)));
    }
    assert!(seen.contains(&(ExpansionPolicy::Private, false, Recursion::Rounds, false, false)));
    assert!(winner.program().overrides.contains(&1));
    let replay = plans("").replay(&receipt).unwrap();
    let chosen = replay.emit_macro().unwrap();
    let round = device_round(&plain, syn::parse_str(&chosen.pipeline).unwrap()).unwrap();
    let step = chosen.report.holes.iter().find(|h| matches!(h.origin,
        cq_cost_model::record::Origin::Rule { variant: 1, .. })).unwrap();
    let route = &round.holes[step.hole].pipeline.passes;
    assert!(!route.iter().any(|p| p.path.segments.last().unwrap().ident == "output"));
    assert_eq!(chosen.stock().unwrap().scheduling[&1].recursion, Some(Recursion::Rounds));
    assert!(plans("require recursion == sweep;").replay(&receipt).is_err());
    assert!(plans("recursive { require reserve_previous_output == true; }").replay(&receipt).is_err());
    let mut local_roots = 0;
    plans("recursive { require distribute_roots == false; }").select(&Default::default(), |candidate| {
        local_roots += 1;
        assert!(!candidate.plan().scheduling[&1].distribute_roots);
        Ok(())
    }).unwrap();
    assert_eq!(local_roots, 3);
    let fixed = plans("recursive { require expansion_strategy == private; require distribute_roots == true; }")
        .replay(&Default::default()).unwrap();
    assert_eq!(fixed.plan().adaptive, [1]);

    let (split, _) = plans("").select(&Default::default(), |candidate| {
        Ok(!candidate.plan().scheduling[&1].split_levels)
    }).unwrap();
    let replay = plans("").replay(&split).unwrap();
    assert_eq!(replay.program().expansion.splits, [1]);
    assert_eq!(replay.program().expansion.shares, [1]);
    let local = library.compile(&input, "").unwrap().plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(local.stock().unwrap().scheduling[&1].recursion, Some(Recursion::Adaptive));
    // The single input scan is priced, unlike the cold recursive step.
    // Its quote cannot be transferred to a manually split implementation.
    assert!(local.stock().unwrap().scheduling[&0].declared_cost.is_some());
    let manual = library.compile(&input, "seed { require split_levels == true; }").unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert!(manual.stock().unwrap().scheduling[&0].declared_cost.is_none());
    assert!(manual.stock().unwrap().scheduling[&0].spread_cost.is_none());
}

#[test]
fn device_offers_cannot_authorize_an_unimplemented_rule() {
    use cq_cost::cost::formula::{
        ExpansionPolicy, Recursion, device::{Expansion, RuleCandidate}, schedule::Library,
    };
    let (input, evidence, _) = guarded();
    let seed = RuleCandidate {
        expansion: Expansion { factor_root: false, split_levels: false, pool: ExpansionPolicy::Private },
        recursion: None, reserve_previous: false, tile_roots_dynamically: true,
    };
    let step = RuleCandidate { recursion: Some(Recursion::Adaptive), ..seed };
    for (variant, candidate, reason) in [
        (0, RuleCandidate { reserve_previous: true, ..seed }, "seed has no previous"),
        (0, RuleCandidate { expansion: Expansion { factor_root: true, ..seed.expansion }, ..seed }, "ineligible factor root"),
        (1, RuleCandidate { expansion: Expansion { split_levels: true, ..step.expansion }, ..step }, "incompatible recursive driver"),
        (1, RuleCandidate { recursion: Some(Recursion::CycleMembers), ..step }, "incompatible recursive driver"),
        (1, RuleCandidate { expansion: Expansion { pool: ExpansionPolicy::ResumePasses(1), ..step.expansion }, ..step }, "at least two passes"),
        (1, RuleCandidate {
            expansion: Expansion { pool: ExpansionPolicy::ResumePasses(3), ..step.expansion },
            recursion: Some(Recursion::Rounds), tile_roots_dynamically: false, ..step
        }, "resume passes require dynamic root tiles"),
    ] {
        let mut library = Library::default();
        library.offer::<RuleCandidate>(move |_, &v| Ok(if v == variant { vec![candidate] } else { vec![] }));
        let failure = library.compile(&input, "").unwrap().plan(&input, &evidence, None, Default::default())
            .err().expect("accepted an invalid GPU offer");
        assert!(failure.to_string().contains(reason), "{failure}");
    }
}

#[test]
fn two_positive_guards_are_linear_but_cannot_share_one_sweep_mask() {
    use cq_cost::cost::formula::Recursion;
    let mut p = program();
    p.inputs.push(("G", 2));
    p.rules[1] = rule(atom("R", &[Var("a"), Var("c")]), &[
        atom("R", &[Var("a"), Var("b")]),
        atom("E", &[Var("b"), Var("c")]),
        atom("F", &[Var("c"), Var("a")]),
        atom("G", &[Var("a"), Var("c")]),
    ]);
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])),
        ("E", Rows::from([vec![1, 2], vec![1, 3]])),
        ("F", Rows::from([vec![2, 0]])),
        ("G", Rows::from([vec![0, 3]])),
    ]);
    let (input, evidence, plain) = gpu_input(&p, &db);
    for sweep in [None, Some(true)] {
        let plan = recursion(&input, &evidence, sweep);
        let replay = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
        let shape = cq_lang_datalog_round::propagation::recognize(&replay, 0).unwrap();
        assert_eq!(plan.stock().unwrap().scheduling[&shape.variant].recursion, Some(Recursion::Rounds));
        let hooks = cq_gpu_datalog_core::print::HoleHooks {
            recursion: Some(cq_gpu_datalog_core::print::Recursion::Adaptive([shape.variant].into())),
            ..Default::default()
        };
        let err = cq_gpu_datalog_core::print::compile_with(&replay, &hooks).unwrap_err();
        assert!(err.to_string().contains("adaptive recursion"), "{err}");
    }
}

#[test]
fn guarded_step_can_be_pinned_without_changing_its_seed_or_expansion_policy() {
    use cq_cost::cost::formula::{self, Recursion};
    let (input, evidence, plain) = guarded();
    let mut hashes = std::collections::BTreeSet::new();
    for (pin, expected) in [(None, Recursion::Adaptive), (Some(false), Recursion::Rounds), (Some(true), Recursion::BitvectorClosure)] {
        let plan = recursion(&input, &evidence, pin);
        assert_eq!(plan.stock().unwrap().scheduling[&0].recursion, None);
        assert_eq!(plan.stock().unwrap().scheduling[&1].recursion, Some(expected));
        assert_eq!(plan.stock().unwrap().scheduling[&1].expansion_pool, formula::ExpansionPolicy::Private);
        assert!(hashes.insert(plan.pipeline_hash));
        let replay = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
        let shape = cq_lang_datalog_round::propagation::recognize(&replay, 0).unwrap();
        assert_eq!(shape.guards[0].columns, [1, 0]);
    }
}

#[test]
fn gpu_formula_replays_per_variant_ownership_and_seed_history() {
    use cq_cost::cost::{estimate, formula};
    use cq_cost_model::estimate::{Profile, Observed, ObservedRelation, OBSERVED_SCHEMA};
    use cq_datalog_configuration::DatalogConfiguration;
    let p = program();
    let db = Database::from([
        ("Base", Rows::from([vec![0, 1]])),
        ("E", (1..8).map(|i| vec![i, i + 100]).collect()),
        ("F", (1..8).map(|i| vec![i + 100, i + 1]).collect()),
    ]);
    let (input, evidence, plain) = gpu_input(&p, &db);
    // An application can select and constrain the authored occurrences
    // without importing any of the stock schedule words.
    {
        use formula::schedule::{Library, Statement, packages::JoinOrder};
        use cq_datalog_seminaive::OrderAtom;
        let mut lab = Library::default();
        lab.define("changing", |_, args| {
            let atom = syn::parse2::<OrderAtom>(args)?;
            Ok(Statement::focus_with(move |source, origin| {
                let Origin::Rule { variant, original_delta: Some(pos), .. } = *origin else {
                    return Ok(false);
                };
                Ok(source.occurrence(variant, pos)?.is_some_and(|a| a.relation == atom.relation)
                    && source.resolve(variant, &atom)? == pos)
            }))
        }).unwrap();
        lab.define("path", |_, args| {
            use syn::parse::{ParseStream, Parser};
            let atoms = (|p: ParseStream| {
                let list;
                syn::bracketed!(list in p);
                list.parse_terminated(|p| p.parse::<OrderAtom>(), syn::Token![,])
            }).parse2(args)?;
            Ok(Statement::constrain_with::<JoinOrder>(move |source, variant| {
                atoms.iter().map(|a| source.resolve(variant, a)).collect()
            }))
        }).unwrap();
        let custom = lab.compile(&input, "changing(R@0) { path([R, E, F]); }").unwrap()
            .plan(&input, &evidence, None, Default::default()).unwrap();
        let stock = Library::standard().unwrap().compile(&input, "delta(R@0) { require join_order == [R,E,F]; }")
            .unwrap().plan(&input, &evidence, None, Default::default()).unwrap();
        assert_eq!(custom.tuning.constraints.join_orders, BTreeMap::from([(1, vec![0,1,2])]));
        assert_eq!(custom.pipeline, stock.pipeline);
        assert!(lab.compile(&input, "changing(R@1) { path([R, E, F]); }").is_err());
        assert!(lab.compile(&input, "changing(R@0) { path([R, E, Missing]); }").is_err());
    }
    let cold = formula::gpu(&input, &evidence, None).unwrap();
    assert_eq!(cold.stock().unwrap().maintenance["R"].ratio, 8);
    assert!(cold.stock().unwrap().maintenance["R"].cost.is_none());
    let history = p.semi_naive(&db);
    let mut profile = Profile::new(&input.identity.program_hash);
    profile.add(estimate::example(&input, &evidence, &Observed {
        schema: OBSERVED_SCHEMA.into(), program_hash: input.identity.program_hash.clone(),
        dataset_hash: evidence.dataset.hash.clone(),
        relations: BTreeMap::from([("R".into(), ObservedRelation {
            rows: history.database["R"].len() as u64,
            rounds: Some(history.rounds[history.component["R"]].len() as u64),
            ..ObservedRelation::default()
        })]),
    }).unwrap());
    let warm = formula::gpu(&input, &evidence, Some(&profile)).unwrap();
    assert!(warm.stock().unwrap().maintenance["R"].cost.is_some());
    assert_eq!(warm.stock().unwrap().maintenance["R"].ratio, 2);
    let recipe: DatalogConfiguration = syn::parse_str(&warm.pipeline).unwrap();
    assert!(device_round(&plain.replace("Rule1", "Other"), recipe.clone()).is_err());
    let replay = device_round(&plain, recipe).unwrap();
    assert_eq!(replay.storage.device.unwrap().relations[p.index("R")].ratio, Some(2));
    for h in &warm.report.holes {
        let Origin::Rule { seed, variant, .. } = h.origin else { continue };
        assert_eq!(warm.stock().unwrap().scheduling[&variant].reserve_previous_output, !seed);
        let path = &replay.holes[h.hole].pipeline.passes;
        assert_eq!(path.iter().any(|pass| pass.path.segments.last().unwrap().ident == "output"), !seed);
    }
    let lost_advice = formula::plan_with(&input, &evidence, None, Default::default(), |env| {
        let mut code = env.standard()?;
        code.assembly.rule_pipeline(1).decompose.truncate(1);
        Ok(code)
    }).err().unwrap();
    assert!(lost_advice.0.contains("emitted device advice"), "{lost_advice}");
    let extra = formula::plan_with(&input, &evidence, None, Default::default(), |env| {
        let mut a = env.standard()?;
        a.assembly.rule_pipeline(0).physical.push(syn::parse_quote!(::stacked_ir::enter));
        a.assembly.rule_pipeline(0).physical.push(syn::parse_quote!(::stacked_ir::leave));
        Ok(a)
    }).unwrap();
    let replay = device_round(&plain, syn::parse_str(&extra.pipeline).unwrap()).unwrap();
    let mut owners = replay.holes.iter().map(|hole| hole.binding.unwrap()).collect::<Vec<_>>();
    owners.sort();
    assert_eq!(owners, [5, 7]);
    use formula::{ExpansionPolicy, PlanConstraints, RuleConstraints};
    use formula::schedule::packages::{DistributeRoots, ExpansionPool, SplitLevels};
    let mut pins = PlanConstraints::default();
    let step = |o: &Origin| matches!(o, Origin::Rule { seed: false, .. });
    pins.restrict(&input, step, RuleConstraints::one::<ExpansionPool>(ExpansionPolicy::ResumePasses(3))).unwrap();
    pins.restrict(&input, step, RuleConstraints::one::<SplitLevels>(true)).unwrap();
    assert!(pins.restrict(&input, |_| true, RuleConstraints::one::<ExpansionPool>(ExpansionPolicy::Shared)).is_err());
    assert!(!pins.variants.contains_key(&0));
    let mut stock = StockConstraints::default();
    stock.ratios.insert("R".into(), 4);
    let tuned = |t: &PlanConstraints, stock: &StockConstraints| {
        let mut requests = Requests::default();
        *requests.require::<PlanConstraints>() = t.clone();
        *requests.require::<StockConstraints>() = stock.clone();
        Schedule::from_requests(&input, requests)?.plan_with(&input, &evidence, None, Default::default(), |env| {
            let mut code = env.standard()?;
            code.assembly.on_rules(env, step, |_, route| {
                route.physical.push(syn::parse_quote!(::stacked_ir::enter));
                route.physical.push(syn::parse_quote!(::stacked_ir::leave));
            })?;
            Ok(code)
        })
    };
    let chosen = tuned(&pins, &stock).unwrap();
    assert_eq!(serde_json::to_value(&chosen.tuning).unwrap()["ratios"]["R"], 4);
    let mut library = formula::schedule::packages::core().unwrap();
    library.install("", formula::schedule::packages::device().unwrap()).unwrap();
    let (entry, exit) = stacked_ir().unwrap();
    library.install("stacked", entry).unwrap();
    library.install("emit", exit).unwrap();
    let chain = "fn(q) { a <- stacked::enter(q); b <- emit::leave(a); return b; }";
    let program = format!("require size_ratio(R) == 4; recursive {{ require expansion_strategy == resume_passes(3); require split_levels == true; {chain} stacked::budget(2,4); stacked::budget(1,2); }}");
    let manual = library.compile(&input, &program).unwrap();
    let scheduled = manual.plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(chosen.pipeline, scheduled.pipeline);
    // A private, single traversal replaces plan_expansion + compile_gpu.
    // The stock consumer checks the packet independently of its producer.
    use formula::native::{ExpansionPlan, Gpu, GpuProgram};
    let replacement = fused::compiler::<Gpu>(|plan| {
        let mut expansion = ExpansionPlan::default();
        for &variant in &plan.order {
            let rule = &plan.scheduling[&variant];
            match rule.expansion_pool {
                ExpansionPolicy::ResumePasses(n) => expansion.resume_passes.push((variant, n)),
                ExpansionPolicy::Shared => expansion.shares.push(variant),
                ExpansionPolicy::Private => (),
            }
            if rule.split_levels { expansion.splits.push(variant); }
            if rule.factor_root { expansion.factors.push(variant); }
        }
        let overrides = plan.scheduling.iter()
            .filter(|(_, rule)| !(rule.reserve_previous_output && rule.distribute_roots))
            .map(|(&variant, _)| variant).collect();
        GpuProgram { expansion, overrides }
    }).unwrap();
    let fused = manual.plan_with(&input, &evidence, None, Default::default(),
        |env| replacement.compose(env)).unwrap();
    assert_eq!(fused.pipeline, scheduled.pipeline);
    assert_eq!(chosen.pipeline_hash, scheduled.pipeline_hash);
    assert!(library.compile(&input, "seed { require reserve_previous_output == true; }").is_err());
    assert!(library.compile(&input, "require size_ratio(R) == 4; require size_ratio(R) == 2;").is_err());
    assert!(library.compile(&input, "recursive { require size_ratio(R) == 4; }").is_err());
    assert!(library.compile(&input, "require recursion == sweep; require recursion == rounds;").is_err());
    let repeated = format!("recursive {{ stacked::budget(2,2); {chain} {chain} }}");
    assert!(library.compile(&input, &repeated).unwrap()
        .plan(&input, &evidence, None, Default::default()).err().unwrap().0.contains("already lowered"));
    for invalid in [
        "pipeline { stacked::enter; emit::leave; }", "stacked::enter;",
        "fn(q) { y <- split_levels[true](q); return y; }",
        "fn(q) { y <- emit::leave(q); return y; }",
        "fn(q) { y <- stacked::enter(q); return y; }",
        "fn(q) { y <- stacked::enter(q); z <- stacked::enter(y); b <- emit::leave(z); return b; }",
        "x <- {good, bad}; match x { good => {} bad => { fn(q) { y <- stacked::enter(q); return y; } } }",
    ] {
        assert!(library.strategy(invalid).is_err(), "{invalid}");
    }
    for (program, diagnostic) in [
        (format!("recursive {{ {chain} }}"), "missing budget"),
        (format!("recursive {{ {chain} stacked::budget(3,4); stacked::budget(1,2); }}"), "disjoint"),
        (format!("stacked::budget(1,3); recursive {{ {chain} }}"), "unconsumed"),
        (format!("recursive {{ stacked::budget(2,3); stacked::budget(3,4); {chain} }}"), "outside budget"),
    ] {
        let err = library.compile(&input, &program).err().unwrap();
        assert!(err.0.contains(diagnostic), "{program}: {err}");
    }
    let named = "fn(q) { entered <- stacked::enter(q); out <- emit::leave(entered); return out; }";
    let mut custom = formula::schedule::Library::default();
    custom.constructor("resume", |(n,): (u32,)| Ok(ExpansionPolicy::ResumePasses(n))).unwrap();
    custom.constant("launches", 3u32).unwrap();
    custom.constructor("count", |(n,): (u32,)| Ok(n)).unwrap();
    library.install("lab", custom).unwrap();
    let reordered = format!("require size_ratio(R) == 4; recursive {{ stacked::budget(1,2); require expansion_strategy == lab::resume(launches); require expansion_strategy == resume_passes(lab::count(launches)); stacked::budget(2,4); {named} require split_levels == true; }}");
    let direct = library.compile(&input, &reordered).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(direct.pipeline, scheduled.pipeline);
    for invalid in [
        "recursive { require expansion_strategy == resume_passes(3); require expansion_strategy == private; }",
        "recursive { require expansion_strategy == resume_passes(1); }",
        "recursive { require expansion_strategy == lab::resume(0); }",
        "recursive { require expansion_strategy == sweep; }",
        "recursive { require expansion_strategy == resume_passes(3,4); }",
    ] {
        assert!(library.compile(&input, invalid).is_err(), "{invalid}");
    }
    let saved = formula::native::schedule(&input, &scheduled).unwrap();
    assert!(saved.contains("require expansion_strategy == resume_passes(3);"));
    let restored = library.compile(&input, &saved).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(restored.stock().unwrap().scheduling[&1].expansion_pool, ExpansionPolicy::ResumePasses(3));
    assert_eq!(chosen.stock().unwrap().scheduling[&1].expansion_pool, ExpansionPolicy::ResumePasses(3));
    assert!(chosen.stock().unwrap().scheduling[&1].split_levels && chosen.stock().unwrap().scheduling[&1].distribute_roots);
    let replay = device_round(&plain, syn::parse_str(&chosen.pipeline).unwrap()).unwrap();
    assert_eq!(replay.storage.device.unwrap().relations[p.index("R")].ratio, Some(4));
    assert_eq!(replay.holes[1].binding, Some(7));
    pins.variants.get_mut(&1).unwrap().insert::<DistributeRoots>(false).unwrap();
    assert!(tuned(&pins, &stock).is_err());
    pins.variants.insert(1, RuleConstraints::one::<ExpansionPool>(ExpansionPolicy::ResumePasses(1)));
    assert!(tuned(&pins, &stock).is_err());
    pins.variants.clear();
    stock.ratios.insert("E".into(), 8);
    assert!(tuned(&pins, &stock).is_err());
    let measured = with_statistics(&input, evidence, &history);
    let selected = formula::gpu(&input, &measured, None).unwrap();
    device_round(&plain, syn::parse_str(&selected.pipeline).unwrap()).unwrap();
}

// The only owner of this intermediate representation is this external
// package. The first pass cannot be used as a complete route transformation.
fn stacked_ir() -> record::Result<(cq_cost::cost::formula::schedule::Library, cq_cost::cost::formula::schedule::Library)> {
    use cq_cost::cost::formula::schedule::{Decisions, Domain, Library, RuleContext, Statement};
    use cq_pipeline::Configuration as Queue;
    use cq_schedule::contract::Pass;
    use record::ExportError;

    struct Entered(Queue);
    enum Budget {}
    impl Domain for Budget {
        type Key = usize;
        type Value = (usize, usize);
        fn meet(a: &Self::Value, b: Self::Value) -> record::Result<Self::Value> {
            let range = (a.0.max(b.0), a.1.min(b.1));
            if range.0 > range.1 { return Err(ExportError("disjoint budgets".into())); }
            Ok(range)
        }
    }
    let mut entry = Library::default();
    entry.define("budget", |_, args| {
        use syn::parse::Parser;
        let parse = |p: syn::parse::ParseStream| {
            let lo = p.parse::<syn::LitInt>()?.base10_parse::<usize>()?;
            p.parse::<syn::Token![,]>()?;
            let hi = p.parse::<syn::LitInt>()?.base10_parse::<usize>()?;
            Ok((lo, hi))
        };
        let (lo, hi) = parse.parse2(args)?;
        if lo > hi { return Err(ExportError("empty budget".into())); }
        Ok(Statement::constrain::<Budget>((lo, hi)))
    })?;
    entry.pass("enter", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|goal: &RuleContext, decisions: &mut Decisions| {
            let &(lo, hi) = decisions.read::<Budget>(&goal.variant)
                .ok_or_else(|| ExportError("missing budget".into()))?;
            if !(lo..=hi).contains(&2) { return Err(ExportError("outside budget".into())); }
            Ok(Pass::<Queue, Entered, RuleContext, ExportError>::checked(
            |goal, q| {
                if goal.target != Target::Gpu { return Err(ExportError("expected GPU route".into())); }
                if q.physical.iter().any(|p| p.path == syn::parse_quote!(::stacked_ir::enter)) {
                    return Err(ExportError("already lowered".into()));
                }
                Ok(q.physical.len())
            },
            |mut q, _| {
                q.physical.push(syn::parse_quote!(::stacked_ir::enter));
                Ok(Entered(q))
            },
            |_, &at, out| {
                if out.0.physical.get(at).is_none_or(|p| p.path != syn::parse_quote!(::stacked_ir::enter)) {
                    return Err(ExportError("expected entry into stacked IR".into()));
                }
                Ok(())
            },
            ))
        })
    })?;
    let mut exit = Library::default();
    exit.pass("leave", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &RuleContext, _: &mut Decisions| Ok(Pass::<Entered, Queue, RuleContext, ExportError>::checked(
            |_, entered| entered.0.physical.len().checked_sub(1).ok_or_else(|| ExportError("missing entry".into())),
            |Entered(mut q), _| {
                q.physical.push(syn::parse_quote!(::stacked_ir::leave));
                Ok(q)
            },
            |_, &at, q| {
                let [first, last] = &q.physical[at..] else { return Err(ExportError("unbalanced stack".into())) };
                if first.path != syn::parse_quote!(::stacked_ir::enter) || last.path != syn::parse_quote!(::stacked_ir::leave) {
                    return Err(ExportError("wrong stack boundaries".into()));
                }
                Ok(())
            },
        )))
    })?;
    Ok((entry, exit))
}

/// The degree facts and degree sequences the planner asks for, exact over
/// the final relations of the reference run; a derived row carries the
/// round it was new in.
fn with_statistics(input: &PlannerInput, mut evidence: DatasetEvidence, history: &support::History) -> DatasetEvidence {
    let database = &history.database;
    let planner = variables::Planner::new(input, &evidence).unwrap();
    let mut collector = cq_load::stats::DegreeCollector::new(planner.requests().unwrap());
    for (name, rows) in database {
        let Some(relation) = collector.relation(name) else { continue };
        let round: HashMap<&Vec<i64>, u32> = history.component.get(name).map_or(HashMap::new(), |component| history.rounds[*component].iter().enumerate()
            .flat_map(|(round, state)| state.delta[name].iter().map(move |row| (row, round as u32))).collect());
        for row in rows { collector.push(relation, round.get(row).copied().unwrap_or(0), row); }
    }
    let provenance = Provenance { producer: "test reference run".into(), method: "exact statistics of the reference run".into(), locator: "partition.rs".into(), run: None, artifact_hash: None };
    evidence.degrees = cq_load::stats::bind_degrees(collector.finish(4).unwrap(), &evidence.dataset.hash, Source::Exact, Claim::Equal, provenance.clone());
    evidence.sequences = planner.sequences().unwrap().into_iter().map(|request| {
        let rows = database.iter().find(|(name, _)| **name == request.rows.relation).map(|(_, rows)| rows).expect("a declared relation");
        let mut keys: HashMap<Vec<i64>, u64> = HashMap::new();
        for row in rows.iter().filter(|row| request.rows.fixed.iter().all(|(column, value)| row[*column] == *value)) {
            *keys.entry(request.columns.iter().map(|column| row[*column]).collect()).or_default() += 1;
        }
        ev::SequenceEvidence {
            value: Fact {
                id: request.id(), source: Source::Exact, claim: Claim::Equal, value: Some(ev::DegreeSequence::of(keys.into_values().collect())),
                lower: None, upper: None, dataset_hash: evidence.dataset.hash.clone(), unit: Unit::Sequence, provenance: provenance.clone(),
            },
            request,
        }
    }).collect();
    evidence.check().unwrap();
    evidence
}

/// R(a, c) :- R(a, b), E(b, m), F(m, c), seeded by Base: rooted at the
/// delta of R, E then F expand below it.
fn program() -> Program {
    Program { inputs: vec![("Base", 2), ("E", 2), ("F", 2)], derived: vec![("R", 2)], rules: vec![
        rule(atom("R", &[Var("a"), Var("b")]), &[atom("Base", &[Var("a"), Var("b")])]),
        rule(atom("R", &[Var("a"), Var("c")]), &[atom("R", &[Var("a"), Var("b")]), atom("E", &[Var("b"), Var("m")]), atom("F", &[Var("m"), Var("c")])]),
    ] }
}

fn steady(inputs: &Database) -> variables::Decided { decide(&program(), inputs) }

fn decide(program: &Program, inputs: &Database) -> variables::Decided {
    let history = program.semi_naive(inputs);
    let evidence = profiled(&program, inputs);
    let input = planned(&program, &evidence);
    let evidence = with_statistics(&input, evidence, &history);
    let decided = variables::Planner::new(&input, &evidence).unwrap().decide("cpu").unwrap();
    let mut steady = input.holes.iter().zip(decided).filter(|(hole, _)| matches!(&hole.origin, Origin::Rule { seed: false, .. }))
        .map(|(_, decided)| decided.expect("the steady variant plans"));
    let only = steady.next().expect("one steady variant");
    assert!(steady.next().is_none());
    only
}

/// 300 roots over 50 keys `b`; `fanout(b)` gives each key its `m`s and each
/// `m` its `c`s. `E` and `F` also hold 20,000 rows each that no root reaches,
/// so the delta is far smaller than the relations below it and is read first.
fn inputs(fanout: impl Fn(i64) -> (Vec<i64>, i64)) -> Database {
    let (mut e, mut f) = (Rows::new(), Rows::new());
    for b in 0..50 {
        let (ms, cs) = fanout(b);
        for m in ms {
            e.insert(vec![b, m]);
            for c in 0..cs { f.insert(vec![m, 10_000 + m * 1_000 + c]); }
        }
    }
    e.extend((1_000..21_000).map(|b| vec![b, 900_000 + b]));
    f.extend((1_000..21_000).map(|m| vec![m, 900_000 + m]));
    BTreeMap::from([("Base", (0..300).map(|a| vec![a, a % 50]).collect::<Rows>()), ("E", e), ("F", f)])
}

fn hub() -> Database {
    // Key 0 reaches 50 `m`s of 200 `c`s each: 10,000 rows under each of its
    // six roots, against 2 under every other root.
    inputs(|b| if b == 0 { ((100..150).collect(), 200) } else { (vec![200 + b], 1) })
}

fn uniform() -> Database { inputs(|b| (vec![200 + b, 300 + b], 2)) }

#[test]
fn a_hub_below_the_delta_is_cut() {
    let decided = steady(&hub());
    assert_eq!(decided.order.before, 0, "{:?}", decided.order.order);
    let cuts = decided.cuts.expect("a target that divides work and known sequences decide cuts");
    assert!(!cuts.at.is_empty(), "{cuts:?}");
}

#[test]
fn uniform_levels_are_not_cut() {
    let decided = steady(&uniform());
    assert_eq!(decided.order.before, 0, "{:?}", decided.order.order);
    let cuts = decided.cuts.expect("a target that divides work and known sequences decide cuts");
    assert!(cuts.at.is_empty(), "{cuts:?}");
}

#[test]
fn gpu_splits_the_priced_hub_below_delta_but_not_uniform_levels() {
    use cq_cost::cost::formula;
    let p = program();
    for (db, split) in [(hub(), true), (uniform(), false)] {
        // Keep the payload eligible for factoring if the joint order and
        // partition search selects it. Neither root nor split is pinned.
        let (input, evidence, plain) = gpu_input_with(&p, &db, |s|
            s.replace("i64", "i32").replace("R(*a, *c)", "R(a, c)"));
        let mut evidence = with_statistics(&input, evidence, &p.semi_naive(&db));
        let selected = formula::gpu(&input, &evidence, None).unwrap();
        let step = selected.report.holes.iter().find(|h| matches!(h.origin,
            Origin::Rule { variant: 1, seed: false, .. })).unwrap();
        assert_eq!(step.basis, cq_cost_model::Basis::Measured);
        assert_eq!(step.candidates[step.selected].plan.order, [0, 1, 2]);
        let rule = &selected.stock().unwrap().scheduling[&1];
        assert!(rule.declared_cost.is_some() && rule.spread_cost.is_some());
        assert_eq!(rule.suggested_cuts.as_slice(), if split { &[1][..] } else { &[] });
        assert_eq!(rule.split_levels, split);
        device_round(&plain, syn::parse_str(&selected.pipeline).unwrap()).unwrap();

        #[cfg(feature = "device-replay")]
        {
            use formula::{native::{self, Gpu, PlanSearch}, schedule::Library};
            use cq_schedule::symbolic::Search;
            use cq_schedule_graph::Backend;
            let rules = Library::standard().unwrap();
            let builder = PlanSearch::<Gpu>::new(&native::device_operations().unwrap(), Gpu::GRAPH).unwrap();
            let replay = builder.search(Search::pure(input.clone()), &evidence, None, Default::default(),
                &rules, rules.strategy("").unwrap()).replay(&Default::default()).unwrap();
            assert_eq!(replay.program().expansion.splits.contains(&1), rule.split_levels);
        }

        if !split {
            // Keep the measured degrees but remove the cascade witness.
            // No split here is unpriced, unlike the uniform winner above.
            evidence.sequences.clear();
            let missing = formula::gpu(&input, &evidence, None).unwrap();
            let rule = &missing.stock().unwrap().scheduling[&1];
            assert!(!rule.split_levels && rule.suggested_cuts.is_empty());
            assert!(rule.declared_cost.is_none() && rule.spread_cost.is_none());
        }
    }
}

#[test]
fn a_delta_whose_rows_share_few_keys_is_factored_at_its_key() {
    // 2,000 roots over 5 keys `b`: R's own column `a` meets nothing else,
    // so per key the output is {a} × {c}, and E and F are read once a key.
    let mut database = inputs(|b| if b < 5 { ((100 + b * 50..150 + b * 50).collect(), 1) } else { (Vec::new(), 0) });
    database.insert("Base", (0..2_000).map(|a| vec![a, a % 5]).collect());
    let decided = steady(&database);
    assert_eq!(decided.order.before, 0, "{:?}", decided.order.order);
    assert_eq!(decided.factor, Some(vec!["b".to_owned()]));
}

#[test]
fn a_delta_whose_every_column_is_read_again_is_not_factored() {
    // V(h, b) :- V(h, f), S(f, b), T(h): `h` is also T's, so no key leaves
    // the changing rows a column of their own.
    let program = Program { inputs: vec![("Base", 2), ("S", 2), ("T", 1)], derived: vec![("V", 2)], rules: vec![
        rule(atom("V", &[Var("h"), Var("f")]), &[atom("Base", &[Var("h"), Var("f")])]),
        rule(atom("V", &[Var("h"), Var("b")]), &[atom("V", &[Var("h"), Var("f")]), atom("S", &[Var("f"), Var("b")]), atom("T", &[Var("h")])]),
    ] };
    let database: Database = BTreeMap::from([
        ("Base", (0..2_000).map(|h| vec![h, h % 5]).collect::<Rows>()),
        ("S", (0..5).flat_map(|f| (0..50).map(move |b| vec![f, 1_000 + f * 50 + b])).collect::<Rows>()),
        ("T", (0..2_000).map(|h| vec![h]).collect::<Rows>()),
    ]);
    let decided = decide(&program, &database);
    assert!(decided.order.factored.is_none() && decided.factor.is_none(), "{:?}", decided.factor);
}

/// The recursive DOOP rules of the measured versions, with their variables:
/// each steady variant's factor key from the body alone (PLAN.md T5.0).
#[test]
fn the_doop_versions_factor_at_their_separator_keys() {
    let v = |names: &[&'static str]| names.iter().map(|name| Var(name)).collect::<Vec<_>>();
    let a = |relation: &'static str, names: &[&'static str]| atom(relation, &v(names));
    let program = Program {
        inputs: vec![("AHA", 3), ("Reach", 1), ("Assign", 2), ("AssignLocal", 3), ("SIF", 4), ("LIF", 4), ("SAI", 3), ("LAI", 3), ("HAT", 2), ("CT", 2), ("Super", 2), ("VarType", 2)],
        derived: vec![("VPT", 2), ("IFPT", 3), ("AIPT", 2)],
        rules: vec![
            rule(a("VPT", &["heap", "var"]), &[a("AHA", &["heap", "var", "m"]), a("Reach", &["m"])]),
            rule(a("VPT", &["heap", "to"]), &[a("Assign", &["from", "to"]), a("VPT", &["heap", "from"])]),
            rule(a("VPT", &["heap", "to"]), &[a("Reach", &["m"]), a("AssignLocal", &["from", "to", "m"]), a("VPT", &["heap", "from"])]),
            rule(a("IFPT", &["heap", "fld", "baseheap"]), &[a("Reach", &["m"]), a("SIF", &["from", "base", "fld", "m"]), a("VPT", &["heap", "from"]), a("VPT", &["baseheap", "base"])]),
            rule(a("VPT", &["heap", "to"]), &[a("Reach", &["m"]), a("LIF", &["base", "sig", "to", "m"]), a("VPT", &["baseheap", "base"]), a("IFPT", &["heap", "sig", "baseheap"])]),
            rule(a("AIPT", &["baseheap", "heap"]), &[a("Reach", &["m"]), a("SAI", &["from", "base", "m"]), a("VPT", &["baseheap", "base"]), a("VPT", &["heap", "from"]),
                a("HAT", &["heap", "ht"]), a("HAT", &["baseheap", "bht"]), a("CT", &["bht", "ct"]), a("Super", &["ct", "ht"])]),
            rule(a("VPT", &["heap", "to"]), &[a("Reach", &["m"]), a("LAI", &["base", "to", "m"]), a("VPT", &["baseheap", "base"]), a("AIPT", &["baseheap", "heap"]),
                a("VarType", &["to", "t"]), a("HAT", &["baseheap", "bht"]), a("CT", &["bht", "bct"]), a("Super", &["t", "bct"])]),
        ],
    };
    let database: Database = program.inputs.iter().map(|(name, arity)| (*name, Rows::from([vec![0; *arity]]))).collect();
    let evidence = profiled(&program, &database);
    let input = planned(&program, &evidence);
    let planner = variables::Planner::new(&input, &evidence).unwrap();
    let mut keys = BTreeMap::new();
    for (hole, declared) in input.holes.iter().enumerate() {
        let Origin::Rule { seed: false, source_rule, original_delta: Some(delta), .. } = &declared.origin else { continue };
        keys.insert((*source_rule, *delta), planner.factor_key(hole).unwrap());
    }
    let key = |names: &[&str]| Some(names.iter().map(|name| name.to_string()).collect::<Vec<_>>());
    assert_eq!(keys, BTreeMap::from([
        ((1, 1), key(&["from"])),                 // VPT_Assign@1
        ((2, 2), key(&["from"])),                 // VPT_AssignLocal@2
        ((3, 2), key(&["from"])),                 // IFPT_Store@2
        ((3, 3), key(&["base"])),                 // IFPT_Store@3
        ((4, 2), None),                           // VPT_LoadField@2: base and baseheap are read again
        ((4, 3), key(&["baseheap", "sig"])),      // VPT_LoadField@3
        ((5, 2), None),                           // AIPT_Store@2: baseheap's type is checked
        ((5, 3), None),                           // AIPT_Store@3: heap's type is checked
        ((6, 2), None),                           // VPT_LoadArray@2
        ((6, 3), key(&["baseheap"])),             // VPT_LoadArray@3
    ]));
}
