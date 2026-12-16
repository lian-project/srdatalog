//! THEORY-PARTITION through the planner: degree sequences in the evidence,
//! partition costs on the target, and the cuts a steady variant is decided
//! with. The statistics are exact counts over the reference run.
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

use cq_cost_model::variables;
use cq_cost::export;
use cq_cost_model::record::{self, Configuration, Origin, PlannerInput, Target};
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, RelationSemantics, ScalarDomain, Source, TargetEvidence, Unit};
use cq_load::{stats::{ColumnSpec, DistinctMode, RelationSpec}, stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA}, stats_source::SourceOptions};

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

// Exercise the GPU host passes without requiring the CUDA runtime. The
// canonical-order optimization is a separate proc macro, not a host pass.
fn device_round(source: &str, program: cq_datalog_configuration::DatalogConfiguration) -> syn::Result<cq_lang_datalog_round::Program> {
    use cq_datalog_configuration::passes;
    let queue = program.resolve_entry(false)?;
    let mut passes = queue.passes.into_iter().skip(1);
    let mut args = || passes.next().unwrap().arguments;
    let strata = passes::stratify(&syn::parse_str(source)?, args())?;
    let strata = passes::specialize(&strata, args())?;
    let inc = passes::incremental(&strata, args())?;
    let storage = cq_datalog_storage::compile_with(&inc, args())?;
    let _canonical = args();
    let device = cq_gpu_datalog_core::storage::compile_with(&storage, args())?;
    let round = cq_datalog_fork::compile_with(&device, args())?;
    cq_gpu_datalog_core::bindings::compile_with(&round, args())
}

fn gpu_input(p: &Program, db: &Database) -> (PlannerInput, DatasetEvidence, String) {
    gpu_input_with(p, db, |s| s.replace("i64", "i32"))
}

fn gpu_input_with(p: &Program, db: &Database, source_text: impl Fn(String) -> String) -> (PlannerInput, DatasetEvidence, String) {
    use cq_datalog_configuration::DatalogConfiguration;
    let mut evidence = profiled(p, db);
    let config = Configuration { target: Target::Gpu, ..config() };
    let mut target = evidence.targets.remove("cpu").unwrap();
    target.configuration_hash = record::sha256(serde_json::to_vec(&config).unwrap());
    evidence.targets.insert("gpu".into(), target);
    let source = source_text(planned_source(p, &evidence));
    let plain = source_text(p.source());
    let seed: DatalogConfiguration = syn::parse_quote!(pipeline {
        incremental = ::cq_datalog::passes::incremental(driver(delta_first););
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
    let round = device_round(&source, seed).unwrap();
    let plans = round.holes.iter().map(|hole| {
        let queue = hole.invocation_pipeline().unwrap();
        let opts = syn::parse2(queue.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
        cq_planning::prefix_valuation(&hole.cq, &opts).unwrap()
    }).collect::<Vec<_>>();
    let input = export::export_datalog(&source, &round, &plans, config).unwrap();
    (input, evidence, plain)
}

#[test]
fn private_diagonal_requires_both_writers_and_preserves_the_rounds_control() {
    use cq_cost::cost::formula::{self, Recursion, Tuning, Variant};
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
    let (input, evidence, plain) = gpu_input_with(&p, &db, |s| {
        s.replace("i64", "u32").replace("output P, C;", "output C;")
    });
    let plan = formula::gpu(&input, &evidence, None).unwrap();
    let replay = device_round(&plain, syn::parse_str(&plan.pipeline).unwrap()).unwrap();
    let cycle = cq_lang_datalog_round::cycle::recognize(&replay, 0).unwrap();
    assert_eq!(plan.scheduling[&cycle.variant].recursion, Some(Recursion::CycleMembers));
    for pin in [None, Some(0), Some(1)] {
        let mut tuning = Tuning { input_hash: Some(input.input_hash.clone()), ..Default::default() };
        match pin {
            None => tuning.sweep = Some(false),
            Some(v) => { tuning.variants.insert(v, Variant { split: Some(true), ..Default::default() }); }
        }
        let fallback = formula::plan_constrained(&input, &evidence, None, Default::default(), &tuning, |env| env.standard()).unwrap();
        assert_eq!(fallback.scheduling[&cycle.variant].recursion, Some(Recursion::Rounds));
        assert_ne!(fallback.pipeline_hash, plan.pipeline_hash);
    }
}

#[test]
fn guarded_step_can_be_pinned_without_changing_its_seed_or_expansion_policy() {
    use cq_cost::cost::formula::{self, Recursion, Tuning};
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
    let (input, evidence, plain) = gpu_input(&p, &db);
    let mut hashes = std::collections::BTreeSet::new();
    for (pin, expected) in [(None, Recursion::Adaptive), (Some(false), Recursion::Rounds), (Some(true), Recursion::Sweep)] {
        let tuning = Tuning { sweep: pin, input_hash: Some(input.input_hash.clone()), ..Default::default() };
        let plan = formula::plan_constrained(&input, &evidence, None, Default::default(), &tuning, |env| env.standard()).unwrap();
        assert_eq!(plan.scheduling[&0].recursion, None);
        assert_eq!(plan.scheduling[&1].recursion, Some(expected));
        assert_eq!(plan.scheduling[&1].pool, formula::Pool::Private);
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
    let cold = formula::gpu(&input, &evidence, None).unwrap();
    assert_eq!(cold.maintenance["R"].ratio, 8);
    assert!(cold.maintenance["R"].cost.is_none());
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
    assert!(warm.maintenance["R"].cost.is_some());
    assert_eq!(warm.maintenance["R"].ratio, 2);
    let recipe: DatalogConfiguration = syn::parse_str(&warm.pipeline).unwrap();
    assert!(device_round(&plain.replace("Rule1", "Other"), recipe.clone()).is_err());
    let replay = device_round(&plain, recipe).unwrap();
    assert_eq!(replay.storage.device.unwrap().relations[p.index("R")].ratio, Some(2));
    for h in &warm.report.holes {
        let Origin::Rule { seed, variant, .. } = h.origin else { continue };
        assert_eq!(warm.scheduling[&variant].reserve_previous, !seed);
        let path = &replay.holes[h.hole].pipeline.passes;
        assert_eq!(path.iter().any(|pass| pass.path.segments.last().unwrap().ident == "output"), !seed);
    }
    let extra = formula::plan_with(&input, &evidence, None, Default::default(), |env| {
        let mut a = env.standard()?;
        a.branch(0).physical.push(syn::parse_quote!(::stacked_ir::enter));
        a.branch(0).physical.push(syn::parse_quote!(::stacked_ir::leave));
        Ok(a)
    }).unwrap();
    let replay = device_round(&plain, syn::parse_str(&extra.pipeline).unwrap()).unwrap();
    let mut owners = replay.holes.iter().map(|hole| hole.binding.unwrap()).collect::<Vec<_>>();
    owners.sort();
    assert_eq!(owners, [5, 7]);
    use formula::{Pool, Tuning, Variant};
    let mut pins = Tuning::default();
    let step = |o: &Origin| matches!(o, Origin::Rule { seed: false, .. });
    pins.restrict(&input, step, Variant { pool: Some(Pool::Frontier(3)), ..Default::default() }).unwrap();
    pins.restrict(&input, step, Variant { split: Some(true), ..Default::default() }).unwrap();
    assert!(pins.restrict(&input, |_| true, Variant { pool: Some(Pool::Shared), ..Default::default() }).is_err());
    assert!(!pins.variants.contains_key(&0));
    pins.ratios.insert("R".into(), 4);
    let tuned = |t: &Tuning| formula::plan_constrained(&input, &evidence, None, Default::default(), t, |env| {
        let mut assembly = env.standard()?;
        assembly.on_rules(env, step, |_, route| {
            route.physical.push(syn::parse_quote!(::stacked_ir::enter));
            route.physical.push(syn::parse_quote!(::stacked_ir::leave));
        })?;
        Ok(assembly)
    });
    let chosen = tuned(&pins).unwrap();
    assert_eq!(chosen.scheduling[&1].pool, Pool::Frontier(3));
    assert!(chosen.scheduling[&1].split && chosen.scheduling[&1].spread);
    let replay = device_round(&plain, syn::parse_str(&chosen.pipeline).unwrap()).unwrap();
    assert_eq!(replay.storage.device.unwrap().relations[p.index("R")].ratio, Some(4));
    assert_eq!(replay.holes[1].binding, Some(7));
    pins.variants.get_mut(&1).unwrap().spread = Some(false);
    assert!(tuned(&pins).is_err());
    pins.variants.get_mut(&1).unwrap().spread = None;
    pins.variants.get_mut(&1).unwrap().pool = Some(Pool::Frontier(1));
    assert!(tuned(&pins).is_err());
    pins.variants.clear();
    pins.ratios.insert("E".into(), 8);
    assert!(tuned(&pins).is_err());
    let measured = with_statistics(&input, evidence, &history);
    let selected = formula::gpu(&input, &measured, None).unwrap();
    device_round(&plain, syn::parse_str(&selected.pipeline).unwrap()).unwrap();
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

#[test]
fn a_hub_below_the_delta_is_cut() {
    // Key 0 reaches 50 `m`s of 200 `c`s each: 10,000 rows under each of its
    // six roots, against 2 under every other root. Delta first, then a
    // phase per level divides it.
    let decided = steady(&inputs(|b| if b == 0 { ((100..150).collect(), 200) } else { (vec![200 + b], 1) }));
    assert_eq!(decided.order.before, 0, "{:?}", decided.order.order);
    let cuts = decided.cuts.expect("a target that divides work and known sequences decide cuts");
    assert!(!cuts.at.is_empty(), "{cuts:?}");
}

#[test]
fn uniform_levels_are_not_cut() {
    let decided = steady(&inputs(|b| (vec![200 + b, 300 + b], 2)));
    assert_eq!(decided.order.before, 0, "{:?}", decided.order.order);
    let cuts = decided.cuts.expect("a target that divides work and known sequences decide cuts");
    assert!(cuts.at.is_empty(), "{cuts:?}");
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
