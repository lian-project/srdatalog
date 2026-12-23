//! Replay the serialized recipe through the real host passes, with no Rayon
//! runtime, instead of inferring the task policy from the report.
use cq_cost::{cost::formula, export, selection::{self, Mode, Pins}};
use cq_schedule_graph::Backend;
use formula::{native::{self, Parallel, PlanSearch}, parallel};
use cq_cost_model::record::{self, Configuration, PlannerInput, Target};
use cq_datalog_configuration::{DatalogConfiguration, passes};
use cq_datalog_partition as partition;
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, Source, Unit};
use cq_load::{
    stats::{ColumnSpec, DistinctMode, RelationSpec},
    stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA},
    stats_source::SourceOptions,
};
use cq_lang_datalog_round as round;
use cq_schedule::symbolic::{Bindings, Search};
use quote::quote;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/fused.rs"]
mod fused;

fn input(phase: Option<u64>) -> (String, PlannerInput, DatasetEvidence) {
    fixture(phase, quote!(relation Out(x:i64);), quote! {
        output Out;
        Small: Out(*x) :- A(x);
        Large: Out(*x) :- B(x);
    }, quote!(layouts(sharded)))
}

fn fixture(
    phase: Option<u64>,
    declarations: proc_macro2::TokenStream,
    rules: proc_macro2::TokenStream,
    layouts: proc_macro2::TokenStream,
) -> (String, PlannerInput, DatasetEvidence) {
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
        #declarations
        #binding
        #rules
    }.to_string();
    let attached = source(quote!(declared_evidence #json {
        A = "A" full [x="x"];
        B = "B" full [x="x"];
    }));
    let strata = cq_datalog_stratify::compile(&syn::parse_str(&attached).unwrap()).unwrap();
    let inc = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&inc).unwrap();
    let storage = partition::compile_storage_with(&storage, layouts).unwrap();
    let round = cq_datalog_fork::compile(&storage).unwrap();
    let program = partition::compile_sharded_with(&round, quote!(threshold = 64)).unwrap();
    (source(quote!()), export_round(&attached, &program.round, config), evidence)
}

fn export_round(source: &str, program: &round::Program, config: Configuration) -> PlannerInput {
    let plans = program.holes.iter().map(|hole| {
        let queue = hole.invocation_pipeline().unwrap();
        let opts = syn::parse2(queue.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
        cq_planning::prefix_valuation(&hole.cq, &opts).unwrap()
    }).collect::<Vec<_>>();
    export::export_datalog(source, program, &plans, config).unwrap()
}

fn replay(source: &str, pipeline: &str) -> partition::ShardedProgram {
    let recipe: DatalogConfiguration = syn::parse_str(pipeline).unwrap();
    let mut queue = recipe.resolve_entry(false).unwrap().passes.into_iter().skip(1);
    let mut next = || queue.next().unwrap();
    let strata = passes::stratify(&syn::parse_str(source).unwrap(), next().arguments).unwrap();
    let strata = passes::specialize(&strata, next().arguments).unwrap();
    let inc = passes::seminaive(&strata, next().arguments).unwrap();
    let mut storage = cq_datalog_storage::compile_with(&inc, next().arguments).unwrap();
    let mut rewrite = next();
    if rewrite.path == syn::parse_quote!(::cq_datalog_hasher::hasher) {
        storage = cq_datalog_optimizations::hasher(&storage, rewrite.arguments).unwrap();
        rewrite = next();
    }
    let storage = partition::compile_storage_with(&storage, rewrite.arguments).unwrap();
    let mut round = cq_datalog_fork::compile_with(&storage, next().arguments).unwrap();
    let mut policy = next();
    if policy.path == syn::parse_quote!(::cq_datalog_schedule::schedule) {
        round = cq_datalog_optimizations::schedule(&round, policy.arguments).unwrap();
        policy = next();
    }
    let scheduled = partition::compile_scan_policy_with(&round, policy.arguments).unwrap();
    partition::compile_sharded_with(&scheduled, next().arguments).unwrap()
}

#[test]
fn mixed_storage_survives_export_order_planning_and_receipt_replay() {
    let args = include_str!("../../../../doc/pipeline.md")
        .split_once("### Per-relation parallel storage").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0;
    let (plain, input, evidence) = fixture(None, quote! {
        relation Reach(x:i64);
        relation Answer(x:i64);
    }, quote! {
        output Reach, Answer;
        Small: Reach(*x) :- A(x);
        Large: Answer(*x) :- B(x);
    }, args.parse().unwrap());
    // Changing the scan's physical binding to a fresh chunk name does
    // not change which input occurrence the valuation reads.
    let pinned = formula::schedule::Library::standard().unwrap().compile(&input, "original(valuation);").unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    let (chosen, receipt) = selection::plan(
        &input, &evidence, None, Default::default(), "", Pins::default(), Mode::Search { limit: 1 },
    ).unwrap();
    assert_eq!(pinned.pipeline, chosen.pipeline);
    let lost_partition = formula::plan_with(&input, &evidence, None, Default::default(), |env| {
        let mut code = env.standard()?;
        code.assembly.program_mut().round.as_mut().unwrap().pop();
        Ok(code)
    }).err().unwrap();
    assert!(lost_partition.0.contains("differs from the selected policy"));
    let (restored, _) = selection::plan_exports(
        Target::CpuPar, Search::pure(input), &evidence, None, Default::default(), "",
        Pins::default(), Mode::Replay(receipt),
    ).unwrap();
    assert_eq!(chosen.pipeline, restored.pipeline);
    let report = &serde_json::to_value(&restored).unwrap()["parallel"];
    assert_eq!(report["layouts"], "mixed");
    assert_eq!(report["keyed"], false);
    let actual = replay(&plain, &restored.pipeline);
    let storage = &actual.round.storage;
    for (i, expected) in [(2, partition::RUN_LAYOUT), (3, partition::SHARDED_LAYOUT)] {
        let canonical = storage.providers[i].canonical_layout();
        assert_eq!(storage.layouts[canonical].provider.token, expected);
    }
}

#[test]
fn joint_parallel_preserves_keyed_waves_timing_and_scan_advice() {
    let (plain, input, evidence) = input(None);
    let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { unreachable!() };
    let original: round::Program = syn::parse_str(round).unwrap();
    let native = cq_datalog_storage::compile(&original.storage.seminaive).unwrap();
    let keyed = cq_datalog_optimizations::hasher(&native, quote!(keyed)).unwrap();
    let storage = partition::compile_storage_with(&keyed, quote!(layouts(sharded))).unwrap();
    for (timing, progress, threshold, grain) in [
        (quote!(phases), quote!(synchronous), 64usize, 64usize),
        (quote!(none), quote!(asynchronous), 0, 2),
    ] {
        let fork = cq_datalog_fork::compile_with(&storage, quote!(timing = #timing;)).unwrap();
        let waves = cq_datalog_optimizations::schedule(&fork, quote!(#progress, per_hole, grain(11))).unwrap();
        let scans = partition::compile_scan_policy_with(&waves, quote!([
            { variant { 1 } grain { 7 } inline_below { 9 } }
        ])).unwrap();
        let tasks = partition::compile_sharded_with(&scans, quote!(threshold = #threshold, grain = #grain)).unwrap();
        formula::check_certificate(&tasks).unwrap();
        let graph = export_round(&input.source, &tasks.round, input.configuration.clone());
        let (direct, _) = selection::plan(
            &graph, &evidence, None, Default::default(), "", Pins::default(), Mode::Search { limit: 1 },
        ).unwrap();
        let (plan, _) = selection::plan_exports(
            Target::CpuPar, Search::pure(graph), &evidence, None, Default::default(), "",
            Pins::default(), Mode::Search { limit: 1 },
        ).unwrap();
        assert_eq!(plan.pipeline, direct.pipeline);
        let actual = replay(&plain, &plan.pipeline);
        formula::check_certificate(&actual).unwrap();
        assert_eq!(actual.round.policy, tasks.round.policy);
        assert_eq!(actual.round.schedule.progress, tasks.round.schedule.progress);
        let schedule = &actual.round.schedule.strata[0];
        assert_eq!(schedule.waves, tasks.round.schedule.strata[0].waves);
        assert_eq!((schedule.policy[0].grain, schedule.policy[0].inline_below), (Some(11), Some(threshold)));
        assert_eq!((schedule.policy[1].grain, schedule.policy[1].inline_below), (Some(7), Some(9)));
        let layout = actual.round.storage.providers[2].canonical_layout();
        assert_eq!(actual.round.storage.layouts[layout].hasher, round::storage::Hasher::Keyed);
    }
}

#[test]
fn shard_projection() {
    use std::fmt::Write;

    // Two join directions give both ownership domains nontrivial permutations.
    let strata = cq_datalog_stratify::compile(&syn::parse_quote! {
        struct Closure;
        relation Edge(x:i32,y:i32) = (edges);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(*x,*y) :- Edge(x,y);
        Reach(*x,*z) :- Reach(x,y), Reach(y,z);
        Reach(*x,*z) :- Reach(y,z), Reach(x,y);
    }).unwrap();
    let inc = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = partition::compile_storage(&cq_datalog_storage::compile(&inc).unwrap()).unwrap();
    let fork = cq_datalog_fork::compile(&storage).unwrap();
    let mut fixture = String::from(
        "From Stdlib Require Import List.\nFrom Calculus Require Import ShardProjection.\nImport ListNotations.\n",
    );
    fn entries(rows: impl Iterator<Item = (usize, usize)>) -> String {
        rows.map(|(i, n)| format!("({i},{n})")).collect::<Vec<_>>().join(";")
    }
    for (progress, threshold, grain) in [
        (quote!(synchronous), 64usize, 64usize),
        (quote!(asynchronous), 0, 2),
    ] {
        let source = cq_datalog_optimizations::schedule(&fork, quote!(#progress, per_hole)).unwrap();
        let stock = partition::compile_sharded_with(&source, quote!(threshold = #threshold, grain = #grain)).unwrap();
        let mut compare = |program: &partition::ShardedProgram, expected| {
            // Separate failures of the structural checker from loss on projection.
            partition::check_sharded(&source, program).unwrap();
            let accepted = formula::check_certificate(program).is_ok();
            assert_eq!(accepted, expected);
            let c = &program.certificate;
            writeln!(fixture,
                "Goal recoverable {} (Tasks {} {} {} [{}] [{}] [{}]) = {}. Proof. reflexivity. Qed.",
                program.round.schedule.progress == round::schedule::ASYNCHRONOUS,
                c.threshold, c.grain, c.self_dedup.is_some(),
                entries(c.chunks.iter().map(|b| (b.variant, b.per_worker))),
                entries(c.layouts.iter().map(|l| (l.index, l.owner))),
                entries(c.delta_layouts.iter().map(|l| (l.index, l.owner))),
                accepted,
            ).unwrap();
        };
        compare(&stock, true);
        let mut changed = stock.clone();
        changed.certificate.threshold += 1;
        compare(&changed, false);
        changed.certificate.threshold = threshold;
        changed.certificate.grain += 1;
        compare(&changed, false);
        for budget in [4usize, 1, 8] {
            let explicit = partition::compile_sharded_with(&source, quote!(
                threshold = #threshold, grain = #grain,
                chunks = [{variant {0} per_worker {#budget}}]
            )).unwrap();
            compare(&explicit, budget == 4);
        }
        for delta in [false, true] {
            let mut changed = stock.clone();
            let c = &mut changed.certificate;
            let owners = if delta { &mut c.delta_layouts } else { &mut c.layouts };
            assert!(owners.len() > 1);
            let n = owners.len();
            for l in owners {
                l.owner = (l.index + 1) % n;
            }
            compare(&changed, false);
        }
        let mut changed = stock;
        changed.certificate.layouts.reverse();
        changed.certificate.delta_layouts.reverse();
        compare(&changed, true);
        changed.certificate.self_dedup = None;
        for scan in &mut changed.round.execution {
            scan.self_dedup = None;
        }
        compare(&changed, false);
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_SHARD_PROJECTION") {
        std::fs::write(path, fixture).unwrap();
    }
}
#[test]
fn joint_parallel_rejects_unrecordable_partition_choices() {
    let (_, input, evidence) = input(None);
    let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { unreachable!() };
    let original: round::Program = syn::parse_str(round).unwrap();
    let fork = cq_datalog_fork::compile(&original.storage).unwrap();
    for args in [
        quote!(threshold = 17),
        quote!(threshold = 64, grain = 5),
        quote!(threshold = 64, chunks = [{variant {0} per_worker {3}}]),
    ] {
        let tasks = partition::compile_sharded_with(&fork, args).unwrap();
        assert!(formula::check_certificate(&tasks).is_err());
    }

    // A valid direct-vector task realization is not the stock per-task dedup.
    // Re-export it so rejection cannot be due to a stale compiler record hash.
    let mut tasks = partition::compile_sharded_with(&fork, quote!(threshold = 64)).unwrap();
    tasks.certificate.self_dedup = None;
    for scan in &mut tasks.round.execution {
        scan.self_dedup = None;
    }
    partition::check_sharded(&fork, &tasks).unwrap();
    assert!(formula::check_certificate(&tasks).is_err());
    let graph = export_round(&input.source, &tasks.round, input.configuration);
    let rejection = selection::plan_exports(
        Target::CpuPar, Search::pure(graph), &evidence, None, Default::default(), "",
        Pins::default(), Mode::Search { limit: 1 },
    ).err().unwrap();
    assert!(rejection.to_string().contains("incumbent"), "{rejection}");
}

#[test]
fn application_printers_replay_a_shared_policy_and_one_rule_override() {
    use formula::native::printer::{self, Printer};
    use formula::schedule::{Library, Statement, packages};

    let (_, input, evidence) = input(None);
    let library = Library::standard().unwrap();
    let planned = library.compile(&input, "require chunks_per_worker == 3; rule(Small) { require grain_size == 8; }")
        .unwrap().plan(&input, &evidence, None, Default::default()).unwrap();

    // This application retains its own choice of which scans to tile.
    let tiled = [0];
    let chunks = 3;
    let mut printer = Printer::default();
    printer::core(&mut printer);
    printer.global(|_, _, out| {
        out.push(format_args!("site::chunks({chunks})"));
        Ok(())
    });
    printer.rule(|rule, out| {
        if tiled.contains(&rule.variant) {
            let scan = &rule.plan.stock()?.parallel.as_ref().unwrap().variants[&rule.variant];
            out.push(format_args!("site::tile({})", scan.grain_size));
        }
        Ok(())
    });
    let saved = printer.render(&input, &planned).unwrap();
    assert_eq!(saved, "site::chunks(3);\n\nrule(Small) {\n    site::tile(8);\n}\n");

    let mut site = Library::default();
    site.define("chunks", |_, args| {
        Ok(Statement::constrain::<packages::ChunksPerWorker>(
            syn::parse2::<syn::LitInt>(args)?.base10_parse()?,
        ))
    }).unwrap();
    site.define("tile", |_, args| {
        Ok(Statement::constrain::<packages::GrainSize>(
            syn::parse2::<syn::LitInt>(args)?.base10_parse()?,
        ))
    }).unwrap();
    let mut reader = packages::core().unwrap();
    reader.install("site", site).unwrap();
    let restored = reader.compile(&input, &saved).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(restored.pipeline, planned.pipeline);
}

#[test]
fn offered_chunking_beats_stock_and_supplies_unpinned_scan_fields() {
    use formula::{ParallelScan, ScanSettings, schedule::Library};

    let (plain, input, evidence) = input(Some(1));
    let original = formula::plan(&input, &evidence, None, Default::default()).unwrap();
    let stock = original.stock().unwrap().parallel.as_ref().unwrap();
    let mut library = Library::standard().unwrap();
    let mut package = Library::default();
    package.offer::<ParallelScan>(|_, &variant| {
        // For 256 rows on four workers, eight chunks per worker halve
        // the narrowest stock span. Inline loses on both scans.
        let inline = ScanSettings { grain_size: 512, chunks_per_worker: 1, sequential_threshold: 0 };
        if variant != 1 {
            return Ok(vec![inline]);
        }
        let fine = ScanSettings { grain_size: 8, chunks_per_worker: 8, sequential_threshold: 3 };
        Ok(vec![inline, fine, ScanSettings { sequential_threshold: 4, ..fine }])
    });
    library.install("application", package).unwrap();
    let plan = |pins| library.compile(&input, pins).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    let selected = plan("");
    let scans = &selected.stock().unwrap().parallel.as_ref().unwrap().variants;
    assert_eq!(scans[&0].cost, stock.variants[&0].cost);
    let large = &scans[&1];
    assert!(!large.manual);
    assert_eq!(large.incumbent_cost, stock.variants[&1].incumbent_cost);
    assert!(large.cost.unwrap() < stock.variants[&1].cost.unwrap());
    let program = replay(&plain, &selected.pipeline);
    let policy = &program.round.schedule.strata[0].policy[1];
    assert_eq!((policy.grain, policy.inline_below), (Some(8), Some(3)));
    assert_eq!(program.certificate.chunks[1].per_worker, 8);

    let manual = include_str!("../../../../doc/pipeline.md")
        .split_once("### Competing inside a compiler decision").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0;
    let pinned = plan(manual);
    let large = &pinned.stock().unwrap().parallel.as_ref().unwrap().variants[&1];
    assert!(large.manual);
    assert_eq!(large.cost, None);
    assert_eq!(large.incumbent_cost, stock.variants[&1].incumbent_cost);
    assert_eq!((large.grain_size, large.sequential_threshold), (8, 3));
    assert_eq!(replay(&plain, &pinned.pipeline).certificate.chunks[1].per_worker, 1);
}

fn scan_planner(site: impl Fn(usize) -> Option<String> + 'static) -> PlanSearch<'static, Parallel> {
    let operations = native::parallel_operations().unwrap();
    PlanSearch::<Parallel>::new(&operations, Parallel::GRAPH).unwrap()
        .with_plans(move |env| parallel::plans(env, &site))
}

#[test]
fn joint_scan_search_can_prefer_a_locally_losing_offer_and_replay_the_checked_packet() {
    use formula::{ParallelScan, ScanSettings, schedule::Library};

    let (plain, input, evidence) = input(Some(1));
    let original = formula::plan(&input, &evidence, None, Default::default()).unwrap();
    let stock = original.stock().unwrap().parallel.as_ref().unwrap();
    let mut rules = Library::standard().unwrap();
    rules.offer::<ParallelScan>(|_, _| {
        // Both run inline, more expensive than the stock winner. They are
        // distinct on Large but collapse after projecting Small's budget.
        let inline = ScanSettings { grain_size: 512, chunks_per_worker: 7, sequential_threshold: 19 };
        Ok(vec![inline, ScanSettings { chunks_per_worker: 8, ..inline }])
    });
    let planner = scan_planner(|id| Some(format!("scan_{id}")));
    let search = |export| planner.search(
        Search::pure(export), &evidence, None, Default::default(), &rules,
        rules.strategy("rule(Small) { require chunks_per_worker == 3; }").unwrap(),
    );
    let mut matching = 0;
    let (receipt, selected) = search(input.clone()).select(&Bindings::new(), |candidate| {
        let scans = &candidate.plan().variants;
        let (small, large) = (&scans[&0], &scans[&1]);
        let price = (small.grain_size.abs_diff(large.grain_size), large.chunks_per_worker.abs_diff(8));
        if price == (0, 0) { matching += 1; }
        Ok(price)
    }).unwrap();
    assert_eq!(matching, 1);
    assert_eq!(receipt, Bindings::from([
        ("scan_0".into(), "grain_512_chunks_3_inline_below_19".into()),
        ("scan_1".into(), "grain_512_chunks_8_inline_below_19".into()),
    ]));
    let scans = &selected.plan().variants;
    let (small, large) = (&scans[&0], &scans[&1]);
    assert!(small.manual && small.cost.is_none());
    assert_eq!(small.incumbent_cost, stock.variants[&0].incumbent_cost);
    assert_eq!(small.driver_rows_per_call, Some(32));
    assert_eq!(large.driver_rows_per_call, Some(256));
    assert!(!large.manual && large.cost.unwrap() > stock.variants[&1].cost.unwrap());
    let program = selected.emit_macro().unwrap();
    let pipeline = search(input).replay(&receipt).unwrap().emit_macro().unwrap().pipeline;
    assert_eq!(program.pipeline, pipeline);
    let actual = replay(&plain, &pipeline);
    for (variant, chunks) in [(0, 3), (1, 8)] {
        assert_eq!(actual.certificate.chunks[variant].per_worker, chunks);
        let policy = &actual.round.schedule.strata[0].policy[variant];
        assert_eq!((policy.grain, policy.inline_below), (Some(512), Some(19)));
    }
}

#[test]
fn unpriced_offers_are_searchable_only_on_exposed_unpinned_scans() {
    use formula::{ParallelScan, ScanSettings, schedule::Library};

    let (_, input, evidence) = input(None);
    let mut rules = Library::standard().unwrap();
    rules.offer::<ParallelScan>(|_, _| Ok(vec![
        ScanSettings { grain_size: 17, chunks_per_worker: 3, sequential_threshold: 8 },
    ]));
    let planner = scan_planner(|id| (id == 1).then(|| "large".into()));
    let search = |manual| planner.search(
        Search::pure(input.clone()), &evidence, None, Default::default(), &rules,
        rules.strategy(manual).unwrap(),
    );
    let (receipt, selected) = search("").select(&Bindings::new(), |candidate| {
        Ok(candidate.plan().variants[&1].grain_size)
    }).unwrap();
    assert_eq!(receipt, Bindings::from([("large".into(), "grain_17_chunks_3_inline_below_8".into())]));
    let scans = &selected.plan().variants;
    assert_eq!(scans[&0].grain_size, 64);
    assert_eq!(scans[&1].cost, None);
    let pinned = "rule(Large) { require grain_size == 11; require chunks_per_worker == 2; require sequential_threshold == 0; }";
    let fixed = search(pinned).replay(&Bindings::new()).unwrap();
    let scan = &fixed.plan().variants[&1];
    assert_eq!((scan.grain_size, scan.chunks_per_worker, scan.sequential_threshold), (11, 2, 0));
    assert!(search(pinned).replay(&receipt).is_err());
}

#[test]
fn invalid_offers_are_rejected_even_without_a_price_or_with_a_pin() {
    use formula::{ParallelScan, ScanSettings, schedule::Library};

    let (_, input, evidence) = input(None);
    let planner = scan_planner(|id| Some(format!("scan_{id}")));
    for (grain_size, chunks_per_worker) in [(0, 1), (1, 0), (1, partition::MAX_CHUNKS_PER_WORKER + 1)] {
        let mut library = Library::standard().unwrap();
        library.offer::<ParallelScan>(move |_, _| {
            Ok(vec![ScanSettings { grain_size, chunks_per_worker, sequential_threshold: 0 }])
        });
        let pins = "require chunks_per_worker == 2; require grain_size == 11;";
        let schedule = library.compile(&input, pins).unwrap();
        assert!(schedule.plan(&input, &evidence, None, Default::default()).is_err());
        let search = planner.search(
            Search::pure(input.clone()), &evidence, None, Default::default(), &library,
            library.strategy(pins).unwrap(),
        );
        let err = search.select(&Bindings::new(), |_| Ok(())).err().unwrap();
        let diagnostic = if grain_size == 0 { "positive scan grain" } else { "invalid chunk budget" };
        assert!(err.to_string().contains(diagnostic), "{err}");
    }
}

#[test]
fn scan_choice_tracks_target_cost_and_one_manual_pin_survives_replay() {
    use formula::native::ParallelProgram;
    let replacement = fused::compiler::<Parallel>(|plan| ParallelProgram {
        budgets: plan.variants.iter().map(|(&variant, scan)| partition::ChunkBudget {
            variant, per_worker: scan.chunks_per_worker,
        }).collect(),
    }).unwrap();
    for phase in [None, Some(1), Some(1000)] {
        let (plain, input, evidence) = input(phase);
        let plan = formula::plan(&input, &evidence, None, Default::default()).unwrap();
        let parallel = plan.stock().unwrap().parallel.as_ref().unwrap();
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
            use formula::schedule::packages::{ChunksPerWorker, GrainSize};
            let fields = pins.variants.entry(id).or_default();
            if let Some(n) = grain_size { fields.insert::<GrainSize>(n)?; }
            if let Some(n) = chunks_per_worker { fields.insert::<ChunksPerWorker>(n)?; }
            formula::plan_constrained(&input, &evidence, None, Default::default(), &pins, |env| env.standard())
        };
        assert!(tune(2, Some(8), None).is_err());
        assert!(tune(0, Some(0), None).is_err());
        assert!(tune(2, None, Some(2)).is_err());
        assert!(tune(0, None, Some(0)).is_err());
        let tuned = tune(0, Some(8), Some(3)).unwrap();
        let lib = formula::schedule::Library::standard().unwrap();
        let policy = lib.compile(&input, "rule(Small) { require grain_size == 8; require chunks_per_worker == 3; }").unwrap();
        let scheduled = policy.plan(&input, &evidence, None, Default::default()).unwrap();
        let fused = policy.plan_with(&input, &evidence, None, Default::default(),
            |env| replacement.compose(env)).unwrap();
        assert_eq!(fused.pipeline, scheduled.pipeline);
        assert_eq!(scheduled.pipeline, tuned.pipeline);
        assert_eq!(scheduled.pipeline_hash, tuned.pipeline_hash);
        let mut custom = formula::schedule::Library::standard().unwrap();
        custom.constant("workers", 3usize).unwrap();
        custom.constructor("twice", |(n,): (usize,)| Ok(n * 2)).unwrap();
        custom.constant("four", 4usize).unwrap();
        let expr = "rule(Small) { require grain_size == twice(four); require chunks_per_worker == workers; }";
        let composed = custom.compile(&input, expr).unwrap()
            .plan(&input, &evidence, None, Default::default()).unwrap();
        assert_eq!(composed.pipeline, tuned.pipeline);
        assert!(lib.compile(&input, "rule(Small) { require chunks_per_worker == 2; require chunks_per_worker == 3; }").is_err());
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
        assert!(tuned.stock().unwrap().parallel.as_ref().unwrap().variants[&0].manual);
    }
}
