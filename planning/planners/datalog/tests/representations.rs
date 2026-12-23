use cq_cost::{
    export,
    selection::{MacroPlanner, Mode, Pins},
};
use cq_cost_model::{
    bounds,
    record::{self, Configuration, Target},
};
use cq_datalog_schedules::{library, views};
use cq_datalog_stratify::fold_projection::maintenance::Request;
use cq_evidence::{
    self as ev, Claim, Fact, Provenance, Rational, RelationSemantics, ScalarDomain, Source,
    TargetEvidence, Unit,
};
use cq_lang_datalog_round::seminaive::source::Program;
use cq_load::{
    stats::{ColumnSpec, DistinctMode, RelationSpec},
    stats_manifest::{DatasetRequest, REQUEST_SCHEMA, RelationInput},
    stats_source::SourceOptions,
};
use cq_schedule::symbolic::Bindings;
use cq_syntax::declared_evidence::DeclaredEvidence;
use quote::ToTokens;

fn paths() -> Program {
    syn::parse_quote! {
        struct Paths;
        relation Edge(x:i64,y:i64) = (edges);
        relation Reach(x:i64,y:i64);
        output Reach;
        Reach(x,y) :- Edge(x,y);
        Reach(x,z) :- Reach(x,y), Edge(y,z);
    }
}

fn pins(key: &str, round: &str) -> Bindings {
    Bindings::from([
        ("paths.state".into(), key.into()),
        ("paths.round".into(), round.into()),
    ])
}

#[test]
fn recursive_catalogue_matches_the_documented_graph() {
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Searching maintained representations")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let lib = library().unwrap();
    let search = |text: &str| {
        lib.search::<_, Program, _>((), text, || Ok(paths().into_token_stream()))
            .unwrap()
    };
    let mut visited = Vec::new();
    let (best, winner) = search(graph)
        .select(&Bindings::new(), |program| {
            let widths = program
                .declarations
                .iter()
                .filter(|r| r.name.to_string().starts_with("Old"))
                .map(|r| r.columns.len())
                .collect::<Vec<_>>();
            let factored = program.declarations.iter().any(|r| r.name == "Temp0");
            visited.push((widths.clone(), factored));
            Ok(widths.iter().sum::<usize>())
        })
        .unwrap();
    assert_eq!(
        visited,
        [
            (vec![2, 1, 2], false),
            (vec![2, 1, 2], true),
            (vec![1, 2], false),
            (vec![2, 2], false),
            (vec![2, 2], true),
        ]
    );
    assert_eq!(best, pins("011", "direct"));
    assert_eq!(search(graph).replay(&best).unwrap(), winner);
    assert!(search(graph).replay(&pins("011", "factored")).is_err());
    assert!(search(graph).replay(&pins("110", "direct")).is_err());
    assert!(search(graph).replay(&pins("11", "direct")).is_err());
    assert!(
        search(&graph.replace("paths, 3", "paths, 2"))
            .select(&Bindings::new(), |_| Ok(0))
            .unwrap_err()
            .to_string()
            .contains("exceeds 2")
    );
    assert!(
        search(&graph.replace("100000", "0"))
            .select(&Bindings::new(), |_| Ok(0))
            .unwrap_err()
            .to_string()
            .contains("work limit")
    );

    // Read the typed witness for every implementation, including its original
    // positions, independently of the dense program's declaration widths.
    let request: Request = syn::parse_str(
        graph
            .split_once("paths, 3, ")
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0,
    )
    .unwrap();
    let mut offers = Vec::new();
    views::representations("paths", 3, request.representations(paths()).unwrap())
        .select(&Bindings::new(), |plan| {
            let temp = plan.program.declarations.iter().any(|r| r.name == "Temp0");
            offers.push(format!(
                "({},{temp})",
                format!("{:?}", plan.retained()).replace(',', ";")
            ));
            Ok(())
        })
        .unwrap();
    assert_eq!(offers.len(), visited.len());
    if let Some(file) = std::env::var_os("CQ_ROCQ_REPRESENTATIONS") {
        let offers = offers.join(";");
        std::fs::write(file, format!(r#"From Stdlib Require Import List PeanoNat.
From Calculus Require Import ProjectionRules CanonicalViews RecursiveViews FactoredRound RepresentationSearch.
From Calculus Require GroupMemo.
Import ListNotations.
Definition edges := rule [atom 0 [0;1]] [0;1].
Definition paths := rule [atom 1 [0;1]] [0;1].
Definition dest := rule [atom 1 [0;1]] [1].
Definition prog : program := fun i => match i with
 | 1 => [edges; rule [atom 1 [0;1];atom 0 [1;2]] [0;2]] | _ => [] end.
Definition stored := [paths;dest;edges].
Definition batch := [paths;edges].
Definition run := GroupMemo.explore (list_eq_dec Nat.eq_dec)
  (children prog batch stored [dest]) (starts prog batch stored [dest]).
Definition implementations k := (k,false) ::
  (if accepts prog (views stored k) batch then [(k,true)] else []).
Example agreement : option_map (fun ks => flat_map implementations (rev ks)) (run 3) = Some [{offers}].
Proof. vm_compute. reflexivity. Qed.
Example cutoff : run 2 = None.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions agreement.
Print Assumptions cutoff.
"#)).unwrap();
    }
}

#[test]
fn inferred_state_matches_explicit_projection_and_replays() {
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Inferring stored columns")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let explicit = graph.replace(
        "incoming {",
        "stored { E(x,y) :- Edge(x,y); D(y) :- Reach(_,y); } incoming {",
    );
    let lib = library().unwrap();
    let run = |text: &str| {
        lib.search::<_, Program, _>((), text, || Ok(paths().into_token_stream()))
            .unwrap()
    };
    let (receipt, program) = run(graph).select(&Bindings::new(), |_| Ok(())).unwrap();
    assert_eq!(receipt, pins("11", "direct"));
    assert_eq!(program, run(graph).replay(&receipt).unwrap());
    assert_eq!(program, run(&explicit).replay(&receipt).unwrap());
    let empty = graph.replace("incoming {", "stored {} incoming {");
    assert!(run(&empty).select(&Bindings::new(), |_| Ok(())).is_err());
    let request: Request = syn::parse_quote! {
        100000, incoming {} temporary {} query { Q(y) :- Reach(_,y); }
    };
    let domain = request.representations(paths()).unwrap();
    assert_eq!(domain.projection(0), Some((0, &[0, 1][..])));
    assert_eq!(domain.projection(1), Some((1, &[1][..])));
    assert_eq!(domain.projection(2), None);
}

#[test]
fn duplicate_views_keep_positional_identity_after_elimination() {
    let request: Request = syn::parse_quote! {
        100000, stored { D(y) :- Reach(_,y); S(x) :- Reach(x,_); E(x,y) :- Edge(x,y); D2(y) :- Reach(_,y); }
        incoming { E(x,y) :- Edge(x,y); D(y) :- Reach(_,y); }
        temporary {} query { Q(y) :- Reach(_,y); }
    };
    let search = || views::representations("paths", 3, request.representations(paths()).unwrap());
    let mut keys = Vec::new();
    search()
        .select(&Bindings::new(), |plan| {
            keys.push(plan.retained().to_vec());
            Ok(())
        })
        .unwrap();
    assert_eq!(keys, [vec![0, 2, 3], vec![2, 3], vec![0, 2]]);
    assert!(search().replay(&pins("1111", "direct")).is_err());
    for key in ["1011", "0011", "1010"] {
        let plan = search().replay(&pins(key, "direct")).unwrap();
        assert_eq!(
            plan.retained(),
            key.match_indices('1').map(|(i, _)| i).collect::<Vec<_>>()
        );
    }
    let impossible: Request = syn::parse_quote! {
        100000, stored { D(y) :- Reach(_,y); } incoming { D(y) :- Reach(_,y); }
        temporary {} query { Q(y) :- Reach(_,y); }
    };
    assert!(
        views::representations("paths", 0, impossible.representations(paths()).unwrap())
            .select_where(&Bindings::new(), |_| Ok(true), |_| Ok(()))
            .unwrap()
            .is_none()
    );
}

fn config() -> Configuration {
    Configuration {
        compiler_hash: record::sha256("maintenance test"),
        target: Target::Cpu,
        invocation: "maintenance".into(),
    }
}

// One snapshot, its actual projection and an insertion. Keep all candidates
// on the same dataset and the same declared row-work scale.
fn evidence(closure: bool) -> DeclaredEvidence {
    let root =
        std::env::temp_dir().join(format!("cq-maintenance-{}-{closure}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    std::fs::write(
        root.join("Edges.csv"),
        (0..20).map(|x| format!("{x},0\n")).collect::<String>(),
    )
    .unwrap();
    std::fs::write(root.join("Dest.csv"), "0\n").unwrap();
    std::fs::write(root.join("Added.csv"), "20,1\n").unwrap();
    let mut next = std::fs::read_to_string(root.join("Edges.csv")).unwrap();
    next.push_str("20,1\n");
    if closure {
        // The new edge 20->1 composes with 1->0. No other destination
        // is reachable from 0, and the old snapshot is already closed.
        next.push_str("20,0\n");
    }
    std::fs::write(root.join("NextEdges.csv"), next).unwrap();
    std::fs::write(root.join("NextDest.csv"), "0\n1\n").unwrap();
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(),
        name: "maintenance".into(),
        date: "2026-12-20".into(),
        formulation: "cost-test".into(),
        hash_mode: ev::HASH_MODE.into(),
        distinct: DistinctMode::Exact,
        metadata: Vec::new(),
        relations: [
            ("Edges", 2),
            ("Dest", 1),
            ("Added", 2),
            ("NextEdges", 2),
            ("NextDest", 1),
        ]
        .into_iter()
        .map(|(name, arity)| RelationInput {
            relation: RelationSpec {
                name: name.into(),
                semantics: RelationSemantics::Set,
                columns: (0..arity)
                    .map(|i| ColumnSpec {
                        name: format!("c{i}"),
                        domain: ScalarDomain::SignedInteger,
                    })
                    .collect(),
                key_sets: Vec::new(),
            },
            path: format!("{name}.csv"),
            options: SourceOptions::default(),
            missing_as_empty: false,
        })
        .collect(),
    };
    let mut document = request.collect(&root).unwrap();
    std::fs::remove_dir_all(&root).unwrap();
    for name in ["NextEdges", "NextDest"] {
        document.relations.get_mut(name).unwrap().scope = ev::RelationScope::Frozen;
    }
    let unit = |id: &str| Fact {
        id: id.into(),
        source: Source::Declared,
        claim: Claim::Equal,
        value: Some(Rational {
            numerator: "1".into(),
            denominator: "1".into(),
        }),
        lower: None,
        upper: None,
        dataset_hash: document.dataset.hash.clone(),
        unit: Unit::DeclaredRowWork,
        provenance: Provenance {
            producer: "test".into(),
            method: "normalized row work".into(),
            locator: "representations.rs".into(),
            run: None,
            artifact_hash: None,
        },
    };
    document.targets.insert(
        "cpu".into(),
        TargetEvidence {
            unit: Unit::DeclaredRowWork,
            configuration_hash: record::sha256(serde_json::to_vec(&config()).unwrap()),
            build_per_row_h: unit("cpu.h"),
            merge_per_row_m: unit("cpu.m"),
            index_per_group_g: None,
            scan_per_row_s: None,
            partition: None,
        },
    );
    DeclaredEvidence {
        document: document.into(),
        bindings: vec![
            syn::parse_quote!(Old0 = "Edges" full [c0="c0",c1="c1"];),
            syn::parse_quote!(Old1 = "Dest" full [c0="c0"];),
            syn::parse_quote!(Batch0 = "Added" full [c0="c0",c1="c1"];),
            syn::parse_quote!(State0 = "NextEdges" full [c0="c0",c1="c1"];),
            syn::parse_quote!(State1 = "NextDest" full [c0="c0"];),
        ],
    }
}

#[test]
fn physical_minimum_and_replay_use_the_winning_state_layout() {
    let facts = evidence(false);
    let request: Request = syn::parse_quote! {
        100000, stored { E(x,y) :- Edge(x,y); D(y) :- Edge(_,y); }
        incoming { E(x,y) :- Edge(x,y); } temporary {} query { Q(y) :- Edge(_,y); }
    };
    let search = || views::representations("paths", 3, request.representations(paths()).unwrap());
    let select = |pins, mode| {
        let inputs = search().then(|plan| {
            let source = plan.with_evidence(&facts)?;
            export::compile_datalog(&source.into_token_stream().to_string(), config())
        });
        let (planner, strategy) = MacroPlanner::link(
            Target::Cpu,
            &facts.document,
            None,
            Default::default(),
            "",
            Default::default(),
        )
        .unwrap();
        planner.plan_with_input(inputs, strategy, pins, mode)
    };
    let mut prices = Vec::new();
    for key in ["11", "01", "10"] {
        let mut pins = Pins::default();
        pins.bind(&format!("paths.state={key}")).unwrap();
        let ((plan, input), _) = select(pins, Mode::Search { limit: 1 }).unwrap();
        let whole = plan.report.whole_run.as_ref().unwrap_or_else(|| {
            panic!(
                "{key}: {:?}",
                plan.report
                    .holes
                    .iter()
                    .map(|h| &h.candidates[h.selected].cost.unknown)
                    .collect::<Vec<_>>()
            )
        });
        let price = bounds::upper(whole, &facts.document)
            .unwrap()
            .unwrap()
            .exact()
            .unwrap();
        prices.push((price, input.input_hash.clone()));
    }
    assert!(prices[1].0 < prices[0].0 && prices[1].0 < prices[2].0);
    let ((plan, record), receipt) = select(Pins::default(), Mode::Search { limit: 3 }).unwrap();
    assert_eq!(record.input_hash, prices[1].1);
    let source: Program = syn::parse_str(&record.source).unwrap();
    let bindings = source.declared_evidence.unwrap().bindings;
    assert_eq!(bindings[0].relation, "Old0");
    assert_eq!(bindings[0].source, "Dest");
    assert_eq!(bindings[1].relation, "State0");
    assert_eq!(bindings[1].source, "NextDest");
    assert_eq!(bindings[2].source, "Added");
    let ((again, input), _) = select(Pins::default(), Mode::Replay(receipt)).unwrap();
    assert_eq!(
        (again.pipeline, &input.source),
        (plan.pipeline, &record.source)
    );
    assert!(select(Pins::default(), Mode::Search { limit: 2 }).is_err());
    let mut missing = facts.clone();
    missing.bindings.truncate(3);
    let source = search()
        .replay(&pins("01", "direct"))
        .unwrap()
        .with_evidence(&missing)
        .unwrap();
    let input = export::compile_datalog(&source.to_token_stream().to_string(), config()).unwrap();
    let report = cq_cost::cost::analyze(&input, &facts.document, "cpu").unwrap();
    assert!(
        report.whole_run.is_none(),
        "old rows cannot certify updated state"
    );
    let mut stale = facts.clone();
    stale.bindings.remove(1);
    assert!(
        search()
            .replay(&pins("01", "direct"))
            .unwrap()
            .with_evidence(&stale)
            .is_err()
    );
}

// Both layouts run the same two steady rounds: the seed contains the old
// closure and the inserted edge, then 20->0 appears, then nothing changes.
// The run identity (unlike the dataset and target) MUST be plan-specific.
fn closure_facts(base: &DeclaredEvidence, program: &Program) -> DeclaredEvidence {
    let mut facts = base.clone();
    let document = std::sync::Arc::make_mut(&mut facts.document);
    let run = ev::RunIdentity {
        program_hash: record::sha256(program.to_token_stream().to_string()),
        configuration_hash: document.targets["cpu"].configuration_hash.clone(),
        admission: ev::Admission::InsertOnlySet,
        run_id: "two-step-closure".into(),
        completed: true,
    };
    let mut names = Vec::new();
    for name in ["NextEdges", "NextDest"]
        .into_iter()
        .take(program.outputs.len() - 1)
    {
        let relation = document.relations.get_mut(name).unwrap();
        relation.scope = ev::RelationScope::RecursiveFinal;
        let rows = relation.rows.as_mut().unwrap();
        rows.provenance.run = Some(run.clone());
        for c in relation.columns.values_mut() {
            for f in [&mut c.distinct, &mut c.max_degree].into_iter().flatten() {
                f.provenance.run = Some(run.clone());
            }
            for f in [&mut c.min, &mut c.max].into_iter().flatten() {
                f.provenance.run = Some(run.clone());
            }
            if let Some(f) = &mut c.heavy {
                f.provenance.run = Some(run.clone());
            }
            if let Some(f) = &mut c.ranges {
                f.provenance.run = Some(run.clone());
            }
        }
        let mut final_rows = rows.clone();
        final_rows.id = format!("{name}.final");
        let mut rounds = final_rows.clone();
        rounds.id = format!("{name}.rounds");
        rounds.unit = Unit::Rounds;
        rounds.value = Some(2);
        relation.recursive = Some(ev::RecursiveEvidence {
            stratum: "0".into(),
            final_rows,
            rounds,
            round_convention: ev::ROUND_CONVENTION.into(),
            run: run.clone(),
            seed_rows: None,
            unconsumed_final_delta_rows: None,
        });
        names.push(name.into());
    }
    document.premises.push(ev::Premise::DeltaSubset {
        id: "closure.subset".into(),
        relations: names,
        source: Source::Declared,
        dataset_hash: document.dataset.hash.clone(),
        provenance: Provenance {
            producer: "test".into(),
            method: "insert-only closure".into(),
            locator: "representations.rs".into(),
            run: Some(run),
            artifact_hash: None,
        },
    });
    facts
}

#[test]
fn recursive_costs_use_each_generated_programs_own_run() {
    let source: Program = syn::parse_quote! {
        struct Closure;
        relation R(x:i64,y:i64);
        output R;
        R(x,z) :- R(x,y), R(y,z);
    };
    let request: Request = syn::parse_quote! {
        100000, stored { P(x,y) :- R(x,y); D(y) :- R(_,y); }
        incoming { B(x,y) :- R(x,y); } temporary {} query { Q(x,y) :- R(x,y); }
    };
    let search =
        || views::representations("paths", 2, request.representations(source.clone()).unwrap());
    let base = evidence(true);
    let recordings = ["11", "10"].map(|key| {
        let plan = search().replay(&pins(key, "direct")).unwrap();
        closure_facts(&base, &plan.program)
    });
    let (planner, strategy) = MacroPlanner::link(
        Target::Cpu,
        &base.document,
        None,
        Default::default(),
        "",
        Default::default(),
    )
    .unwrap();
    let manual = strategy.reusable();
    let inputs = || {
        search().then(|plan| {
            let facts = &recordings[2 - plan.retained().len()];
            let program = plan.with_evidence(facts)?;
            export::compile_datalog(&program.into_token_stream().to_string(), config())
        })
    };
    let lookup = |input: &record::PlannerInput| {
        recordings
            .iter()
            .map(|f| f.document.as_ref())
            .find(|doc| {
                doc.relations["NextEdges"]
                    .recursive
                    .as_ref()
                    .unwrap()
                    .run
                    .program_hash
                    == input.identity.program_hash
            })
            .ok_or_else(|| record::ExportError("no matching closure history".into()))
    };
    let ((plan, input), receipt) = planner
        .plan_with_facts(
            inputs(),
            lookup,
            manual(),
            Pins::default(),
            Mode::Search { limit: 2 },
        )
        .unwrap();
    let whole = plan.report.whole_run.as_ref().unwrap();
    assert!(
        bounds::upper(whole, lookup(&input).unwrap())
            .unwrap()
            .is_some()
    );
    assert_eq!(
        syn::parse_str::<Program>(&input.source)
            .unwrap()
            .outputs
            .len(),
        2
    );
    let ((again, _), _) = planner
        .plan_with_facts(
            inputs(),
            lookup,
            manual(),
            Pins::default(),
            Mode::Replay(receipt),
        )
        .unwrap();
    assert_eq!(again.pipeline, plan.pipeline);

    for mut wrong in [
        (*recordings[0].document).clone(),
        (*recordings[1].document).clone(),
    ] {
        if wrong.relations["NextDest"].recursive.is_some() {
            wrong
                .targets
                .get_mut("cpu")
                .unwrap()
                .build_per_row_h
                .value
                .as_mut()
                .unwrap()
                .numerator = "2".into();
        } else {
            wrong.dataset.hash = record::sha256("different batch");
        }
        let error = planner
            .plan_with_facts(
                inputs(),
                |_| Ok(&wrong),
                manual(),
                Pins::default(),
                Mode::Search { limit: 2 },
            )
            .err()
            .unwrap();
        assert!(error.to_string().contains("dataset and target costs"));
    }
    assert!(
        planner
            .plan_with_facts(
                inputs(),
                |_| Ok(&recordings[1].document),
                manual(),
                Pins::default(),
                Mode::Search { limit: 2 }
            )
            .is_err()
    );
}
