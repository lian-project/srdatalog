use cq_cost::export::CheckInput;
use cq_cost_model::record::{self, Configuration, Target};
use cq_datalog_schedules::{host, library, relational::Realization};
use cq_lang_datalog_round::{self as round, Program};
use cq_schedule::symbolic::Bindings;
use cq_stage::Language;
use quote::{ToTokens, quote};

fn cpu() -> Configuration {
    Configuration {
        compiler_hash: record::sha256("registered host prefix test"),
        target: Target::Cpu,
        invocation: "nested schedule".into(),
    }
}

#[test]
fn closure_exports_the_same_valuations_through_fused_and_split_planners() {
    let source = "
        struct Closure;
        relation Edge(x:i32,y:i32) = (edges);
        relation Blocked(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Seed: Reach(*x,*y) :- Edge(x,y), where x > 0, !Blocked(x);
        Transitive: Reach(*x,*z) :- Reach(x,y), Reach(y,z), where x != 3;
    ";
    let pipeline = cq_datalog_configuration::DatalogConfiguration::default()
        .resolve_entry(false)
        .unwrap();
    let mut program = cq_datalog_configuration::compile_round(
        &pipeline, syn::parse_str(source).unwrap(),
    ).unwrap();
    let compiler = host::compiler().unwrap();
    let fused = host::export(&compiler, source, &program, cpu()).unwrap();
    fused.check().unwrap();
    assert!(fused.holes.iter().any(|h| matches!(h.origin, record::Origin::View { .. })));
    assert!(fused.holes.iter().any(|h| matches!(h.origin, record::Origin::NegativeKey { .. })));
    assert_eq!(fused, cq_cost::export::compile_datalog(source, cpu()).unwrap());

    for hole in &mut program.holes {
        let plan = hole.plan.unwrap();
        hole.pipeline.passes[plan].path = syn::parse_quote!(::mini_linq::passes::prefix_valuation);
        hole.pipeline.passes.insert(
            plan + 1,
            syn::parse_quote!(::cq_datalog::passes::lower_valuation),
        );
        hole.lower += 1;
    }
    let split = host::export(&compiler, source, &program, cpu()).unwrap();
    split.check().unwrap();
    assert_eq!(split.holes, fused.holes);
    assert_ne!(split.input_hash, fused.input_hash);

    // A key hole has no rule advice to expose a misplaced planning slot
    // through option parsing. The typed Ordering still has exactly one owner.
    let key = split.holes.iter()
        .position(|h| matches!(h.origin, record::Origin::NegativeKey { .. })).unwrap();
    let owner = program.holes[key].plan.unwrap();
    program.holes[key].plan = Some(owner + 1);
    assert!(host::export(&compiler, source, &program, cpu()).unwrap_err().to_string()
        .contains("did not report a checked valuation"));
    program.holes[key].plan = Some(owner);

    program.holes[0].plan = None;
    assert!(host::export(&compiler, source, &program, cpu()).unwrap_err().to_string()
        .contains("no planning invocation"));
}

#[test]
fn documented_state_graph_preserves_exports_and_exposes_two_guarded_steps() {
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Choosing which predicates stay recursive").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0;
    let source = quote! {
        struct Ssa;
        relation Read(bb:u32,v:u32) = (reads);
        relation FrAny(bb:u32,v:u32) = (refs);
        relation Pred(s:u32,bb:u32) = (pred);
        relation WriteKey(v:u32,bb:u32,i:u32) = (writes);
        relation Df(a:u32,b:u32) = (df);
        relation LiveEntry(bb:u32,v:u32); relation LiveExit(bb:u32,v:u32);
        relation DefBlock(v:u32,bb:u32); relation InDefDF(bb:u32,v:u32); relation PhiKey(v:u32,bb:u32);
        output LiveEntry, LiveExit, PhiKey, InDefDF;
        LiveEntry(bb,v) :- Read(bb,v);
        LiveEntry(bb,v) :- LiveExit(bb,v), !FrAny(bb,v);
        LiveExit(bb,v) :- LiveEntry(s,v), Pred(s,bb);
        DefBlock(v,bb) :- WriteKey(v,bb,_);
        DefBlock(v,bb) :- PhiKey(v,bb);
        InDefDF(bb,v) :- DefBlock(v,defbb), Df(defbb,bb);
        PhiKey(v,bb) :- InDefDF(bb,v), LiveEntry(bb,v);
    };
    let lib = library().unwrap();
    let run = lib.compile_graph::<proc_macro2::TokenStream, round::seminaive::source::Program, _>((), graph).unwrap();
    let reduced = run(source.clone()).unwrap().into_token_stream();
    let queue = cq_datalog_configuration::DatalogConfiguration::default().resolve_entry(false).unwrap();
    let program = cq_datalog_configuration::compile_round(&queue, reduced.clone()).unwrap();
    let mut steps = Vec::new();
    for (i, component) in program.context.strata.iter().enumerate() {
        if component.steps.is_empty() { continue; }
        let shape = round::propagation::recognize(&program, i).unwrap();
        steps.push((program.context.relations[shape.relation].declaration.name.to_string(), shape.guards[0].positive));
    }
    assert_eq!(steps, [("LiveEntry".into(), false), ("PhiKey".into(), true)]);
    let compiler = host::compiler().unwrap();
    host::export(&compiler, &reduced.to_string(), &program, cpu()).unwrap().check().unwrap();
    assert!(host::export(&compiler, &source.to_string(), &program, cpu()).is_err());
}

#[test]
fn documented_dispatch_reuses_exactly_the_call_graph_targets() {
    use round::seminaive::source::{self, BodyItem};
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Reusing a recursive projection")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let text = include_str!("../../../../applications/doop/srd/src/generated.rs")
        .lines()
        .skip_while(|line| line.trim() != "struct SrdDoop;")
        .take_while(|line| line.trim() != "};")
        .collect::<Vec<_>>()
        .join("\n");
    let original: source::Program = syn::parse_str(&text).unwrap();
    let lib = library().unwrap();
    let run = lib
        .compile_graph::<proc_macro2::TokenStream, source::Program, _>((), graph)
        .unwrap();
    let folded = run(text.parse().unwrap()).unwrap();
    source::check_rewrite(&original, &folded).unwrap();

    let discovery = include_str!("../../../../doc/pipeline.md")
        .split_once("### Discovering recursive projections")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    assert_eq!(
        lib.search::<proc_macro2::TokenStream, source::Program, _>((), discovery, || Ok(text.parse().unwrap()))
            .unwrap()
            .replay(&Bindings::from([("dispatch.r_reachable".into(), "r_callgraphedge(c1)".into())]))
            .unwrap(),
        folded
    );
    let restricted = discovery.replace("[dispatch]", "[dispatch, r_callgraphedge]");
    let discovery = restricted.as_str();
    let search = || {
        lib.search::<proc_macro2::TokenStream, source::Program, _>((), discovery, || {
            Ok(text.parse().unwrap())
        })
        .unwrap()
    };
    let mut seen = Vec::new();
    let (receipt, chosen) = search()
        .select(&Bindings::new(), |p| {
            seen.push(p.rules.len());
            Ok(p.rules.len())
        })
        .unwrap();
    seen.sort_unstable();
    assert_eq!(seen, [folded.rules.len(), original.rules.len()]);
    assert_eq!(chosen, folded);
    assert_eq!(
        receipt,
        Bindings::from([("dispatch.r_reachable".into(), "r_callgraphedge(c1)".into())])
    );
    assert_eq!(search().replay(&receipt).unwrap(), folded);
    assert_eq!(
        search()
            .replay(&Bindings::from([(
                "dispatch.r_reachable".into(),
                "inline".into()
            )]))
            .unwrap(),
        original
    );

    let mut producers = Vec::new();
    let mut matched = Vec::new();
    let mut retained = folded
        .rules
        .iter()
        .zip(&folded.labels)
        .filter(|(_, l)| l.is_some())
        .peekable();
    for (rule, label) in original.rules.iter().zip(&original.labels) {
        assert!(label.is_some());
        if retained.peek().is_some_and(|(_, l)| *l == label) {
            assert_eq!(retained.next(), Some((rule, label)));
            if rule.head.relation == "r_callgraphedge" {
                producers.push(rule);
            }
        } else {
            assert_eq!(rule.head.relation, "r_reachable");
            matched.push(rule);
        }
    }
    assert!(retained.next().is_none());
    assert_eq!((producers.len(), matched.len()), (4, 4));
    let mut added = folded
        .rules
        .iter()
        .zip(&folded.labels)
        .filter(|(_, l)| l.is_none());
    let (project, _) = added.next().unwrap();
    assert!(added.next().is_none());
    assert_eq!(project.head.relation, "r_reachable");
    assert_eq!(project.body.len(), 1);
    let BodyItem::Positive { atom } = &project.body[0] else {
        panic!("expected projection")
    };
    assert_eq!(atom.relation, "r_callgraphedge");
    assert!(matches!(atom.args[0], syn::Expr::Infer(_)));
    assert_eq!(project.head.args[0], atom.args[1]);

    // Main already has a matching consumer, despite the different binder.
    let mut extra = original.clone();
    extra
        .rules
        .push(syn::parse_quote!(r_callgraphedge(x,x) :- r_mainmethoddeclaration(x);));
    extra.labels.push(None);
    let with_main = run(extra.to_token_stream()).unwrap();
    assert!(
        !with_main
            .labels
            .iter()
            .flatten()
            .any(|l| l == "Reachable_Main")
    );
    let main = original
        .labels
        .iter()
        .position(|l| l.as_ref().is_some_and(|l| l == "Reachable_Main"))
        .unwrap();
    let renamed = extra.rules.pop().unwrap();

    // Unlike static dispatch, this arm has no reachable-caller premise.
    extra
        .rules
        .push(syn::parse_quote!(r_callgraphedge(i,m) :- r_staticmethodinvocation(i,m,_);));
    extra.check().unwrap();
    let error = run(extra.to_token_stream()).unwrap_err();
    assert!(
        error.to_string().contains("no matching consumer"),
        "{error}"
    );

    if let Some(path) = std::env::var_os("CQ_ROCQ_PROJECTION_FOLD") {
        let mut encode = encode_rules(&original);
        let p = producers
            .into_iter()
            .map(&mut encode)
            .collect::<Vec<_>>()
            .join(";");
        let m = matched
            .into_iter()
            .map(&mut encode)
            .collect::<Vec<_>>()
            .join(";");
        let covered = encode(&renamed);
        let seed = encode(&original.rules[main]);
        let uncovered = encode(extra.rules.last().unwrap());
        std::fs::write(
            path,
            format!(
                r#"
From Stdlib Require Import List.
From Calculus Require Import ProjectionRules.
Import ListNotations.
Definition producers := [{p}].
Definition removed := [{m}].
Theorem dispatch : fold_law [1] producers removed.
Proof. apply checked_fold. vm_compute. reflexivity. Qed.
Theorem renamed_main : fold_law [1] ({covered} :: producers) ({seed} :: removed).
Proof. apply checked_fold. vm_compute. reflexivity. Qed.
Example extra_edge : check [1] ({uncovered} :: producers) removed = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_column : check [0] producers removed = false.
Proof. vm_compute. reflexivity. Qed.
"#
            ),
        )
        .unwrap();
    }
}

// Intern spellings across *all* clauses. Do not share the compiler's
// alpha-numbering, head projection, matching or class assignment.
fn encode_rules(
    program: &round::seminaive::source::Program,
) -> impl FnMut(&round::seminaive::source::Query) -> String {
    let mut names = std::collections::BTreeMap::new();
    let mut intern = move |name| {
        let next = names.len();
        *names.entry(name).or_insert(next)
    };
    use round::seminaive::source::{BodyItem, Query};
    let mut wildcard = 0;
    fn variable(e: &syn::Expr) -> &syn::Ident {
        match e {
            syn::Expr::Path(p) => p.path.get_ident().unwrap(),
            _ => panic!("not a variable: {e:?}"),
        }
    }
    move |q: &Query| {
        let body = q
            .body
            .iter()
            .map(|item| {
                let BodyItem::Positive { atom } = item else {
                    panic!("not a positive read")
                };
                // Reads and equation owners must share the same symbol table.
                let r = program
                    .declarations
                    .iter()
                    .position(|d| d.name == atom.relation)
                    .unwrap();
                let args = atom
                    .args
                    .iter()
                    .map(|e| match e {
                        // Each anonymous argument is its own existential,
                        // including when mapped to a named binder.
                        syn::Expr::Infer(_) => {
                            wildcard += 1;
                            format!("Some {}", intern(format!("#{wildcard}")))
                        }
                        _ => format!("Some {}", intern(variable(e).to_string())),
                    })
                    .collect::<Vec<_>>()
                    .join(";");
                format!("({r},[{args}])")
            })
            .collect::<Vec<_>>()
            .join(";");
        let head = q
            .head
            .args
            .iter()
            .map(|e| {
                let e = match e {
                    syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => u.expr.as_ref(),
                    _ => e,
                };
                intern(variable(e).to_string()).to_string()
            })
            .collect::<Vec<_>>()
            .join(";");
        format!("rule [{body}] [{head}]")
    }
}

#[test]
fn documented_dispatch_multiple_consumers_replay_like_individual_folds() {
    use round::seminaive::source::{self, BodyItem};
    let original: source::Program = syn::parse_quote! {
        struct Multi;
        relation Seed(x:u32) = (seed);
        relation Link(x:u32,y:u32) = (links);
        relation Next(x:u32,y:u32) = (next);
        relation Jump(x:u32,y:u32) = (jump);
        relation Edges(from:u32,to:u32);
        relation Reach(x:u32);
        relation Trail(a:u32,b:u32,c:u32);
        output Reach, Edges, Trail;
        Start: Reach(x) :- Seed(x);
        E1: Edges(x,y) :- Reach(x), Link(x,y);
        T1: Trail(v,u,v) :- Reach(u), Link(u,v);
        R1: Reach(y) :- Reach(x), Link(x,y);
        L1: Reach(x) :- Reach(x), Link(x,y);
        E2: Edges(x,y) :- Trail(x,_,_), Next(x,y);
        R2: Reach(b) :- Trail(a,_,_), Next(a,b);
        T2: Trail(y,x,y) :- Trail(x,_,_), Next(x,y);
        L2: Reach(x) :- Trail(x,_,_), Next(x,y);
        Resume: Reach(z) :- Edges(_,y), Jump(y,z);
    };
    let library = library().unwrap();
    fn search<'a>(
        library: &cq_datalog_schedules::Library,
        source: &'a source::Program,
    ) -> cq_schedule::symbolic::Search<'a, source::Program, cq_cost_model::record::ExportError>
    {
        library
            .search::<_, source::Program, _>(
                (),
                "fn(s) { t <- views::projections[use_edges, Edges](s); return t; }",
                move || Ok(source.clone()),
            )
            .unwrap()
    }
    let pins = |reach: &str, trail: &str| {
        Bindings::from([
            ("use_edges.Reach".into(), reach.into()),
            ("use_edges.Trail".into(), trail.into()),
        ])
    };
    let mut visited = 0;
    search(&library, &original)
        .select(&Bindings::new(), |_| {
            visited += 1;
            Ok(())
        })
        .unwrap();
    assert_eq!(visited, 6);
    for reach in ["inline", "Edges(from)", "Edges(to)"] {
        for trail in ["inline", "Edges(to,from,to)"] {
            let mut expected = original.clone();
            for (consumer, arm) in [("Trail", trail), ("Reach", reach)] {
                if arm != "inline" {
                    expected = cq_datalog_configuration::passes::fold_projection(
                        &expected,
                        format!("{consumer}, {arm}").parse().unwrap(),
                    )
                    .unwrap();
                }
            }
            let actual = search(&library, &original)
                .replay(&pins(reach, trail))
                .unwrap();
            assert_eq!(actual, expected);
        }
    }
    assert!(
        search(&library, &original)
            .replay(&pins("inline", "Edges(to,to,to)"))
            .is_err()
    );
    assert!(
        search(&library, &original)
            .replay(&Bindings::new())
            .is_err()
    );
    let mut partial = original.clone();
    partial
        .rules
        .push(syn::parse_quote!(Edges(a,b) :- Jump(a,b);));
    partial.labels.push(None);
    assert_eq!(
        search(&library, &partial).replay(&Bindings::new()).unwrap(),
        partial
    );
    assert!(
        search(&library, &partial)
            .replay(&pins("inline", "inline"))
            .is_err()
    );
    let mut observed = original.clone();
    observed.observer = Some(syn::parse_quote!(observer));
    assert!(
        search(&library, &observed)
            .replay(&Bindings::new())
            .is_err()
    );

    if let Some(path) = std::env::var_os("CQ_ROCQ_PROJECTION_FAMILY") {
        let result = search(&library, &original)
            .replay(&pins("Edges(to)", "Edges(to,from,to)"))
            .unwrap();
        let mut encode = encode_rules(&original);
        let mut by_name = |name: &str| {
            original
                .rules
                .iter()
                .zip(&original.labels)
                .filter(|(q, l)| {
                    q.head.relation == name && (name == "Edges" || !result.labels.contains(l))
                })
                .map(|(q, _)| encode(q))
                .collect::<Vec<_>>()
                .join(";")
        };
        let producer = by_name("Edges");
        let mut sites = Vec::new();
        for (q, _) in result
            .rules
            .iter()
            .zip(&result.labels)
            .filter(|(_, l)| l.is_none())
        {
            assert_eq!(q.body.len(), 1);
            let BodyItem::Positive { atom } = &q.body[0] else {
                panic!()
            };
            assert_eq!(atom.relation, "Edges");
            let slots = q
                .head
                .args
                .iter()
                .map(|e| atom.args.iter().position(|x| x == e).unwrap().to_string())
                .collect::<Vec<_>>()
                .join(";");
            let clauses = by_name(&q.head.relation.to_string());
            sites.push(format!("view {} [{slots}] [{clauses}]", sites.len()));
        }
        assert_eq!(sites.len(), 2);
        let family = sites.join(";");
        std::fs::write(
            path,
            format!(
                r#"
From Stdlib Require Import List.
From Calculus Require Import ProjectionRules.
Import ListNotations.
Theorem joint : family_law [{producer}] [{family}].
Proof. apply checked_family. vm_compute. reflexivity. Qed.
"#
            ),
        )
        .unwrap();
    }
}

#[test]
fn projections_discover_a_union_even_with_strictly_redundant_producers() {
    use round::seminaive::source::Program;
    let original: Program = syn::parse_quote! {
        struct Paths;
        relation E(x:u32,y:u32) = (edges);
        relation S(x:u32) = (seeds);
        relation A(x:u32);
        relation B(x:u32);
        output B;
        P: A(v) :- B(u), E(u,v);
        Strict: A(v) :- B(u), E(u,v), S(v);
        Seed: B(v) :- S(v);
        Q: B(y) :- E(x,y), E(x,_), B(x);
        Back: B(x) :- A(x);
    };
    let library = library().unwrap();
    let picked = all_projections(&library, &original)
        .replay(&Bindings::from([("reuse.B".into(), "A(x)".into())]))
        .unwrap();
    let expected =
        cq_datalog_configuration::passes::fold_projection(&original, quote!(B, A(x))).unwrap();
    assert_eq!(picked, expected);
    assert!(picked.labels[3].is_none());
    if let Some(path) = std::env::var_os("CQ_ROCQ_CONTAINMENT") {
        let mut encode = encode_rules(&original);
        let p = encode(&original.rules[0]);
        let strict = encode(&original.rules[1]);
        let q = encode(&original.rules[3]);
        std::fs::write(
            path,
            format!(
                "From Stdlib Require Import List.
From Calculus Require Import ProjectionRules.
Import ListNotations.
Theorem projected : fold_law [0] [{p};{strict}] [{q}].
Proof. apply checked_fold. vm_compute. reflexivity. Qed.
Example insufficient : check [0] [{strict}] [{q}] = false.
Proof. vm_compute. reflexivity. Qed."
            ),
        )
        .unwrap();
    }
}

#[test]
fn projections_discover_exactly_the_removable_unions() {
    use cq_datalog_stratify::fold_projection::Projections;
    use round::seminaive::source::Program;
    use std::ops::ControlFlow;

    // Each arm uses at most two variables. Its canonical database fits
    // in {0,1}, so all 16 interpretations of B suffice for containment.
    // Pack the four possible output tuples of each interpretation in u64.
    // The fourth arm is symmetric: both singleton checks can choose x,
    // while (x,x) need not be a valid joint witness.
    let arms = [
        "(x,y) :- B(x,y);",
        "(y,x) :- B(x,y);",
        "(x,y) :- B(x,y), B(y,x);",
        "(x,y) :- B(x,x), B(y,y);",
        "(x,x) :- B(x,y);",
    ];
    let mut rows = [[0u64; 5]; 4];
    for db in 0..16usize {
        let has = |x: usize, y: usize| db & (1usize << (2 * x + y)) != 0;
        for x in 0..2usize {
            for y in 0..2usize {
                let answers = [
                    (has(x, y), [x, y]),
                    (has(x, y), [y, x]),
                    (has(x, y) && has(y, x), [x, y]),
                    (has(x, x) && has(y, y), [x, y]),
                    (has(x, y), [x, x]),
                ];
                for (i, (present, tuple)) in answers.into_iter().enumerate() {
                    if present {
                        for (map, values) in rows.iter_mut().enumerate() {
                            values[i] |= 1 << (4 * db + 2 * tuple[map / 2] + tuple[map % 2]);
                        }
                    }
                }
            }
        }
    }
    let union = |mask: usize, map: usize| {
        rows[map].iter().enumerate().fold(0, |acc, (i, bits)| {
            if mask & (1 << i) == 0 {
                acc
            } else {
                acc | bits
            }
        })
    };
    let mut query: Program = syn::parse_quote! {
        struct Union;
        relation A(a:u32,b:u32); relation B(a:u32,b:u32); output B;
        Loop: B(x,y) :- A(x,y);
    };
    let producer = query.declarations[0].name.clone();
    let append = |name: &str, mask: usize, program: &mut Program| {
        for (i, arm) in arms.iter().enumerate() {
            if mask & (1 << i) != 0 {
                program
                    .rules
                    .push(syn::parse_str(&format!("{name}{arm}")).unwrap());
                program.labels.push(Some(quote::format_ident!("{name}{i}")));
            }
        }
    };
    let labels = ["A(a,a)", "A(a,b)", "A(b,a)", "A(b,b)"];
    for ps in 1..32 {
        query.rules.truncate(1);
        query.labels.truncate(1);
        append("A", ps, &mut query);
        for qs in 1..32 {
            let mut original = query.clone();
            append("B", qs, &mut original);
            let space = Projections::discover(original, Some(&producer)).unwrap();
            let mut found = [false; 4];
            let mut stack = vec![(String::new(), space.choices())];
            while let Some((prefix, node)) = stack.pop() {
                match node.expand() {
                    ControlFlow::Continue(children) => {
                        stack.extend(
                            children
                                .into_iter()
                                .map(|(s, child)| (format!("{prefix}{s}"), child)),
                        );
                    }
                    ControlFlow::Break(choice) if prefix != "inline" => {
                        let map = labels.iter().position(|&s| s == prefix).unwrap();
                        assert!(!found[map]);
                        found[map] = true;
                        let result = choice.finish().unwrap();
                        let mut removed = qs;
                        for label in result.labels.iter().flatten() {
                            if let Some(id) = label.to_string().strip_prefix('B') {
                                removed &= !(1 << id.parse::<usize>().unwrap());
                            }
                        }
                        assert_eq!(union(ps, map), union(removed, 1));
                    }
                    ControlFlow::Break(_) => {}
                }
            }
            for map in 0..4 {
                let exists = (1..32).any(|ms| ms & qs == ms && union(ms, 1) == union(ps, map));
                assert_eq!(
                    found[map], exists,
                    "producer {ps} consumer {qs} {}",
                    labels[map]
                );
            }
        }
    }
}

#[test]
fn projections_discover_and_replay_a_wide_repeated_head_lazily() {
    use cq_schedule::policy::{self, Mode, PlanError};
    use round::seminaive::source::Program;
    let columns = (0..12)
        .map(|i| format!("c{i}:u32"))
        .collect::<Vec<_>>()
        .join(",");
    let args = ["x"; 12].join(",");
    let original: Program = syn::parse_str(&format!(
        "struct Wide;
        relation S(x:u32) = (seeds);
        relation A({columns}); relation B({columns}); output B;
        A({args}) :- B({args});
        B({args}) :- B({args});
        B({args}) :- A({args}), S(x);"
    ))
    .unwrap();
    let library = library().unwrap();
    let search = || all_projections(&library, &original);
    let arm = format!("A({})", ["c11"; 12].join(","));
    let picked = search()
        .replay(&Bindings::from([("reuse.B".into(), arm.clone())]))
        .unwrap();
    let manual = format!("B,{arm}").parse().unwrap();
    assert_eq!(
        picked,
        cq_datalog_configuration::passes::fold_projection(&original, manual).unwrap()
    );
    let result = policy::plan(
        search().constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |_| Ok(()),
        |_| -> Result<(), _> { panic!("published a partial minimum") },
    );
    assert!(matches!(result, Err(PlanError::Limit(2))));

    // The first eleven positions match all 12 input columns. Only the
    // last position reveals that no complete assignment can work.
    let different = format!("{},y", ["x"; 11].join(","));
    let impossible: Program = syn::parse_str(&format!(
        "struct Wide;
        relation S(x:u32) = (seeds);
        relation A({columns}); relation B({columns}); output B;
        A({args}) :- B({different});
        B({different}) :- B({different});
        B({args}) :- A({args}), S(x);"
    ))
    .unwrap();
    let untouched = all_projections(&library, &impossible)
        .replay(&Bindings::new())
        .unwrap();
    assert_eq!(untouched, impossible);
}

// Exercise the same serialized Source boundary as `cq-compile --emit source`.
// The proof exporter gets neither a planner receipt nor a fixture witness.
fn factor_pair(
    name: &str,
    original: &round::seminaive::source::Program,
    result: &round::seminaive::source::Program,
) {
    if let Some(dir) = std::env::var_os("CQ_ROCQ_FACTOR_PAIRS") {
        let dir = std::path::Path::new(&dir);
        for (suffix, program) in [("before", original), ("after", result)] {
            std::fs::write(
                dir.join(format!("{name}.{suffix}")),
                program.to_token_stream().to_string(),
            )
            .unwrap();
        }
    }
}

#[test]
fn documented_dispatch_factors_the_three_virtual_outputs() {
    use cq_datalog_schedules::views::factor_bindings;
    use cq_datalog_stratify::factor;
    use round::seminaive::source::{self, BodyItem};
    let text = include_str!("../../../../applications/doop/srd/src/generated.rs")
        .lines()
        .skip_while(|line| line.trim() != "struct SrdDoop;")
        .take_while(|line| line.trim() != "};")
        .collect::<Vec<_>>()
        .join("\n");
    let original: source::Program = syn::parse_str(&text).unwrap();
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Sharing a join across rules")
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let library = library().unwrap();
    let search = || {
        library
            .search::<proc_macro2::TokenStream, source::Program, _>((), graph, || {
                Ok(text.parse().unwrap())
            })
            .unwrap()
    };
    let key = "joins.VirtualDispatch_MultiHead_0@0..4";
    for (mask, width) in [(7usize, 4), (3, 4), (5, 3), (6, 2)] {
        let arms = (0..3)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| format!("VirtualDispatch_MultiHead_{i}@0..4"))
            .collect::<Vec<_>>();
        let arm = if mask == 7 {
            "materialize".to_owned()
        } else {
            format!("materialize({})", arms.join(","))
        };
        let pins = factor_bindings(
            &syn::parse_quote!(joins),
            original.clone(),
            Bindings::from([(key.into(), arm)]),
        )
        .unwrap();
        if mask == 7 {
            let mut stale = pins.clone();
            stale.insert(
                "joins.VirtualDispatch_MultiHead_2@1..3".into(),
                "inline".into(),
            );
            assert!(factor_bindings(&syn::parse_quote!(joins), original.clone(), stale).is_err());
        }
        let result = search().replay(&pins).unwrap();
        factor::check(&original, &result).unwrap();
        source::check_extension(&original, &result).unwrap();
        let helper = result.rules.last().unwrap();
        let name = &helper.head.relation;
        assert_eq!(result.rules.len(), original.rules.len() + 1);
        assert_eq!(helper.head.args.len(), width);
        let mut calls = 0;
        for (index, (old, new)) in original.rules.iter().zip(&result.rules).enumerate() {
            if old == new {
                continue;
            }
            let label = original.labels[index].as_ref().unwrap();
            assert!(arms.contains(&format!("{label}@0..4")));
            assert_eq!(old.body, helper.body);
            assert_eq!(new.head, old.head);
            let [BodyItem::Positive { atom }] = new.body.iter().collect::<Vec<_>>()[..] else {
                panic!("expected a single helper call");
            };
            assert_eq!(atom.relation, *name);
            assert_eq!(atom.args, helper.head.args);
            calls += 1;
        }
        assert_eq!(calls, arms.len());
        factor_pair(&format!("Choice{mask}"), &original, &result);
    }
}

#[test]
fn factor_interposed_reads_keep_the_skipped_join_key() {
    use round::seminaive::source::{self, BodyItem};
    let original: source::Program = syn::parse_quote! {
        struct Interposed;
        relation E(x:u32,k:u32) = (edges);
        relation F(x:u32,k:u32) = (filters);
        relation L(k:u32,z:u32) = (left);
        relation R(k:u32,z:u32) = (right);
        relation A(z:u32);
        relation B(z:u32);
        output A, B;
        First: A(z) :- E(x,k), L(k,z), F(x,k);
        Second: B(w) :- E(y,j), R(j,w), F(y,j);
    };
    let library = library().unwrap();
    let result = library
        .search::<_, source::Program, _>(
            (),
            "fn(s) { t <- views::factor[joins, subsets(2, 100)](s); return t; }",
            || Ok(original.clone()),
        )
        .unwrap()
        .replay(&Bindings::from([(
            "joins.First@0+2".into(),
            "materialize".into(),
        )]))
        .unwrap();
    source::check_extension(&original, &result).unwrap();
    assert_eq!(result.rules.len(), 3);
    assert_eq!(&result.labels[..2], &original.labels);
    let helper = &result.rules[2];
    let name = &helper.head.relation;
    let expected: source::Query = syn::parse_quote!(#name(k) :- E(x,k), F(x,k););
    assert_eq!(helper, &expected);

    // Keep the original relation IDs even when encoding a fresh call.
    assert_eq!(
        &result.declarations[..original.declarations.len()],
        &original.declarations
    );
    for (old, new) in original.rules.iter().zip(&result.rules) {
        assert_eq!(new.head, old.head);
        assert_eq!(new.body.len(), 2);
        assert_eq!(new.body[1], old.body[1]);
        let (BodyItem::Positive { atom: first }, BodyItem::Positive { atom: call }) =
            (&old.body[0], &new.body[0])
        else {
            panic!("expected a helper call in place of E");
        };
        assert_eq!(call.relation, *name);
        assert_eq!(call.args.len(), 1);
        assert_eq!(call.args[0], first.args[1]);
    }
    let both: source::Program = syn::parse_quote! {
        struct Interleaved;
        relation E(x:u32,k:u32) = (edges);
        relation F(k:u32,y:u32) = (filters);
        relation G(x:u32,k:u32) = (left);
        relation H(k:u32,y:u32) = (right);
        relation A(x:u32,y:u32);
        relation B(x:u32,y:u32);
        output A, B;
        P: A(x,y) :- E(x,k), F(k,y), G(x,k), H(k,y);
        Q: B(u,v) :- E(u,j), F(j,v), G(u,j), H(j,v);
    };
    let opts = syn::parse_quote!(joins, subsets(2, 12));
    let pins = cq_datalog_schedules::views::factor_bindings(
        &opts,
        both.clone(),
        Bindings::from([
            ("joins.P@0+2".into(), "materialize".into()),
            ("joins.P@1+3".into(), "materialize".into()),
        ]),
    )
    .unwrap();
    let factored = library
        .search::<_, source::Program, _>(
            (),
            "fn(s) { t <- views::factor[joins, subsets(2, 12)](s); return t; }",
            || Ok(both.clone()),
        )
        .unwrap()
        .replay(&pins)
        .unwrap();
    cq_datalog_stratify::factor::check(&both, &factored).unwrap();
    assert_eq!(factored.rules.len(), 4);

    // Relation sorting alone cannot align the two uses of E. The first
    // argument of the second caller comes from its last original read.
    let reversed: source::Program = syn::parse_quote! {
        struct Reversed;
        relation E(x:u32,y:u32) = (edges);
        relation G(y:u32) = (guard);
        relation A(x:u32,z:u32);
        relation B(x:u32,z:u32);
        output A, B;
        P: A(x,z) :- E(x,y), E(y,z), G(y);
        Q: B(a,c) :- G(b), E(b,c), E(a,b);
    };
    let edits = Bindings::from([("joins.P@0..3".into(), "materialize".into())]);
    let pins = |opts| cq_datalog_schedules::views::factor_bindings(&opts, reversed.clone(), edits.clone());
    assert!(pins(syn::parse_quote!(joins, subsets(3, 12))).is_err());
    // Per rule: E/E costs two orders, E/G costs one twice, E/E/G costs two.
    assert!(pins(syn::parse_quote!(joins, unordered(3, 11))).is_err());
    let exact = pins(syn::parse_quote!(joins, unordered(3, 12))).unwrap();
    let reversed_result = library
        .search::<_, source::Program, _>(
            (),
            "fn(s) { t <- views::factor[joins, unordered(3, 12)](s); return t; }",
            || Ok(reversed.clone()),
        )
        .unwrap()
        .replay(&exact)
        .unwrap();
    cq_datalog_stratify::factor::check(&reversed, &reversed_result).unwrap();
    let helper = &reversed_result.rules[2].head.relation;
    let expected: source::Query = syn::parse_quote!(B(a,c) :- #helper(a,c););
    assert_eq!(reversed_result.rules[1], expected);
    let mut wrong = reversed_result.clone();
    wrong.rules[1] = syn::parse_quote!(B(a,c) :- #helper(c,a););
    source::contract::check(&wrong).unwrap();
    assert!(cq_datalog_stratify::factor::check(&reversed, &wrong).is_err());

    factor_pair("Interposed", &original, &result);
    factor_pair("Interleaved", &both, &factored);
    factor_pair("Reversed", &reversed, &reversed_result);
    factor_pair("Swapped", &reversed, &wrong);
}

#[test]
fn recursive_maintenance_guard() {
    use round::seminaive::source::Program;
    let source: Program = syn::parse_quote! {
        struct Paths;
        relation Edge(x:u32,y:u32) = (edges);
        relation Reach(x:u32,y:u32);
        output Reach;
        Reach(x,y) :- Edge(x,y);
        Reach(x,z) :- Reach(x,y), Edge(y,z);
    };
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Checking recursive view maintenance").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0;
    let lib = library().unwrap();
    let run = |g| lib.compile_graph::<Program, Program, _>((), g).unwrap()(source.clone());
    assert_eq!(run(graph).unwrap(), source);
    let missing = graph.replace("Edges(x,y) :- Edge(x,y);", "Edges(x) :- Edge(x,_);");
    assert!(run(&missing).unwrap_err().to_string().contains("no maintainable subset"));
    assert!(run(&graph.replace("100000", "0")).unwrap_err().to_string().contains("work limit"));

    let entry = include_str!("../../../../doc/pipeline.md")
        .split_once("### Compiling an insertion program").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0;
    let generate = |g: &str| {
        lib.compile_graph::<proc_macro2::TokenStream, Program, _>((), g).unwrap()(
            source.to_token_stream(),
        )
    };
    let selected = generate(entry).unwrap();
    assert_eq!(selected.outputs.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["State0", "State1", "Answer"]);
    assert!(selected.declarations.iter().any(|r| r.name == "Temp0"));
    let fallback = generate(&entry.replace("Next(y) :- Reach(_,y);", "")).unwrap();
    assert!(!fallback.declarations.iter().any(|r| r.name == "Temp0"));
    for program in [selected, fallback] {
        cq_datalog_stratify::compile(&program).unwrap();
    }
    assert!(generate(&entry.replace("100000", "0")).unwrap_err().to_string().contains("work limit"));
}

#[test]
fn factor_within_rule_uses_independent_witnesses() {
    use cq_datalog_schedules::views::factor_bindings;
    use cq_datalog_stratify::factor;
    use round::seminaive::source::{self, Program};
    let original: Program = syn::parse_quote! {
        struct Supported;
        relation Seed(x:u32) = (seed);
        relation Edge(a:u32,x:u32) = (edges);
        relation Guard(x:u32,y:u32) = (guard);
        relation Reach(x:u32);
        output Reach;
        Start: Reach(x) :- Seed(x);
        Step: Reach(x) :- Reach(a), Edge(a,x), Reach(b), Edge(b,y), Guard(x,y);
    };
    let edits = Bindings::from([("joins.Step@0..2".into(), "materialize".into())]);
    let pins = |opts, edits| factor_bindings(&opts, original.clone(), edits);
    assert!(pins(syn::parse_quote!(joins, subsets(2, 10)), edits.clone()).is_err());
    assert!(pins(syn::parse_quote!(joins, subsets(2, 9), within_rule), edits.clone()).is_err());
    let opts = || syn::parse_quote!(joins, subsets(2, 10), within_rule);
    let lib = library().unwrap();
    let search = || {
        lib.search::<_, Program, _>(
            (),
            "fn(s) { t <- views::factor[joins, subsets(2, 10), within_rule](s); return t; }",
            || Ok(original.clone()),
        )
        .unwrap()
    };
    assert_eq!(search().replay(&pins(opts(), Bindings::new()).unwrap()).unwrap(), original);
    let mut target = search().replay(&pins(opts(), edits).unwrap()).unwrap();
    let helper = &target.rules[2].head.relation;
    let def: source::Query = syn::parse_quote!(#helper(x) :- Reach(a), Edge(a,x););
    let step: source::Query = syn::parse_quote!(Reach(x) :- #helper(x), #helper(y), Guard(x,y););
    assert_eq!(target.rules[2], def);
    assert_eq!(target.rules[1], step);
    let sites = factor::witnesses(&original, &target).unwrap();
    assert_eq!(sites[&(1, 0)], [0, 1]);
    assert_eq!(sites[&(1, 1)], [2, 3]);
    cq_datalog_stratify::compile(&target).unwrap();
    factor_pair("Within", &original, &target);
    // The round can use H, but its external update cannot join an
    // incoming edge with a hidden old Reach. Recheck the cut after pruning.
    use cq_datalog_stratify::fold_projection::maintenance::Request;
    let request: Request = syn::parse_quote! {
        100000, stored {
            H(x) :- Reach(a), Edge(a,x);
            S(x) :- Seed(x);
            E(x,y) :- Edge(x,y);
            G(x,y) :- Guard(x,y);
        }
        incoming {
            S(x) :- Seed(x);
            E(x,y) :- Edge(x,y);
            G(x,y) :- Guard(x,y);
            R(x) :- Reach(x);
        }
        temporary { S(x) :- Seed(x); E(x,y) :- Edge(x,y); G(x,y) :- Guard(x,y); }
        query { Q(x) :- Reach(a), Edge(a,x); }
    };
    let analysis = request.select_factored(&original, &target).unwrap();
    assert_eq!(analysis.retained, [1, 2, 3]);
    assert!(!analysis.feasible && !analysis.factored);
    assert!(request.compile_factored(&original, &target).is_err());
    let all: Request = syn::parse_quote! {
        100000, stored { S(x) :- Seed(x); E(x,y) :- Edge(x,y); G(x,y) :- Guard(x,y); R(x) :- Reach(x); }
        incoming { S(x) :- Seed(x); E(x,y) :- Edge(x,y); G(x,y) :- Guard(x,y); R(x) :- Reach(x); }
        temporary { S(x) :- Seed(x); E(x,y) :- Edge(x,y); G(x,y) :- Guard(x,y); R(x) :- Reach(x); }
        query { Q(x) :- Reach(x); }
    };
    let with_helper = all.compile_factored(&original, &target).unwrap();
    assert!(with_helper.rules.iter().any(|q| q.head.relation == "Temp0"
        && q.body.iter().any(|item| item.atom().is_some_and(|a| a.relation == "State3"))
        && q.body.iter().any(|item| item.atom().is_some_and(|a| a.relation == "State1"))));
    if let Some(dir) = std::env::var_os("CQ_ROCQ_FACTOR_PAIRS") {
        // Only the EDB interface is supplied here. The two rule bodies,
        // temporary view and its projection come from the serialized pair.
        std::fs::write(std::path::Path::new(&dir).join("Within.round"), r#"
Definition base := [rule [(0,[Some 0])] [0];
                    rule [(1,[Some 0;Some 1])] [0;1];
                    rule [(2,[Some 0;Some 1])] [0;1]].
Definition proposed := hs ++ base.
Definition stored := proposed ++ tl (map snd src).
Example discovered_cut :
  FactoredRound.accepts (by_owner src) stored proposed = true /\
  FactoredRound.accepts (by_owner src) stored base = false /\
  forallb (RecursiveSelection.readable (by_owner src) stored) stored = true.
Proof. vm_compute. repeat split. Qed.
Print Assumptions discovered_cut.
"#).unwrap();
    }
    target.rules[1] = syn::parse_quote!(Reach(x) :- #helper(x), #helper(x), Guard(x,y););
    source::contract::check(&target).unwrap();
    assert!(factor::check(&original, &target).is_err());
    assert!(request.select_factored(&original, &target).is_err());
    assert!(all.compile_factored(&original, &target).is_err());
}

#[test]
fn factor_within_rule_pins_a_proper_subset_of_calls() {
    use cq_datalog_schedules::views::factor_bindings;
    use round::seminaive::source::{self, Program};
    let original: Program = syn::parse_quote! {
        struct Chain;
        relation E(x:u32,y:u32) = (e);
        relation F(x:u32,y:u32) = (f);
        relation A(x:u32,y:u32);
        output A;
        P: A(x,z) :- E(x,a), F(a,b), E(b,c), F(c,d), E(d,e), F(e,z);
    };
    let pins = |arm: &str| factor_bindings(
        &syn::parse_quote!(joins, unordered(2, 21), within_rule),
        original.clone(),
        Bindings::from([("joins.P@0..2".into(), arm.into())]),
    );
    assert!(pins("materialize(P@0..2)").is_err());
    assert!(pins("materialize(P@0..2,P@1..3)").is_err());
    let selected = pins("materialize(P@0..2,P@4..6)").unwrap();
    let target = library().unwrap().search::<_, Program, _>(
        (),
        "fn(s) { t <- views::factor[joins, unordered(2, 21), within_rule](s); return t; }",
        || Ok(original.clone()),
    ).unwrap().replay(&selected).unwrap();
    let helper = &target.rules[1].head.relation;
    let expected: source::Query = syn::parse_quote!(A(x,z) :- #helper(x,b), E(b,c), F(c,d), #helper(d,z););
    assert_eq!(target.rules[0], expected);
    cq_datalog_stratify::factor::check(&original, &target).unwrap();
    factor_pair("WithinSubset", &original, &target);
}

/// The graph of doc/pipeline.md: unrolling repeats the join of two steps,
/// factoring shares it, and factoring again squares the shared relation. The
/// helpers read finished relations only, so no round recomputes them.
#[test]
fn documented_strides_square_a_step_relation_before_the_loop() {
    use round::seminaive::source::{self, Program};
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("#### Taking several steps per round").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0
        .replacen("src <- surface_if_let(tokens);", "", 1)
        .replacen("fn(tokens)", "fn(src)", 1);
    let original: Program = syn::parse_quote! {
        struct Walks;
        relation Start(x:u32,d:u32) = (start);
        relation Step(x:u32,y:u32,v:u32) = (step);
        relation ReachesEnd(y:u32,d:u32,v:u32);
        output ReachesEnd;
        ReachesEnd(y,d,v) :- Start(x,d), Step(x,y,v);
        ReachesEnd(y,d,v) :- ReachesEnd(x,d,v), Step(x,y,v);
    };
    // The base rule takes one step, so rules 1 and 3 are the first with two and four.
    let library = library().unwrap();
    let pair = |rule: usize| format!("{rule}@1..3");
    let mut pins = Bindings::new();
    let target: Program = loop {
        let search = library.search::<_, Program, _>((), &graph, || Ok(original.clone())).unwrap();
        match search.replay(&pins) {
            Ok(target) => break target,
            Err(error) => {
                let text = error.to_string();
                let key = text.split('`').nth(1).unwrap_or_else(|| panic!("{text}")).to_owned();
                let share = key == format!("two.{}", pair(1)) || key == format!("four.{}", pair(3));
                let choice = if share { "materialize" } else { "inline" };
                assert!(pins.insert(key, choice.into()).is_none(), "{text}");
            }
        }
    };
    let graph = source::contract::check(&target).unwrap().graph;
    let helpers = target.declarations[original.declarations.len()..].iter().map(|d| &d.name).collect::<Vec<_>>();
    assert_eq!(helpers.len(), 2);
    for helper in &helpers {
        let i = graph.index(helper).unwrap();
        assert!(!graph.reach[i][i], "a helper is computed once");
        let rules = target.rules.iter().filter(|q| q.head.relation == **helper).collect::<Vec<_>>();
        assert_eq!(rules.len(), 1);
        let reads = rules[0].body.iter().filter_map(|item| item.atom()).map(|a| a.relation.to_string()).collect::<Vec<_>>();
        assert!(reads.len() == 2 && reads[0] == reads[1], "a square: {reads:?}");
    }
    let recursive = target.rules.iter()
        .filter(|q| q.body.iter().any(|item| item.atom().is_some_and(|a| a.relation == "ReachesEnd")))
        .collect::<Vec<_>>();
    assert_eq!(recursive.len(), 1);
    let reads = recursive[0].body.iter().filter_map(|item| item.atom()).map(|a| a.relation.to_string()).collect::<Vec<_>>();
    assert_eq!(reads, ["ReachesEnd".to_owned(), helpers[1].to_string(), helpers[1].to_string()]);
}

#[test]
fn factor_after_reuse_below_negation() {
    use round::seminaive::source::{self, Program};
    let original: Program = syn::parse_quote! {
        struct SignedPaths;
        relation Edge(x:i32,y:i32) = (edges);
        relation Reach(x:i32,y:i32);
        relation Path(x:i32,y:i32);
        relation Extra(x:i32,y:i32);
        relation Visible(x:i32,y:i32);
        output Visible;
        Seed: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*z) :- Reach(x,y), Edge(t,y), Edge(y,z);
        Extend: Path(*x,*z) :- Edge(y,z), Edge(t,x), Reach(x,y);
        More: Reach(*x,*z) :- Path(x,y), Edge(y,z);
        Duplicate: Extra(*x,*z) :- Edge(y,z), Edge(t,x), Reach(x,y);
        Back: Reach(*x,*y) :- Extra(x,y);
        Visible(*x,*y) :- Reach(x,y), !Extra(x,y);
    };
    let library = library().unwrap();
    let run = |graph, input: &Program, pins| {
        library.search::<_, Program, _>((), graph, || Ok(input.clone()))
            .unwrap().replay(&pins).unwrap()
    };
    let projection = ("reuse.Extra".into(), "Path(x,y)".into());
    let join = ("joins.Step@0+2".into(), "materialize".into());
    let middle = run("fn(s) { p <- views::projections[reuse, Path](s); return p; }",
        &original, Bindings::from([projection.clone()]));
    let target = run("fn(s) { p <- views::projections[reuse, Path](s);
        t <- views::factor[joins, unordered(2, 9)](p); return t; }",
        &original, Bindings::from([projection, join.clone()]));
    let factor = |p: &Program| run("fn(s) { t <- views::factor[joins, unordered(2, 9)](s); return t; }",
        p, Bindings::from([join.clone()]));
    assert_eq!(factor(&middle), target);
    factor_pair("Signed", &middle, &target);
    // The second step remains independently valid. Only the joint check
    // can detect that the intermediate projection reversed the edge.
    let mut swapped = middle;
    let i = swapped.rules.iter().position(|q| q.head.relation == "Extra").unwrap();
    swapped.rules[i] = syn::parse_quote!(Extra(y,x) :- Path(x,y););
    source::contract::check(&swapped).unwrap();
    let wrong = factor(&swapped);
    cq_datalog_stratify::factor::check(&swapped, &wrong).unwrap();
    factor_pair("WrongProjection", &swapped, &wrong);
    if let Some(dir) = std::env::var_os("CQ_ROCQ_FACTOR_PAIRS") {
        std::fs::write(std::path::Path::new(&dir).join("Signed.original"),
            original.to_token_stream().to_string()).unwrap();
    }
}

#[test]
fn factor_subsets_replay_without_enumerating_billions_of_subsets() {
    use cq_schedule::policy::{self, Mode, PlanError};
    use round::seminaive::source::Program;
    let mut text = String::from(
        "struct Many;
        relation E(x:u32,y:u32) = (edges);
        relation A(x:u32); output A;",
    );
    for i in 0..32 {
        text.push_str(&format!("R{i}: A(x) :- E(x,y), E(y,z);"));
    }
    let library = library().unwrap();
    let original: Program = syn::parse_str(&text).unwrap();
    let search = || {
        library
            .search::<_, Program, _>(
                (),
                "fn(s) { t <- views::factor[reuse](s); return t; }",
                || Ok(original.clone()),
            )
            .unwrap()
    };
    let chosen = search()
        .replay(&Bindings::from([(
            "reuse.R0@0..2".into(),
            "materialize(R1@0..2,R31@0..2)".into(),
        )]))
        .unwrap();
    let changes: Vec<_> = original
        .rules
        .iter()
        .zip(&chosen.rules)
        .enumerate()
        .filter_map(|(i, (old, new))| (old != new).then_some(i))
        .collect();
    assert_eq!(changes, [1, 31]);
    let result = policy::plan(
        search().constrain(Bindings::new()),
        Mode::Search { limit: 2 },
        |_| Ok(true),
        |_| Ok(()),
        |_| -> Result<(), _> { panic!("published a partial minimum") },
    );
    assert!(matches!(result, Err(PlanError::Limit(2))));
}

fn all_projections<'a>(
    library: &cq_datalog_schedules::Library,
    source: &'a round::seminaive::source::Program,
) -> cq_schedule::symbolic::Search<
    'a,
    round::seminaive::source::Program,
    cq_cost_model::record::ExportError,
> {
    library
        .search::<_, round::seminaive::source::Program, _>(
            (),
            "fn(s) { t <- views::projections[reuse](s); return t; }",
            move || Ok(source.clone()),
        )
        .unwrap()
}

fn projection_trio() -> round::seminaive::source::Program {
    syn::parse_quote! {
        struct Trio;
        relation Seed(x:u32) = (seed);
        relation Link(x:u32,y:u32) = (links);
        relation A(a:u32);
        relation B(b:u32);
        relation C(c:u32);
        output A, B, C;
        A0: A(x) :- Seed(x);
        B0: B(x) :- Seed(x);
        C0: C(x) :- Seed(x);
        AA: A(y) :- A(x), Link(x,y);
        BA: B(y) :- A(x), Link(x,y);
        CA: C(y) :- A(x), Link(x,y);
        AB: A(y) :- B(x), Link(x,y);
        BB: B(y) :- B(x), Link(x,y);
        CB: C(y) :- B(x), Link(x,y);
        AC: A(y) :- C(x), Link(x,y);
        BC: B(y) :- C(x), Link(x,y);
        CC: C(y) :- C(x), Link(x,y);
    }
}

// Reconstruct the selected edges from actual emitted rules, independently
// of the compiler's site order, cycle test and canonical body numbers.
fn emit_forest(
    proof: &mut String,
    case: usize,
    original: &round::seminaive::source::Program,
    selected: &round::seminaive::source::Program,
) {
    use round::seminaive::source::BodyItem;
    use std::fmt::Write;
    let mut encode = encode_rules(original);
    let mut parent = std::collections::BTreeMap::new();
    let mut kept = std::collections::BTreeMap::<usize, Vec<String>>::new();
    let mut edges = Vec::new();
    let id = |name: &syn::Ident| {
        original
            .declarations
            .iter()
            .position(|d| d.name == *name)
            .unwrap()
    };
    for (q, label) in selected.rules.iter().zip(&selected.labels) {
        if label.is_some() {
            kept.entry(id(&q.head.relation)).or_default().push(encode(q));
            continue;
        }
        assert_eq!(q.body.len(), 1);
        let BodyItem::Positive { atom } = &q.body[0] else {
            panic!()
        };
        let c = id(&q.head.relation);
        let p = id(&atom.relation);
        assert!(parent.insert(c, p).is_none());
        let mut clauses = |owner: usize, removed: bool| {
            original
                .rules
                .iter()
                .zip(&original.labels)
                .filter(|(r, l)| {
                    id(&r.head.relation) == owner && (!removed || !selected.labels.contains(l))
                })
                .map(|(r, _)| encode(r))
                .collect::<Vec<_>>()
                .join(";")
        };
        let producers = clauses(p, false);
        let removed = clauses(c, true);
        let slots = q
            .head
            .args
            .iter()
            .map(|arg| atom.args.iter().position(|a| a == arg).unwrap().to_string())
            .collect::<Vec<_>>()
            .join(";");
        edges.push(format!("edge {c} {p} [{slots}] [{producers}] [{removed}]"));
    }
    let mut ranks = String::new();
    for &c in parent.keys() {
        let mut rank = 0;
        let mut at = c;
        while let Some(next) = parent.get(&at) {
            rank += 1;
            assert!(rank <= parent.len());
            at = *next;
        }
        write!(ranks, "| {c} => {rank} ").unwrap();
    }
    writeln!(
        proof,
        "Definition edges{case} : list reuse_edge := [{}].",
        edges.join(";")
    )
    .unwrap();
    let mut clauses = String::new();
    for (k, rules) in kept {
        write!(clauses, "| {k} => [{}] ", rules.join(";")).unwrap();
    }
    writeln!(proof, "Definition kept{case} (k : nat) : list clause := match k with {clauses}| _ => [] end.
Definition order{case} (x : nat) := match x with {ranks}| _ => 0 end.
Theorem forest{case} : program_law kept{case} edges{case}.
Proof. apply (checked_program order{case}); vm_compute; reflexivity. Qed.
Theorem contextual{case} : reuse_law kept{case} edges{case}.
Proof. apply (reuse_certificate order{case}); vm_compute; reflexivity. Qed.").unwrap();
}

fn trio_receipt(a: &str, b: &str, c: &str) -> Bindings {
    Bindings::from([
        ("reuse.A".into(), a.into()),
        ("reuse.B".into(), b.into()),
        ("reuse.C".into(), c.into()),
    ])
}

#[test]
fn projections_discover_exactly_the_acyclic_reuse_forests() {
    const A: &str = "A(a)";
    const B: &str = "B(b)";
    const C: &str = "C(c)";
    let original = projection_trio();
    let library = library().unwrap();
    let search = || all_projections(&library, &original);
    let mut expected = Vec::new();
    let mut proof = String::from("From Stdlib Require Import List.\nFrom Calculus Require Import ProjectionRules Stratified.\nImport ListNotations.\n");
    let certificate = std::env::var_os("CQ_ROCQ_PROJECTION_FOREST");
    for a in ["inline", B, C] {
        for b in ["inline", A, C] {
            for c in ["inline", A, B] {
                let receipt = trio_receipt(a, b, c);
                let replay = search().replay(&receipt);
                if matches!(
                    [a, b, c],
                    [B, A, _] | [C, _, A] | [_, C, B] | [B, C, A] | [C, A, B]
                ) {
                    assert!(replay.is_err(), "accepted cycle {receipt:?}");
                    continue;
                }
                // Fold leaves first: in either direction of a chain the middle
                // relation must still have its original arms when read.
                let mut folds = [("A", A, a), ("B", B, b), ("C", C, c)];
                folds.sort_unstable_by_key(|(_, name, _)| [a, b, c].contains(name));
                let mut manual = original.clone();
                for (consumer, _, arm) in folds {
                    if arm != "inline" {
                        manual = cq_datalog_configuration::passes::fold_projection(
                            &manual,
                            format!("{consumer}, {arm}").parse().unwrap(),
                        )
                        .unwrap();
                    }
                }
                let actual = replay.unwrap();
                assert_eq!(actual, manual, "{receipt:?}");
                if certificate.is_some() {
                    emit_forest(&mut proof, expected.len(), &original, &actual);
                }
                expected.push(manual);
            }
        }
    }
    assert_eq!(expected.len(), 16);
    if let Some(path) = certificate {
        std::fs::write(path, proof).unwrap();
    }
    search()
        .select(&Bindings::new(), |program| {
            let i = expected.iter().position(|p| p == program).unwrap();
            expected.swap_remove(i);
            Ok(())
        })
        .unwrap();
    assert!(expected.is_empty());

    // Either producer for C would close a cycle, but its site is still active.
    let mut partial = trio_receipt(B, C, "inline");
    partial.remove("reuse.C");
    assert!(search().replay(&partial).is_err());
    let (receipt, _) = search().select(&partial, |_| Ok(())).unwrap();
    assert_eq!(receipt, trio_receipt(B, C, "inline"));
}

#[test]
fn projections_keep_an_unsupported_arm_only_on_the_consumer_side() {
    let mut original = projection_trio();
    original
        .rules
        .push(syn::parse_quote!(C(x) :- Seed(x), where x > 0;));
    original.labels.push(Some(syn::parse_quote!(Filtered)));
    let library = library().unwrap();
    let search = || all_projections(&library, &original);
    let mut visited = 0;
    search()
        .select(&Bindings::new(), |_| {
            visited += 1;
            Ok(())
        })
        .unwrap();
    // A and B have three acyclic combinations; C can use either or neither.
    assert_eq!(visited, 9);
    for receipt in [
        trio_receipt("C(c)", "inline", "inline"),
        trio_receipt("inline", "C(c)", "inline"),
    ] {
        assert!(search().replay(&receipt).is_err());
    }
    let folded = search()
        .replay(&trio_receipt("inline", "A(a)", "B(b)"))
        .unwrap();
    let first =
        cq_datalog_configuration::passes::fold_projection(&original, quote!(C, B(b))).unwrap();
    let manual =
        cq_datalog_configuration::passes::fold_projection(&first, quote!(B, A(a))).unwrap();
    assert_eq!(folded, manual);
    assert_eq!(folded.rules.last(), original.rules.last());
    assert_eq!(folded.labels.last(), original.labels.last());
}

#[test]
fn projections_do_not_offer_a_matching_producer_in_another_component() {
    let original = syn::parse_quote! {
        struct Separate;
        relation Seed(x:u32) = (seed);
        relation Link(x:u32,y:u32) = (links);
        relation A(a:u32);
        relation B(b:u32);
        output A, B;
        A(x) :- Seed(x);
        A(y) :- A(x), Link(x,y);
        B(x) :- Seed(x);
        B(y) :- A(x), Link(x,y);
        B(y) :- B(x), Link(x,y);
    };
    let library = library().unwrap();
    let search = || all_projections(&library, &original);
    assert_eq!(search().replay(&Bindings::new()).unwrap(), original);
    for arm in ["inline", "A(a)"] {
        let receipt = Bindings::from([("reuse.B".into(), arm.into())]);
        assert!(search().replay(&receipt).is_err());
    }
}

#[test]
fn projections_combine_independent_components_without_admitting_cycles() {
    let original = syn::parse_quote! {
        struct Pairs;
        relation Seed(x:u32) = (seed);
        relation Link(x:u32,y:u32) = (links);
        relation A(a:u32);
        relation B(b:u32);
        relation C(c:u32);
        relation D(d:u32);
        output A, B, C, D;
        A(x) :- Seed(x);
        B(x) :- Seed(x);
        C(x) :- Seed(x);
        D(x) :- Seed(x);
        A(y) :- A(x), B(x), Link(x,y);
        B(y) :- A(x), B(x), Link(x,y);
        C(y) :- C(x), D(x), Link(x,y);
        D(y) :- C(x), D(x), Link(x,y);
    };
    let library = library().unwrap();
    let search = || all_projections(&library, &original);
    let mut visited = 0;
    search()
        .select(&Bindings::new(), |_| {
            visited += 1;
            Ok(())
        })
        .unwrap();
    assert_eq!(visited, 9);
    let mut receipt = trio_receipt("B(b)", "inline", "D(d)");
    receipt.insert("reuse.D".into(), "inline".into());
    let folded = search().replay(&receipt).unwrap();
    let first =
        cq_datalog_configuration::passes::fold_projection(&original, quote!(A, B(b))).unwrap();
    let manual =
        cq_datalog_configuration::passes::fold_projection(&first, quote!(C, D(d))).unwrap();
    assert_eq!(folded, manual);
    receipt.insert("reuse.B".into(), "A(a)".into());
    receipt.insert("reuse.D".into(), "C(c)".into());
    assert!(search().replay(&receipt).is_err());
}

const PATHS: &str = "
    struct Paths;
    relation Edge(x:i32,y:i32) = (edges);
    relation Reach(x:i32,y:i32);
    output Reach;
    Seed: Reach(*x,*y) :- Edge(x,y);
    Extend: Reach(*x,*z) :- Reach(x,y), Edge(y,z);
";

const DEVICE_GRAPH: &str = "fn(src) {
    d <- surface_if_let(src);
    s <- stratify(d);
    v <- specialize(s);
    i <- seminaive[driver(delta_first);](v);
    l <- storage(i);
    ordered <- canonical[ordered](l);
    device <- device_storage[ratio(8)](ordered);
    rounds <- fork[
        cq = pipeline {
            ::mini_linq::passes::plan,
            ::mini_linq::passes::index_demands,
            ::mini_linq::passes::lower,
            ::cq_gpu_sequence::capture_constants,
            ::mini_linq::passes::select,
            ::cq_gpu_datalog::bind_inputs,
            ::cq_gpu_sequence::bind_runs,
            ::cq_gpu_sequence::select_catalog,
            ::mini_linq::passes::represent,
            ::cq_gpu_sequence::stage,
            ::mini_linq::passes::sequence,
            ::cq_gpu_sequence::decompose,
            ::cq_gpu_sequence::machine_grade,
            ::cq_gpu_sequence::translate_arena
        };
        plan = 0;
        lower = 2;
        terminals = [::cq_gpu_sequence::translate_arena => batch];
    ](device);
    bound <- bind_round[binding = ::cq_gpu_datalog::bind_inputs, head_cursor](rounds);
    return bound;
}";

const PARALLEL_GRAPH: &str = "fn(src) {
    d <- surface_if_let(src);
    s <- stratify(d);
    v <- specialize(s);
    i <- seminaive[driver(delta_first);](v);
    l <- storage(i);
    keyed <- hasher[keyed](l);
    shards <- shard_storage[layouts(sharded)](keyed);
    rounds <- fork(shards);
    waves <- schedule[by_head, grain(32)](rounds);
    scans <- scan_policy[[{ variant { 1 } grain { 7 } inline_below { 9 } }]](waves);
    tasks <- partition[threshold = 17, grain = 5](scans);
    return tasks;
}";

#[test]
fn device_export_checks_the_recorded_binding_and_only_interprets_the_prefix() {
    let compiler = std::rc::Rc::new(host::compiler().unwrap());
    let lib = cq_datalog_schedules::with_compiler(compiler.clone()).unwrap();
    let build = lib.compile_graph::<proc_macro2::TokenStream, Program, _>((), DEVICE_GRAPH).unwrap();
    let mut program = build(PATHS.parse().unwrap()).unwrap();
    let export = |p: &Program| host::export(&compiler, PATHS, p, Configuration { target: Target::Gpu, ..cpu() });
    let input = export(&program).unwrap();
    input.check().unwrap();
    let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { unreachable!() };
    let recorded: Program = syn::parse_str(round).unwrap();
    cq_gpu_datalog_core::bindings::check(&recorded).unwrap();
    assert_eq!(recorded, program);
    assert!(host::export(&compiler, PATHS, &program, cpu()).is_err());

    let child = "fn(r) { z <- rule::physical[Seed, seed, fn(x) { return x; }](r); return z; }";
    let project = lib.search::<_, Program, _>((), child, || Ok(recorded.clone())).unwrap();
    assert!(project.replay(&Bindings::new()).unwrap_err().to_string().contains("host rule"));

    let slot = program.holes[0].binding.unwrap();
    program.holes[0].binding = Some(slot + 1);
    assert!(export(&program).unwrap_err().to_string().contains("binding invocation"));
    program.holes[0].binding = None;
    assert!(export(&program).unwrap_err().to_string().contains("missing GPU binding"));
    program.holes[0].binding = Some(slot);
    let plan = program.holes[0].plan.unwrap();
    program.holes[0].pipeline.passes[plan].path = syn::parse_quote!(other::plan);
    assert!(export(&program).unwrap_err().to_string().contains("unregistered compiler step"));
}

#[test]
fn parallel_export_observes_partitioned_scans_not_the_serial_queue() {
    let compiler = std::rc::Rc::new(host::compiler().unwrap());
    let lib = cq_datalog_schedules::with_compiler(compiler.clone()).unwrap();
    let build = lib.compile_graph::<proc_macro2::TokenStream, cq_datalog_partition::ShardedProgram, _>(
        (), PARALLEL_GRAPH,
    ).unwrap();
    let mut program = build(PATHS.parse().unwrap()).unwrap().round;
    let export = |p: &Program| host::export(&compiler, PATHS, p, Configuration { target: Target::CpuPar, ..cpu() });
    let input = export(&program).unwrap();
    input.check().unwrap();
    assert!(!program.execution.is_empty());
    for task in &program.execution {
        let normal: round::cq::Program = syn::parse_str(&input.holes[task.hole].normalized_cq).unwrap();
        assert!(normal.declarations.iter().any(|decl| decl.name == task.binding));
    }
    assert!(host::export(&compiler, PATHS, &program, cpu()).is_err());
    assert!(host::export(&compiler, PATHS, &program, Configuration { target: Target::Gpu, ..cpu() }).is_err());
    let hole = &mut program.holes[0];
    hole.binding = Some(hole.lower + 1);
    assert!(export(&program).unwrap_err().to_string().contains("cannot have a device binding"));
}

// DDisasm-inspired live-variable and definition propagation across strata.
fn analysis() -> Program {
    let build = library()
        .unwrap()
        .compile_graph::<proc_macro2::TokenStream, Program, _>(
            (),
            "fn(src) { d <- surface_if_let(src); s <- stratify(d); v <- specialize(s);
         i <- seminaive[driver(delta_first);](v); l <- storage(i); r <- fork(l); return r; }",
        )
        .unwrap();
    build(quote! {
        struct DefUse;
        relation Next(b:u32,c:u32) = (next);
        relation Killed(b:u32,v:u32) = (killed);
        relation Use(b:u32,p:u32,v:u32) = (uses);
        relation Last(b:u32,d:u32,v:u32) = (last);
        relation Live(b:u32,v:u32,q:u32);
        relation Prior(p:u32,b:u32,v:u32);
        relation DefUseAt(d:u32,v:u32,p:u32);
        output DefUseAt;
        Start: Live(*b,*v,*p) :- Use(b,p,v);
        Propagate: Live(*b,*v,*p) :- Next(b,c), Live(c,v,p), !Killed(b,v);
        Follow: Prior(*p,*c,*v) :- Use(b,p,v), Next(b,c), Live(c,v,_);
        Def: DefUseAt(*d,*v,*p) :- Last(b,d,v), Live(b,v,p);
        L1003: DefUseAt(*d,*v,*q) :- Prior(p,b,v), DefUseAt(d,v,p), Live(b,v,q);
    })
    .unwrap()
}

const NESTED: &str = "fn(r) {
    v <- rule::structures[L1003, delta(DefUseAt), access <- {default, buffered}; match access {
        default => { fn(x) { return x; } }
        buffered => { fn(x) { y <- cq::lookahead[batch(32)](x); return y; } }
    }](r);
    return v;
}";

#[test]
fn region_lowers_physical_to_the_same_checked_structures_residual() {
    use cq_stage_schedule::RegionInput;
    use cq_lang_structures::physical::Program as Physical;
    use cq_schedule::contract::Pass;

    let mut compiler = host::compiler().unwrap();
    compiler.region::<Physical, host::StructuresBoundary>("selection").unwrap();
    compiler.region::<cq_lang_ix::ra::Program, host::PhysicalBoundary>("early").unwrap();
    assert!(compiler.region::<Physical, host::PhysicalBoundary>("invalid").is_err());
    let mut lib = cq_datalog_schedules::with_compiler(compiler).unwrap();
    lib.pass::<RegionInput<Physical>, Realization, (), _>("select_for_rule", |_, args| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        Ok(|_: &(), _: &mut ()| {
            Ok(Pass::checked(
                |_, input: &RegionInput<Physical>| Ok(input.program.check()?),
                |input, _| {
                    let (p, s) = cq_structure_selection::compile_with_consumer(
                        &input.program, Default::default(), input.consumer.as_ref(),
                    )?;
                    Ok(Realization::new(p, s))
                },
                |_, _, result| Ok(result.check()?),
            ))
        })
    }).unwrap();
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("To schedule **across** stages").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("```").unwrap().0;
    let parent = analysis();
    let run = |source, receipt: &Bindings| {
        lib.search::<_, Program, _>((), source, || Ok(parent.clone())).unwrap().replay(receipt)
    };
    let reference = run(NESTED, &[("access".into(), "buffered".into())].into()).unwrap();
    assert_ne!(reference, parent);
    let selected = run(graph, &Bindings::new()).unwrap();
    assert_eq!(selected, reference);
    assert_eq!(selected.to_token_stream().to_string(), reference.to_token_stream().to_string());
    let wrong = graph.replace("rule::selection", "rule::early");
    assert!(lib.search::<Program, Program, _>((), &wrong, || panic!("link first")).is_err());
}

#[test]
fn ranking_sees_the_whole_round_and_replay_changes_just_the_selected_version() {
    let lib = library().unwrap();
    let parent = analysis();
    let search = || {
        lib.search::<_, Program, _>((), NESTED, || Ok(parent.clone()))
            .unwrap()
    };
    let mut visits = 0;
    let (receipt, chosen) = search()
        .select(&Bindings::new(), |result| {
            visits += 1;
            round::check_rewrite(&parent, result)?;
            Ok(result == &parent) // prefer a changed implementation, independent of arm names
        })
        .unwrap();
    assert_eq!(visits, 2);
    assert_eq!(receipt["access"], "buffered");
    assert_eq!(search().replay(&receipt).unwrap(), chosen);
    assert_eq!(
        search()
            .replay(&[("access".into(), "default".into())].into())
            .unwrap(),
        parent
    );
    let updates: Vec<_> = chosen
        .holes
        .iter()
        .zip(&parent.holes)
        .filter(|(x, y)| x != y)
        .collect();
    assert_eq!(updates.len(), 1);
    let (after, before) = updates[0];
    let facts = before.planning.as_ref().unwrap();
    assert_eq!(facts.rule, "L1003");
    assert_eq!(facts.delta, Some(1));
    assert_eq!(after.planning, before.planning);
    assert_eq!(after.cq, before.cq);
    assert!(search().replay(&Bindings::new()).is_err());
    let printed = chosen.to_token_stream();
    let loaded = syn::parse2::<Program>(printed).unwrap();
    let reenter = "fn(r) { z <- rule::structures[L1003, delta(DefUseAt), fn(x) { return x; }](r); return z; }";
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), reenter, || Ok(p.clone()))
            .unwrap()
            .replay(&Bindings::new())
    };
    assert_eq!(replay(&loaded).unwrap(), loaded);
    let mut stale = loaded;
    let pass = stale
        .holes
        .iter_mut()
        .flat_map(|h| &mut h.pipeline.passes)
        .find(|op| op.path == syn::parse_quote!(::cq_datalog::passes::restore_structures))
        .unwrap();
    pass.arguments = quote!("old";);
    assert!(
        replay(&stale)
            .unwrap_err()
            .to_string()
            .contains("changed since scheduling")
    );
}

#[test]
fn dependent_provider_search_replays_both_boundaries_and_rejects_stale_physical() {
    let lib = library().unwrap();
    let parent = analysis();
    let graph = "fn(r) {
        p <- rule::physical[L1003, delta(DefUseAt@1), fn(x) {
            y <- cq::materialize(x); return y;
        }](r);
        z <- rule::structures[L1003, delta(DefUseAt), index <- {default, runs}; match index {
            default => { fn(x) { return x; } }
            runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
        }](p);
        return z;
    }";
    let search = || {
        lib.search::<_, Program, _>((), graph, || Ok(parent.clone()))
            .unwrap()
    };
    let mut candidates = Vec::new();
    let (pins, best) = search()
        .select(&Bindings::new(), |candidate| {
            round::check_rewrite(&parent, candidate)?;
            candidates.push(candidate.clone());
            Ok(candidate
                .holes
                .iter()
                .map(|h| h.pipeline.passes.len())
                .sum::<usize>())
        })
        .unwrap();
    assert_eq!(candidates.len(), 2);
    assert_ne!(candidates[0], candidates[1]);
    assert_eq!(search().replay(&pins).unwrap(), best);
    let chosen = search()
        .replay(&[("index".into(), "runs".into())].into())
        .unwrap();
    let mut loaded = syn::parse2::<Program>(chosen.to_token_stream()).unwrap();
    let reenter = "fn(r) { z <- rule::structures[L1003, delta(DefUseAt), fn(x) { return x; }](r); return z; }";
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), reenter, || Ok(p.clone()))
            .unwrap()
            .replay(&Bindings::new())
    };
    assert_eq!(replay(&loaded).unwrap(), loaded);
    let pass = loaded
        .holes
        .iter_mut()
        .flat_map(|h| &mut h.pipeline.passes)
        .find(|op| op.path == syn::parse_quote!(::cq_datalog::passes::restore_physical))
        .unwrap();
    pass.arguments = quote!("stale";);
    assert!(
        replay(&loaded)
            .unwrap_err()
            .to_string()
            .contains("Physical input changed")
    );
}

#[test]
fn one_parameter_can_control_two_boundaries_without_cross_products() {
    let parent = analysis();
    let lib = library().unwrap();
    let program = "policy <- {native, local};
        fn(r) {
            p <- rule::physical[L1003, delta(DefUseAt), match policy {
                native => { fn(x) { return x; } }
                local => { fn(x) { y <- cq::materialize(x); return y; } }
            }](r);
            z <- rule::structures[L1003, delta(DefUseAt), match policy {
                native => { fn(x) { return x; } }
                local => {
                    layout <- {ordinary, runs};
                    match layout {
                        ordinary => { fn(x) { return x; } }
                        runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
                    }
                }
            }](p);
            return z;
        }";
    let space = || {
        lib.search::<_, Program, _>((), program, || Ok(parent.clone()))
            .unwrap()
    };
    let mut results = Vec::new();
    space()
        .select(&Bindings::new(), |p| {
            results.push(p.clone());
            Ok(())
        })
        .unwrap();
    let native = Bindings::from([("policy".into(), "native".into())]);
    let local = Bindings::from([("policy".into(), "local".into())]);
    let runs = Bindings::from([("layout".into(), "runs".into())]);
    let (receipt, selected) = space().select(&runs, |_| Ok(())).unwrap();
    assert_eq!(receipt["policy"], "local");
    assert_eq!(space().replay(&native).unwrap(), parent);
    assert_eq!(space().replay(&receipt).unwrap(), selected);
    assert!(space().replay(&local).is_err());
    let mut extra = native;
    extra.extend(runs);
    assert!(space().replay(&extra).is_err());
    assert_eq!(results.len(), 3);
    assert!(results.contains(&parent) && results.contains(&selected));
    assert_ne!(selected, parent);
    assert_eq!(
        results
            .iter()
            .filter(|p| **p != parent && **p != selected)
            .count(),
        1
    );
}

#[test]
fn compiler_links_by_checked_ports_not_the_position_or_last_identifier() {
    use cq_datalog_schedules::with_compiler;
    use round::cq;
    let mut parent = analysis();
    let hole = parent
        .holes
        .iter()
        .position(|h| h.planning.as_ref().is_some_and(|p| p.rule == "L1003"))
        .unwrap();
    let h = &mut parent.holes[hole];
    h.pipeline
        .passes
        .insert(0, syn::parse_quote!(::mini_linq::passes::observe_cq));
    h.plan = h.plan.map(|i| i + 1);
    h.lower += 1;
    parent.check().unwrap();
    let mut custom = host::compiler().unwrap();
    let observe = |x: &cq::Program, args, _: &mut cq_stage_schedule::Context| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        Ok(x.clone())
    };
    let path: syn::Path = syn::parse_quote!(::mini_linq::passes::observe_cq);
    custom.stages.step(path.clone(), observe).unwrap();
    assert!(custom.stages.step(path, observe).is_err());
    let lib = with_compiler(custom).unwrap();
    let replay = |p: &Program| {
        lib.search::<_, Program, _>((), NESTED, || Ok(p.clone()))
            .unwrap()
            .replay(&[("access".into(), "buffered".into())].into())
    };
    let scheduled = replay(&parent).unwrap();
    assert_ne!(scheduled, parent);
    assert_eq!(scheduled.holes[hole].lower, parent.holes[hole].lower);
    parent.holes[hole].pipeline.passes[0] = syn::parse_quote!(other::observe_cq);
    assert!(
        replay(&parent)
            .unwrap_err()
            .to_string()
            .contains("unregistered compiler step")
    );
    parent.holes[hole].pipeline.passes[0] = syn::parse_quote!(::mini_linq::passes::select);
    assert!(
        replay(&parent)
            .unwrap_err()
            .to_string()
            .contains("input type mismatch")
    );
}

#[test]
fn selected_prefix_controls_storage_and_final_coverage() {
    use cq_datalog_configuration::passes;
    use cq_datalog_schedules::with_compiler;
    use round::{cq, demands};
    let mut compiler = host::compiler().unwrap();
    // The two application implementations choose opposite join orders.
    // Both lower through MiniLinq's actual checked CQ / VO / RA passes.
    for (path, reverse) in [
        (syn::parse_quote!(app::forward), false),
        (syn::parse_quote!(app::backward), true),
    ] {
        compiler.stages.step(path, move |source: &cq::Program, args, ctx| {
            let mut atoms: Vec<_> = source.query.body.iter().enumerate().filter_map(|(i, item)| {
                let cq::BodyItem::Positive { atom } = item else { return None };
                let name = &atom.relation;
                let pos = syn::Index::from(i);
                Some(quote!(#name @ #pos))
            }).collect();
            if reverse { atoms.reverse(); }
            let opts = syn::parse2(quote!(no_reduce, order(#(#atoms),*), #args))?;
            let (cq, vo) = cq_planning::prefix_valuation(source, &opts)?;
            let input = passes::Ordering::new(cq, vo);
            let mut planning = None;
            let algebra = passes::lower_valuation(&input, quote!(), &mut planning)?;
            ctx.report(|| demands::from_algebra(
                &algebra, &input.cq, &input.valuation, &planning.as_ref().unwrap().steps,
            ))?;
            ctx.planning = planning;
            ctx.report(|| Ok(input))?;
            Ok(algebra)
        }).unwrap();
    }
    compiler.stages.step(syn::parse_quote!(app::unreported), |source: &cq::Program, args, _| {
        cq_planning::compile_prefix(source, &syn::parse2(args)?)
    }).unwrap();
    let compiler = std::rc::Rc::new(compiler);
    let lib = with_compiler(std::rc::Rc::clone(&compiler)).unwrap();
    let input: round::seminaive::source::Program = syn::parse_quote! {
        struct Joins;
        relation Left(a:i32) = (left);
        relation Pair(a:i32,b:i32) = (pairs);
        relation Right(b:i32) = (right);
        relation Out(a:i32,b:i32);
        output Out;
        First: Out(*a,*b) :- Left(a), Pair(a,b), Right(b);
        Second: Out(*a,*b) :- Left(a), Pair(a,b), Right(b);
    };
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Lookup requirements of a selected join").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0;
    let run = |graph| lib.compile_graph::<_, Program, _>((), graph).unwrap()(input.clone());
    let result = run(graph).unwrap();
    let source = input.to_token_stream().to_string();
    let export = |program: &Program| host::export(&compiler, &source, program, cpu());
    let mixed = export(&result).unwrap();
    mixed.check().unwrap();
    let mut invalid = result.clone();
    let second = &mut invalid.holes[1];
    let plan = second.plan.unwrap();
    second.pipeline.passes[plan].path = syn::parse_quote!(unknown::backward);
    assert!(export(&invalid).unwrap_err().to_string().contains("unregistered compiler step"));
    invalid.holes[1].pipeline.passes[plan].path = syn::parse_quote!(app::unreported);
    assert!(export(&invalid).unwrap_err().to_string().contains("did not report a checked valuation"));
    for (variant, key) in [(0, 0), (1, 1)] {
        let demand = result.storage.demands.iter()
            .find(|d| d.variant == variant && d.relation == "Pair").unwrap();
        assert_eq!(demand.columns, [key]);
        assert_eq!(result.storage.layouts[demand.index].columns[0], key);
    }
    let changed = graph.replacen("app::backward", "app::forward", 1);
    assert!(run(&changed).unwrap_err().to_string().contains("CK-DL-LookupDemand"));
    let unknown = graph.replace("app::backward", "unknown::backward");
    assert!(run(&unknown).unwrap_err().to_string().contains("unregistered compiler step"));
    let missing = graph.replace("app::backward", "app::unreported");
    assert!(run(&missing).unwrap_err().to_string().contains("did not report lookup"));

    // Price the joint result: the same Pair access in both rules shares
    // one layout. Neither compiler step needs to know the other's order.
    let shared = graph.replace("app::backward", "app::forward");
    let alternatives = format!("order <- {{mixed, shared}}; match order {{
        mixed => {{ {graph} }} shared => {{ {shared} }}
    }}");
    let search = || lib.search::<_, Program, _>((), &alternatives, || Ok(input.clone())).unwrap();
    let price = |p: &Program| Ok(p.storage.layouts.iter().filter(|l| l.relation == "Pair").count());
    let (receipt, winner) = search().select(&Bindings::new(), price).unwrap();
    assert_eq!(receipt["order"], "shared");
    assert_eq!(price(&winner).unwrap(), 1);
    let shared = export(&winner).unwrap();
    // Fork may also rename layouts; compare actual source read order,
    // not just different serialized identifiers.
    let forward = |hole: &record::Hole| {
        hole.occurrences[0].vo_steps[0] < hole.occurrences[2].vo_steps[0]
    };
    assert!(forward(&mixed.holes[0]));
    assert!(!forward(&mixed.holes[1]));
    assert!(forward(&shared.holes[1]));
    assert_ne!(mixed.holes[1].checked_vo, shared.holes[1].checked_vo);
    assert_eq!(price(&result).unwrap(), 2);
    assert_eq!(search().replay(&receipt).unwrap(), winner);
    let forced = Bindings::from([("order".into(), "mixed".into())]);
    assert_eq!(search().select(&forced, price).unwrap().1, result);
}

#[test]
fn child_is_typed_when_linked_and_checked_against_its_parent_when_run() {
    let mut lib = library().unwrap();
    let wrong = NESTED.replace("cq::lookahead[batch(32)]", "specialize");
    assert!(
        lib.search::<Program, Program, _>((), &wrong, || panic!("not linked"))
            .is_err()
    );
    let parent = analysis();
    for invalid in [
        "L1003, seed",
        "Missing, seed",
        "L1003, delta(Live)",
        "L1003, delta(DefUseAt@0)",
    ] {
        let graph = NESTED.replace("L1003, delta(DefUseAt)", invalid);
        assert!(
            lib.search::<_, Program, _>((), &graph, || Ok(parent.clone()))
                .unwrap()
                .replay(&[("access".into(), "default".into())].into())
                .is_err(),
            "{invalid}"
        );
    }
    // Even an independently registered optimizer that returns a well-formed
    // but unrelated realization cannot change the calling query's Physical.
    lib.optimization::<Realization, Realization, ()>("foreign", |_, _| {
        Ok(cq_schedule::contract::Optimization::checked(
            |_, source: &Realization| Ok(source.check()?),
            |_, _, _| {
                let physical: cq_lang_structures::physical::Program = syn::parse_quote!(physical {
                    relation Other(a:i64); r = pipe rename Other {a -> z};
                    result = let canon project r keep {z}; return result as answer(z);
                });
                cq_schedule::symbolic::Search::pure(physical)
            },
            |_, _, physical| Ok(physical.check()?),
            |physical, _| {
                let annotations = cq_structure_selection::compile(&physical)?;
                Ok(Realization::new(physical, annotations))
            },
            |_, _, _, other| Ok(other.check()?),
        ))
    })
    .unwrap();
    let graph = NESTED.replace("cq::lookahead[batch(32)]", "foreign");
    assert!(
        lib.search::<_, Program, _>((), &graph, || Ok(parent.clone()))
            .unwrap()
            .replay(&[("access".into(), "buffered".into())].into())
            .is_err()
    );
}
