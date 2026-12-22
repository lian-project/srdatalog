use super::*;
use std::fmt::Write;

// Serialize the resolved clauses, not a second hand-encoded example. Rocq
// recomputes the selected list, reader and temporary-view test independently.
fn clauses(arms: &[Arm]) -> String {
    fn vars(xs: &[usize]) -> String {
        format!("{:?}", xs).replace(',', ";")
    }
    let mut text = String::from("[");
    for (j, arm) in arms.iter().enumerate() {
        if j != 0 {
            text.push(';');
        }
        text.push_str("rule [");
        for (k, (i, xs)) in arm.body.iter().enumerate() {
            if k != 0 {
                text.push(';');
            }
            write!(text, "atom {i} {}", vars(xs)).unwrap();
        }
        write!(text, "] {}", vars(&arm.output)).unwrap();
    }
    text.push(']');
    text
}

// Re-read the published rules, not the witness buffers. Dense input slots
// depend on the block: Old ++ Batch, State alone, or Temp alone.
fn emitted(out: &mut String, program: &Program, result: &Selection, p: &Problem) {
    let source::Analysis {
        graph, positions, ..
    } = source::contract::check(program).unwrap();
    let count = result.retained.len();
    let names = |prefix: &str, n| {
        (0..n)
            .map(|i| positions[&format!("{prefix}{i}")])
            .collect::<Vec<_>>()
    };
    let state = names("State", count);
    let temps = names(
        "Temp",
        if result.factored {
            p.temporary.len()
        } else {
            0
        },
    );
    let mut inputs = names("Old", count);
    inputs.extend(names("Batch", p.incoming.len()));
    let answer = positions["Answer"];
    let empty = |n| (0..n).map(|_| Vec::new()).collect::<Vec<Vec<Arm>>>();
    let (mut updates, mut round, mut private) = (empty(count), empty(count), empty(temps.len()));
    let mut reader = Vec::new();
    for (i, q) in program.rules.iter().enumerate() {
        let mut a = arm(i, q, &graph).unwrap();
        let owner = graph.index(&q.head.relation).unwrap();
        let (block, from) = if owner == answer {
            (&mut reader, &state)
        } else if let Some(j) = temps.iter().position(|&k| k == owner) {
            (&mut private[j], &state)
        } else {
            let j = state.iter().position(|&k| k == owner).unwrap();
            if inputs.contains(&a.body[0].0) {
                (&mut updates[j], &inputs)
            } else {
                (&mut round[j], if result.factored { &temps } else { &state })
            }
        };
        for (r, _) in &mut a.body {
            *r = from.iter().position(|k| k == r).unwrap();
        }
        block.push(a);
    }
    for (name, unions) in [("seeds", updates), ("aux", private), ("recursive", round)] {
        let body = unions
            .iter()
            .map(|xs| clauses(xs))
            .collect::<Vec<_>>()
            .join(";");
        writeln!(out, "Definition {name} : list (list clause) := [{body}].").unwrap();
    }
    let (first, last) = if result.factored {
        (
            "readers kept (next prog) cut",
            "readers cut (fun v => [v]) kept",
        )
    } else {
        ("[]", "readers kept (consequences prog) kept")
    };
    writeln!(
        out,
        "Example generated :
  same_blocks seeds (map (update kept incoming) kept) = true /\\
  same_blocks aux ({first}) = true /\\
  same_blocks recursive ({last}) = true /\\
  same_union {} (map (candidate kept) query) = true.
Proof. vm_compute. repeat split. Qed.
Print Assumptions generated.",
        clauses(&reader)
    )
    .unwrap();
}

fn compare(
    out: &mut String,
    name: &str,
    p: &Problem,
    result: &Selection,
    program: Option<&Program>,
) {
    writeln!(
        out,
        "Module {name}.\nDefinition prog : program := fun i => match i with"
    )
    .unwrap();
    for (i, arms) in p.rules.iter().enumerate().filter(|(_, a)| !a.is_empty()) {
        writeln!(out, "| {i} => {}", clauses(arms)).unwrap();
    }
    writeln!(out, "| _ => [] end.").unwrap();
    for (label, arms) in [
        ("stored", &p.stored),
        ("incoming", &p.incoming),
        ("cut", &p.temporary),
        ("query", &p.query),
    ] {
        writeln!(
            out,
            "Definition {label} : list clause := {}.",
            clauses(arms)
        )
        .unwrap();
    }
    let positions = format!("{:?}", result.retained).replace(',', ";");
    writeln!(
        out,
        "Definition kept := FactoredRound.select prog incoming cut stored.
Example agreement : kept = map (fun i => nth i stored (rule [] [])) {positions} /\\
  RelationalRewriting.check kept query = {} /\\
  (negb (length cut =? 0) && FactoredRound.accepts prog kept cut) = {}.
Proof. vm_compute. repeat split. Qed.
Print Assumptions agreement.",
        result.feasible, result.factored
    )
    .unwrap();
    if let Some(program) = program {
        emitted(out, program, result, p);
    }
    writeln!(out, "End {name}.").unwrap();
}

fn reach() -> Program {
    syn::parse_quote! {
        struct Paths;
        relation Edge(x:u32,y:u32) = (edges);
        relation Reach(x:u32,y:u32);
        output Reach;
        Reach(x,y) :- Edge(x,y);
        Reach(x,z) :- Reach(x,y), Edge(y,z);
    }
}

#[test]
fn canonical_selections() {
    let file = std::env::var_os("CQ_ROCQ_MAINTENANCE");
    let mut out = String::from(
        "From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RecursiveViews ConjunctiveRound FactoredRound.
Import ListNotations.
Definition same_union a b := covered a b && covered b a.
Fixpoint same_blocks (a b : list (list clause)) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => same_union x y && same_blocks xs ys
  | _, _ => false end.\n",
    );
    let mut case =
        |name: &str, source: &Program, mut request: Request, ids: &[usize], feasible, factored| {
            let p = request.resolve(source, &[]).unwrap();
            let result = p.select(request.limit).unwrap();
            assert_eq!(
                (result.retained.as_slice(), result.feasible, result.factored),
                (ids, feasible, factored),
                "{name}"
            );
            assert_eq!(p.select(result.work).unwrap(), result);
            assert!(
                p.select(result.work - 1)
                    .unwrap_err()
                    .to_string()
                    .contains("work limit")
            );
            request.limit = result.work - 1;
            assert!(
                request
                    .compile(source)
                    .unwrap_err()
                    .to_string()
                    .contains("work limit")
            );
            request.limit = result.work;
            let compiled = request.compile(source);
            let program = if feasible {
                let program = compiled.unwrap();
                crate::compile(&program).unwrap();
                Some(program)
            } else {
                assert!(
                    compiled
                        .unwrap_err()
                        .to_string()
                        .contains("no maintainable subset")
                );
                None
            };
            if file.is_some() {
                compare(&mut out, name, &p, &result, program.as_ref());
            }
        };
    let source = reach();
    for (name, cut, factored) in [
        (
            "Projected",
            quote::quote!(D(y) :- Reach(_,y); E(x,y) :- Edge(x,y);),
            true,
        ),
        ("Fallback", quote::quote!(E(x,y) :- Edge(x,y);), false),
        ("Direct", quote::quote!(), false),
    ] {
        // The first query arm is redundant, even though it cannot be
        // reconstructed in isolation. The duplicated destination survives.
        case(
            name,
            &source,
            syn::parse_quote! {
                100000, stored { D(y) :- Reach(_,y); S(x) :- Reach(x,_); E(x,y) :- Edge(x,y); D2(y) :- Reach(_,y); }
                incoming { E(x,y) :- Edge(x,y); D(y) :- Reach(_,y); }
                temporary { #cut }
                query { Q(x) :- Reach(x,_), Reach(_,x); Q(x) :- Reach(_,x); }
            },
            &[0, 2, 3],
            true,
            factored,
        );
    }
    case(
        "MissingDestination",
        &source,
        syn::parse_quote! {
            100000, stored { D(y) :- Reach(_,y); S(x) :- Edge(x,_); }
            incoming { E(x,y) :- Edge(x,y); D(y) :- Reach(_,y); }
            temporary {} query { Q(x) :- Reach(_,x); }
        },
        &[1],
        false,
        false,
    );
    for (name, cut, factored) in [
        (
            "Mixed",
            quote::quote!(E(x,y) :- Edge(x,y); R(x,y) :- Reach(x,y);),
            true,
        ),
        ("MixedDirect", quote::quote!(), false),
    ] {
        case(
            name,
            &source,
            syn::parse_quote! {
                100000, stored { P(x,z) :- Reach(x,y), Reach(y,z); R(x,y) :- Reach(x,y); E(x,y) :- Edge(x,y); }
                incoming { E(x,y) :- Edge(x,y); R(x,y) :- Reach(x,y); }
                temporary { #cut }
                query { Q(x,z) :- Reach(x,y), Reach(y,z); }
            },
            &[0, 1, 2],
            true,
            factored,
        );
    }
    case(
        "HiddenJoin",
        &source,
        syn::parse_quote! {
            100000, stored { X(x) :- Edge(x,_); Y(y) :- Edge(_,y); P(x,z) :- Edge(x,y), Edge(y,z); }
            incoming { E(x,y) :- Edge(x,y); } temporary { X(x) :- Edge(x,_); Y(y) :- Edge(_,y); }
            query { Q(x,z) :- Edge(x,y), Edge(y,z); }
        },
        &[0, 1],
        false,
        true,
    );
    let diagonal = syn::parse_quote! {
        struct Diagonal;
        relation A(x:u32) = (a);
        relation G(x:u32) = (g);
        relation D(x:u32,y:u32);
        output D;
        D(x,x) :- A(x);
    };
    case(
        "RepeatedHead",
        &diagonal,
        syn::parse_quote! {
            100000, stored { T(x) :- D(x,x); V(x) :- A(x); }
            incoming { T(x) :- D(x,x); V(x) :- A(x); } temporary {}
            query { Q(x,x) :- D(x,x); }
        },
        &[0, 1],
        true,
        false,
    );
    case(
        "Cascade",
        &diagonal,
        syn::parse_quote! {
            100000, stored { Both(x) :- D(x,_), G(x); Raw(x,y) :- D(x,y); Mark(x) :- G(x); V(x) :- A(x); }
            incoming { S(x) :- D(x,_); Mark(x) :- G(x); V(x) :- A(x); } temporary {}
            query { Q(x) :- D(x,_), G(x); }
        },
        &[2, 3],
        false,
        false,
    );
    if let Some(path) = file {
        std::fs::write(path, out).unwrap();
    }
}

#[test]
fn unsupported_requests_and_incomplete_search_are_not_negative_decisions() {
    let source = reach();
    for body in [
        "Edge(x)",
        "Missing(x)",
        "Edge(y,z)",
        "Edge(x,0u32)",
        "Edge(x,y), !Edge(y,x)",
        "Edge(x,y), where x > 0u32",
    ] {
        let request: Request = syn::parse_str(&format!(
            "100, stored {{}} incoming {{}} temporary {{}} query {{ Q(x) :- {body}; }}"
        ))
        .unwrap();
        assert!(request.select(&source).is_err(), "{body}");
    }
    for query in [
        "",
        "Q(x) :- Edge(x,_); Q(x,y) :- Edge(x,y);",
        "Q(x) :- Edge(x,_); R(x) :- Edge(x,_);",
    ] {
        assert!(
            syn::parse_str::<Request>(&format!(
                "100, stored {{}} incoming {{}} temporary {{}} query {{ {query} }}"
            ))
            .is_err()
        );
    }
    let typed = syn::parse_quote! {
        struct Typed;
        relation Mixed(x:u32,y:u64) = (mixed);
        relation Copy(x:u32);
        output Copy;
        Copy(x) :- Mixed(x,_);
    };
    for query in [
        "Q(x) :- Mixed(x,_); Q(y) :- Mixed(_,y);",
        "Q(x) :- Mixed(x,x);",
    ] {
        let request: Request = syn::parse_str(&format!(
            "1000, stored {{ M(x,y) :- Mixed(x,y); }} incoming {{ M(x,y) :- Mixed(x,y); }}
             temporary {{}} query {{ {query} }}"
        ))
        .unwrap();
        assert!(request.compile(&typed).is_err());
    }
    // More than a machine word of binary choices. Neither a shift nor
    // allocating the product is necessary to stop at the work limit.
    let body = vec!["Edge(x,y)"; 70].join(",");
    let request: Request = syn::parse_str(&format!("1000, stored {{ P(x,y) :- {body}; }} incoming {{ E(x,y) :- Edge(x,y); }} temporary {{}} query {{ Q(x) :- Edge(x,_); }}")).unwrap();
    assert!(
        request
            .select(&source)
            .unwrap_err()
            .to_string()
            .contains("work limit")
    );
}
