use cq_lang_datalog_round::{
    Program,
    cycle::{Certificate, recognize},
    propagation,
};

fn compile(text: &str, specialize: bool) -> Program {
    let mut strata = cq_datalog_stratify::compile(&syn::parse_str(text).unwrap()).unwrap();
    if specialize {
        strata = cq_datalog_specialize::compile(&strata).unwrap();
    }
    let inc = cq_datalog_seminaive::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&inc).unwrap();
    cq_datalog_fork::compile(&storage).unwrap()
}

const SOURCE: &str = "struct Graph;
    relation Links(a:u32,b:u32) = (links);
    relation T(a:u32,b:u32);
    relation Cyclic(a:u32);
    output Cyclic;
    T(*a,*b) :- Links(a,b);
    T(*a,*b) :- T(a,m), Links(m,b);
    Cyclic(*v) :- T(v,v);";

#[test]
fn private_closure_erases_exactly_with_or_without_specialized_views() {
    for step in ["T(a,m), Links(m,b)", "Links(a,m), T(m,b)"] {
        for specialize in [false, true] {
            let p = compile(&SOURCE.replace("T(a,m), Links(m,b)", step), specialize);
            let plan = recognize(&p, 0).unwrap();
            assert_eq!((plan.paths.edge, plan.paths.step.head, plan.result), (0, 1, 2));
            assert_eq!(plan.erase(), &p);
            let forged = Certificate {
                producer: 0,
                consumer: 0,
            };
            assert!(forged.check(&p).is_none());
        }
    }
}

#[test]
fn positive_paths_do_not_require_a_private_consumer_or_machine_word() {
    for text in [
        SOURCE.replace("output Cyclic;", "output Cyclic, T;"),
        SOURCE.replace("u32", "u64"),
    ] {
        let p = compile(&text, false);
        let paths = propagation::transitive_closure(&p, 0).unwrap();
        assert_eq!(paths.writers().map(|w| w.head), [1, 1]);
        assert!(recognize(&p, 0).is_none());
    }
    for text in [
        SOURCE.replace("Links(m,b)", "Links(b,m)"),
        SOURCE.replace("T(*a,*b) :- Links", "T(*b,*a) :- Links"),
    ] {
        let p = compile(&text, false);
        assert!(propagation::recognize(&p, 0).is_some());
        assert!(propagation::transitive_closure(&p, 0).is_none());
    }
}

#[test]
fn keyed_closure_correspondence() {
    use std::fmt::Write;
    let mut proof = String::from(
        "From Stdlib Require Import List Bool PeanoNat.\n\
         From Calculus Require Import Propagation.\n\
         Import ListNotations.\n\
         Definition nodes := [0;1;2;3].\n\
         Definition edge (a b : nat) := match a,b with\n\
           | 0,1 | 1,2 | 2,1 | 2,3 => true | _,_ => false end.\n",
    );
    // A tail into and out of a two-cycle. Positive paths exclude (0,0)
    // and (3,3); the two orientations must agree on off-diagonal rows too.
    for (step, point) in [("T(a,m), Links(m,b)", 1), ("Links(a,m), T(m,b)", 0)] {
        let p = compile(&SOURCE.replace("T(a,m), Links(m,b)", step), true);
        let shape = propagation::recognize(&p, 0).unwrap();
        assert_eq!((shape.point, shape.from, shape.to), (point, 1 - point, point));
        assert!(propagation::transitive_closure(&p, 0).is_some());
        writeln!(proof, "Example paths_{point} :
            map (fun x => filter (paths nodes edge {} x) nodes) nodes =
            [[1;2;3];[1;2;3];[1;2;3];[]]. Proof. vm_compute. reflexivity. Qed.",
            shape.point == 0).unwrap();
    }
    // Start outside the allow set. For key 0, 1 is permitted but 2
    // is blocked. For key 1 only 2 is permitted, so 1 is unreachable.
    for (edge, reverse) in [("Links(m,b)", false), ("Links(b,m)", true)] {
        let p = compile(&format!("struct Guarded;
            relation Links(x:u32,y:u32) = (edges);
            relation Allow(x:u32,k:u32) = (allow);
            relation Stop(k:u32,x:u32) = (stop);
            relation Start(k:u32,x:u32) = (start);
            relation T(k:u32,x:u32);
            output T;
            T(*a,*b) :- Start(a,b);
            T(*a,*b) :- T(a,m), {edge}, Allow(b,a), !Stop(a,b);"), false);
        let s = propagation::recognize(&p, 0).unwrap();
        assert_eq!((s.point, s.from, s.to), (1, usize::from(reverse), usize::from(!reverse)));
        assert!(propagation::transitive_closure(&p, 0).is_none());
        let [allow, stop] = &s.guards[..] else { panic!("missing guards") };
        assert_eq!((allow.relation, allow.positive, &allow.columns[..]), (1, true, &[1, 0][..]));
        assert_eq!((stop.relation, stop.positive, &stop.columns[..]), (2, false, &[0, 1][..]));
        let rows = |k| (0..4).filter(|&x| {
            let permits = |g: &propagation::Guard, data: &[[usize; 2]]| {
                data.iter().any(|row| row[g.columns[0]] == k && row[g.columns[1]] == x) == g.positive
            };
            permits(allow, &[[1, 0], [2, 0], [2, 1]]) && permits(stop, &[[0, 2]])
        }).collect::<Vec<_>>();
        for (k, mask) in [(0, vec![1]), (1, vec![2])] {
            let allowed = rows(k);
            assert_eq!(allowed, mask);
            let expected = if k == 0 && !reverse { "[0;1]" } else { "[0]" };
            writeln!(proof, "Example guarded_{reverse}_{k} :
                filter (propagate nodes (fun y x => edge {} {})
                    (fun x => existsb (Nat.eqb x) {allowed:?}) (Nat.eqb 0)) nodes =
                {expected}. Proof. vm_compute. reflexivity. Qed.",
                ["y", "x"][s.from], ["y", "x"][s.to]).unwrap();
        }
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_PROPAGATION") {
        std::fs::write(path, proof).unwrap();
    }
}

#[test]
fn unrelated_consumer_cannot_authorize_shortening_a_closure() {
    let text = SOURCE.replace(
        "output Cyclic;",
        "relation Other(a:u32); output Cyclic, Other;",
    );
    let p = compile(&format!("{text} Other(x) :- Links(x,x);"), true);
    let real = recognize(&p, 0).unwrap();
    let other = p
        .context
        .strata
        .iter()
        .position(|s| s.members == [3])
        .unwrap();
    assert_ne!(real.consumer, other);
    assert!(
        Certificate {
            producer: 0,
            consumer: other
        }
        .check(&p)
        .is_none()
    );
}

#[test]
fn reject_observable_or_nonclosure_producers_even_with_forged_witnesses() {
    let other_use = SOURCE.replace(
        "output Cyclic;",
        "relation Other(a:u32); output Cyclic, Other;",
    );
    for text in [
        SOURCE.replace("output Cyclic;", "output Cyclic, T;"),
        format!("{other_use} Other(x) :- r#T(x,y);"),
        format!("{other_use} Other(x) :- Links(x,y), !T(x,y);"),
        format!("{other_use} Other(x) :- T(x,x);"),
        format!("{SOURCE} T(y,x) :- Links(x,y);"),
        format!("{SOURCE} Cyclic(x) :- Links(x,y);"),
        format!("observe = (|_, _| ()); {SOURCE}"),
        SOURCE.replace("Links(m,b);", "Links(m,b), where a != b;"),
        SOURCE.replace("T(v,v)", "T(v,w)"),
        SOURCE.replace("T(*a,*b) :- Links", "T(*b,*a) :- Links"),
        SOURCE.replace("Links(m,b)", "Links(b,m)"),
        SOURCE.replace("T(a,m), Links(m,b)", "T(a,m), T(m,b)"),
        SOURCE.replace("T(a,m), Links(m,b)", "T(a,m), Links(m,b), Cyclic(a)"),
    ] {
        for specialize in [false, true] {
            let p = compile(&text, specialize);
            for producer in 0..p.context.strata.len() {
                assert!(recognize(&p, producer).is_none(), "{text}");
                for consumer in 0..p.context.strata.len() {
                    assert!(
                        Certificate { producer, consumer }.check(&p).is_none(),
                        "{text}"
                    );
                }
            }
        }
    }
}
