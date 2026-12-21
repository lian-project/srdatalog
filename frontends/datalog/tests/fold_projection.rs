use cq_datalog_configuration::passes;
use cq_lang_datalog_source::{BodyItem, Program, contract};
use quote::quote;
use std::collections::BTreeSet;

#[test]
fn recursive_dispatch_preserves_seeds_callbacks_and_shared_callees() {
    macro_rules! run {
        ($($pass:tt)*) => {{
            let (reach, edges, shared) = cq_datalog::datalog! {
                pipeline { surface = [$($pass)*]; }
                struct Dispatch;
                relation Seed(m:u32) = ([(0,), (7,)]);
                relation Direct(src:u32,dst:u32) = ([(0,1),(0,2),(3,4),(5,6),(7,2),(8,9)]);
                relation Site(src:u32,key:u32,tag:u32) = ([(1,10,11),(1,11,12),(2,12,13),(4,14,15),(8,10,18)]);
                relation Target(key:u32,dst:u32) = ([(10,3),(11,3),(12,3),(14,0)]);
                relation Callback(m:u32,n:u32) = ([(3,5)]);
                relation Reach(m:u32);
                relation Edges(from:u32,to:u32);
                relation Shared(a:u32,b:u32);
                output Reach, Edges, Shared;
                Reach(m) :- Seed(m);
                Reach(v) :- Reach(u), Direct(u,v);
                Edges(*x,*y) :- Reach(x), Direct(x,y);
                Edges(x,y) :- Reach(x), Site(x,k,_), Target(k,y);
                Reach(*x) :- Reach(y), Site(y,z,_), Target(z,x);
                Reach(n) :- Edges(_,m), Callback(m,n);
                Shared(a,b) :- Edges(a,t), Edges(b,t), where a < b;
            };
            (reach.collect::<BTreeSet<_>>(), edges.collect::<BTreeSet<_>>(), shared.collect::<BTreeSet<_>>())
        }};
    }
    let folded = run!(::cq_datalog::passes::fold_projection(Reach, Edges(to)));
    assert_eq!(folded, run!());
    // Two sites yield 1 -> 3, the callback alone enables 5 -> 6, and 8 is unreachable.
    assert_eq!(
        folded.0,
        BTreeSet::from([(0,), (1,), (2,), (3,), (4,), (5,), (6,), (7,)])
    );
    assert_eq!(
        folded.1,
        BTreeSet::from([
            (0, 1),
            (0, 2),
            (1, 3),
            (2, 3),
            (3, 4),
            (4, 0),
            (5, 6),
            (7, 2)
        ])
    );
    assert_eq!(folded.2, BTreeSet::from([(0, 7), (1, 2)]));
}

#[test]
fn reordered_repeated_columns_feed_the_next_join() {
    macro_rules! run {
        ($($pass:tt)*) => {{
            let (reach, edges) = cq_datalog::datalog! {
                pipeline { surface = [$($pass)*]; }
                struct History;
                relation Seed(m:u32) = ([(1,)]);
                relation Step(src:u32,site:u32,dst:u32) = ([(1,11,2),(2,22,3),(3,33,2),(5,55,6)]);
                relation Redirect(src:u32,dst:u32) = ([(3,5)]);
                relation Reach(current:u32,previous:u32,copy:u32);
                relation Edges(from:u32,site:u32,to:u32);
                output Reach, Edges;
                Reach(x,x,x) :- Seed(x);
                Edges(f,k,t) :- Reach(f,_,f), Step(f,k,t);
                Reach(b,a,b) :- Reach(a,_,a), Step(a,s,b);
                Reach(z,x,z) :- Edges(x,_,y), Redirect(y,z);
            };
            (reach.collect::<BTreeSet<_>>(), edges.collect::<BTreeSet<_>>())
        }};
    }
    let folded = run!(::cq_datalog::passes::fold_projection(
        Reach,
        Edges(to, from, to)
    ));
    assert_eq!(folded, run!());
    assert_eq!(
        folded.0,
        BTreeSet::from([
            (1, 1, 1),
            (2, 1, 2),
            (3, 2, 3),
            (2, 3, 2),
            (5, 2, 5),
            (6, 5, 6)
        ])
    );
    assert_eq!(
        folded.1,
        BTreeSet::from([(1, 11, 2), (2, 22, 3), (3, 33, 2), (5, 55, 6)])
    );
}

#[test]
fn two_recursive_consumers_feed_the_shared_producer() {
    macro_rules! run {
        ($($pass:tt)*) => {{
            let (reach, edges, trail) = cq_datalog::datalog! {
                pipeline { surface = [$($pass)*]; }
                struct Multi;
                relation Seed(x:u32) = ([(1,)]);
                relation Link(x:u32,y:u32) = ([(1,2),(3,4),(8,9)]);
                relation Next(x:u32,y:u32) = ([(2,3),(4,1)]);
                relation Jump(x:u32,y:u32) = ([(4,7)]);
                relation Edges(from:u32,to:u32);
                relation Reach(x:u32);
                relation Trail(a:u32,b:u32,c:u32);
                output Reach, Edges, Trail;
                Reach(x) :- Seed(x);
                Edges(x,y) :- Reach(x), Link(x,y);
                Trail(v,u,v) :- Reach(u), Link(u,v);
                Reach(y) :- Reach(x), Link(x,y);
                Edges(x,y) :- Trail(x,_,_), Next(x,y);
                Reach(b) :- Trail(a,_,_), Next(a,b);
                Trail(y,x,y) :- Trail(x,_,_), Next(x,y);
                Reach(z) :- Edges(_,y), Jump(y,z);
            };
            (reach.collect::<BTreeSet<_>>(), edges.collect::<BTreeSet<_>>(),
             trail.collect::<BTreeSet<_>>())
        }};
    }
    let shared = run!(
        ::cq_datalog::passes::fold_projection(Reach, Edges(to)),
        ::cq_datalog::passes::fold_projection(Trail, Edges(to, from, to))
    );
    assert_eq!(shared, run!());
    assert_eq!(shared.0, BTreeSet::from([(1,), (2,), (3,), (4,), (7,)]));
    assert_eq!(shared.1, BTreeSet::from([(1, 2), (2, 3), (3, 4), (4, 1)]));
    assert_eq!(
        shared.2,
        BTreeSet::from([(2, 1, 2), (3, 2, 3), (4, 3, 4), (1, 4, 1)])
    );
}

const SOURCE: &str = "struct Dispatch;
    relation Seed(m:u32) = (seed);
    relation Link(src:u32,key:u32,dst:u32) = (links);
    relation Target(key:u32,dst:u32) = (targets);
    relation Reach(m:u32);
    relation Edges(from:u32,to:u32);
    relation Caller(m:u32);
    output Reach, Edges, Caller;
    Entry: Reach(m) :- Seed(m);
    DirectReach: Reach(v) :- Reach(u), Link(u,_,v), Seed(u);
    VirtualEdge: Edges(x,y) :- Reach(x), Link(x,k,y), Target(k,y);
    Resume: Reach(w) :- Edges(_,y), Link(y,1u32,w);
    DirectEdge: Edges(*a,*b) :- Reach(a), Link(a,_,b), Seed(a);
    VirtualReach: Reach(*z) :- Reach(y), Link(y,x,z), Target(x,z);
    Consumer: Caller(m) :- Edges(m,_);";

#[test]
fn only_the_covered_arms_lose_their_labels_and_become_one_projection() {
    let p: Program = syn::parse_str(SOURCE).unwrap();
    let folded = passes::fold_projection(&p, quote!(Reach, Edges(to))).unwrap();
    contract::check(&folded).unwrap();
    let retained = folded
        .rules
        .iter()
        .zip(&folded.labels)
        .filter(|(_, label)| label.is_some());
    assert!(
        retained.eq(p.rules.iter().zip(&p.labels).filter(|(_, label)| {
            !label
                .as_ref()
                .is_some_and(|l| l == "DirectReach" || l == "VirtualReach")
        }))
    );
    let mut new = folded
        .rules
        .iter()
        .zip(&folded.labels)
        .filter(|(_, label)| label.is_none());
    let (projection, _) = new.next().unwrap();
    assert!(new.next().is_none());
    assert_eq!(projection.head.relation, "Reach");
    assert_eq!(projection.body.len(), 1);
    let Some(BodyItem::Positive { atom }) = projection.body.first() else {
        panic!("expected a single projection, got {projection:?}");
    };
    assert_eq!(atom.relation, "Edges");
    assert!(matches!(atom.args[0], syn::Expr::Infer(_)));
}

#[test]
fn permutations_redundant_reads_and_fresh_existentials_are_folds() {
    for text in [
        SOURCE.replace("Link(y,x,z), Target(x,z)", "Target(x,z), Link(y,x,z)"),
        SOURCE.replace("Target(x,z)", "Target(x,z), Target(x,t)"),
        SOURCE.replace("Link(u,_,v)", "Link(u,w,v)"),
    ] {
        let p: Program = syn::parse_str(&text).unwrap();
        contract::check(&p).unwrap();
        let folded = passes::fold_projection(&p, quote!(Reach, Edges(to))).unwrap();
        contract::check(&folded).unwrap();
        assert!(
            !folded
                .labels
                .iter()
                .flatten()
                .any(|l| l == "VirtualReach" || l == "DirectReach")
        );
    }
}

#[test]
fn partial_or_one_way_matches_are_not_folds() {
    for text in [
        SOURCE.replace(
            "VirtualReach: Reach(*z) :- Reach(y), Link(y,x,z), Target(x,z);",
            "",
        ),
        SOURCE.replace("Target(x,z)", "Target(x,w)"),
        SOURCE.replace("Link(y,x,z), Target(x,z)", "Link(y,y,z), Target(y,z)"),
        SOURCE.replace("Target(x,z)", "Target(x,z), Target(z,x)"),
        SOURCE.replace("Reach(*z)", "Reach(*x)"),
        SOURCE.replace("Edges(x,y)", "Edges(*x + 1,y)"),
        SOURCE
            .replace("Link(u,_,v)", "Link(u,1u32,v)")
            .replace("Link(a,_,b)", "Link(a,1u32,b)"),
        SOURCE
            .replace("Link(u,_,v)", "Link(u,_,v), where u != v")
            .replace("Link(a,_,b)", "Link(a,_,b), where a != b"),
        SOURCE.replace("Edges(_,y)", "Seed(y)"),
        format!("observe = (observer); {SOURCE}"),
    ] {
        let p: Program = syn::parse_str(&text).unwrap();
        contract::check(&p).unwrap();
        assert!(
            passes::fold_projection(&p, quote!(Reach, Edges(to))).is_err(),
            "{text}"
        );
    }
}

#[test]
fn column_selection_and_rewrite_phase_are_checked() {
    let p: Program = syn::parse_str(SOURCE).unwrap();
    for args in [
        quote!(Reach, Edges()),
        quote!(Reach, Edges(missing)),
        quote!(Reach, Edges(from)),
        quote!(Reach, Edges(to, to)),
        quote!(Reach, Reach(m)),
        quote!(Reach, Seed(m)),
    ] {
        assert!(passes::fold_projection(&p, args.clone()).is_err(), "{args}");
    }
    // Resume has a frozen filter eligible for both passes, outside the matched arms.
    let strata = passes::stratify(&p, quote!()).unwrap();
    let specialized = passes::specialize(&strata, quote!(only(Resume,Link@1,pattern);)).unwrap();
    let hoisted = passes::hoist_invariants(&strata).unwrap();
    for late in [specialized.source, hoisted.source] {
        assert!(passes::fold_projection(&late, quote!(Reach, Edges(to))).is_err());
    }
}
