use cq_cost::cost::shared_filters::{Decision, Pair, Profile, Run, advise};
use cq_cost_model::record::{Configuration, Target, sha256};
use cq_datalog_configuration::passes::stratify;
use cq_lang_datalog_round::incremental::strata::source;
use quote::quote;
use std::collections::BTreeSet;

fn program() -> source::Program {
    syn::parse_quote! {
        struct P;
        relation Seed(x:i32) = (seed);
        relation T(x:i32,tag:i32) = (tags);
        relation A(x:i32);
        relation B(x:i32,y:i32);
        output A;
        A(x) :- Seed(x);
        B(x,*x+1) :- A(x);
        A(y) :- A(t), B(x,y), T(x,7);
        A(*b+1) :- A(t), T(a,7), B(a,b);
    }
}
fn config() -> Configuration {
    Configuration {
        compiler_hash: sha256("compiler"),
        target: Target::Cpu,
        invocation: "cpu pipeline".into(),
    }
}
fn pair(dataset: &str) -> Pair {
    let hash = sha256(format!("decoded:{dataset}"));
    Pair {
        dataset_hash: sha256(dataset),
        incumbent: Run {
            evaluation_ns: Some(100),
            rounds: Some(3),
            output_hash: Some(hash.clone()),
        },
        shared: Run {
            evaluation_ns: Some(90),
            rounds: Some(5),
            output_hash: Some(hash),
        },
    }
}
#[test]
fn replay_requires_both_programs_and_a_strict_whole_evaluation_win() {
    let p = program();
    let train = BTreeSet::from([sha256("a"), sha256("b")]);
    let initial = advise(&p, config(), &train, None).unwrap();
    assert_eq!(initial.decision, Decision::Unknown);
    assert_eq!(stratify(&p, initial.arguments).unwrap().source, p);
    let mut profile = Profile {
        scope: initial.scope,
        pairs: vec![pair("a"), pair("b")],
    };
    let choice = advise(&p, config(), &train, Some(&profile)).unwrap();
    assert_eq!(choice.decision, Decision::Shared);
    let applied = stratify(&p, choice.arguments.clone()).unwrap();
    assert_eq!(
        applied,
        stratify(&p, quote!(shared_filters(force))).unwrap()
    );
    assert_ne!(applied.source, p);
    let mut stale = p.clone();
    stale.rules[2] = syn::parse_quote!(A(y) :- A(t), B(x,y), T(x,8););
    assert!(stratify(&stale, choice.arguments).is_err());
    let hash = &profile.scope.source_hash;
    assert!(stratify(&p, quote!(shared_filters(#hash,#hash))).is_err());
    assert!(stratify(&p, quote!(shared_filters(force, extra))).is_err());
    assert!(stratify(&p, quote!(shared_filters)).is_err());
    // More rounds can make average time/round improve while total time loses.
    for elapsed in [100, 110] {
        profile.pairs[1].shared.evaluation_ns = Some(elapsed);
        let choice = advise(&p, config(), &train, Some(&profile)).unwrap();
        assert_eq!(choice.decision, Decision::NotDominant);
        assert_eq!(stratify(&p, choice.arguments).unwrap().source, p);
    }
}

#[test]
fn incomplete_stale_or_held_out_evidence_cannot_enable_rewriting() {
    let p = program();
    let train = BTreeSet::from([sha256("a"), sha256("b")]);
    let scope = advise(&p, config(), &train, None).unwrap().scope;
    let profile = Profile {
        scope,
        pairs: vec![pair("a"), pair("b")],
    };
    let check = |f: fn(&mut Profile), expected| {
        let mut evidence = profile.clone();
        f(&mut evidence);
        let choice = advise(&p, config(), &train, Some(&evidence)).unwrap();
        assert_eq!(choice.decision, expected);
        assert!(choice.arguments.is_empty());
    };
    check(|e| e.pairs[1] = pair("a"), Decision::Unknown);
    check(|e| e.pairs.push(pair("test")), Decision::ScopeMismatch);
    check(
        |e| e.scope.configuration.target = Target::Gpu,
        Decision::ScopeMismatch,
    );
    check(
        |e| e.scope.configuration.compiler_hash = sha256("stale"),
        Decision::ScopeMismatch,
    );
    check(
        |e| e.scope.shared_hash = sha256("other"),
        Decision::ScopeMismatch,
    );
    check(|e| e.pairs[1].incumbent.rounds = None, Decision::Unknown);
    check(
        |e| e.pairs[0].shared.evaluation_ns = None,
        Decision::Unknown,
    );
    check(
        |e| e.pairs[0].shared.output_hash = Some(sha256("other")),
        Decision::OutputMismatch,
    );
    let one = Profile {
        pairs: vec![pair("a"), pair("a")],
        ..profile
    };
    assert_eq!(
        advise(&p, config(), &BTreeSet::from([sha256("a")]), Some(&one))
            .unwrap()
            .decision,
        Decision::Unknown
    );
}
