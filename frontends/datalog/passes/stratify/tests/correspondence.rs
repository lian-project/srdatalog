use cq_datalog_stratify::{check, compile};
use cq_lang_datalog_source as source;
use cq_lang_datalog_strata as strata;
use quote::{ToTokens, quote};

#[test]
fn shared_filters_preserve_projection_and_key_identity() {
    let p: source::Program = syn::parse_quote! {
        struct Filters;
        relation Seed(x:i32,y:i32,z:i32) = (seed);
        relation Tag(k:i32,c:i32,w:i32) = (tags);
        relation R(x:i32,y:i32,z:i32);
        output R;
        R(x,y,z) :- Seed(x,y,z);
        R(x,y,z) :- R(x,_,_), R(_,y,z), Tag(y,7,_);
        R(a,c,b) :- R(a,_,_), Tag(b,7,_), R(_,b,c);
        R(x,z,y) :- R(x,_,_), R(_,y,z), Tag(z,7,_);
        R(z,x,y) :- R(x,_,_), R(_,y,z), Tag(y,8,_);
    };
    let out = cq_datalog_stratify::shared_filters::compile(&p).unwrap();
    let analysis = strata::contract::check(&out).unwrap();
    assert_eq!(out.source.rules.len(), 6);
    let helper = &out.source.rules[5].head.relation;
    let expected: source::Query = syn::parse_quote!(#helper(y,z) :- R(_,y,z), Tag(y,7,_););
    assert_eq!(out.source.rules[5], expected);
    assert_eq!(analysis.changing_positions[5], [0]);
    assert_eq!(out.source.rules[2], syn::parse_quote!(R(a,c,b) :- R(a,_,_), #helper(b,c);));
    assert_eq!(&out.source.rules[3..5], &p.rules[3..5]);
    assert_eq!(out, syn::parse2(out.to_token_stream()).unwrap());
    use cq_datalog_stratify::shared_filters::check as correspondence;
    correspondence(&p, &out.source).unwrap();
    // These alternatives are independently well-formed, but unfold to a
    // different source (including a renamed occurrence with reversed keys).
    for (index, replacement) in [
        (5, syn::parse_quote!(#helper(y,z) :- R(_,y,z), Tag(y,8,_);)),
        (5, syn::parse_quote!(#helper(y,z) :- R(_,y,z), Tag(z,7,_);)),
        (5, syn::parse_quote!(#helper(z,y) :- R(_,y,z), Tag(y,7,_);)),
        (2, syn::parse_quote!(R(a,c,b) :- R(a,_,_), #helper(c,b);)),
        (2, syn::parse_quote!(R(a,b,c) :- R(a,_,_), #helper(b,c);)),
        (4, syn::parse_quote!(R(z,x,y) :- R(x,_,_), R(_,y,z), Tag(y,7,_);)),
    ] {
        let mut changed = out.source.clone();
        changed.rules[index] = replacement;
        source::contract::check(&changed).unwrap();
        assert!(correspondence(&p, &changed).is_err());
    }
    let mut exposed = out.source.clone();
    exposed.outputs.push(helper.clone());
    source::contract::check(&exposed).unwrap();
    assert!(correspondence(&p, &exposed).is_err());
}

#[test]
fn shared_filters_do_not_drop_guard_payload_or_choose_ambiguous_inputs() {
    let p: source::Program = syn::parse_quote! {
        struct Filters;
        relation Seed(x:i32,y:i32) = (seed);
        relation Tag(k:i32,c:i32,w:i32) = (tags);
        relation R(x:i32,y:i32);
        output R;
        R(x,y) :- Seed(x,y);
        R(x,w) :- R(x,_), R(y,_), Tag(y,7,w);
        R(w,x) :- R(x,_), R(y,_), Tag(y,7,w);
        R(x,z) :- R(x,y), R(y,z), Tag(y,7,_);
        R(z,x) :- R(x,y), R(y,z), Tag(y,7,_);
    };
    assert_eq!(cq_datalog_stratify::shared_filters::compile(&p).unwrap().source, p);
}

#[test]
fn exact_sccs_dependency_order_and_source_preservation() {
    let source: source::Program = syn::parse_quote! {
        struct P;
        relation E(x:i32) = (e);
        relation A(x:i32); relation B(x:i32); relation C(x:i32);
        output C;
        A(*x) :- E(x); A(*x) :- B(x); B(*x) :- A(x);
        C(*x) :- E(x), !A(x);
    };
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    assert_eq!(
        target,
        syn::parse2::<strata::Program>(target.to_token_stream()).unwrap()
    );
    let expected: strata::Program =
        syn::parse2(quote!(#source strata { component [A,B]; component [C]; })).unwrap();
    assert_eq!(target, expected);
    for components in [
        vec![
            vec![syn::parse_quote!(A)],
            vec![syn::parse_quote!(B)],
            vec![syn::parse_quote!(C)],
        ],
        vec![vec![
            syn::parse_quote!(A),
            syn::parse_quote!(B),
            syn::parse_quote!(C),
        ]],
        vec![
            vec![syn::parse_quote!(C)],
            vec![syn::parse_quote!(A), syn::parse_quote!(B)],
        ],
        vec![],
    ] {
        let mut changed = target.clone();
        changed.components = components;
        assert!(check(&source, &changed).is_err());
    }
    let mut changed = target;
    changed.source.observer = Some(syn::parse_quote!(observer));
    assert!(check(&source, &changed).is_err());
}

#[test]
fn independent_authored_component_order_does_not_replay_selection() {
    let source: source::Program = syn::parse_quote! {
        struct P; relation E(x:i32) = (e); relation A(x:i32); relation B(x:i32);
        output A; A(*x) :- E(x); B(*x) :- E(x);
    };
    let target: strata::Program =
        syn::parse2(quote!(#source strata { component [B]; component [A]; })).unwrap();
    check(&source, &target).unwrap();
    assert_ne!(compile(&source).unwrap(), target);
}

#[test]
fn authored_coarser_partition_is_admitted_without_changing_default_selection() {
    let source: source::Program = syn::parse_quote! {
        struct Coarser;
        relation E(x:i32) = (e);
        relation A(x:i32); relation B(x:i32);
        output B;
        A(*x) :- E(x);
        B(*x) :- A(x);
    };
    let target: strata::Program = syn::parse2(quote!(#source strata { component [B,A]; })).unwrap();
    check(&source, &target).unwrap();
    let default: strata::Program =
        syn::parse2(quote!(#source strata { component [A]; component [B]; })).unwrap();
    assert_eq!(compile(&source).unwrap(), default);
}
