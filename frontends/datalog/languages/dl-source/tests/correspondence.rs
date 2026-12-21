use cq_lang_datalog_source::{Program, check_rewrite, contract};
use quote::quote;
type Mutation = Box<dyn Fn(&mut Program)>;
const SOURCE: &str = include_str!("fixtures/source.datalog");
#[test]
fn unsafe_unstratified_modes_and_optional_syntax_are_rejected() {
    for source in [
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x), !A(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); relation B(x:i32); output A; A(*x) :- E(x), !B(x); B(*x) :- A(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(y) :- E(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x), !E(y);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- !E(x), E(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x), !E(*x+1);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x), neg!{E(x)};",
        "struct P; relation E(x:i32) = (e); output E; E(*x) :- E(x);",
    ] {
        let program: Program = syn::parse_str(source).unwrap();
        assert!(contract::check(&program).is_err(), "{source}");
    }
    // Frozen core has no relation modes; these fail during parsing, not checking.
    assert!(
        syn::parse_str::<Program>(
            "struct P; relation E(x:i32) parameter; relation A(x:i32); output A; A(*x) :- E(x);"
        )
        .is_err()
    );
}

#[test]
fn negation_checks_the_scope_of_typed_and_inferred_keys() {
    for binding in [quote!(let y = *x), quote!(let y:i32 = *x)] {
        let program: Program = syn::parse2(quote! {
            struct OwnedKey;
            relation D(x:i32) = (domain);
            relation R(x:i32) = (blocked);
            relation Out(x:i32);
            output Out;
            Out(*x) :- D(x), #binding, !R(y);
        })
        .unwrap();
        contract::check(&program).unwrap();
        let mut late = program;
        late.rules[0] = syn::parse_quote!(Out(*x) :- D(x), !R(y), #binding;);
        assert!(contract::check(&late).is_err());
    }
}

#[test]
fn rewrites_preserve_source_name_schemas_bindings_output_and_observer() {
    let original: Program = syn::parse_str(SOURCE).unwrap();
    let mutations: Vec<Mutation> = vec![
        Box::new(|p| p.name = syn::parse_quote!(Renamed)),
        Box::new(|p| p.outputs = vec![syn::parse_quote!(Reach)]),
        Box::new(|p| p.observer = Some(syn::parse_quote!(observe_round))),
        Box::new(|p| p.declarations[0].columns[0].ty = syn::parse_quote!(i64)),
        Box::new(|p| p.declarations[0].value = Some(syn::parse_quote!(= (other_edges)))),
        Box::new(|p| p.declarations.swap(0, 1)),
    ];
    for (index, mutate) in mutations.into_iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        contract::check(&changed).unwrap();
        assert!(
            check_rewrite(&original, &changed).is_err(),
            "mutation {index}"
        );
    }
}

#[test]
fn rewrites_admit_changed_rules_under_the_semantic_refinement_premise() {
    let original: Program = syn::parse_str(SOURCE).unwrap();
    let mut reordered = original.clone();
    reordered.rules.swap(0, 1);
    check_rewrite(&original, &reordered).unwrap();
    let mut redundant = original.clone();
    redundant.rules.push(redundant.rules[0].clone());
    redundant.labels.push(None);
    check_rewrite(&original, &redundant).unwrap();
    check_rewrite(&redundant, &original).unwrap();

    // Structural admissibility deliberately does not claim rule equivalence.
    // A plugin must discharge refinement for any such rule-body change.
    let mut changed = original.clone();
    changed.rules[0].head.args[0] = syn::parse_quote!(*y);
    check_rewrite(&original, &changed).unwrap();
}

#[test]
fn rewrites_check_both_programs_and_preserve_models() {
    let original: Program = syn::parse_str(SOURCE).unwrap();
    let mutations: Vec<Mutation> = vec![
        Box::new(|p| p.rules[0].head.args[0] = syn::parse_quote!(missing)),
        Box::new(|p| {
            p.rules[1] = syn::parse_quote!(
                Reach(*x,*y) :- Edge(x,y), !Reach(x,y);
            )
        }),
        Box::new(|p| {
            p.models.remove("Reach");
        }),
        Box::new(|p| {
            p.models.insert("Reach".into(), syn::parse_quote!(lattice));
        }),
    ];
    for mutate in mutations {
        let mut invalid = original.clone();
        mutate(&mut invalid);
        assert!(check_rewrite(&original, &invalid).is_err());
        assert!(check_rewrite(&invalid, &original).is_err());
    }
}

#[test]
fn generated_bindings_follow_let_negation_scope_restrictions() {
    let program: Program = syn::parse_quote! {
        struct GeneratedKey;
        relation D(x:i32) = (domain);
        relation R(x:i32) = (blocked);
        relation Out(x:i32);
        output Out;
        Out(y) :- D(x), for y in [*x], !R(y);
    };
    contract::check(&program).unwrap();
    let mut late = program;
    late.rules[0] = syn::parse_quote!(Out(y) :- D(x), !R(y), for y in [*x];);
    assert!(contract::check(&late).is_err());
}
