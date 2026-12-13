use cq_datalog_incremental as seminaive;
use cq_datalog_stratify::{self as stratify, invariants};
use cq_lang_datalog_source::{BodyItem, Program};
use cq_lang_datalog_strata::contract;
use quote::ToTokens;

fn source() -> Program {
    syn::parse_quote! {
        struct Filtered;
        relation Seed(x:i32,y:i32) = (seed);
        relation Edge(x:i32,y:i32) = (edges);
        relation Block(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(*x,*y) :- Seed(x,y);
        Reach(*x,*z) :- Reach(x,y), Edge(y,z), !Block(z);
    }
}

#[test]
fn frozen_filter_roundtrips_and_erases_independently() {
    let before = stratify::compile(&source()).unwrap();
    let after = invariants::compile(&before).unwrap();
    assert_eq!(after.source.invariants.len(), 1);
    assert_eq!(after.source.invariants[0].rule, 1);
    let parsed: cq_lang_datalog_strata::Program = syn::parse2(after.to_token_stream()).unwrap();
    assert_eq!(parsed, after);
    invariants::check(&before, &parsed).unwrap();
    let scheduled = seminaive::compile(&parsed).unwrap();
    cq_lang_datalog_incremental::contract::check(
        &syn::parse2(scheduled.to_token_stream()).unwrap(),
    )
    .unwrap();
    assert_eq!(
        cq_lang_datalog_strata::invariants::erase(&after).unwrap(),
        before
    );
}

#[test]
fn helper_projection_is_relational_and_type_blind() {
    for ty in [
        "i64",
        "::core::primitive::u32",
        "bool",
        "char",
        "&'static str",
        "String",
        "UserType",
    ] {
        let mut source = source();
        for declaration in &mut source.declarations {
            for column in &mut declaration.columns {
                column.ty = syn::parse_str(ty).unwrap();
            }
        }
        let before = stratify::compile(&source).unwrap();
        let after = invariants::compile(&before).unwrap();
        let helper = after.source.rules.last().unwrap();
        assert_eq!(helper.head.args[0], syn::parse_quote!(y));
        assert_eq!(helper.head.args[1], syn::parse_quote!(z));
        invariants::check(&before, &after).unwrap();
        for expression in [
            syn::parse_quote!(*y),
            syn::parse_quote!((*y).clone()),
            syn::parse_quote!(z),
        ] {
            let mut forged = after.clone();
            forged.source.rules.last_mut().unwrap().head.args[0] = expression;
            assert!(contract::check(&forged).is_err());
        }
    }
}

#[test]
fn helper_projection_preserves_each_selected_code_domain() {
    let source: Program = syn::parse_quote! {
        struct FilteredCodes;
        relation Seed(x:u32 in (names),y:u32 in (names)) = (seed);
        relation Edge(kind:u32 in (kinds),x:u32 in (names),y:u32 in (names)) = (edges);
        relation Block(x:u32 in (names)) = (blocked);
        relation Reach(x:u32 in (names),y:u32 in (names));
        output Reach;
        Reach(*x,*y) :- Seed(x,y);
        Reach(*x,*z) :- Reach(x,y), Edge("edge",y,z), !Block(z);
    };
    let before = stratify::compile(&source).unwrap();
    let after = invariants::compile(&before).unwrap();
    assert_eq!(after.source.invariants.len(), 1);
    let helper = after.source.declarations.last().unwrap();
    assert_eq!(helper.columns.len(), 2);
    for (column, input) in helper
        .columns
        .iter()
        .zip(source.declarations[1].columns.iter().skip(1))
    {
        assert_eq!(column.ty, input.ty);
        assert_eq!(column.domain, input.domain);
    }
    let parsed = syn::parse2(after.to_token_stream()).unwrap();
    invariants::check(&before, &parsed).unwrap();
    seminaive::compile(&parsed).unwrap();
    for domain in [None, Some(syn::parse_quote!(in (kinds)))] {
        let mut forged = after.clone();
        forged.source.declarations.last_mut().unwrap().columns[0].domain = domain;
        assert!(contract::check(&forged).is_err());
    }
}

#[test]
fn forged_filter_binding_schema_and_scc_are_rejected() {
    let before = stratify::compile(&source()).unwrap();
    let good = invariants::compile(&before).unwrap();
    let mut bad = good.clone();
    bad.source.rules.last_mut().unwrap().body.pop();
    assert!(contract::check(&bad).is_err());
    let mut bad = good.clone();
    bad.source.rules.last_mut().unwrap().head.args[0] = syn::parse_quote!((*z).clone());
    assert!(contract::check(&bad).is_err());
    let mut bad = good.clone();
    bad.source.declarations.last_mut().unwrap().columns[0].ty = syn::parse_quote!(String);
    assert!(contract::check(&bad).is_err());
    let mut bad = good.clone();
    bad.components.reverse();
    assert!(contract::check(&bad).is_err());
    let mut bad = good.clone();
    if let BodyItem::Positive { atom } = &mut bad.source.rules[1].body[1] {
        let first = atom.args[0].clone();
        atom.args[0] = atom.args[1].clone();
        atom.args[1] = first;
    }
    assert!(contract::check(&bad).is_err());
}

#[test]
fn leaves_drivers_unfiltered_atoms_opaque_clauses_and_expanding_joins_alone() {
    for body in [
        "Reach(*x,*z) :- Edge(y,z), !Block(z), Reach(x,y);",
        "Reach(*x,*z) :- Reach(x,y), Edge(y,z);",
        "Reach(*x,*z) :- Reach(x,y), Edge(y,z), where z > 0, !Block(z);",
        "Reach(*x,*z) :- Reach(x,y), Edge(y,z), !Block(x);",
        // An argument naming a rule variable is a join, not a closed selection.
        "Reach(*x,*z) :- Reach(x,y), Edge(y,*x + z);",
    ] {
        let mut p = source();
        p.rules[1] = syn::parse_str(body).unwrap();
        let p = stratify::compile(&p).unwrap();
        assert!(
            invariants::compile(&p)
                .unwrap()
                .source
                .invariants
                .is_empty(),
            "{body}"
        );
    }
}

#[test]
fn each_frozen_atom_gets_its_own_bounded_helper_without_join_materialization() {
    let mut p = source();
    p.rules[1] = syn::parse_quote! {
        Reach(*x,*z) :- Reach(x,y), Edge(y,z), Edge(z,w), !Block(w);
    };
    let before = stratify::compile(&p).unwrap();
    let after = invariants::compile(&before).unwrap();
    assert_eq!(after.source.invariants.len(), 1);
    let helper = after.source.rules.last().unwrap();
    assert_eq!(helper.body.len(), 2);
    assert!(matches!(&helper.body[0], BodyItem::Positive { atom } if atom.args.len() == 2));
    assert!(matches!(&helper.body[1], BodyItem::Negation(_)));
    invariants::check(&before, &after).unwrap();
    seminaive::compile(&after).unwrap();
}

#[test]
fn closed_selections_factor_every_frozen_atom_of_one_rule() {
    let p: Program = syn::parse_quote! {
        struct Selected;
        relation Seed(x:i32,y:i32) = (seed);
        relation Edge(kind:i32,x:i32,y:i32) = (edges);
        relation Block(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(x,y) :- Seed(x,y);
        Reach(x,w) :- Reach(x,y), Edge(LOAD,y,z), Edge(STORE + 0,z,w), !Block(z), Edge(y,_,w);
    };
    let before = stratify::compile(&p).unwrap();
    let after = invariants::compile(&before).unwrap();
    // `LOAD` is a bare name, hence a variable: `Edge(LOAD,y,z)` joins on it.
    // `STORE + 0` is closed; `_` alone projects and does not select.
    assert_eq!(after.source.invariants.len(), 2);
    assert!(after.source.invariants.iter().all(|entry| entry.rule == 1));
    let parsed: cq_lang_datalog_strata::Program = syn::parse2(after.to_token_stream()).unwrap();
    assert_eq!(parsed, after);
    invariants::check(&before, &parsed).unwrap();
    seminaive::compile(&parsed).unwrap();
    assert_eq!(
        cq_lang_datalog_strata::invariants::erase(&after).unwrap(),
        before
    );
    // The negation is bound by the first factored atom, which must own it.
    let first = &after.source.invariants[0].helper;
    let definition = after
        .source
        .rules
        .iter()
        .find(|rule| rule.head.relation == *first)
        .unwrap();
    assert_eq!(definition.body.len(), 2);
    let mut moved = after.clone();
    let owner = moved
        .source
        .rules
        .iter()
        .position(|rule| rule.head.relation == *first)
        .unwrap();
    let negation = moved.source.rules[owner].body.pop().unwrap();
    let second = after.source.invariants[1].helper.clone();
    let other = moved
        .source
        .rules
        .iter()
        .position(|rule| rule.head.relation == second)
        .unwrap();
    moved.source.rules[other].body.push(negation.into_value());
    assert!(contract::check(&moved).is_err());
    let mut disagreeing = after.clone();
    disagreeing.source.invariants[1].source.body.pop();
    assert!(contract::check(&disagreeing).is_err());
}

#[test]
fn frozen_lower_strata_are_materialized_before_the_consumer() {
    let p: Program = syn::parse_quote! {
        struct Lower;
        relation Edge(x:i32,y:i32) = (edges);
        relation Block(x:i32) = (blocked);
        relation Frozen(x:i32,y:i32);
        relation Reach(x:i32,y:i32);
        output Reach;
        Frozen(*x,*y) :- Edge(x,y);
        Reach(*x,*y) :- Edge(x,y);
        Reach(*x,*z) :- Reach(x,y), Frozen(y,z), !Block(z);
    };
    let after = invariants::compile(&stratify::compile(&p).unwrap()).unwrap();
    assert_eq!(after.source.invariants.len(), 1);
    contract::check(&after).unwrap();
}

#[test]
fn maximal_filter_includes_bound_negations_before_the_frozen_atom() {
    let mut p = source();
    p.rules[1] = syn::parse_quote! {
        Reach(*x,*z) :- Reach(x,y), !Block(y), Edge(y,z), !Block(z);
    };
    let before = stratify::compile(&p).unwrap();
    let after = invariants::compile(&before).unwrap();
    assert_eq!(after.source.invariants.len(), 1);
    assert_eq!(after.source.rules.last().unwrap().body.len(), 3);
    invariants::check(&before, &after).unwrap();
    let mut omitted = after.clone();
    omitted.source.rules.last_mut().unwrap().body.pop();
    assert!(contract::check(&omitted).is_err());
}

fn benchmark_program(text: &str) -> Program {
    use proc_macro2::{TokenStream, TokenTree};
    fn find(tokens: TokenStream) -> Option<Program> {
        let tokens: Vec<_> = tokens.into_iter().collect();
        for window in tokens.windows(3) {
            if let [
                TokenTree::Ident(name),
                TokenTree::Punct(bang),
                TokenTree::Group(body),
            ] = window
                && name == "datalog"
                && bang.as_char() == '!'
            {
                let mut body = body.stream().into_iter().peekable();
                if matches!(body.peek(), Some(TokenTree::Ident(name)) if name == "pipeline") {
                    body.next();
                    assert!(matches!(body.next(), Some(TokenTree::Group(_))));
                }
                return Some(syn::parse2(body.collect()).unwrap());
            }
        }
        tokens.into_iter().find_map(|token| match token {
            TokenTree::Group(group) => find(group.stream()),
            _ => None,
        })
    }
    // `ddisasm_engine!` abstracts the identity type as `$id`; the u32 and i64
    // instances share these rules.
    let text = text.replace("$id", "i64");
    find(text.parse().unwrap()).expect("benchmark must contain a Datalog invocation")
}

#[test]
fn ddisasm_selects_the_register_filter_and_address_selections() {
    let source = benchmark_program(include_str!("../../../../../applications/ddisasm/src/mini_engine.rs"));
    let before = stratify::compile(&source).unwrap();
    let after = invariants::compile(&before).unwrap();
    assert_eq!(
        after
            .source
            .invariants
            .iter()
            .map(|h| h.rule)
            .collect::<Vec<_>>(),
        [8, 15, 15]
    );
    invariants::check(&before, &after).unwrap();
    seminaive::compile(&after).unwrap();
}

#[test]
fn doop_invariant_selection_is_checked_without_blanket_join_materialization() {
    let source = benchmark_program(include_str!("../../../../../applications/doop/shared/src/mini_engine.rs"));
    let before = stratify::compile(&source).unwrap();
    let after = invariants::compile(&before).unwrap();
    eprintln!(
        "DOOP invariant rules: {:?}",
        after
            .source
            .invariants
            .iter()
            .map(|h| h.rule)
            .collect::<Vec<_>>()
    );
    invariants::check(&before, &after).unwrap();
    seminaive::compile(&after).unwrap();
}
