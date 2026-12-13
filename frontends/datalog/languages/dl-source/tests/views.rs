use cq_lang_datalog_source::{BodyItem, Program, contract, views};
use quote::ToTokens;

fn text(views: &str, specializations: &str) -> String {
    format!(
        "struct V;
        relation E(x:u32, y:u32) = (edges);
        relation R(x:u32, y:u32);
        relation __cq_view_E_0(x:u32, y:u32);
        output R;
        R(*x, *y) :- __cq_view_E_0(x, y);
        R(*x, *z) :- R(x, y), E(y, z);
        {specializations}
        {views}"
    )
}

fn program(views: &str, specializations: &str) -> Program {
    syn::parse_str(&text(views, specializations)).unwrap()
}

/// Rejected when parsing or checking.
fn rejected(views: &str, specializations: &str) -> bool {
    syn::parse_str::<Program>(&text(views, specializations))
        .map_or(true, |program| contract::check(&program).is_err())
}

const SPECIALIZED: &str = "specializations { rule 0 { R(*x, *y) :- E(x, y), where x > 3u32, where y <= y; } }";

#[test]
fn predicate_views_and_specializations_round_trip_and_erase() {
    let original = program(
        "view __cq_view_E_0 = E(x, y) where x > 3u32, where x == 7u32, where y != x;",
        SPECIALIZED,
    );
    contract::check(&original).unwrap();
    let view = &original.views[0];
    assert_eq!(view.predicates.len(), 3);
    assert!(view.filters() && !views::filters(&view.slots()));
    let reparsed: Program = syn::parse2(original.to_token_stream()).unwrap();
    assert_eq!(reparsed, original);
    // Erasure restores the specialized rule from its source and every other
    // view read from its pattern, then drops the views and records.
    let erased = views::erase(&original).unwrap();
    assert_eq!(erased.rules[0], original.specializations[0].source);
    assert_eq!(erased.rules[1], original.rules[1]);
    assert!(erased.views.is_empty() && erased.specializations.is_empty());
    assert!(erased.declarations.iter().all(|declaration| declaration.name != "__cq_view_E_0"));
    contract::check(&erased).unwrap();
}

#[test]
fn view_predicates_name_only_view_columns_and_closed_parameters() {
    for text in [
        // `z` is no view argument variable.
        "view __cq_view_E_0 = E(x, y) where z > 3u32;",
        // A parameter naming a view variable is not closed.
        "view __cq_view_E_0 = E(x, y) where x > (y + 1u32);",
        // A predicate names some view column.
        "view __cq_view_E_0 = E(x, y) where 3u32 > 2u32;",
        // A view with predicates names every column.
        "view __cq_view_E_0 = E(x, _) where x > 3u32;",
    ] {
        assert!(rejected(text, SPECIALIZED), "{text}");
    }
    // A closed host parameter is admitted.
    let closed = program("view __cq_view_E_0 = E(x, y) where x > (limits.low);", "");
    contract::check(&closed).unwrap();
}

#[test]
fn specializations_name_distinct_rules_and_unspecialized_sources() {
    let view = "view __cq_view_E_0 = E(x, y) where x > 3u32;";
    for specializations in [
        // Out of range, out of order, another head, a source reading a view.
        "specializations { rule 2 { R(*x, *y) :- E(x, y), where x > 3u32; } }",
        "specializations { rule 1 { R(*x, *z) :- R(x, y), E(y, z); } rule 0 { R(*x, *y) :- E(x, y); } }",
        "specializations { rule 0 { R(*y, *x) :- E(x, y), where x > 3u32; } }",
        "specializations { rule 0 { R(*x, *y) :- __cq_view_E_0(x, y); } }",
    ] {
        assert!(rejected(view, specializations), "{specializations}");
    }
}

#[test]
fn clause_map_follows_the_kept_clauses() {
    let source: cq_lang_datalog_source::Query =
        syn::parse_quote!(R(*x, *z) :- R(x, y), where y > 3u32, E(y, z), where z <= z, if *z > 0;);
    let target: cq_lang_datalog_source::Query =
        syn::parse_quote!(R(*x, *z) :- __cq_view_R_0(x, y), __cq_view_E_0(y, z), if *z > 0;);
    assert!(matches!(target.body[1], BodyItem::Positive { .. }));
    assert_eq!(
        views::clause_map(&source, &target),
        [Some(0), None, Some(1), None, Some(2)]
    );
}
