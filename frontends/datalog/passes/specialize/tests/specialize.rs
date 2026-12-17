use cq_datalog_specialize as specialize;
use cq_datalog_stratify::{self as stratify, invariants};
use cq_lang_datalog_strata::source::{BodyItem, Program as Source, views::Slot};
use cq_lang_datalog_strata::{Program, contract};
use quote::ToTokens;

fn source() -> Source {
    syn::parse_quote! {
        struct Filtered;
        relation E(k:u32, x:u32, y:u32) = (edges);
        relation R(x:u32, y:u32);
        relation T(x:u32);
        output R, T;
        R(*x, *y) :- E(8u32, x, y);
        R(*x, *z) :- R(x, y), E(consts.s_LOAD, y, z);
        R(*x, *x) :- E(_, x, x);
        R(*a, *b) :- E(8u32, a, b), R(b, _);
        R(*x, *y) :- E(k, x, y), R(k, _);
        T(*x) :- R(x, 5u32), !E(8u32, x, _);
        T(*x) :- R(x, y), E(_, y, (y + 1));
    }
}

fn atom(program: &Program, rule: usize, position: usize) -> &cq_syntax::Atom {
    let BodyItem::Positive { atom } = &program.source.rules[rule].body[position] else {
        panic!("positive atom expected")
    };
    atom
}

fn specialized() -> (Program, Program) {
    let before = stratify::compile(&source()).unwrap();
    let after = specialize::compile(&before).unwrap();
    (before, after)
}

#[test]
fn constants_repeats_and_shared_patterns_read_views() {
    let (before, after) = specialized();
    let views = &after.source.views;
    assert_eq!(views.len(), 4);
    // A literal constant; the wildcard-free columns keep E's column order.
    assert_eq!(views[0].name, "__cq_view_E_0");
    assert_eq!(views[0].args, syn::parse_quote!(8u32, x, y));
    assert_eq!(atom(&after, 0, 0).relation, "__cq_view_E_0");
    assert_eq!(atom(&after, 0, 0).args, syn::parse_quote!(x, y));
    // A host constant is its own pattern.
    assert_eq!(views[1].name, "__cq_view_E_1");
    assert_eq!(views[1].args, syn::parse_quote!(consts.s_LOAD, x, y));
    assert_eq!(atom(&after, 1, 1).args, syn::parse_quote!(y, z));
    // A repeat drops its second occurrence; the wildcard stays a column.
    assert_eq!(views[2].args, syn::parse_quote!(k, x, x));
    assert_eq!(views[2].slots(), [Slot::Column, Slot::Column, Slot::Repeat(1)]);
    assert_eq!(views[2].columns(), [0, 1]);
    assert_eq!(views[2].fixed(), [2]);
    assert_eq!(atom(&after, 2, 0).args, syn::parse_quote!(_, x));
    // An identical pattern shares its view.
    assert_eq!(atom(&after, 3, 0).relation, "__cq_view_E_0");
    assert_eq!(atom(&after, 3, 0).args, syn::parse_quote!(a, b));
    // A view of an IDB.
    assert_eq!(views[3].name, "__cq_view_R_0");
    assert_eq!(views[3].args, syn::parse_quote!(x, 5u32));
    assert_eq!(views[3].fixed(), [1]);
    assert_eq!(atom(&after, 5, 0).args, syn::parse_quote!(x));
    // Unchanged: distinct variables and `_`, negations, heads, and a
    // rule-dependent expression (it names `y`, so it is no constant).
    for (rule, position) in [(1, 0), (3, 1), (4, 0), (4, 1), (6, 0), (6, 1)] {
        assert_eq!(
            after.source.rules[rule].body[position],
            before.source.rules[rule].body[position]
        );
    }
    assert_eq!(after.source.rules[5].body[1], before.source.rules[5].body[1]);
    for rule in 0..before.source.rules.len() {
        assert_eq!(after.source.rules[rule].head, before.source.rules[rule].head);
    }
    // Declarations: R's columns at the column positions, no value.
    let declaration = after
        .source
        .declarations
        .iter()
        .find(|declaration| declaration.name == "__cq_view_E_2")
        .unwrap();
    let names: Vec<_> = declaration.columns.iter().map(|column| column.name.to_string()).collect();
    assert_eq!(names, ["k", "x"]);
    assert!(declaration.value.is_none());
    assert_eq!(after.components, before.components);
}

#[test]
fn views_roundtrip_erase_and_take_their_base_component() {
    let (before, after) = specialized();
    let parsed: Program = syn::parse2(after.to_token_stream()).unwrap();
    assert_eq!(parsed, after);
    specialize::check(&before, &parsed).unwrap();
    cq_lang_datalog_strata::check_rewrite(&before, &parsed).unwrap();
    cq_lang_datalog_strata::source::check_rewrite(&before.source, &parsed.source).unwrap();
    assert_eq!(cq_lang_datalog_strata::views::erase(&parsed).unwrap(), before);
    let analysis = contract::check(&parsed).unwrap();
    let index = |name: &str| analysis.positions[name];
    assert_eq!(analysis.component[index("__cq_view_E_0")], None);
    assert_eq!(analysis.component[index("__cq_view_R_0")], analysis.component[index("R")]);
    assert!(analysis.components.iter().flatten().all(|&member| member != index("__cq_view_R_0")));
    // The view occurrence is changing exactly when R's was.
    let original = contract::check(&before).unwrap();
    assert_eq!(analysis.changing_positions, original.changing_positions);
}

#[test]
fn views_get_deltas_iff_their_base_does_and_no_variants() {
    let (before, after) = specialized();
    let incremental = cq_datalog_incremental::compile(&after).unwrap();
    let reparsed: cq_lang_datalog_incremental::Program =
        syn::parse2(incremental.to_token_stream()).unwrap();
    cq_lang_datalog_incremental::contract::check(&reparsed).unwrap();
    let deltas: Vec<_> = incremental.deltas.iter().map(|delta| delta.relation.to_string()).collect();
    assert_eq!(deltas, ["R", "T", "__cq_view_R_0"]);
    let original = cq_datalog_incremental::compile(&before).unwrap();
    let shape = |program: &cq_lang_datalog_incremental::Program| {
        program.variants.iter().map(|variant| (variant.rule, variant.delta)).collect::<Vec<_>>()
    };
    assert_eq!(shape(&incremental), shape(&original));
    let analysis = cq_lang_datalog_incremental::contract::check(&reparsed).unwrap();
    // T's rule over the R view is a seed: T's component follows R's.
    assert!(analysis.changing_positions[5].is_empty());
    // A missing view delta, or one for an EDB view, is rejected.
    let mut missing = incremental.clone();
    missing.deltas.retain(|delta| delta.relation != "__cq_view_R_0");
    assert!(cq_lang_datalog_incremental::contract::check(&missing).is_err());
    let mut extra = incremental;
    extra.deltas.push(cq_lang_datalog_incremental::Delta {
        relation: syn::parse_quote!(__cq_view_E_0),
        name: syn::parse_quote!(__cq_datalog_delta_99),
    });
    assert!(cq_lang_datalog_incremental::contract::check(&extra).is_err());
}

#[test]
fn recursive_view_occurrence_is_changing_and_reads_its_delta() {
    let source: Source = syn::parse_quote! {
        struct Recursive;
        relation E(x:u32, y:u32) = (edges);
        relation R(x:u32, y:u32);
        output R;
        R(*x, *y) :- E(x, y);
        R(*x, *z) :- R(x, 3u32), E(x, z);
    };
    let before = stratify::compile(&source).unwrap();
    let after = specialize::compile(&before).unwrap();
    assert_eq!(contract::check(&after).unwrap().changing_positions[1], [0]);
    let incremental = cq_datalog_incremental::compile(&after).unwrap();
    let delta = incremental
        .deltas
        .iter()
        .find(|delta| delta.relation == "__cq_view_R_0")
        .unwrap();
    let variant = incremental.variants.iter().find(|variant| variant.rule == 1).unwrap();
    assert_eq!(variant.delta, Some(0));
    let BodyItem::Positive { atom } = &variant.query.body[0] else { panic!() };
    assert_eq!(atom.relation, delta.name);
    assert_eq!(atom.args, syn::parse_quote!(x));
}

#[test]
fn unfiltered_programs_are_unchanged() {
    let source: Source = syn::parse_quote! {
        struct Plain;
        relation E(x:u32, y:u32) = (edges);
        relation R(x:u32, y:u32);
        output R;
        R(*x, *y) :- E(x, y);
        R(*x, *z) :- R(x, y), E(y, z), !E(z, 3u32);
    };
    let before = stratify::compile(&source).unwrap();
    let after = specialize::compile(&before).unwrap();
    assert_eq!(after, before);
    assert_eq!(after.to_token_stream().to_string(), before.to_token_stream().to_string());
}

#[test]
fn specialization_follows_invariant_hoisting() {
    let source: Source = syn::parse_quote! {
        struct Hoisted;
        relation Seed(x:i32,y:i32) = (seed);
        relation Edge(k:u8,x:i32,y:i32) = (edges);
        relation Block(x:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(*x,*y) :- Seed(x,y);
        Reach(*x,*z) :- Reach(x,y), Edge(1u8,y,z), !Block(z);
    };
    let before = stratify::compile(&source).unwrap();
    let hoisted = invariants::compile(&before).unwrap();
    assert_eq!(hoisted.source.invariants.len(), 1);
    let after = specialize::compile(&hoisted).unwrap();
    assert_eq!(after.source.views.len(), 1);
    // The helper's frozen input reads the view; the certificate is unchanged.
    assert_eq!(after.source.invariants, hoisted.source.invariants);
    let parsed: Program = syn::parse2(after.to_token_stream()).unwrap();
    specialize::check(&hoisted, &parsed).unwrap();
    cq_lang_datalog_strata::check_rewrite(&hoisted, &parsed).unwrap();
    cq_datalog_incremental::compile(&parsed).unwrap();
    // Hoisting refuses to run on specialized strata.
    assert!(invariants::compile(&after).is_err());
}

#[test]
fn checker_rejects_wrong_columns() {
    let (before, after) = specialized();
    let mut forged = after.clone();
    let declaration = forged
        .source
        .declarations
        .iter_mut()
        .find(|declaration| declaration.name == "__cq_view_E_0")
        .unwrap();
    declaration.columns = declaration.columns.iter().rev().cloned().collect();
    assert!(contract::check(&forged).is_err());
    assert!(specialize::check(&before, &forged).is_err());
    let mut forged = after.clone();
    let declaration = forged
        .source
        .declarations
        .iter_mut()
        .find(|declaration| declaration.name == "__cq_view_E_2")
        .unwrap();
    // Dropping the wildcard's column breaks injectivity.
    declaration.columns = declaration.columns.iter().skip(1).cloned().collect();
    assert!(contract::check(&forged).is_err());
    // A read passing the wrong column arguments.
    let mut forged = after;
    let BodyItem::Positive { atom } = &mut forged.source.rules[0].body[0] else { panic!() };
    atom.args = syn::parse_quote!(y, x);
    assert!(specialize::check(&before, &forged).is_err());
}

#[test]
fn checker_rejects_a_missing_substitution() {
    let (before, after) = specialized();
    let mut forged = after.clone();
    forged.source.rules[3] = before.source.rules[3].clone();
    contract::check(&forged).unwrap();
    assert!(specialize::check(&before, &forged).is_err());
    // A substitution of an unfiltered atom is equally rejected.
    let mut forged = after;
    let BodyItem::Positive { atom } = &mut forged.source.rules[4].body[0] else { panic!() };
    atom.relation = syn::parse_quote!(__cq_view_E_0);
    atom.args = syn::parse_quote!(x, y);
    assert!(specialize::check(&before, &forged).is_err());
}

#[test]
fn checker_rejects_a_view_head_or_negated_view() {
    let (before, after) = specialized();
    let mut forged = after.clone();
    forged
        .source
        .rules
        .push(syn::parse_quote!(__cq_view_E_0(*x, *y) :- E(8u32, x, y);));
    forged.source.labels.push(None);
    assert!(contract::check(&forged).is_err());
    assert!(specialize::check(&before, &forged).is_err());
    let mut forged = after.clone();
    forged.source.rules[5].body[1] = syn::parse_quote!(!__cq_view_E_0(x, _));
    assert!(contract::check(&forged).is_err());
    // A view must filter, and a constant may not name a view variable.
    let mut forged = after.clone();
    forged.source.views[0].args = syn::parse_quote!(k, x, y);
    assert!(contract::check(&forged).is_err());
    let mut forged = after;
    forged.source.views[0].args = syn::parse_quote!((x + 1), x, y);
    assert!(contract::check(&forged).is_err());
}

/// R is recursive; S is not. Rule 0 has seed variants only (it reads no
/// member of R's component) and keeps its predicate. Rule 1's `y > 3u32`
/// targets both changing R atoms (each read by the other's step version) and
/// its `z <= z` is reflexive; rule 2's irreflexive `x < x` stays a predicate;
/// rule 3 only drops a reflexive clause; rule 4 (non-recursive S) is
/// untouched; rule 5's `z > 3u32` targets only the non-changing E; rule 6's
/// `x > 3u32` reuses rule 1's views; rule 7's `z != x` targets only its sole
/// changing occurrence (always the delta scan) and stays, while its
/// reflexive `y <= y` is still dropped.
fn hoisting() -> Source {
    syn::parse_quote! {
        struct Hoist;
        relation E(x:u32, y:u32) = (edges);
        relation F(x:u32, y:u32) = (more);
        relation R(x:u32, y:u32);
        relation S(x:u32);
        output R, S;
        R(*x, *y) :- E(x, y), where x > 3u32;
        R(*x, *z) :- R(x, y), R(y, z), where y > 3u32, where z <= z;
        R(*x, *y) :- R(x, y), R(y, z), F(x, y), where x < x;
        R(*x, *y) :- R(y, x), where x >= x;
        S(*x) :- E(x, y), where y != 0u32;
        R(*x, *z) :- R(x, y), E(y, z), where z > 3u32;
        R(*x, *z) :- R(w, x), R(x, z), where x > 3u32;
        R(*x, *y) :- R(x, z), E(z, y), where z != x, where y <= y;
    }
}

fn view(text: proc_macro2::TokenStream) -> cq_lang_datalog_strata::source::View {
    syn::parse2(text).unwrap()
}

#[test]
fn selected_occurrences_share_views_without_changing_other_reads() {
    use specialize::{Site, check_selected, compile_selected, eligible};
    let before = stratify::compile(&source()).unwrap();
    let all = eligible(&before).unwrap();
    assert_eq!(compile_selected(&before, &all).unwrap(), specialize::compile(&before).unwrap());
    let first = Site { rule: 0, clause: 0, filter: specialize::Filter::Pattern };
    let second = Site { rule: 3, ..first };
    let chosen = [first].into();
    let partial = compile_selected(&before, &chosen).unwrap();
    assert_eq!(partial.source.views.len(), 1);
    assert_eq!(atom(&partial, 3, 0), atom(&before, 3, 0));
    assert!(check_selected(&before, &partial, &[second].into()).is_err());
    assert!(specialize::check(&before, &partial).is_err());
    let shared = compile_selected(&before, &[first, second].into()).unwrap();
    assert_eq!(shared.source.views.len(), 1);
    assert_eq!(atom(&shared, 0, 0).relation, atom(&shared, 3, 0).relation);
    assert!(check_selected(&before, &shared, &chosen).is_err());
    for (rule, clause) in [(0, 9), (4, 0), (5, 1), (90, 0)] {
        let bad = [first, Site { rule, clause, ..first }].into();
        assert!(compile_selected(&before, &bad).is_err());
        assert!(check_selected(&before, &partial, &bad).is_err());
    }
}

#[test]
fn selected_targets_discharge_only_their_own_predicates_in_source_coordinates() {
    use specialize::{Site, check_selected, compile_selected, eligible};
    let before = stratify::compile(&syn::parse_quote! {
        struct Partial;
        relation E(x:u32,y:u32) = (edges);
        relation R(x:u32,y:u32);
        output R;
        R(*x,*y) :- E(x,y);
        R(*x,*z) :- R(x,y), where x <= x, R(y,z), where y > 3u32, where x != 7u32;
    }).unwrap();
    use specialize::Filter::Predicate;
    let left = Site { rule: 1, clause: 0, filter: Predicate(3) };
    let right = Site { clause: 2, ..left };
    let other_test = Site { filter: Predicate(4), ..left };
    assert_eq!(eligible(&before).unwrap(), [left, right, other_test].into());
    let inline = compile_selected(&before, &Default::default()).unwrap();
    assert!(inline.source.views.is_empty());
    assert_eq!(inline.source.rules[1], syn::parse_quote!(
        R(*x,*z) :- R(x,y), R(y,z), where y > 3u32, where x != 7u32;
    ));
    let selection = [right].into();
    let after = compile_selected(&before, &selection).unwrap();
    assert_eq!(after.source.rules[1], syn::parse_quote!(
        R(*x,*z) :- R(x,y), __cq_view_R_0(y,z), where x != 7u32;
    ));
    assert_eq!(after.source.views[0], view(quote::quote!(view __cq_view_R_0 = R(x,y) where x > 3u32;)));
    let parsed = syn::parse2(after.to_token_stream()).unwrap();
    check_selected(&before, &parsed, &selection).unwrap();
    assert_eq!(cq_lang_datalog_strata::views::erase(&parsed).unwrap(), before);
    cq_datalog_incremental::compile(&parsed).unwrap();
    let mut forged = after;
    forged.source.rules[1].body.pop();
    // Even an exact erasure can hide an uncovered predicate.
    assert_eq!(cq_lang_datalog_strata::views::erase(&forged).unwrap(), before);
    assert!(check_selected(&before, &forged, &selection).is_err());
    assert!(specialize::recover_selection(&before, &forged).is_err());
    let one = compile_selected(&before, &[left].into()).unwrap();
    assert_eq!(one.source.rules[1], syn::parse_quote!(
        R(*x,*z) :- __cq_view_R_0(x,y), R(y,z), where x != 7u32;
    ));
    let invalid = [right, Site { filter: Predicate(4), ..right }].into();
    assert!(compile_selected(&before, &invalid).is_err());
    assert!(check_selected(&before, &parsed, &invalid).is_err());
    let other = compile_selected(&before, &[left, other_test].into()).unwrap();
    assert_eq!(other.source.views[0].predicates.len(), 2);
    assert_eq!(other.source.rules[1].body.len(), 2);
}

#[test]
fn recovery_preserves_repeated_predicates_and_their_residual_order() {
    use specialize::{Filter::Predicate, Site, compile_selected, recover_selection};
    let before = stratify::compile(&syn::parse_quote! {
        struct Repeated;
        relation E(a:u32,b:u32) = (edges);
        relation R(x:u32);
        output R;
        R(*x) :- E(x,1u32), E(2u32,x), where x > 3u32, where x < 9u32, where x > 3u32;
    }).unwrap();
    let at = |clause, position| Site { rule: 0, clause, filter: Predicate(position) };
    for chosen in [
        // Both copies in one read, with another read sharing either copy.
        vec![at(0, 2), at(0, 4), at(1, 4)],
        // The second read's order forces the first read to take the later copy.
        vec![at(0, 4), at(1, 2), at(1, 3)],
        // The residual order distinguishes two placements of the same test.
        vec![at(0, 4), at(1, 4)],
        vec![at(0, 2), at(1, 2)],
    ] {
        let recorded = compile_selected(&before, &chosen.into_iter().collect()).unwrap();
        let parsed = syn::parse2(recorded.to_token_stream()).unwrap();
        let sites = recover_selection(&before, &parsed).unwrap();
        assert_eq!(compile_selected(&before, &sites).unwrap(), recorded);
    }
}

#[test]
fn recovery_requires_the_exact_record_not_just_legal_view_reads() {
    let (before, mut recorded) = specialized();
    recorded.source.views.swap(0, 1);
    // The same names and references still satisfy the placement checker,
    // but changing the view load order would change the planned holes.
    specialize::check(&before, &recorded).unwrap();
    assert!(specialize::recover_selection(&before, &recorded).is_err());
}

/// Observe emitted atoms and remaining tests, not the compiler's Derivation.
#[test]
fn filter_assignment_correspondence() {
    use specialize::{Filter::*, Site};
    use std::fmt::Write;
    let before = stratify::compile(&syn::parse_quote! {
        struct Overlap;
        relation E(k:u32,y:u32) = (edges);
        relation R(x:u32,y:u32);
        output R;
        R(*x,*z) :- R(x,y), R(y,z), E(1u32,y), where y > 3u32, where x != 7u32;
    }).unwrap();
    let choices = [(0, Predicate(3)), (1, Predicate(3)), (2, Predicate(3)),
                   (0, Predicate(4)), (2, Pattern)]
        .map(|(clause, filter)| Site { rule: 0, clause, filter });
    assert_eq!(specialize::eligible(&before).unwrap(), choices.into());
    let mut proof = String::from(r#"
From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import SelectiveViews.
Import ListNotations.
Definition targets p i := match p with
  | 3 => Nat.leb i 2 | 4 => Nat.eqb i 0 | _ => false end.
Definition pick n p i := Nat.testbit n (if Nat.eqb p 3 then i else 3).
Definition slotsChosen n i := Nat.eqb i 2 && Nat.testbit n 4.
"#);
    let list = |xs: &[usize]| format!("{xs:?}").replace(',', ";");
    for mask in 0..32usize {
        let selection = choices.iter().enumerate()
            .filter_map(|(bit, site)| (mask & (1 << bit) != 0).then_some(*site)).collect();
        let after = specialize::compile_selected(&before, &selection).unwrap();
        assert_eq!(cq_lang_datalog_strata::views::erase(&after).unwrap(), before);
        assert_eq!(specialize::recover_selection(&before, &after).unwrap(), selection);
        let mut checks = Vec::new();
        for i in 0..3 {
            let read = atom(&after, 0, i);
            let actual = after.source.view(&read.relation);
            let mut assigned = Vec::new();
            if let Some(v) = actual {
                let first = if i == 1 {
                    view(quote::quote!(view V = R(x,y) where x > 3u32;))
                } else {
                    view(quote::quote!(view V = R(x,y) where y > 3u32;))
                };
                let second = view(quote::quote!(view V = R(x,y) where x != 7u32;));
                for p in &v.predicates {
                    if *p == first.predicates[0] {
                        assigned.push(3);
                    } else {
                        assert_eq!(*p, second.predicates[0]);
                        assigned.push(4);
                    }
                }
            }
            if i == 2 && mask & 16 != 0 {
                assert_eq!(read.args, syn::parse_quote!(y));
            } else {
                assert_eq!(read.args, atom(&before, 0, i).args);
            }
            checks.push(format!("materialized [3;4] targets (pick {mask}) (slotsChosen {mask}) {i} = {}", actual.is_some()));
            checks.push(format!("assigned [3;4] targets (pick {mask}) {i} = {}", list(&assigned)));
        }
        let remaining: Vec<_> = after.source.rules[0].body.iter().skip(3)
            .map(|item| before.source.rules[0].body.iter().position(|p| p == item).unwrap()).collect();
        checks.push(format!("residual [0;1;2] [3;4] targets (pick {mask}) = {}", list(&remaining)));
        writeln!(proof, "Example placement_{mask} : {}. Proof. repeat split; reflexivity. Qed.",
            checks.join(" /\\ ")).unwrap();
    }
    if let Some(file) = std::env::var_os("CQ_ROCQ_VIEWS") {
        std::fs::write(file, proof).unwrap();
    }
}

#[test]
fn recursive_rules_hoist_their_local_predicates_into_shared_views() {
    let before = stratify::compile(&hoisting()).unwrap();
    let after = specialize::compile(&before).unwrap();
    let views = &after.source.views;
    // Rule 1's predicate is renamed to each target's column names (on R(y, z)
    // it constrains R's first column); rule 6's targets share those views.
    assert_eq!(views[0], view(quote::quote!(view __cq_view_R_0 = R(x, y) where y > 3u32;)));
    assert_eq!(views[1], view(quote::quote!(view __cq_view_R_1 = R(x, y) where x > 3u32;)));
    // The irreflexive predicate is kept, hoisted into each target's view.
    assert_eq!(views[2], view(quote::quote!(view __cq_view_R_2 = R(x, y) where x < x;)));
    assert_eq!(views[3], view(quote::quote!(view __cq_view_F_0 = F(x, y) where x < x;)));
    // Rule 5's only target is the non-changing E.
    assert_eq!(views[4], view(quote::quote!(view __cq_view_E_0 = E(x, y) where y > 3u32;)));
    assert_eq!(views.len(), 5);
    assert!(views.iter().all(|view| view.filters() && view.slots().iter().all(|slot| *slot == Slot::Column)));
    let rules = &after.source.rules;
    let relations = |rule: usize| -> Vec<String> {
        rules[rule]
            .body
            .iter()
            .map(|item| match item {
                BodyItem::Positive { atom } => atom.relation.to_string(),
                other => other.to_token_stream().to_string(),
            })
            .collect()
    };
    // Every hoisted `where` and every reflexive clause left its rule; the
    // seed-only rule 0 is unchanged.
    assert_eq!(rules[0], before.source.rules[0]);
    assert_eq!(relations(1), ["__cq_view_R_0", "__cq_view_R_1"]);
    assert_eq!(atom(&after, 1, 1).args, syn::parse_quote!(y, z));
    assert_eq!(relations(2), ["__cq_view_R_2", "R", "__cq_view_F_0"]);
    assert_eq!(relations(3), ["R"]);
    // The non-recursive rule keeps its predicate and its base atom.
    assert_eq!(rules[4], before.source.rules[4]);
    assert_eq!(relations(5), ["R", "__cq_view_E_0"]);
    assert_eq!(relations(6), ["__cq_view_R_0", "__cq_view_R_1"]);
    // A predicate on the sole changing occurrence stays a per-row test on the
    // delta scan; only the reflexive clause leaves.
    assert_eq!(relations(7), ["R", "E", "where z != x"]);
    // Each changed rule records its source, in rule order.
    let recorded: Vec<_> = after.source.specializations.iter().map(|entry| entry.rule).collect();
    assert_eq!(recorded, [1, 2, 3, 5, 6, 7]);
    for entry in &after.source.specializations {
        assert_eq!(entry.source, before.source.rules[entry.rule]);
    }
    // Text, erasure and the downstream passes accept the result.
    let parsed: Program = syn::parse2(after.to_token_stream()).unwrap();
    assert_eq!(parsed, after);
    assert_eq!(cq_lang_datalog_strata::views::erase(&parsed).unwrap(), before);
    specialize::check(&before, &parsed).unwrap();
    cq_lang_datalog_strata::check_rewrite(&before, &parsed).unwrap();
    cq_datalog_incremental::compile(&parsed).unwrap();
}

#[test]
fn non_recursive_programs_keep_their_predicates() {
    let source: Source = syn::parse_quote! {
        struct Flat;
        relation E(x:u32, y:u32) = (edges);
        relation S(x:u32);
        output S;
        S(*x) :- E(x, y), where y != 0u32, where x <= x;
    };
    let before = stratify::compile(&source).unwrap();
    let after = specialize::compile(&before).unwrap();
    assert_eq!(after, before);
}

#[test]
fn checker_rejects_inexact_hoisting_and_specialization_records() {
    let before = stratify::compile(&hoisting()).unwrap();
    let after = specialize::compile(&before).unwrap();
    let mutations: Vec<Box<dyn Fn(&mut Program)>> = vec![
        // A hoisted predicate left in the rule (erasure still restores the source).
        Box::new(|p| p.source.rules[1].body.push(syn::parse_quote!(where y > 3u32))),
        // A reflexive clause kept.
        Box::new(|p| p.source.rules[3].body.push(syn::parse_quote!(where x >= x))),
        // A delta-only predicate hoisted out of its rule.
        Box::new(|p| {
            p.source.rules[7].body.pop();
        }),
        // A view missing, or carrying another, predicate.
        Box::new(|p| p.source.views[1].predicates.clear()),
        Box::new(|p| {
            let other = p.source.views[2].predicates[0].clone();
            p.source.views[1].predicates = vec![other];
        }),
        // A changed rule without its specialization, or a spurious one.
        Box::new(|p| {
            p.source.specializations.remove(3);
        }),
        Box::new(|p| {
            let source = p.source.rules[4].clone();
            p.source.specializations.push(cq_lang_datalog_strata::source::Specialization { rule: 4, source });
        }),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut forged = after.clone();
        mutate(&mut forged);
        assert!(specialize::check(&before, &forged).is_err(), "mutation {index}");
    }
}

#[test]
fn erasure_restores_specialized_rules_exactly() {
    let before = stratify::compile(&hoisting()).unwrap();
    let after = specialize::compile(&before).unwrap();
    let erased = cq_lang_datalog_strata::views::erase(&after).unwrap();
    assert_eq!(erased, before);
    assert!(erased.source.views.is_empty() && erased.source.specializations.is_empty());
    // A specialization whose source differs from the original rule breaks exactness.
    let mut forged = after;
    forged.source.specializations[0].source = before.source.rules[4].clone();
    assert!(specialize::check(&before, &forged).is_err());
}
