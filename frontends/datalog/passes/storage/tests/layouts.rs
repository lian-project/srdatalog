use cq_datalog_storage::{check, compile};
use cq_datalog_stratify as stratify;
use cq_lang_datalog_storage::{BodyItem, Program, contract, incremental};
use incremental::strata::source;
use quote::ToTokens;

fn scheduled(source: source::Program) -> (incremental::Program, Program) {
    let strata = stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile(&strata).unwrap();
    let target = compile(&incremental).unwrap();
    (incremental, target)
}

fn choices(program: &Program) -> Vec<(String, Vec<usize>, usize)> {
    program
        .layouts
        .iter()
        .map(|layout| {
            (
                layout.relation.to_string(),
                layout.columns.clone(),
                layout.key,
            )
        })
        .collect()
}

#[test]
fn delta_binds_only_at_its_written_positive_position() {
    let (strata, target) = scheduled(syn::parse_quote! {
        struct Layouts;
        relation E(x:i32,y:i32,z:i32) = (e);
        relation F(x:i32,y:i32,z:i32) = (f);
        relation R(x:i32,y:i32,z:i32);
        output R;
        R(*x,*y,*z) :- E(x,y,z);
        R(*x,*z,*w) :- E(x,y,_), R(y,z,w), F(z,x,w), E(w,x,y), E(w,x,y);
        R(*x,*y,*z) :- R(x,y,z), R(z,y,x);
    });
    assert_eq!(
        choices(&target),
        vec![
            ("E".into(), vec![0, 1, 2], 0),
            ("F".into(), vec![0, 1, 2], 3),
            ("E".into(), vec![0, 1, 2], 3),
            ("R".into(), vec![0, 1, 2], 3),
            ("R".into(), vec![0, 1, 2], 0),
        ]
    );
    assert_eq!(target.incremental.variants[1].delta, Some(1));
    // Existing all-column-keyed reads are the canonical layouts; none is added.
    let canonical: Vec<_> = target.providers.iter().map(|p| p.canonical).collect();
    assert_eq!(canonical, [Some(2), Some(1), Some(3)]);
    check(&strata, &target).unwrap();
    let mut wrong = target.clone();
    wrong.layouts[0].columns = vec![1, 0, 2];
    wrong.layouts[0].key = 1;
    assert!(check(&strata, &wrong).is_err());
    for variant in &target.incremental.variants {
        let mut erased = variant.query.clone();
        if let Some(position) = variant.delta {
            let BodyItem::Positive { atom } = &mut erased.body[position] else {
                unreachable!()
            };
            let BodyItem::Positive { atom: original } =
                &strata.strata.source.rules[variant.rule].body[position]
            else {
                unreachable!()
            };
            atom.relation = original.relation.clone();
        }
        assert_eq!(erased, strata.strata.source.rules[variant.rule]);
    }
}

#[test]
fn constants_and_lets_are_keys_but_wildcards_and_repeats_do_not_prebind_variables() {
    let (_, target) = scheduled(syn::parse_quote! {
        struct Bindings;
        relation E(x:i32,y:i32,z:i32) = (e);
        relation A(x:i32);
        output A;
        A(*x) :- E(x,x,_), let n = *x, E(x,x,7), E(_,x,n), E(_,_,(1 + 2));
    });
    assert_eq!(
        choices(&target),
        vec![
            ("E".into(), vec![0, 1, 2], 0),
            ("E".into(), vec![0, 1, 2], 3),
            ("E".into(), vec![1, 2, 0], 2),
            ("E".into(), vec![2, 0, 1], 1),
            ("A".into(), vec![0], 1),
        ]
    );
    let canonical: Vec<_> = target.providers.iter().map(|p| p.canonical).collect();
    assert_eq!(canonical, [Some(1), Some(4)]);
    contract::check(&target).unwrap();
}

#[test]
fn disconnected_full_reads_are_scans_and_negative_reads_have_separate_policy() {
    let (_, target) = scheduled(syn::parse_quote! {
        struct Scans;
        relation E(x:i32) = (e);
        relation F(x:i32) = (f);
        relation Blocked(x:i32) = (blocked);
        relation A(x:i32);
        relation B(x:i32);
        output B;
        A(*x) :- E(x);
        B(*x) :- A(x), F(y), !Blocked(x);
    });
    assert_eq!(
        choices(&target),
        vec![
            ("E".into(), vec![0], 0),
            ("A".into(), vec![0], 0),
            ("F".into(), vec![0], 0),
            ("Blocked".into(), vec![0], 1),
            ("A".into(), vec![0], 1),
            ("B".into(), vec![0], 1),
        ]
    );
    assert_eq!(&target.policy.negation_keys, "borrowed");
}

#[test]
fn correlated_bounds_order_the_rhs_without_claiming_an_equality_key() {
    let (_, plan) = scheduled(syn::parse_quote! {
        struct Windows;
        relation Windows(lo:i64, hi:i64) = (windows);
        relation Hits(id:i64, x:i64) = (hits);
        relation Out(id:i64);
        output Out;
        Out(*id) :- Windows(lo,hi), let ceiling:i64 = *hi - 1, Hits(id,x), where ceiling > x;
    });
    let read = &plan.reads[1];
    let rhs = &plan.layouts[read.index];
    assert_eq!(rhs.relation, "Hits");
    assert_eq!(rhs.key, 0);
    assert_eq!(read.columns, [1, 0]);
}

#[test]
fn keyed_bounds_keep_the_entire_equality_prefix() {
    let (_, plan) = scheduled(syn::parse_quote! {
        struct Windows;
        relation Windows(a:i64,b:i64,lo:i64,hi:i64) = (windows);
        relation Hits(id:i64,b:i64,x:i64,a:i64) = (hits);
        relation Out(id:i64);
        output Out;
        Out(*id) :- Windows(a,b,lo,hi), Hits(id,b,x,a), where x >= lo, where x < hi;
    });
    let read = &plan.reads[1];
    assert_eq!(plan.layouts[read.index].key, 2);
    assert_eq!(read.columns, [1, 3, 2, 0]);
}

#[test]
fn independent_strata_and_empty_idbs_are_explicit() {
    let (strata, target) = scheduled(syn::parse_quote! {
        struct Empty;
        relation E(x:i32) = (e);
        relation A(x:i32);
        relation Empty(x:i32);
        output Empty;
        A(*x) :- E(x);
    });
    assert_eq!(strata.strata.components.len(), 2);
    assert_eq!(target.incremental.deltas.len(), 2);
    assert_eq!(target.incremental.variants.len(), 1);
    assert_eq!(
        choices(&target),
        vec![
            ("E".into(), vec![0], 0),
            ("A".into(), vec![0], 1),
            ("Empty".into(), vec![0], 1),
        ]
    );
}

#[test]
fn authored_written_order_layouts_preserve_later_delta_probes() {
    let source: incremental::Program =
        syn::parse_str(include_str!("fixtures/written_order.datalog")).unwrap();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    assert_eq!(
        choices(&target),
        vec![
            ("Alloc".into(), vec![0, 1], 0),
            ("VarPointsTo".into(), vec![1, 0], 1),
            ("Assign".into(), vec![1, 0], 1),
            ("VarPointsTo".into(), vec![0, 1], 0),
            ("Assign".into(), vec![0, 1], 0),
            ("VarPointsTo".into(), vec![0, 1], 2),
        ]
    );
    let replay: Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(target, replay);
    check(&source, &replay).unwrap();
}
#[test]
fn delta_demands_cover_constants_later_scans_and_shared_mixed_keys_exactly() {
    let source: incremental::Program =
        syn::parse_str(include_str!("fixtures/delta_probes.datalog")).unwrap();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    let decisions: Vec<_> = target
        .delta_layouts
        .iter()
        .map(|l| (l.relation.to_string(), l.columns.clone(), l.key))
        .collect();
    assert_eq!(
        decisions,
        vec![
            ("R".into(), vec![2, 0, 1], 1),
            ("R".into(), vec![1, 0, 2], 1),
            ("R".into(), vec![0, 1, 2], 0),
            ("R".into(), vec![0, 1, 2], 2)
        ]
    );
    assert_eq!(
        choices(&target),
        vec![
            ("E".into(), vec![0, 1, 2], 0),
            ("R".into(), vec![0, 1, 2], 3),
        ]
    );
    let replay: Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(target, replay);
    check(&source, &replay).unwrap();
}
#[test]
fn inputs_get_an_all_column_layout_only_when_returned_or_negated() {
    let (_, target) = scheduled(syn::parse_quote! {
        struct Inputs;
        relation Read(x:i32,y:i32) = (read);
        relation Returned(x:i32,y:i32) = (returned);
        relation Negated(x:i32,y:i32) = (negated);
        relation Unread(x:i32,y:i32) = (unread);
        relation R(x:i32,y:i32);
        output R, Returned;
        R(*x,*y) :- Read(x,y), Returned(y,z), !Negated(x,y);
    });
    assert_eq!(
        choices(&target),
        vec![
            ("Read".into(), vec![0, 1], 0),
            ("Returned".into(), vec![0, 1], 1),
            ("Returned".into(), vec![0, 1], 2),
            ("Negated".into(), vec![0, 1], 2),
            ("Unread".into(), vec![0, 1], 0),
            ("R".into(), vec![0, 1], 2),
        ]
    );
    // A read-only input names its read layout; no membership layout is added.
    let canonical: Vec<_> = target.providers.iter().map(|p| p.canonical).collect();
    assert_eq!(canonical, [Some(0), Some(2), Some(3), Some(4), Some(5)]);
    let changes: &[fn(&mut Program)] = &[
        // A returned input must be enumerated through an all-column key.
        |p| p.providers[1].canonical = Some(1),
        // A canonical layout belongs to its own relation.
        |p| p.providers[0].canonical = Some(4),
    ];
    for change in changes {
        let mut changed = target.clone();
        change(&mut changed);
        assert!(contract::check(&changed).is_err());
    }
}
#[test]
fn insertion_negation_and_read_semantics_are_checked() {
    let (_, source) = scheduled(
        syn::parse_quote! {struct Q;relation E(x:i32)=(e);relation R(x:i32);output R;R(*x):-E(x);},
    );
    let changes: &[fn(&mut Program)] = &[
        |p| p.policy.insertion = syn::parse_quote!(bag),
        |p| p.policy.negation_keys = syn::parse_quote!(owned),
        |p| p.reads.clear(),
        |p| p.reads[0].position = usize::MAX,
        |p| p.reads[0].index = usize::MAX,
    ];
    for mutate in changes {
        let mut changed = source.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err());
    }
}

#[test]
fn default_providers_record_concrete_types_in_declaration_order() {
    let (_, target) = scheduled(syn::parse_quote! {
        struct Providers;
        relation E(x:i32,y:u64) = (e);
        relation R(y:u64,x:i32);
        output R;
        R(*y,*x) :- E(x,y);
        R(*y,*x) :- R(y,x), E(x,y);
    });
    let expected: Vec<cq_lang_datalog_storage::Providers> = vec![
        syn::parse_quote! {
            canonical { [1] }
            delta { @rows_vec as ::std::vec::Vec<(i32, u64,)> }
            next { @rows_vec as ::std::vec::Vec<(i32, u64,)> }
            delta_init { ::std::vec::Vec::new() }
            next_init { ::std::vec::Vec::new() }
        },
        syn::parse_quote! {
            canonical { [2] }
            delta { @rows_vec as ::std::vec::Vec<(u64, i32,)> }
            next { @rows_vec as ::std::vec::Vec<(u64, i32,)> }
            delta_init { ::std::vec::Vec::new() }
            next_init { ::std::vec::Vec::new() }
        },
    ];
    assert_eq!(target.providers, expected);
    let scan: cq_lang_datalog_storage::Provider = syn::parse_quote!(
        @hash_map as ::std::collections::HashMap<(), ::std::vec::Vec<(i32, u64,)>, ::std::hash::BuildHasherDefault<::cq_datalog::rustc_hash::FxHasher>>
    );
    assert_eq!(target.layouts[0].provider, scan);
    assert_eq!(
        target.layouts[0].protocol,
        cq_lang_datalog_storage::LayoutProtocol::GroupedMap
    );
    // A full-key layout has no payload: it is a key set, not a map of `Vec<()>`.
    let lookup: cq_lang_datalog_storage::Provider = syn::parse_quote!(
        @hash_set as ::std::collections::HashSet<(i32, u64,), ::std::hash::BuildHasherDefault<::cq_datalog::rustc_hash::FxHasher>>
    );
    assert_eq!(target.layouts[1].provider, lookup);
    assert_eq!(
        target.layouts[1].protocol,
        cq_lang_datalog_storage::LayoutProtocol::Set
    );
    assert!(
        target
            .layouts
            .iter()
            .all(|layout| layout.maintenance == "admitted_rows")
    );
    assert!(
        target
            .delta_layouts
            .iter()
            .all(|layout| layout.maintenance == "replace_each_run")
    );
    let replay: Program = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(target, replay);
}

#[test]
fn delta_driver_is_recorded_and_independently_checked() {
    let source: source::Program = syn::parse_quote! {
        struct Drivers;
        relation E(x:i32,y:i32) = (e);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- E(x,y);
        R(*x,*z) :- E(x,y), R(y,z);
    };
    let strata = stratify::compile(&source).unwrap();
    let incremental = cq_datalog_incremental::compile_with_driver(
        &strata,
        cq_datalog_incremental::DriverPolicy::DeltaFirst,
    )
    .unwrap();
    let target = cq_datalog_storage::compile(&incremental).unwrap();
    let variant = &target.incremental.variants[1];
    assert_eq!(variant.delta, Some(1));
    assert_eq!(variant.order, [1, 0]);
    assert!(matches!(&variant.query.body[0], BodyItem::Positive { atom }
        if atom.relation == target.incremental.deltas[0].name));
    assert!(target.delta_layouts.is_empty());
    assert!(
        target
            .to_token_stream()
            .to_string()
            .contains("delta 1 order [1 , 0]")
    );
    let replay = syn::parse2(target.to_token_stream()).unwrap();
    check(&incremental, &replay).unwrap();
    let mut wrong = target.clone();
    wrong.incremental.variants[1].order = vec![0, 1];
    assert!(contract::check(&wrong).is_err());
    let mut wrong = target.clone();
    let body = &mut wrong.incremental.variants[1].query.body;
    let first = body[0].clone();
    body[0] = body[1].clone();
    body[1] = first;
    assert!(contract::check(&wrong).is_err());
    let mut wrong = target.clone();
    wrong.incremental.variants[1].delta = Some(0);
    assert!(contract::check(&wrong).is_err());
    let cpu = cq_datalog_incremental::compile(&strata).unwrap();
    assert_eq!(cpu.variants[1].order, [0, 1]);
    let mut wrong = target.clone();
    let index = wrong
        .reads
        .iter()
        .find(|read| read.variant == 1 && read.position == 1)
        .unwrap()
        .index;
    wrong.layouts[index].columns.swap(0, 1);
    assert!(contract::check(&wrong).is_err());
}

#[test]
fn delta_driver_can_cross_clauses_when_their_inputs_are_bound() {
    for clause in [
        "where x > 0",
        "if *x > 0",
        "!Blocked(x)",
        "let copied = *x",
        "for copied in [*x]",
    ] {
        let source: source::Program = syn::parse_str(&format!(
            "struct Dependencies;
             relation E(x:i32) = (e);
             relation Blocked(x:i32) = (blocked);
             relation R(x:i32);
             output R;
             R(*x) :- E(x);
             R(*x) :- E(x), {clause}, R(x);"
        ))
        .unwrap();
        let strata = stratify::compile(&source).unwrap();
        let target = cq_datalog_incremental::compile_with_driver(
            &strata,
            cq_datalog_incremental::DriverPolicy::DeltaFirst,
        )
        .unwrap();
        assert_eq!(target.variants[1].order, [0, 1, 2]);
        let mut reordered = target.clone();
        let body = &target.variants[1].query.body;
        reordered.variants[1].order = vec![2, 1, 0];
        reordered.variants[1].query.body = [body[2].clone(), body[1].clone(), body[0].clone()]
            .into_iter()
            .collect();
        incremental::contract::check(&reordered).unwrap();
        let storage = cq_datalog_storage::compile(&reordered).unwrap();
        check(&reordered, &storage).unwrap();

        let mut unbound = target.clone();
        unbound.variants[1].order = vec![1, 2, 0];
        unbound.variants[1].query.body = [body[1].clone(), body[2].clone(), body[0].clone()]
            .into_iter()
            .collect();
        assert!(
            incremental::contract::check(&unbound).is_err(),
            "clause must not precede every binder of x: {clause}"
        );
    }
}
