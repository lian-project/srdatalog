use cq_lang_datalog_storage::{Layout, Program, check_rewrite, contract, seminaive};
fn authored(text: &str) -> Program {
    cq_datalog_storage::compile(&syn::parse_str(text).unwrap()).unwrap()
}
use quote::ToTokens;

const SEMINAIVE: &str = include_str!("fixtures/seminaive.datalog");

#[test]
fn layouts_require_complete_permutations_and_available_leading_keys() {
    let original: Program = authored(SEMINAIVE);
    let mutations: &[fn(&mut Program)] = &[
        |p| p.layouts.clear(),
        |p| {
            p.layouts.pop();
        },
        |p| p.layouts.reverse(),
        |p| p.layouts[0].relation = syn::parse_quote!(Unknown),
        |p| p.layouts[0].relation = syn::parse_quote!(ReachChanges),
        |p| p.layouts[0].relation = syn::parse_quote!(Blocked),
        |p| p.layouts[0].columns.clear(),
        |p| p.layouts[0].columns = vec![0],
        |p| p.layouts[0].columns = vec![0, 0],
        |p| p.layouts[0].columns = vec![0, 2],
        |p| p.layouts[0].columns = vec![0, 1, 2],
        |p| p.layouts[0].columns = vec![1, 0],
        |p| p.layouts[0].key = 3,
        |p| p.layouts[0].key = 1,
        |p| p.layouts[2].columns = vec![1, 0],
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "mutation {index}");
        assert!(
            check_rewrite(&original, &changed).is_err(),
            "rewrite {index}"
        );
        assert!(
            check_rewrite(&changed, &original).is_err(),
            "invalid rewrite source {index}"
        );
    }
}

#[test]
fn storage_choices_are_not_accepted_by_logical_languages() {
    let source = authored(SEMINAIVE);
    assert!(syn::parse2::<seminaive::Program>(source.to_token_stream()).is_err());
    assert!(syn::parse2::<seminaive::strata::Program>(source.to_token_stream()).is_err());
    assert!(syn::parse2::<seminaive::strata::source::Program>(source.to_token_stream()).is_err());
}
#[test]
fn layout_syntax_round_trips_and_rejects_malformed_records() {
    let source = authored(SEMINAIVE);
    let tokens = source.to_token_stream();
    assert_eq!(syn::parse2::<Program>(tokens.clone()).unwrap(), source);
    for malformed in [
        tokens.to_string().replacen("key { 0", "key { -1", 1),
        tokens.to_string().replacen("columns", "unknown", 1),
    ] {
        assert!(syn::parse_str::<Program>(&malformed).is_err());
    }
}

#[test]
fn variant_order_does_not_redefine_layout_order_but_rewrites_preserve_both() {
    let source: Program = authored(SEMINAIVE);
    let mut reversed = source.seminaive.clone();
    reversed.variants.reverse();
    let target = cq_datalog_storage::compile(&reversed).unwrap();
    contract::check(&target).unwrap();
    assert_eq!(source.layouts, target.layouts);
    assert_eq!(source.delta_layouts, target.delta_layouts);
    assert!(check_rewrite(&source, &target).is_err());
    let mut erased = source.clone();
    erased.reads.clear();
    assert!(contract::check(&erased).is_err());
    assert!(check_rewrite(&source, &erased).is_err());
}

#[test]
fn source_order_not_later_delta_bindings_determines_var_points_to_keys() {
    let source: Program = authored(include_str!("fixtures/written_order.datalog"));
    contract::check(&source).unwrap();
    let mut reversed = source.seminaive.clone();
    reversed.variants.reverse();
    let reordered = cq_datalog_storage::compile(&reversed).unwrap();
    contract::check(&reordered).unwrap();
    assert!(check_rewrite(&source, &reordered).is_err());

    // The later delta binds heap only after VarPointsTo(heap,from).
    // Its col1 host is shared with an earlier variant, not replaced by col0+1.
    assert_eq!(source.layouts[1].columns, [1, 0]);
    assert_eq!(source.layouts[1].key, 1);
    let mut missing = source.clone();
    missing.layouts.remove(1);
    assert!(contract::check(&missing).is_err());
    let mut prebound = source.clone();
    prebound.layouts[3].key = 1;
    prebound.layouts[3].columns = vec![1, 0];
    assert!(contract::check(&prebound).is_err());
    let replay: Program = syn::parse2(source.to_token_stream()).unwrap();
    assert_eq!(source, replay);
    contract::check(&replay).unwrap();
}

#[test]
fn authored_constant_keys_are_optional_but_new_variables_and_wildcards_are_not_keys() {
    let source = cq_datalog_storage::compile(&syn::parse_quote! {
        struct Constants;
        relation E(x:i32,y:i32,z:i32) = (e);
        relation R(x:i32);
        output R;
        R(*x) :- E(x,x,7), E(_,x,(1 + 2));
        strata { component [R]; }
        seminaive { scheme seminaive_covering;


            delta R = D;


            variant 0 seed { R(*x) :- E(x,x,7), E(_,x,(1 + 2)); }
        }
    })
    .unwrap();
    contract::check(&source).unwrap();
    for index in 0..2 {
        let mut missing_constant = source.clone();
        missing_constant.layouts[index].key -= 1;
        respell(&mut missing_constant, index);
        check_rewrite(&source, &missing_constant).unwrap();
    }
    let mut repeated = source.clone();
    repeated.layouts[0].key = 2;
    respell(&mut repeated, 0);
    assert!(contract::check(&repeated).is_err());
    let mut wildcard = source.clone();
    wildcard.layouts[1].key = 3;
    respell(&mut wildcard, 1);
    assert!(contract::check(&wildcard).is_err());
}

#[test]
fn direct_factored_delta_requires_declaration_order_to_be_key_first() {
    let strata = cq_datalog_stratify::compile(&syn::parse_quote! {
        struct Groups;
        relation Seed(a:i32,b:i32) = (seeds);
        relation Edge(x:i32,y:i32) = (edges);
        relation R(a:i32,b:i32);
        output R;
        R(*a,*b) :- Seed(a,b);
        R(b,c) :- R(a,b), Edge(a,c);
        R(a,c) :- R(a,b), Edge(b,c);
    }).unwrap();
    let mut variants = cq_datalog_seminaive::compile(&strata).unwrap();
    seminaive::factorize_deltas(&mut variants, false);
    let mut storage = cq_datalog_storage::compile(&variants).unwrap();
    let mut roots = storage.reads.iter_mut().filter(|r| {
        r.position == 0 && variants.variants[r.variant].factorize_delta
    });
    let direct = roots.next().unwrap();
    assert!(direct.kind == "direct");
    let permuted = roots.next().unwrap();
    assert_eq!(permuted.columns, [1, 0]);
    // Both scans read R's delta. Substituting the direct scan satisfies
    // arity, lifetime and declaration order, but groups on the wrong field.
    permuted.kind = direct.kind.clone();
    permuted.index = direct.index;
    permuted.columns = direct.columns.clone();
    storage.rebind_demands();
    assert!(contract::check(&storage).err().unwrap().to_string().contains("J ++ P"));
}

#[test]
fn delta_layouts_require_idb_relations_and_available_keys() {
    let original: Program = authored(include_str!("fixtures/written_order.datalog"));
    let mutations: &[fn(&mut Program)] = &[
        |p| p.delta_layouts.clear(),
        |p| {
            p.delta_layouts.pop();
        },
        |p| p.delta_layouts.reverse(),
        |p| p.delta_layouts[0].relation = syn::parse_quote!(Unknown),
        |p| p.delta_layouts[0].relation = syn::parse_quote!(RecentPointsTo),
        |p| p.delta_layouts[0].relation = syn::parse_quote!(Assign),
        |p| p.delta_layouts[0].columns.clear(),
        |p| p.delta_layouts[0].columns = vec![0],
        |p| p.delta_layouts[0].columns = vec![0, 0],
        |p| p.delta_layouts[0].columns = vec![0, 2],
        |p| p.delta_layouts[0].columns = vec![0, 1, 2],
        |p| p.delta_layouts[0].columns = vec![0, 1],
        |p| p.delta_layouts[0].key = 2,
        |p| p.delta_layouts[0].key = 3,
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "delta mutation {index}");
        assert!(
            check_rewrite(&original, &changed).is_err(),
            "delta rewrite {index}"
        );
    }
}

#[test]
fn alternate_layouts_and_recorded_reads_are_admissible() {
    let original = authored(SEMINAIVE);
    let mut alternate = original.clone();
    let index = alternate.layouts.len();
    alternate.layouts.push(Layout {
        relation: syn::parse_quote!(Edge),
        columns: vec![1, 0],
        key: 0,
        provider: syn::parse_quote!(
            @hash_map as ::std::collections::HashMap<(), ::std::vec::Vec<(i32, i32,)>, ::cq_storage::HashState>
        ),
        hasher: cq_lang_datalog_storage::Hasher::Keyed,
        maintenance: syn::parse_quote!(admitted_rows),
        protocol: cq_lang_datalog_storage::LayoutProtocol::GroupedMap,
        view: None,
    });
    alternate.reads[0].index = index;
    alternate.reads[0].columns = vec![1, 0];
    check_rewrite(&original, &alternate).unwrap();
    cq_datalog_storage::check(&original.seminaive, &alternate).unwrap();

    // Layout storage order is not an IR obligation when bindings are updated.
    let count = alternate.layouts.len();
    alternate.layouts.reverse();
    for read in &mut alternate.reads {
        if read.kind == "full" {
            read.index = count - 1 - read.index;
        }
    }
    for provider in &mut alternate.providers {
        provider.canonical = provider.canonical.map(|canonical| count - 1 - canonical);
    }
    alternate.reads.reverse();
    alternate.rebind_demands();
    check_rewrite(&original, &alternate).unwrap();

    // Every declared extra structure has its own checked maintenance record.
    alternate.layouts.push(original.layouts[0].clone());
    alternate.delta_layouts.push(Layout {
        relation: syn::parse_quote!(Result),
        columns: vec![1, 0],
        key: 0,
        provider: syn::parse_quote!(
            @hash_map as ::std::collections::HashMap<(), ::std::vec::Vec<(i32, i32,)>, ::cq_storage::HashState>
        ),
        hasher: cq_lang_datalog_storage::Hasher::Keyed,
        maintenance: syn::parse_quote!(replace_each_run),
        protocol: cq_lang_datalog_storage::LayoutProtocol::GroupedMap,
        view: None,
    });
    check_rewrite(&original, &alternate).unwrap();
}

#[test]
fn every_read_must_serve_exactly_its_positive_occurrence() {
    let original = authored(SEMINAIVE);
    let mutations: &[fn(&mut Program)] = &[
        |p| p.reads.push(p.reads[0].clone()),
        |p| p.reads[0].variant = usize::MAX,
        |p| p.reads[0].position = usize::MAX,
        |p| p.reads[0].index = usize::MAX,
        |p| p.reads[0].kind = syn::parse_quote!(other),
        |p| p.reads[0].kind = syn::parse_quote!(delta),
        |p| p.reads[0].kind = syn::parse_quote!(direct),
        |p| p.reads[0].columns = vec![1, 0],
        |p| p.reads[1].kind = syn::parse_quote!(full),
        |p| p.reads[1].index = 0,
        |p| p.reads[1].columns = vec![1, 0],
        |p| p.negations.clear(),
        |p| p.negations[0].component = usize::MAX,
        |p| p.negations[0].relation = 0,
        |p| p.negations[0].columns.clear(),
        |p| p.negations[0].filters.push((1, syn::parse_quote!(7))),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "read mutation {index}");
    }
}

#[test]
fn negations_record_a_checked_set_key_provider_and_hasher() {
    use cq_lang_datalog_storage::{Hasher, LayoutProtocol, provider};
    let original = authored(SEMINAIVE);
    assert!(!original.negations.is_empty());
    for negative in &original.negations {
        assert_eq!(
            negative.provider,
            syn::parse_quote!(@hash_set as ::std::collections::HashSet<_, ::std::hash::BuildHasherDefault<::cq_datalog::rustc_hash::FxHasher>>)
        );
        assert_eq!(negative.hasher, Hasher::Fx);
    }
    let tokens = original.to_token_stream();
    assert_eq!(syn::parse2::<Program>(tokens).unwrap(), original);
    // Legal alternatives: the keyed hasher, and a declared verbatim set token.
    let mut keyed = original.clone();
    keyed.negations[0].provider = syn::parse_quote!(@hash_set as ::cq_storage::HashSet<_>);
    keyed.negations[0].hasher = Hasher::Keyed;
    check_rewrite(&original, &keyed).unwrap();
    let mut authored_set = original.clone();
    authored_set.tokens.push(provider::declared(
        "custom_set",
        provider::Spelling::Verbatim,
        Some(LayoutProtocol::Set),
        provider::Admission::None,
        false,
        provider::TaskHasher::Fx,
        &[provider::HostRead::Membership],
        &[],
    ));
    authored_set.negations[0].provider = syn::parse_quote!(@custom_set as ::my::KeySet<_>);
    authored_set.negations[0].hasher = Hasher::None;
    check_rewrite(&original, &authored_set).unwrap();
    // Illegal records: spelling, hasher, token and protocol must agree.
    let mutations: &[fn(&mut Program)] = &[
        |p| p.negations[0].hasher = Hasher::Keyed,
        |p| p.negations[0].hasher = Hasher::None,
        |p| {
            p.negations[0].provider.ty =
                syn::parse_quote!(::std::collections::HashSet<(i32,), ::cq_storage::HashState>)
        },
        |p| p.negations[0].provider.token = syn::parse_quote!(undeclared),
        |p| {
            p.negations[0].provider = syn::parse_quote!(
                @hash_map as ::std::collections::HashMap<_, ::std::vec::Vec<()>, ::std::hash::BuildHasherDefault<::cq_datalog::rustc_hash::FxHasher>>
            )
        },
        |p| {
            p.negations[0].provider = syn::parse_quote!(@rows_vec as ::std::vec::Vec<_>);
            p.negations[0].hasher = Hasher::None;
        },
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(
            contract::check(&changed).is_err(),
            "key-set mutation {index}"
        );
    }
}

#[test]
fn rust_bindings_are_available_only_after_their_written_clause() {
    let original = authored(
        "struct Q; relation E(x:i32,y:i32)=(e); relation R(x:i32); output R;
         R(*x) :- E(x,_), let n = x, for y in [x], E(n,y);
         strata { component [R]; }
         seminaive { scheme seminaive_covering; delta R = D;
           variant 0 seed { R(*x) :- E(x,_), let n = x, for y in [x], E(n,y); }
         }",
    );
    let mut alternate = original.clone();
    let index = alternate.layouts.len();
    alternate.layouts.push(Layout {
        relation: syn::parse_quote!(E),
        columns: vec![1, 0],
        key: 2,
        provider: syn::parse_quote!(
            @hash_map as ::std::collections::HashMap<(i32, i32,), ::std::vec::Vec<()>, ::cq_storage::HashState>
        ),
        hasher: cq_lang_datalog_storage::Hasher::Keyed,
        maintenance: syn::parse_quote!(admitted_rows),
        protocol: cq_lang_datalog_storage::LayoutProtocol::GroupedMap,
        view: None,
    });
    alternate.reads[1].index = index;
    alternate.reads[1].columns = vec![1, 0];
    alternate.rebind_demands();
    check_rewrite(&original, &alternate).unwrap();
    alternate.reads[0].index = index;
    alternate.reads[0].columns = vec![1, 0];
    alternate.rebind_demands();
    assert!(contract::check(&alternate).is_err());
}

#[test]
fn direct_delta_scans_may_replace_later_indexed_probes() {
    let original = authored(SEMINAIVE);
    let mut alternate = original.clone();
    let read = alternate
        .reads
        .iter_mut()
        .find(|r| r.kind == "delta")
        .unwrap();
    read.kind = syn::parse_quote!(direct);
    read.index = 2;
    read.columns = vec![0, 1];
    alternate.rebind_demands();
    check_rewrite(&original, &alternate).unwrap();
}

#[test]
fn provider_coverage_and_every_layout_maintenance_are_required() {
    let original = authored(SEMINAIVE);
    let mutations: &[fn(&mut Program)] = &[
        |p| p.providers.clear(),
        |p| {
            p.providers.pop();
        },
        |p| p.providers.push(p.providers[0].clone()),
        |p| p.layouts[0].maintenance = syn::parse_quote!(every_candidate),
        |p| p.layouts[0].maintenance = syn::parse_quote!(replace_each_run),
        |p| p.delta_layouts[0].maintenance = syn::parse_quote!(append),
        |p| p.delta_layouts[0].maintenance = syn::parse_quote!(admitted_rows),
        |p| p.providers[2].next = syn::parse_quote!(@rows_vec as custom::DifferentRows),
        |p| p.providers[2].canonical = Some(usize::MAX),
        |p| p.providers[2].canonical = None,
        |p| p.providers[2].canonical = p.providers[0].canonical,
        |p| {
            let reach = p.providers[2].canonical_layout();
            p.layouts[reach].key -= 1;
        },
        |p| {
            p.providers[0].delta = syn::parse_quote!(@rows_vec as custom::UnusedRows);
            p.providers[0].next = syn::parse_quote!(@rows_vec as custom::UnusedRows);
        },
        |p| p.providers[0].delta_init = syn::parse_quote!(custom::empty()),
        |p| p.providers[0].next_init = syn::parse_quote!(custom::empty()),
        |p| {
            let mut extra = p.layouts[0].clone();
            extra.maintenance = syn::parse_quote!(omit);
            p.layouts.push(extra);
        },
        |p| {
            let mut extra = p.delta_layouts[0].clone();
            extra.maintenance = syn::parse_quote!(omit);
            p.delta_layouts.push(extra);
        },
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(
            contract::check(&changed).is_err(),
            "provider mutation {index}"
        );
        assert!(check_rewrite(&original, &changed).is_err());
        assert!(cq_datalog_storage::check(&original.seminaive, &changed).is_err());
    }
}

#[test]
fn opaque_providers_and_initializers_are_not_whitelisted() {
    let original = authored(SEMINAIVE);
    let mut alternate = original.clone();
    // Opaque providers are authored verbatim tokens with declared facts.
    let canonical = alternate.providers[2].canonical_layout();
    for (name, protocol) in [
        ("custom_delta", None),
        ("ordered_set", Some(alternate.layouts[canonical].protocol)),
        (
            "ordered_map",
            Some(cq_lang_datalog_storage::LayoutProtocol::GroupedMap),
        ),
    ] {
        alternate
            .tokens
            .push(cq_lang_datalog_storage::provider::declared(
                name,
                cq_lang_datalog_storage::provider::Spelling::Verbatim,
                protocol,
                cq_lang_datalog_storage::provider::Admission::None,
                false,
                cq_lang_datalog_storage::provider::TaskHasher::Fx,
                &[],
                &[],
            ));
    }
    let provider = &mut alternate.providers[2];
    provider.delta = syn::parse_quote!(@custom_delta as custom::Delta<(i32, i32,)>);
    provider.next = syn::parse_quote!(@custom_delta as custom::Delta<(i32, i32,)>);
    provider.delta_init = syn::parse_quote!(custom::Delta::empty());
    provider.next_init = syn::parse_quote!(custom::Delta::empty());
    alternate.layouts[canonical].provider = syn::parse_quote!(
        @ordered_set as ::std::collections::BTreeMap<(i32, i32,), ::std::vec::Vec<()>>
    );
    alternate.layouts[0].provider = syn::parse_quote!(
        @ordered_map as ::std::collections::BTreeMap<(), ::std::vec::Vec<(i32, i32,)>>
    );
    alternate.delta_layouts[0].provider = syn::parse_quote!(
        @ordered_map as ::std::collections::BTreeMap<(i32,), ::std::vec::Vec<(i32,)>>
    );
    alternate.layouts[canonical].hasher = cq_lang_datalog_storage::Hasher::None;
    alternate.layouts[0].hasher = cq_lang_datalog_storage::Hasher::None;
    alternate.delta_layouts[0].hasher = cq_lang_datalog_storage::Hasher::None;
    check_rewrite(&original, &alternate).unwrap();
    cq_datalog_storage::check(&original.seminaive, &alternate).unwrap();
    let replay: Program = syn::parse2(alternate.to_token_stream()).unwrap();
    assert_eq!(replay, alternate);
    contract::check(&replay).unwrap();
}

#[test]
fn provider_records_reject_missing_or_malformed_fields() {
    let source = authored(SEMINAIVE);
    let provider = source.providers[0].to_token_stream().to_string();
    for malformed in [
        provider.replacen("canonical", "unknown", 1),
        provider.replacen("delta_init", "unknown", 1),
        provider.replacen("next_init", "unknown", 1),
        provider.replacen("canonical {", "canonical { x", 1),
    ] {
        assert!(syn::parse_str::<cq_lang_datalog_storage::Providers>(&malformed).is_err());
    }
    let layout = source.layouts[0].to_token_stream().to_string();
    for malformed in [
        layout.replacen("provider", "unknown", 1),
        layout.replacen("maintenance", "unknown", 1),
        layout.replacen("provider {", "provider { 123", 1),
    ] {
        assert!(syn::parse_str::<Layout>(&malformed).is_err());
    }
}

/// Respell a base-token layout after its key changed: the token's spelling of
/// the new key/payload schema (a full-key set becomes a grouped map).
fn respell(program: &mut Program, index: usize) {
    use cq_lang_datalog_storage::provider;
    let layout = &mut program.layouts[index];
    let declaration = program
        .seminaive
        .strata
        .source
        .declarations
        .iter()
        .find(|declaration| declaration.name == layout.relation)
        .unwrap();
    let (key, payload) =
        cq_lang_datalog_storage::layout_schema(declaration, &layout.columns, layout.key);
    let token = provider::hash_map();
    layout.protocol = cq_lang_datalog_storage::LayoutProtocol::GroupedMap;
    layout.provider.ty = provider::spell(&token, &key, &payload, layout.hasher).unwrap();
    layout.provider.token = token.token;
}

/// `R(x,1)` (a constant view, read as a direct delta in R's component and as a
/// keyed full layout later) and `R(x,x)` (a repeat view, read full later).
const VIEWS: &str = "
    struct Q;
    relation E(x:i32,y:i32) = (e);
    relation R(x:i32,y:i32);
    relation T(x:i32);
    output R, T;
    R(*x,*y) :- E(x,y);
    R(*x,*z) :- R(x,1), E(x,z);
    R(*x,*z) :- R(x,y), E(y,z);
    T(*y) :- E(x,y), R(x,1);
    T(*x) :- R(x,x);
";

fn specialized(text: &str) -> Program {
    let source = syn::parse_str(text).unwrap();
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let strata = cq_datalog_specialize::compile(&strata).unwrap();
    let seminaive = cq_datalog_seminaive::compile(&strata).unwrap();
    cq_datalog_storage::compile(&seminaive).unwrap()
}

fn view_relations(program: &Program) -> Vec<usize> {
    let source = &program.seminaive.strata.source;
    (0..source.declarations.len())
        .filter(|&index| source.view(&source.declarations[index].name).is_some())
        .collect()
}

fn relation_index(program: &Program, layout: &Layout) -> usize {
    let source = &program.seminaive.strata.source;
    source
        .declarations
        .iter()
        .position(|declaration| declaration.name == layout.relation)
        .unwrap()
}

#[test]
fn view_layouts_are_filtered_with_their_base_and_views_have_no_canonical_layout() {
    use cq_lang_datalog_storage::ViewLayout;
    let original = specialized(VIEWS);
    contract::check(&original).unwrap();
    let views = view_relations(&original);
    assert_eq!(views.len(), 2);
    for &view in &views {
        assert_eq!(original.providers[view].canonical, None);
    }
    // Every layout of a view is a filtered layout maintained with its base,
    // and each is read: no all-column canonical layout was added for a view.
    for (index, layout) in original.layouts.iter().enumerate() {
        let view = views.contains(&relation_index(&original, layout));
        assert_eq!(layout.view, view.then_some(ViewLayout { base: None }));
        assert_eq!(layout.maintenance == "view_of_base", view);
        if view {
            assert!(original.reads.iter().any(|read| read.kind == "full" && read.index == index));
        }
    }
    let view_layout = original
        .layouts
        .iter()
        .position(|layout| layout.view.is_some())
        .unwrap();
    let base_layout = original
        .layouts
        .iter()
        .position(|layout| layout.view.is_none())
        .unwrap();
    let view = relation_index(&original, &original.layouts[view_layout]);
    let mutations: Vec<Box<dyn Fn(&mut Program)>> = vec![
        // A canonical layout for a view.
        Box::new(move |p| p.providers[view].canonical = Some(view_layout)),
        // A view layout without its realization.
        Box::new(move |p| p.layouts[view_layout].view = None),
        // A view layout published on its own.
        Box::new(move |p| p.layouts[view_layout].maintenance = syn::parse_quote!(admitted_rows)),
        // A base layout claiming a view realization or view maintenance.
        Box::new(move |p| p.layouts[base_layout].view = Some(ViewLayout { base: None })),
        Box::new(move |p| p.layouts[base_layout].maintenance = syn::parse_quote!(view_of_base)),
        // A non-view relation without a canonical layout.
        Box::new(|p| p.providers[0].canonical = None),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "mutation {index}");
    }
    let reparsed: Program = syn::parse2(original.to_token_stream()).unwrap();
    assert_eq!(reparsed, original);
}

#[test]
fn subtree_view_layouts_require_their_base_ordered_by_the_fixed_prefix() {
    use cq_lang_datalog_storage::ViewLayout;
    let mut program = specialized(VIEWS);
    let source = program.seminaive.strata.source.clone();
    let view = source
        .views
        .iter()
        .find(|view| !view.constants().is_empty())
        .unwrap();
    let base = source
        .declarations
        .iter()
        .position(|declaration| declaration.name == view.base)
        .unwrap();
    let view_layout = program
        .layouts
        .iter()
        .position(|layout| layout.relation == view.name)
        .unwrap();
    assert!(program.filtered_view(&view.name));
    // A P-first base layout: the fixed positions, then the view layout's
    // columns mapped back to base positions, keyed by the fixed prefix.
    let columns = view.columns();
    let fixed = view.fixed();
    let mut subtree = program.layouts[program.providers[base].canonical.unwrap()].clone();
    subtree.columns = fixed
        .iter()
        .copied()
        .chain(program.layouts[view_layout].columns.iter().map(|&column| columns[column]))
        .collect();
    subtree.key = fixed.len();
    program.layouts.push(subtree);
    let subtree = program.layouts.len() - 1;
    respell(&mut program, subtree);
    program.layouts[view_layout].view = Some(ViewLayout {
        base: Some(subtree),
    });
    contract::check(&program).unwrap();
    // DL-FilterView: the view stays filtered exactly while it keeps a filtered layout.
    let filtered_layouts = program
        .layouts
        .iter()
        .chain(&program.delta_layouts)
        .filter(|layout| layout.relation == view.name && layout.view == Some(ViewLayout { base: None }))
        .count();
    assert_eq!(program.filtered_view(&view.name), filtered_layouts > 0);
    let view_index = source.views.iter().position(|candidate| candidate.name == view.name).unwrap();
    let reparsed: Program = syn::parse2(program.to_token_stream()).unwrap();
    assert_eq!(reparsed, program);
    let mutations: Vec<Box<dyn Fn(&mut Program)>> = vec![
        // The base order does not start with the fixed prefix.
        Box::new(move |p| {
            p.layouts[subtree].columns.reverse();
            respell(p, subtree);
        }),
        // The base key does not cover the fixed prefix.
        Box::new(move |p| {
            p.layouts[subtree].key = 0;
            respell(p, subtree);
        }),
        // The base is a layout of another relation, or absent.
        Box::new(move |p| p.layouts[view_layout].view = Some(ViewLayout { base: Some(view_layout) })),
        Box::new(move |p| p.layouts[view_layout].view = Some(ViewLayout { base: Some(usize::MAX) })),
        // DL-SubtreeView: a view carrying a predicate is never a subtree.
        Box::new(move |p| {
            p.seminaive.strata.source.views[view_index].predicates = vec![syn::parse_quote!(x > 0)];
        }),
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = program.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "mutation {index}");
    }
}

#[test]
fn selected_requirements_are_checked_in_source_coordinates() {
    use cq_datalog_fork::demands::{Lookup, Requirements};
    let source = cq_datalog_stratify::compile(&syn::parse_quote! {
        struct Read;
        relation Pair(a:i32,b:i32) = (pairs);
        relation Out(a:i32,b:i32);
        output Out;
        Out(*a,*b) :- Pair(a,b);
    }).unwrap();
    let inc = cq_datalog_seminaive::compile(&source).unwrap();
    let report = |occurrences, occurrence, keys: &[&[&str]]| {
        Ok(Some(Requirements {
            occurrences,
            lookups: keys.iter().map(|columns| Lookup {
                occurrence,
                columns: columns.iter().map(|s| syn::parse_str(s).unwrap()).collect(),
            }).collect(),
        }))
    };
    let bind = |occurrences, occurrence, keys: &[&[&str]]| {
        cq_datalog_storage::compile_using(&inc, quote::quote!(), &|_| report(occurrences, occurrence, keys))
    };
    let result = bind(1, 0, &[&["b"], &["b", "a"], &["b"]]).unwrap();
    assert_eq!(result.demands.len(), 2);
    assert_eq!(result.reads[0].columns, [1, 0]);
    // A full key does not distinguish permutations. The final compiler
    // still has to find it in the recording for this exact occurrence.
    let proper = bind(1, 0, &[&["b"]]).unwrap();
    assert_eq!(proper.layouts, result.layouts);
    assert_eq!(proper.reads, result.reads);
    let replay = |storage: &Program| {
        cq_datalog_fork::compile_using(storage, quote::quote!(), &|_| report(1, 0, &[&["a", "b"]]))
    };
    replay(&result).unwrap();
    assert!(replay(&proper).unwrap_err().to_string().contains("CK-DL-LookupDemand"));
    let full = bind(1, 0, &[&["a", "b"]]).unwrap();
    assert_eq!(full.layouts, bind(1, 0, &[]).unwrap().layouts);
    assert_ne!(full.reads[0].columns, proper.reads[0].columns);
    assert!(bind(2, 0, &[&["a"]]).is_err());
    assert!(bind(1, 1, &[&["a"]]).is_err());
    assert!(bind(1, 0, &[&["not_a_column"]]).is_err());
    assert!(bind(1, 0, &[&[]]).is_err());
    assert!(bind(1, 0, &[&["a"], &["b"]]).unwrap_err().to_string().contains("nested"));
}

/// DL-LookupDemand / CK-DL-LookupDemand: every planned lookup is recorded,
/// bound like its read, in the read's lifetime, and leads its layout.
#[test]
fn lookup_demands_are_recorded_leading_reads_of_their_layouts() {
    let original = authored(SEMINAIVE);
    assert!(!original.demands.is_empty());
    let round = cq_datalog_fork::compile(&original).unwrap();
    // A missing demand: the final holes still look the read up.
    let mut missing = original.clone();
    missing.demands.remove(0);
    contract::check(&missing).unwrap();
    assert!(check_rewrite(&original, &missing).is_err());
    let mut unrecorded = round.clone();
    unrecorded.storage = missing.clone();
    assert!(cq_datalog_fork::check(&missing, &unrecorded).is_err());
    let mutations: &[fn(&mut Program)] = &[
        // A demand bound to a layout it does not lead.
        |p| {
            let demand = &p.demands[0];
            let read = p.reads.iter().find(|r| r.variant == demand.variant && r.position == demand.position).unwrap();
            let trailing = *read.columns.last().unwrap();
            assert!(!demand.columns.contains(&trailing) || demand.columns.len() == read.columns.len());
            p.demands[0].columns = vec![trailing];
        },
        // The wrong lifetime: a full read recorded as a delta lookup and back.
        |p| {
            p.demands[0].kind = if p.demands[0].kind == "full" {
                syn::parse_quote!(delta)
            } else {
                syn::parse_quote!(full)
            }
        },
        |p| p.demands[0].index = usize::MAX,
        |p| p.demands[0].relation = syn::parse_quote!(Unknown),
        |p| p.demands[0].columns.clear(),
        |p| p.demands.push(p.demands[0].clone()),
        |p| p.demands[0].position = usize::MAX,
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert!(contract::check(&changed).is_err(), "demand mutation {index}");
    }
}
