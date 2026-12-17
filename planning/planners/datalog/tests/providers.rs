use cq_cost::cost::formula::schedule::Library;
use cq_datalog_schedules::relational::{self, Realization};
use cq_lang_structures::{self as ir, provider::base};
use cq_stage::Language;
use quote::{ToTokens, quote};

fn fixture() -> Realization {
    let physical = syn::parse_quote! { physical {
        relation L(a:i64); relation R(a:i64,b:i64);
        l = pipe rename L {a -> x};
        r = let rename R {a -> x,b -> y};
        joined = pipe probe first [x] l,r;
        result = let canon project joined keep {x,y};
        return result as answer(x,y);
    }};
    let selected = cq_structure_selection::compile(&physical).unwrap();
    Realization::new(physical, selected)
}

#[test]
fn semantic_binding_not_spelling_selects_the_physical_provider() {
    let mut lib = Library::default();
    lib.install("cq", relational::library().unwrap()).unwrap();
    let mut other = Library::default();
    // Same spelling, different declaration. Neither name is a keyword.
    other
        .constant("sort", base::declaration("hash_index"))
        .unwrap();
    other.constant("hash", base::declaration("sort")).unwrap();
    lib.install("other", other).unwrap();
    let space = lib
        .implementations::<_, Realization, _>(
            (),
            "
        layout <- {indexed, runs}; match layout {
            indexed => { fn(x) {
                y <- cq::probe_index[hash](x);
                z <- cq::distinct_rows[result, sort](y);
                return z;
            } }
            runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
        }",
            || Ok(fixture()),
        )
        .unwrap()
        .constrain(Default::default())
        .unwrap();
    let indexed = space
        .replay(&[("layout".into(), "indexed".into())].into())
        .unwrap();
    let run = lib
        .compile_graph::<Realization, Realization, _>(
            (),
            "fn(x) {
        y <- cq::probe_index[other::sort](x);
        z <- cq::distinct_rows[result, other::hash](y);
        return z;
    }",
        )
        .unwrap();
    let aliased = run(fixture()).unwrap();
    assert_eq!(
        aliased.to_token_stream().to_string(),
        indexed.to_token_stream().to_string()
    );
    let (binding, winner) = space
        .select(space.candidates(), |plan| {
            let facts = ir::contract::check(&plan.physical, &plan.structures)?;
            let provider = &facts.built["r"][0].1;
            let capabilities = plan
                .structures
                .structures
                .providers
                .facts(provider)
                .unwrap();
            Ok(!capabilities.reads(&ir::provider::Capability::Range))
        })
        .unwrap();
    assert_eq!(binding["layout"], "runs");
    winner.check().unwrap();
    let start = fixture();
    let direct = cq_structure_selection::retype(
        &start.physical,
        &start.structures,
        quote!(kind(payload) => @sorted_run as ::cq_storage::SortedRun<_, _>),
    )
    .unwrap();
    assert_eq!(winner.physical, start.physical);
    assert_eq!(winner.structures, direct);
}

fn repeated(mode: proc_macro2::TokenStream, column: syn::Ident) -> Realization {
    let physical = syn::parse_quote! { physical {
        relation L(a:i64); relation R(a:i64,b:i64);
        l = pipe rename L {a -> x};
        r = #mode rename R {a -> x,b -> y};
        p = pipe probe first [x] l,r;
        q = pipe project p keep {#column};
        joined = let canon probe first [#column] q,r;
        return joined as answer(x,y);
    }};
    let selected = cq_structure_selection::compile(&physical).unwrap();
    Realization::new(physical, selected)
}

#[test]
fn provider_search_targets_one_reader_and_replays_qualified_aliases() {
    let mut lib = Library::default();
    lib.install("cq", relational::library().unwrap()).unwrap();
    let graph = "fn(x) {
        a <- cq::probe_provider[first, p, r, indexed=hash, runs=sorted_run](x);
        b <- cq::probe_provider[second, joined, r, indexed=hash, runs=ordered_alias::hash](a);
        return b;
    }";
    let mut alias = Library::default();
    alias.constant("hash", base::declaration("sorted_run")).unwrap();
    lib.install("ordered_alias", alias).unwrap();
    let search = || lib.search::<Realization, Realization, _>((), graph, || {
        Ok(repeated(quote!(let), syn::parse_quote!(y)))
    }).unwrap();
    let (receipt, winner) = search().select(&Default::default(), |plan| {
        let facts = ir::contract::check(&plan.physical, &plan.structures)?;
        let ordered = |key: &str| {
            let (provider, _) = facts.built_on("r", &[key.to_owned()]).unwrap();
            facts.facts(provider).reads(&ir::provider::Capability::Range)
        };
        Ok((ordered("x"), !ordered("y")))
    }).unwrap();
    assert_eq!(receipt["first"], "indexed");
    assert_eq!(receipt["second"], "runs");
    let replay = search().replay(&receipt).unwrap();
    assert_eq!(winner.structures, replay.structures);
    winner.check().unwrap();
}

#[test]
fn host_lookup_preserves_siblings_and_rejects_shared_keys() {
    let lib = relational::library().unwrap();
    let graph = "fn(x) {
        a <- probe_provider[layout, p, r, runs=sorted_run](x);
        return a;
    }";
    let receipt = [("layout".into(), "runs".into())].into();
    let search = |mode: proc_macro2::TokenStream, key: syn::Ident| {
        lib.search::<Realization, Realization, _>((), graph, move || {
            Ok(repeated(mode.clone(), key.clone()))
        }).unwrap()
    };
    let winner = search(quote!(pipe), syn::parse_quote!(y)).replay(&receipt).unwrap();
    let before = repeated(quote!(pipe), syn::parse_quote!(y));
    let index = before.structures.structures.entries.iter().position(|entry| {
        matches!(&entry.structure, ir::Structure::Host {
            reader: ir::ReaderRef::Result(name), .. } if name == "p")
    }).unwrap();
    let index = syn::Index::from(index);
    let expected = cq_structure_selection::retype(
        &before.physical, &before.structures,
        quote!(entry(#index) => @sorted_run as ::cq_storage::SortedRun<_, _>),
    ).unwrap();
    assert_eq!(winner.structures, expected);
    for mode in [quote!(pipe), quote!(let)] {
        let error = search(mode, syn::parse_quote!(x)).replay(&receipt).err().unwrap();
        assert!(error.to_string().contains("shared"), "{error}");
    }
}

#[test]
fn provider_search_checks_the_actual_probe_and_all_static_arms() {
    let lib = relational::library().unwrap();
    for (args, message) in [
        ("site, joined, r", "at least one arm"),
        ("site, joined, r, a=hash, a=sorted_run", "repeated arm"),
        ("site, joined, r, a=hash, b=sort", "Exact"),
    ] {
        let graph = format!("outer <- {{ok, bad}}; match outer {{
            ok => {{ fn(x) {{ return x; }} }}
            bad => {{ fn(x) {{ y <- probe_provider[{args}](x); return y; }} }}
        }}");
        let error = lib.search::<Realization, Realization, _>((), &graph, || panic!("not linked"))
            .err().unwrap();
        assert!(error.to_string().contains(message), "{error}");
    }
    for args in ["site, joined, l, a=hash", "site, result, r, a=hash"] {
        let graph = format!("fn(x) {{ y <- probe_provider[{args}](x); return y; }}");
        let error = lib.search::<Realization, Realization, _>((), &graph, || Ok(fixture()))
            .unwrap().replay(&[("site".into(), "a".into())].into()).err().unwrap();
        assert!(error.to_string().contains("no replaceable payload probe"), "{error}");
    }
}

#[test]
fn wrong_sort_missing_capability_and_wrong_site_are_distinct_failures() {
    let mut lib = relational::library().unwrap();
    lib.constant("number", 42_usize).unwrap();
    for (operation, message) in [
        ("probe_index[number]", "expected"),
        ("probe_index[sort]", "Exact"),
        ("distinct_rows[result, hash]", "Distinct"),
        ("probe_index[absent]", "unknown constant"),
        ("probe_index[probe_index]", "not a constant"),
    ] {
        let text = format!(
            "x <- {{ok, bad}}; match x {{ ok => {{ fn(x) {{ return x; }} }} bad => {{ fn(x) {{ y <- {operation}(x); return y; }} }} }}"
        );
        let error = lib
            .implementations::<Realization, Realization, _>((), &text, || panic!("not linked"))
            .err()
            .unwrap();
        assert!(error.to_string().contains(message), "{error}");
    }
    let wrong = lib
        .compile_graph::<Realization, Realization, _>(
            (),
            "fn(x) { y <- distinct_rows[r, sort](x); return y; }",
        )
        .unwrap();
    assert!(
        wrong(fixture())
            .err()
            .unwrap()
            .to_string()
            .contains("no distinct row storage")
    );
}
