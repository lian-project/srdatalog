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
        choose(layout) {
            indexed { graph(x) {
                let y = cq::probe_index[hash](x);
                let z = cq::distinct_rows[result, sort](y);
                return z;
            } }
            runs { graph(x) { let y = cq::probe_index[sorted_run](x); return y; } }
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
            "graph(x) {
        let y = cq::probe_index[other::sort](x);
        let z = cq::distinct_rows[result, other::hash](y);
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
            "choose(x) {{ ok {{ graph(x) {{ return x; }} }} bad {{ graph(x) {{ let y = {operation}(x); return y; }} }} }}"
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
            "graph(x) { let y = distinct_rows[r, sort](x); return y; }",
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
