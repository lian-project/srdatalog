use cq_datalog_schedules::{datalog, execution, waves};
use cq_lang_datalog_round::{self as round, Program};
use cq_schedule::symbolic::Bindings;
use quote::ToTokens;

fn fixture() -> Program {
    let run = datalog::library().unwrap().compile_graph::<round::incremental::source::Program, Program, _>((),
        "graph(x) { let s = stratify(x); let i = incremental(s); let t = storage(i); let r = fork(t); return r; }").unwrap();
    run(syn::parse_quote! {
        struct Mutual;
        relation E(x:i32) = (rows);
        relation A(x:i32);
        relation B(x:i32);
        output A;
        A(*x) :- E(x);
        A(*x) :- B(x);
        A(*x) :- A(x);
        B(*x + 1) :- A(x), where x < 5;
    })
    .unwrap()
}

#[test]
fn independent_package_can_change_representation_without_changing_the_consumer() {
    let mut lib = execution::library().unwrap();
    lib.install("lab", waves::library().unwrap()).unwrap();
    let input = fixture();
    let plans = lib
        .implementations::<_, Program, _>(
            (),
            "
        choose(grouping) {
            whole { graph(r) { return r; } }
            single { graph(r) { let y = schedule[per_hole](r); return y; } }
            paired { graph(r) {
                let tasks = lab::order(&r);
                let y = lab::batch[2](r, tasks);
                let z = lab::max_width[2](y);
                return z;
            } }
        }",
            || Ok(input.clone()),
        )
        .unwrap()
        .constrain(Bindings::new())
        .unwrap();
    let bind = |name: &str| Bindings::from([("grouping".into(), name.into())]);
    let fits = |p: &Program| {
        Ok(p.schedule.strata[0]
            .waves
            .iter()
            .all(|w| w.holes.len() <= 2))
    };
    let price = |p: &Program| Ok(p.schedule.strata[0].waves.len());
    assert!(
        plans
            .select_where([bind("whole")], fits, |_| -> Result<usize, _> {
                panic!("infeasible result priced")
            })
            .unwrap()
            .is_none()
    );
    let manual = plans.validate(&bind("paired"), fits).unwrap().unwrap();
    let (binding, best) = plans
        .select_where(plans.candidates(), fits, price)
        .unwrap()
        .unwrap();
    assert_eq!(binding, bind("paired"));
    assert_eq!(manual, best);
    let direct = cq_datalog_optimizations::schedule(
        &input,
        quote::quote!(strata(0 { seed [0] step [0 1] [2] })),
    )
    .unwrap();
    assert_eq!(
        best.to_token_stream().to_string(),
        direct.to_token_stream().to_string()
    );
    assert_eq!(plans.replay(&bind("whole")).unwrap(), input);
    assert!(plans.select_where([bind("typo")], fits, price).is_err());
}

#[test]
fn search_derives_the_width_domain_from_the_checked_round() {
    let lib = cq_datalog_schedules::library().unwrap();
    let input = fixture();
    let plan = || {
        lib.implementations::<_, Program, _>(
            (),
            "graph(x) { let r = schedule[per_hole](x); return r; }",
            || Ok(input.clone()),
        )
        .unwrap()
        .bind(|r| waves::batches("width", r))
    };
    let mut scored = Vec::new();
    let (receipt, selected) = plan()
        .select(&Bindings::new(), |p| {
            let waves = &p.schedule.strata[0].waves;
            let width = waves.iter().map(|w| w.holes.len()).max().unwrap();
            scored.push(width);
            Ok((width > 2, waves.len()))
        })
        .unwrap();
    assert_eq!(scored, [1, 2, 3]);
    assert_eq!(receipt, Bindings::from([("width".into(), "2".into())]));
    assert_eq!(plan().replay(&receipt).unwrap(), selected);
    let manual = lib.compile_graph::<Program, Program, _>((),
        "graph(x) { let order = waves::order(&x); let y = waves::batch[2](x, order); return y; }"
    ).unwrap();
    assert_eq!(selected, manual(input.clone()).unwrap());
    assert!(
        plan()
            .replay(&Bindings::from([("width".into(), "4".into())]))
            .is_err()
    );

    let single = lib.compile_graph::<round::incremental::source::Program, Program, _>((),
        "graph(x) { let s = stratify(x); let i = incremental(s); let t = storage(i); let r = fork(t); return r; }"
    ).unwrap()(syn::parse_quote! {
        struct Single;
        relation E(x:i32) = (rows);
        relation A(x:i32);
        output A;
        A(*x) :- E(x);
        A(*x + 1) :- A(x), where x < 5;
    }).unwrap();
    assert_eq!(
        waves::batches("width", single.clone())
            .replay(&Bindings::new())
            .unwrap(),
        single
    );
    assert!(waves::batches("width", single).replay(&receipt).is_err());
}

#[test]
fn width_is_a_result_constraint_and_the_private_port_cannot_escape() {
    let lib = cq_datalog_schedules::library().unwrap();
    let compile = |s: &str| lib.compile_graph::<Program, Program, _>((), s);
    let guard = compile("graph(r) { let y = waves::max_width[2](r); return y; }").unwrap();
    assert!(
        guard(fixture())
            .unwrap_err()
            .to_string()
            .contains("exceeds width")
    );
    assert!(
        compile("graph(r) { let p = waves::order(&r); let y = waves::batch[0](r, p); return y; }")
            .is_err()
    );
    let relational = compile("graph(r) { let x = schedule[relational](r); let p = waves::order(&x); let y = waves::batch[2](x, p); return y; }").unwrap();
    assert!(
        relational(fixture())
            .unwrap_err()
            .to_string()
            .contains("synchronous")
    );
    assert!(
        lib.implementations::<Program, Program, _>(
            (),
            "choose(site) {
        ok { graph(r) { return r; } }
        bad { graph(r) { let p = waves::order(&r); return p; } }
    }",
            || panic!("ill-typed arms must reject before execution")
        )
        .is_err()
    );
}
