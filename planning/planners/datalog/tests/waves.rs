use cq_datalog_schedules::{datalog, execution, waves};
use cq_lang_datalog_round::{self as round, Program};
use cq_schedule::symbolic::Bindings;
use quote::ToTokens;

fn fixture() -> Program {
    let run = datalog::library().unwrap().compile_graph::<round::incremental::source::Program, Program, _>((),
        "fn(x) { s <- stratify(x); i <- incremental(s); t <- storage(i); r <- fork(t); return r; }").unwrap();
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
        grouping <- {whole, single, paired}; match grouping {
            whole => { fn(r) { return r; } }
            single => { fn(r) { y <- schedule[per_hole](r); return y; } }
            paired => { fn(r) {
                tasks <- lab::order(&r);
                y <- lab::batch[2](r, tasks);
                z <- lab::max_width[2](y);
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
        lib.search::<_, Program, _>(
            (),
            "fn(x) {
                r <- schedule[per_hole](x);
                grouped <- waves::batches[width](r);
                checked <- waves::max_width[3](grouped);
                return checked;
            }",
            || Ok(input.clone()),
        )
        .unwrap()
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
    let manual = lib
        .compile_graph::<Program, Program, _>(
            (),
            "fn(x) { order <- waves::order(&x); y <- waves::batch[2](x, order); return y; }",
        )
        .unwrap();
    assert_eq!(selected, manual(input.clone()).unwrap());
    assert!(
        plan()
            .replay(&Bindings::from([("width".into(), "4".into())]))
            .is_err()
    );

    let single = lib.compile_graph::<round::incremental::source::Program, Program, _>((),
        "fn(x) { s <- stratify(x); i <- incremental(s); t <- storage(i); r <- fork(t); return r; }"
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
fn adjacent_choices_restart_a_segment_with_only_the_selected_program() {
    let lib = waves::library().unwrap();
    let input = fixture();
    let source = "fn(x) {
        a <- batches[first](x);
        b <- batches[second](a);
        ord <- order(&b);
        c <- max_width[3](b);
        d <- batch[2](c,ord);
        e <- batches[last](d);
        return e;
    }";
    let pins = Bindings::from([
        ("first".into(), "1".into()),
        ("second".into(), "3".into()),
        ("last".into(), "2".into()),
    ]);
    let expected = lib
        .compile_graph::<Program, Program, _>(
            (),
            "fn(x) { ord <- order(&x); y <- batch[2](x,ord); return y; }",
        )
        .unwrap()(input.clone())
    .unwrap();
    let actual = lib
        .search::<_, Program, _>((), source, || Ok(input.clone()))
        .unwrap()
        .replay(&pins)
        .unwrap();
    assert_eq!(actual, expected);

    let stale = source.replace("order(&b)", "order(&a)");
    assert!(
        lib.search::<Program, Program, _>((), &stale, || panic!("stale input"))
            .err()
            .unwrap()
            .to_string()
            .contains("already moved")
    );
}

#[test]
fn dependent_graphs_do_not_copy_live_owners_or_lose_observations() {
    let lib = cq_datalog_schedules::library().unwrap();
    let input = fixture();
    let invalid = "fn(r) {
        order <- waves::order(&r);
        y <- waves::batches[first](r);
        z <- waves::batch[1](y, order);
        return z;
    }";
    let failure = lib
        .search::<Program, Program, _>((), invalid, || panic!("input requested at link time"))
        .err()
        .unwrap();
    assert!(failure.to_string().contains("only live value"));
    let source = "strategy <- {unchanged, regroup}; match strategy {
        unchanged => { fn(x) { return x; } }
        regroup => { fn(x) {
            a <- waves::batches[first](x);
            order <- waves::order(&a);
            b <- waves::batch[1](a, order);
            c <- waves::batches[second](b);
            d <- waves::max_width[3](c);
            return d;
        } }
    }";
    assert!(
        lib.implementations::<_, Program, _>((), source, || Ok(input.clone()))
            .is_err()
    );
    let search = || {
        lib.search::<_, Program, _>((), source, || Ok(input.clone()))
            .unwrap()
    };
    let pins = Bindings::from([("first".into(), "3".into()), ("second".into(), "2".into())]);
    let (receipt, chosen) = search()
        .select(&pins, |p| Ok(p.schedule.strata[0].waves.len()))
        .unwrap();
    assert_eq!(receipt["strategy"], "regroup");
    assert_eq!(search().replay(&receipt).unwrap(), chosen);
    assert_eq!(
        chosen.schedule.strata[0]
            .waves
            .iter()
            .map(|w| w.holes.len())
            .collect::<Vec<_>>(),
        [1, 2, 1]
    );
    assert!(search().replay(&pins).is_err());
    assert_eq!(
        search()
            .replay(&Bindings::from([("strategy".into(), "unchanged".into())]))
            .unwrap(),
        input
    );
    let reject = "fn(r) {
        a <- waves::batches[width](r);
        b <- waves::max_width[1](a);
        return b;
    }";
    let err = lib
        .search::<_, Program, _>((), reject, || Ok(input.clone()))
        .unwrap()
        .select(&Bindings::new(), |_| Ok(0))
        .unwrap_err();
    assert!(err.to_string().contains("exceeds width"), "{err}");
}

#[test]
fn width_is_a_result_constraint_and_the_private_port_cannot_escape() {
    let lib = cq_datalog_schedules::library().unwrap();
    let compile = |s: &str| lib.compile_graph::<Program, Program, _>((), s);
    let guard = compile("fn(r) { y <- waves::max_width[2](r); return y; }").unwrap();
    assert!(
        guard(fixture())
            .unwrap_err()
            .to_string()
            .contains("exceeds width")
    );
    assert!(
        compile("fn(r) { p <- waves::order(&r); y <- waves::batch[0](r, p); return y; }").is_err()
    );
    let relational = compile("fn(r) { x <- schedule[relational](r); p <- waves::order(&x); y <- waves::batch[2](x, p); return y; }").unwrap();
    assert!(
        relational(fixture())
            .unwrap_err()
            .to_string()
            .contains("synchronous")
    );
    assert!(
        lib.implementations::<Program, Program, _>(
            (),
            "site <- {ok, bad}; match site {
        ok => { fn(r) { return r; } }
        bad => { fn(r) { p <- waves::order(&r); return p; } }
    }",
            || panic!("ill-typed arms must reject before execution")
        )
        .is_err()
    );
}
