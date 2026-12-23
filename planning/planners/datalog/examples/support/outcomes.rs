use cq_lang_datalog_round::{Program, seminaive::source};
use cq_schedule::{
    policy::{self, Mode, PlanError},
    symbolic::{Bindings, Error},
};

fn receipt(b: &Bindings) -> String {
    let mut entries = Vec::new();
    for (k, v) in b {
        let pair = match (k.as_str(), v.as_str()) {
            ("mode", "broken") => "(0,1)",
            ("mode", "strict") => "(0,2)",
            ("mode", "wide") => "(0,3)",
            ("mode", "unknown") => "(0,4)",
            ("width", "1") => "(1,1)",
            ("width", "2") => "(1,2)",
            ("width", "3") => "(1,3)",
            ("width", "4") => "(1,4)",
            _ => panic!("unexpected decision: {k}={v}"),
        };
        entries.push(pair);
    }
    format!("[{}]", entries.join(";"))
}

fn width(round: &Program) -> usize {
    round.schedule.strata[0]
        .waves
        .iter()
        .map(|w| w.holes.len())
        .max()
        .unwrap()
}

pub fn compare() {
    let lib = cq_datalog_schedules::library().unwrap();
    let input: source::Program = syn::parse_quote! {
        struct Mutual;
        relation E(x:i32) = (rows);
        relation A(x:i32);
        relation B(x:i32);
        output A;
        A(*x) :- E(x);
        A(*x) :- B(x);
        A(*x) :- A(x);
        B(*x + 1) :- A(x), where x < 5;
    };
    let function = |body: &str| {
        format!(
            "fn(q) {{
        s <- stratify(q); i <- seminaive(s); t <- storage(i); r <- fork(t);
        {body} return y;
    }}"
        )
    };
    let fixed = |n| format!("o <- waves::order(&r); x <- waves::batch[{n}](r,o);");
    let alternative = |limit| {
        function(&format!(
            "x <- waves::batches[width](r); y <- waves::max_width[{limit}](x);"
        ))
    };
    let broken = function(&(fixed(3) + "y <- waves::max_width[1](x);"));
    let text = format!(
        "mode <- {{wide, strict, broken}}; match mode {{
        broken => {{ {broken} }} strict => {{ {} }} wide => {{ {} }}
    }}",
        alternative(2),
        alternative(3)
    );
    let search = || {
        lib.search::<_, Program, _>((), &text, || Ok(input.clone()))
            .unwrap()
    };
    let direct: Vec<_> = (1..=3)
        .map(|n| {
            let code = function(&(fixed(n) + "y <- waves::max_width[3](x);"));
            lib.compile_graph::<_, Program, _>((), &code).unwrap()(input.clone()).unwrap()
        })
        .collect();
    println!("From Stdlib Require Import PeanoNat.");
    println!("From Calculus Require ScheduleExample Eligibility BoundedSelection.");
    println!("Definition limited := BoundedSelection.search Nat.eq_dec Nat.eq_dec \
        ScheduleExample.program ScheduleExample.eligible ScheduleExample.price ScheduleExample.before.");
    println!("Definition anytime := BoundedSelection.anytime Nat.eq_dec Nat.eq_dec \
        ScheduleExample.program ScheduleExample.eligible ScheduleExample.price ScheduleExample.before.");
    for (i, mode) in ["", "broken", "strict", "wide", "unknown"]
        .iter()
        .enumerate()
    {
        for (j, w) in ["", "1", "2", "3", "4"].iter().enumerate() {
            let pins: Bindings = [("mode", *mode), ("width", *w)]
                .into_iter()
                .filter(|(_, v)| !v.is_empty())
                .map(|(k, v)| (k.into(), v.into()))
                .collect();
            let observed = match search().replay(&pins) {
                Ok(plan) => {
                    let n = width(&plan);
                    assert_eq!(plan, direct[n - 1]);
                    format!("Some (inl {n})")
                }
                Err(Error::Binding(_)) => "None".into(),
                Err(Error::Evaluation(e)) => {
                    assert!(e.to_string().contains("exceeds width"), "{e}");
                    "Some (inr tt)".into()
                }
            };
            let eligible = |p: &Program| Ok(width(p) >= 2);
            let validated = match search().validate(&pins, eligible) {
                Ok(Some(plan)) => {
                    let n = width(&plan);
                    assert_eq!(plan, direct[n - 1]);
                    format!("Some (inl (Some {n}))")
                }
                Ok(None) => "Some (inl None)".into(),
                Err(Error::Binding(_)) => "None".into(),
                Err(Error::Evaluation(e)) => {
                    assert!(e.to_string().contains("exceeds width"), "{e}");
                    "Some (inr tt)".into()
                }
            };
            let chosen =
                match search().select_where(&pins, eligible, |p| Ok(3 - width(p))) {
                    Ok(Some((b, plan))) => {
                        let n = width(&plan);
                        assert_eq!(plan, direct[n - 1]);
                        assert_eq!(search().validate(&b, eligible).unwrap().unwrap(), plan);
                        format!("inl (Some ({},{},{n}))", 3 - n, receipt(&b))
                    }
                    Ok(None) => "inl None".into(),
                    Err(Error::Evaluation(e)) => {
                        assert!(e.to_string().contains("exceeds width"), "{e}");
                        "inr tt".into()
                    }
                    Err(e) => panic!("{e}"),
                };
            let p = receipt(&pins);
            println!(
                "Example exact_{i}_{j} : ScheduleExample.replay {p} = {observed}. Proof. reflexivity. Qed."
            );
            println!(
                "Example valid_{i}_{j} : option_map (Eligibility.validate ScheduleExample.eligible) (ScheduleExample.replay {p}) = {validated}. Proof. reflexivity. Qed."
            );
            println!(
                "Example best_{i}_{j} : ScheduleExample.winner {p} = {chosen}. Proof. reflexivity. Qed."
            );
            // Seven unpinned terminals. Include the cut immediately before
            // the first failing width, and the budget that reaches it.
            for limit in 0..=7 {
                let result = policy::plan(
                    search().constrain(pins.clone()),
                    Mode::Search { limit },
                    eligible,
                    |plan| Ok(3 - width(plan)),
                    Ok,
                );
                let bounded = match result {
                    Ok((b, plan)) => {
                        let n = width(&plan);
                        assert_eq!(plan, direct[n - 1]);
                        format!("Some (inl (Some ({},{},{n})))", 3 - n, receipt(&b))
                    }
                    Err(PlanError::Limit(n)) if n == limit => "None".into(),
                    Err(PlanError::Empty) => "Some (inl None)".into(),
                    Err(PlanError::Search(Error::Evaluation(e))) => {
                        assert!(e.to_string().contains("exceeds width"), "{e}");
                        "Some (inr tt)".into()
                    }
                    Err(e) => panic!("{e}"),
                };
                println!(
                    "Example cut_{i}_{j}_{limit} : limited {p} {limit} = {bounded}. Proof. reflexivity. Qed."
                );
                let progress = policy::anytime(
                    search().constrain(pins.clone()),
                    limit,
                    eligible,
                    |plan| Ok(3 - width(plan)),
                    Ok,
                );
                let observed = match progress {
                    Ok(progress) => {
                        let best = match progress.incumbent {
                            None => "None".into(),
                            Some((b, plan)) => {
                                let n = width(&plan);
                                assert_eq!(plan, direct[n - 1]);
                                assert_eq!(search().validate(&b, eligible).unwrap().unwrap(), plan);
                                format!("Some ({},{},{n})", 3 - n, receipt(&b))
                            }
                        };
                        format!("inl ({},{best})", progress.complete)
                    }
                    Err(PlanError::Search(Error::Evaluation(e))) => {
                        assert!(e.to_string().contains("exceeds width"), "{e}");
                        "inr tt".into()
                    }
                    Err(e) => panic!("{e}"),
                };
                println!(
                    "Example prefix_{i}_{j}_{limit} : anytime {p} {limit} = {observed}. Proof. reflexivity. Qed."
                );
            }
        }
    }
    eprintln!("Compared 25 whole-program receipts, 200 strict and 200 anytime selections.");
}
