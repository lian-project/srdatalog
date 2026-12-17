//! Emit ground Rocq judgments for the actual linker's answers. Compare
//! every return position, including a name that has not yet been bound.
use cq_cost::cost::formula::schedule::{Decisions, Library};
use cq_cost_model::record::ExportError;
use cq_datalog_schedules::waves;
use cq_lang_datalog_round::Program;
use cq_schedule::{
    contract::Pass,
    symbolic::{Bindings, Error},
};
use std::fmt::Write;

#[path = "support/outcomes.rs"]
mod outcomes;

fn visit(lib: &Library, source: &mut String, code: &mut String, n: usize, count: &mut usize) {
    print!(
        "Example graph_{} : answers [{}] {} = [",
        *count,
        code,
        n + 2
    );
    for i in 0..=n + 1 {
        let tail = source.len();
        write!(source, "return x{i}; }}").unwrap();
        let accepted = lib
            .search::<Program, Program, _>((), source, || panic!("linking requested a program"))
            .is_ok();
        print!("{}{accepted}", if i == 0 { "" } else { ";" });
        source.truncate(tail);
        *count += 1;
    }
    println!("]. Proof. reflexivity. Qed.");
    if n == 3 {
        return;
    }
    let mut extend = |call: String, signature: String| {
        let (s, c) = (source.len(), code.len());
        write!(source, "x{} <- {call}; ", n + 1).unwrap();
        if n > 0 {
            code.push(';');
        }
        code.push_str(&signature);
        visit(lib, source, code, n + 1, count);
        source.truncate(s);
        code.truncate(c);
    };
    for i in 0..=n {
        extend(format!("order(&x{i})"), format!("observe {i}"));
        extend(format!("max_width[3](x{i})"), format!("transfer {i}"));
        extend(format!("batches[k{n}](x{i})"), format!("branch {i}"));
        for j in 0..=n {
            extend(format!("batch[2](x{i},x{j})"), format!("merge {i} {j}"));
        }
    }
}

// A small, non-commutative test of declaration order, arm lookup and
// lexical scope. The two b domains overlap, but are not interchangeable.
const SOURCE: &str = "
    a <- {two, one, three};
    match a {
        one => {
            b <- {two, three};
            match b {
                three => { fn(x) { y <- add[13](x); return y; } }
                two => { fn(x) { y <- add[12](x); return y; } }
            }
        }
        three => { fn(x) { return x; } }
        two => {
            b <- {two, one};
            match b {
                one => { fn(x) { y <- add[21](x); return y; } }
                two => { fn(x) { y <- add[22](x); return y; } }
            }
        }
    }";

fn receipt(b: &Bindings) -> String {
    let mut text = String::from("[");
    for (i, (k, v)) in b.iter().enumerate() {
        let key = match k.as_str() {
            "a" => 0,
            "b" => 1,
            _ => unreachable!(),
        };
        let arm = match v.as_str() {
            "one" => 1,
            "two" => 2,
            "three" => 3,
            "other" => 4,
            _ => unreachable!(),
        };
        write!(text, "{}({key},{arm})", if i == 0 { "" } else { ";" }).unwrap();
    }
    text.push(']');
    text
}

fn decisions() {
    let mut lib = Library::default();
    lib.pass::<u32, u32, (), _>("add", |_, args| {
        let n: u32 = syn::parse2::<syn::LitInt>(args)?.base10_parse()?;
        Ok(move |_: &(), _: &mut Decisions| {
            Ok(Pass::checked(
                |_, x: &u32| Ok(*x),
                move |x, _| {
                    x.checked_add(n)
                        .ok_or_else(|| ExportError("overflow".into()))
                },
                move |_, old, y: &u32| {
                    if y.checked_sub(n) == Some(*old) {
                        Ok(())
                    } else {
                        Err(ExportError("wrong increment".into()))
                    }
                },
            ))
        })
    })
    .unwrap();
    let plans = || {
        lib.implementations::<u32, u32, _>((), SOURCE, || Ok(0))
            .unwrap()
    };
    let search = || lib.search::<u32, u32, _>((), SOURCE, || Ok(0)).unwrap();
    let space = plans().constrain(Bindings::new()).unwrap();
    let paths: Vec<_> = space
        .candidates()
        .map(|b| {
            let y = space.replay(&b).unwrap();
            (b, y)
        })
        .collect();
    // Independent reference tree. Its branch continuations receive the
    // declared value, not the ordinal of the matching arm in SOURCE.
    println!(
        "From Stdlib Require Import PeanoNat.
From Calculus Require Import Symbolic Parameters.
Definition reference : @Tree nat nat nat :=
  parameter 0 [2;1;3] (fun a => match a with
    | 1 => parameter 1 [2;3] (fun b => result (10+b))
    | 2 => parameter 1 [2;1] (fun b => result (20+b))
    | _ => result 0 end).
Definition replay b :=
  match resolve _ (interpret Nat.eq_dec Nat.eq_dec reference) b with
  | Some (y,ks) => if list_eq_dec Nat.eq_dec ks (map fst b) then Some y else None
  | None => None end."
    );
    let entries: Vec<_> = paths
        .iter()
        .map(|(b, y)| format!("({},{y})", receipt(b)))
        .collect();
    println!(
        "Example enumerated : paths reference = [{}]. Proof. reflexivity. Qed.",
        entries.join(";")
    );

    let labels = ["", "one", "two", "three", "other"];
    for (i, a) in labels.iter().enumerate() {
        for (j, b) in labels.iter().enumerate() {
            let pins: Bindings = [("a", *a), ("b", *b)]
                .into_iter()
                .filter(|(_, v)| !v.is_empty())
                .map(|(k, v)| (k.into(), v.into()))
                .collect();
            let result = |r| match r {
                Ok(y) => format!("Some {y}"),
                Err(Error::Binding(_)) => "None".to_owned(),
                Err(Error::Evaluation(e)) => panic!("unexpected evaluation error: {e}"),
            };
            let actual = result(space.replay(&pins));
            assert_eq!(actual, result(search().replay(&pins)), "{pins:?}");
            println!(
                "Example replay_{i}_{j} : replay {} = {actual}. Proof. reflexivity. Qed.",
                receipt(&pins)
            );

            let expected: Vec<_> = paths
                .iter()
                .filter(|(p, _)| pins.iter().all(|(k, v)| p.get(k) == Some(v)))
                .cloned()
                .collect();
            let constrained: Vec<_> = match plans().constrain(pins.clone()) {
                Ok(s) => s
                    .candidates()
                    .map(|p| {
                        let y = s.replay(&p).unwrap();
                        (p, y)
                    })
                    .collect(),
                Err(_) => vec![],
            };
            assert_eq!(constrained, expected, "{pins:?}");
            let mut scored = vec![];
            let winner = search().select(&pins, |y| {
                scored.push(*y);
                Ok(*y)
            });
            assert!(
                scored.iter().copied().eq(expected.iter().map(|(_, y)| *y)),
                "{pins:?}"
            );
            match expected.into_iter().min_by_key(|(_, y)| *y) {
                Some(best) => assert_eq!(winner.unwrap(), best),
                None => assert!(matches!(winner, Err(Error::Binding(_)))),
            }
        }
    }
    eprintln!(
        "Compared {} DSL paths and 25 replay / partial pin cases.",
        paths.len()
    );
}

fn main() {
    // Independently state the signatures: false = Round, true = PhaseOrder.
    println!("From Stdlib Require Import List Bool.\nFrom Calculus Require Import Linker.
Import ListNotations.
Definition observe i := instruction [operand i Borrow false] true false.
Definition transfer i := instruction [operand i Move false] false false.
Definition branch i := instruction [operand i Move false] false true.
Definition merge i j := instruction [operand i Move false; operand j Move true] false false.
Definition answers code n := map (fun i => accepts Bool.bool_dec code [Some false] i false) (seq 0 n).");
    let mut count = 0;
    visit(
        &waves::library().unwrap(),
        &mut "fn(x0) { ".into(),
        &mut String::new(),
        0,
        &mut count,
    );
    eprintln!("Generated {count} Rust linker decisions for Rocq.");
    decisions();
    outcomes::compare();
}
