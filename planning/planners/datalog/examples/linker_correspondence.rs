//! Emit ground Rocq judgments for the actual linker's answers. Compare
//! every return position, including a name that has not yet been bound.
use cq_cost::cost::formula::schedule::Library;
use cq_datalog_schedules::waves;
use cq_lang_datalog_round::Program;
use std::fmt::Write;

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
}
