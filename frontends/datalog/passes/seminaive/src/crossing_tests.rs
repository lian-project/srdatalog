use super::*;
use cq_dependencies::horn::{self, Blocked, Rule, Saturation};
use std::io::{BufWriter, Write};

// Compare the actual indexed solver against extracted full scans. Each line
// carries the original implications, not just a claimed order or a digest.
fn compare(
    out: &mut impl Write,
    size: usize,
    rules: &[Rule],
    seed: &[usize],
    drivers: &[usize],
) -> Result<Saturation, Blocked> {
    fn list(out: &mut impl Write, ids: &[usize]) {
        write!(out, " {}", ids.len()).unwrap();
        for id in ids {
            write!(out, " {id}").unwrap();
        }
    }
    let result = horn::saturate(size, rules, seed, drivers);
    write!(out, "{}", rules.len()).unwrap();
    for rule in rules {
        list(out, &rule.premises);
        list(out, &rule.conclusions);
    }
    list(out, seed);
    list(out, drivers);
    match &result {
        Ok(s) => {
            write!(out, " 0").unwrap();
            list(out, &s.trace);
            let known: Vec<_> = (0..size).filter(|&i| s.known[i]).collect();
            list(out, &known);
        }
        Err(b) => write!(out, " 1 {} {}", b.rule, b.premise).unwrap(),
    }
    writeln!(out).unwrap();
    result
}

#[test]
fn ordered_saturation() {
    let file = std::env::var_os("CQ_ROCQ_HORN");
    let mut out: Box<dyn Write> = match &file {
        Some(path) => Box::new(BufWriter::new(std::fs::File::create(path).unwrap())),
        None => Box::new(std::io::sink()),
    };
    // When the binding fires, the newly ready lower-numbered guard must
    // precede the other ready guard. Neither guard contributes any facts.
    let query: Query = syn::parse_quote! {
        Out(*z) :- A(x), B(y), let z: i32 = (*x + *y), if *z > 0, if *x > 0, C(z);
    };
    for (named, expected) in [
        (&[1, 0, 5][..], &[1, 0, 2, 3, 4, 5][..]),
        (&[0, 1, 5], &[0, 4, 1, 2, 3, 5]),
        (&[1, 5], &[]),
        (&[5], &[]),
    ] {
        let Crossing { names, rules, atoms } = dependencies(&query, named).unwrap();
        let result = compare(&mut out, names.len(), &rules, &[], &atoms);
        if expected.is_empty() {
            assert_eq!(result.unwrap_err(), Blocked { rule: 5, premise: names["z"] });
            assert_eq!(crossing(&query, named).unwrap_err(), "reads `C` before `z` is bound");
        } else {
            assert_eq!(result.unwrap().trace, expected);
            assert_eq!(crossing(&query, named).unwrap(), expected);
        }
    }
    // A computed argument can read another column of its own tuple,
    // regardless of argument order, but cannot supply an external variable.
    let computed: Query = syn::parse_quote! {
        Out(*z) :- A(x), if *x > 0, B(*z + *x, z), C(*w + 1, w);
    };
    for named in [&[3, 0, 2][..], &[2, 0, 3]] {
        let Crossing { names, rules, atoms } = dependencies(&computed, named).unwrap();
        let result = compare(&mut out, names.len(), &rules, &[], &atoms);
        if named[0] == 3 {
            assert_eq!(result.unwrap().trace, [3, 0, 1, 2]);
        } else {
            assert_eq!(result.unwrap_err(), Blocked { rule: 2, premise: names["x"] });
        }
    }
    let opaque: Query = syn::parse_quote! {
        Out(*x) :- A(x), if *x > 0, B(hidden!(x), y);
    };
    let Crossing { names, rules, atoms } = dependencies(&opaque, &[2, 0]).unwrap();
    let blocked = compare(&mut out, names.len(), &rules, &[], &atoms).unwrap_err();
    assert_eq!(blocked, Blocked { rule: 2, premise: names["x"] });
    let rules = [
        Rule { premises: vec![0, 1, 0], conclusions: vec![2, 3, 2] },
        Rule { premises: vec![2], conclusions: vec![1] },
        Rule { premises: vec![], conclusions: vec![0] },
        Rule { premises: vec![2, 3], conclusions: vec![] },
    ];
    let dormant = compare(&mut out, 4, &rules, &[], &[]).unwrap();
    assert_eq!(dormant.known, [true, false, false, false]);
    assert_eq!(dormant.trace, [2]);
    let active = compare(&mut out, 4, &rules, &[1, 1], &[]).unwrap();
    assert_eq!(active.trace, [2, 0, 1, 3]);
    assert_eq!(active.known, [true; 4]);
    assert_eq!(compare(&mut out, 4, &rules, &[], &[3]).unwrap_err(), Blocked { rule: 3, premise: 2 });
    if file.is_none() {
        return;
    }
    // Every subset of three premises at each of three heads, every seed,
    // every ordered subset of the rules as drivers (including none).
    let subset = |bits: usize| (0..3).filter(|i| bits & (1 << i) != 0).collect::<Vec<_>>();
    for mask in 0..512 {
        let rules: Vec<_> = (0..3).map(|i| Rule {
            premises: subset(mask >> (3 * i)),
            conclusions: vec![i],
        }).collect();
        for bits in 0..8 {
            let seed = subset(bits);
            let _ = compare(&mut out, 3, &rules, &seed, &[]);
            for i in 0..3 {
                let _ = compare(&mut out, 3, &rules, &seed, &[i]);
                for j in (0..3).filter(|&j| j != i) {
                    let _ = compare(&mut out, 3, &rules, &seed, &[i, j]);
                    let _ = compare(&mut out, 3, &rules, &seed, &[i, j, 3 - i - j]);
                }
            }
        }
    }
    out.flush().unwrap();
}
