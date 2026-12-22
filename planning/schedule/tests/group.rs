use cq_schedule::symbolic::{Bindings, Error, Expression, Search};
use std::cell::RefCell;

// A diamond, a cycle, a dead end and an alias. Only the shared child has
// a useful implementation. A replay must not accept its unnormalized alias.
fn plans(log: &RefCell<Vec<String>>, limit: usize) -> Search<'_, (String, u32), &'static str> {
    Search::group(
        "layout".into(),
        "root".into(),
        limit,
        |key| {
            log.borrow_mut().push(key.into());
            let key = match key {
                "dead" => return Ok(None),
                "alias" => "shared",
                other => other,
            };
            Ok(Some((key.to_owned(), key.to_owned())))
        },
        |key| {
            match key {
                "root" => vec!["left", "right"],
                "left" => vec!["dead", "alias"],
                "right" => vec!["shared", "dead", "alias"],
                "shared" => vec!["root"],
                _ => unreachable!(),
            }
            .into_iter()
            .map(String::from)
        },
    )
    .bind(|key| {
        if key != "shared" {
            return Search::pure((key, 10));
        }
        Expression::choose(
            "method".into(),
            vec![
                ("scan".into(), Expression::generate(|| Ok(15))),
                ("probe".into(), Expression::generate(|| Ok(2))),
            ],
        )
        .unwrap()
        .then(move |price| Ok((key.clone(), price)))
        .into()
    })
}

#[test]
fn equivalent_derivations_share_implementation_work_not_receipt_entries() {
    let log = RefCell::new(Vec::new());
    let mut prices = Vec::new();
    let (receipt, best) = plans(&log, 4)
        .select(&Bindings::new(), |(_, price)| {
            prices.push(*price);
            Ok(*price)
        })
        .unwrap();
    prices.sort_unstable();
    assert_eq!(prices, [2, 10, 10, 10, 15]);
    assert_eq!(
        log.borrow().as_slice(),
        ["root", "left", "dead", "alias", "right"]
    );
    assert_eq!(best, ("shared".into(), 2));
    assert_eq!(plans(&log, 4).replay(&receipt).unwrap(), best);
    let mut invalid = receipt;
    invalid.insert("layout".into(), "alias".into());
    assert!(plans(&log, 4).replay(&invalid).is_err());
    let restricted = Bindings::from([("method".into(), "scan".into())]);
    let (_, next) = plans(&log, 4)
        .select(&restricted, |(_, price)| Ok(*price))
        .unwrap();
    assert_eq!(next, ("shared".into(), 15));
}

#[test]
fn exhaustion_and_rule_errors_never_publish_a_prefix_winner() {
    let log = RefCell::new(Vec::new());
    let err = plans(&log, 3)
        .select(&Bindings::new(), |(_, price)| Ok(*price))
        .unwrap_err();
    assert!(err.to_string().contains("exceeds 3"));
    let result = Search::group(
        "g".into(),
        "a".into(),
        2,
        |key| {
            if key == "a" {
                Ok(Some((key.to_owned(), 1)))
            } else {
                Err("analysis failed")
            }
        },
        |_| std::iter::once("b".into()),
    )
    .select(&Bindings::new(), |&n| Ok(n));
    assert_eq!(result, Err(Error::Evaluation("analysis failed")));
}
