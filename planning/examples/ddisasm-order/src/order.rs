use cq_cost_model::record::{ExportError, Result};
use cq_datalog_schedules::Library;
use cq_lang_datalog_source::{BodyItem, Program, contract};
use cq_schedule::{
    contract::Optimization,
    symbolic::{Expression, Search},
};
use std::rc::Rc;
use syn::Ident;

// A receipt names a driver relation per head. No internal occurrence indices
// or application types are needed in the compiler graph.
struct Drivers {
    source: Rc<Program>,
    first: Vec<Ident>,
}

fn relation(item: &BodyItem) -> Result<&Ident> {
    match item {
        BodyItem::Positive { atom } => Ok(&atom.relation),
        _ => Err(ExportError("expected a positive join".into())),
    }
}

fn choices(source: Rc<Program>) -> Search<'static, Drivers, ExportError> {
    let mut sites = Vec::with_capacity(source.rules.len());
    for rule in &source.rules {
        let arms = rule.body.iter().map(|item| {
            let name = relation(item)?.clone();
            Ok((name.to_string(), Expression::generate(move || Ok(name.clone()))))
        }).collect::<Result<_>>();
        let site = rule.head.relation.to_string();
        match arms.and_then(|v| Expression::choose(site, v).map_err(ExportError)) {
            Ok(choice) => sites.push(choice),
            Err(error) => return Search::invalid(error.to_string()),
        }
    }
    Search::from(Expression::sequence(sites).then(move |first| {
        Ok(Drivers { source: Rc::clone(&source), first })
    }))
}

// In this fragment each conjunction consists of exactly two positive reads.
// Each occurrence binds the same columns in either order, so exchanging them
// preserves the satisfying valuations. No guard, binding or negation moves.
fn analyze(_: &(), source: &Rc<Program>, plan: &Drivers) -> Result<Vec<bool>> {
    if plan.first.len() != source.rules.len() {
        return Err(ExportError("incomplete join order".into()));
    }
    source.rules.iter().zip(&plan.first).map(|(rule, first)| {
        if rule.body.len() != 2 {
            return Err(ExportError("expected a binary join".into()));
        }
        let (left, right) = (relation(&rule.body[0])?, relation(&rule.body[1])?);
        if first != left && first != right {
            return Err(ExportError("driver not in join".into()));
        }
        Ok(first == right)
    }).collect()
}

fn lower(plan: Drivers, swaps: &[bool]) -> Result<Program> {
    let mut output = (*plan.source).clone();
    for (rule, &swap) in output.rules.iter_mut().zip(swaps) {
        if swap {
            let mut items = rule.body.iter_mut();
            std::mem::swap(items.next().unwrap(), items.next().unwrap());
        }
    }
    Ok(output)
}

fn validate(source: &Program, swaps: &[bool], output: &Program) -> Result<()> {
    contract::check(output)?;
    // Reconstruct the whole promised program, including every argument,
    // unchanged heads, declarations and output interface, not just its types.
    let mut expected = source.clone();
    for (rule, &swap) in expected.rules.iter_mut().zip(swaps) {
        if swap {
            let trailing = rule.body.trailing_punct();
            let right = rule.body.pop().unwrap().into_value();
            if !trailing {
                rule.body.pop_punct();
            }
            rule.body.insert(0, right);
        }
    }
    if &expected != output {
        return Err(ExportError("not the witnessed join permutation".into()));
    }
    Ok(())
}

type Order = Optimization<Rc<Program>, Program, (), ExportError>;

fn optimization(emit: fn(Drivers, &[bool]) -> Result<Program>) -> Order {
    Optimization::checked(
        |_, input: &Rc<Program>| {
            contract::check(input)?;
            Ok(Rc::clone(input))
        },
        |_, input, _| choices(input),
        analyze,
        move |plan, swaps| emit(plan, swaps),
        |_, input, swaps, output| validate(input, swaps, output),
    )
}

pub(super) fn package() -> Result<Library> {
    let mut lib = Library::default();
    lib.optimization("order", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(optimization(lower))
    })?;
    Ok(lib)
}

// Price the estimated number of outer rows, not elapsed time. These local
// estimates correspond to the nonempty example fixture, not compiler policy.
pub(super) fn price(program: &Program) -> Result<usize> {
    program.rules.iter().map(|rule| {
        let driver = relation(&rule.body[0])?;
        match driver.to_string().as_str() {
            "JumpTableStart" | "RegDefUseBlockLastDef" => Ok(2),
            "RelJumpTableEntryCandidate" => Ok(5),
            "RegDefUseUsed" => Ok(4),
            _ => Err(ExportError(format!("missing estimate for {driver}"))),
        }
    }).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use cq_schedule::symbolic::{Bindings, Error};

    #[test]
    fn well_typed_but_changed_projection_never_reaches_pricing_or_replay() {
        let source = super::super::slice().unwrap();
        let bad = optimization(|plan, swaps| {
            let mut output = lower(plan, swaps)?;
            let args = &mut output.rules[0].head.args;
            args[0] = args[1].clone(); // JumpTableTarget(dest, dest)
            contract::check(&output)?;
            Ok(output)
        });
        let search = || bad.run(&(), Rc::clone(&source));
        let receipt = Bindings::from([
            ("JumpTableTarget".into(), "JumpTableStart".into()),
            ("RegDefUseDefUsed".into(), "RegDefUseUsed".into()),
        ]);
        for error in [
            search().select::<()>(&Bindings::new(), |_| panic!("priced corrupt output")).unwrap_err(),
            search().replay(&receipt).unwrap_err(),
        ] {
            assert!(matches!(&error, Error::Evaluation(ExportError(message))
                if message == "not the witnessed join permutation"), "{error}");
        }
    }
}
