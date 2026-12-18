//! A checked, order-preserving partition of a row stream. The scheduler sees
//! only the plan; the backend allocates offsets only for the selected plan.
use cq_schedule::{
    contract::Pass,
    policy::{Mode, Receipt, plan_with_receipt},
    symbolic::Bindings,
};
use cq_schedule_graph::{Backend, Library};
use std::{error::Error, num::NonZeroUsize, rc::Rc};

#[derive(Debug, PartialEq, Eq)]
pub struct Partition {
    pub rows: usize,
    pub ends: Vec<usize>,
}

pub struct Plan {
    rows: usize,
    width: NonZeroUsize,
}

impl Plan {
    pub fn batches(&self) -> usize {
        self.rows.div_ceil(self.width.get())
    }
}

fn reject(reason: &str) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), reason)
}

/// Install this package under any namespace. `batch` is an ordinary pass.
pub fn library() -> syn::Result<Library> {
    let mut lib = Library::<()>::default();
    lib.pass::<usize, Plan, (), _>("batch", |_, args| {
        let size = syn::parse2::<syn::LitInt>(args)?;
        let width = NonZeroUsize::new(size.base10_parse()?)
            .ok_or_else(|| syn::Error::new_spanned(size, "expected a positive batch width"))?;
        Ok(move |_: &(), _: &mut ()| {
            Ok(Pass::checked(
                |_, &rows| Ok(rows),
                move |rows, _| Ok(Plan { rows, width }),
                move |_, &rows, plan| {
                    if plan.rows != rows || plan.width != width {
                        return Err(reject("changed batch request"));
                    }
                    Ok(())
                },
            ))
        })
    })?;
    lib.pass::<Rc<Plan>, Vec<usize>, (), _>("boundaries", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &(), _: &mut ()| {
            Ok(Pass::checked(
                |_, plan: &Rc<Plan>| Ok(plan.batches()),
                |plan, &count| {
                    let mut ends = Vec::new();
                    ends.try_reserve_exact(count).map_err(|_| reject("too many batches"))?;
                    for start in (0..plan.rows).step_by(plan.width.get()) {
                        ends.push(start.saturating_add(plan.width.get()).min(plan.rows));
                    }
                    Ok(ends)
                },
                |_, &count, ends| {
                    if ends.len() != count { return Err(reject("wrong batch count")); }
                    Ok(())
                },
            ))
        })
    })?;
    Ok(lib)
}

pub struct Batches;
impl Backend for Batches {
    type Error = syn::Error;
    type Context<'a> = ();
    type Goal = ();
    type Plan = Plan;
    type Program = Vec<usize>;
    type Output = Partition;
    const GOAL: () = ();
    const GRAPH: &'static str = "fn(plan) { ends <- boundaries(plan); return ends; }";

    // Provider.v: check rows width start ends. Check actual boundaries, not
    // just the number of batches or the name of the pass producing them.
    fn check(ends: &Vec<usize>, plan: &Plan) -> syn::Result<()> {
        let mut start = 0;
        for &stop in ends {
            if stop <= start || stop != start + plan.width.get().min(plan.rows - start) {
                return Err(reject("invalid batch boundary"));
            }
            start = stop;
        }
        if start != plan.rows { return Err(reject("incomplete partition")); }
        Ok(())
    }

    fn emit(_: &(), plan: Plan, ends: Vec<usize>) -> syn::Result<Partition> {
        Ok(Partition { rows: plan.rows, ends })
    }
}

pub type Selection = Receipt<usize, Vec<usize>>;

/// Search minimizes the number of batches. A pin restricts search; replay
/// reconstructs the entire saved path and verifies both identities.
pub fn plan(
    rows: usize, pins: Bindings, mode: Mode<Selection>,
) -> Result<(Selection, Partition), Box<dyn Error>> {
    let lib = library()?;
    let lower = lib.compile_backend::<Batches>(Batches::GRAPH)?;
    let plans = lib.implementations::<usize, Plan, _>((), include_str!("../schedule.dl"), || Ok(rows))?;
    Ok(plan_with_receipt(
        plans.constrain(pins)?, mode, |_| Ok(true), |p| Ok(p.batches()),
        |p| lower(&(), Rc::new(p)), |out| (&out.rows, out.ends.as_slice()),
    )?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn search_pin_and_replay() {
        let search = || Mode::Search { limit: 2 };
        let (saved, best) = plan(7, Bindings::new(), search()).unwrap();
        assert_eq!(best.ends, [4, 7]);
        let pins = Bindings::from([("width".into(), "single".into())]);
        let (_, manual) = plan(7, pins, search()).unwrap();
        assert_eq!(manual.ends, [1, 2, 3, 4, 5, 6, 7]);
        assert!(plan(8, Bindings::new(), Mode::Replay(saved.clone())).is_err());
        assert_eq!(plan(7, Bindings::new(), Mode::Replay(saved)).unwrap().1, best);
        assert!(plan(0, Bindings::new(), search()).unwrap().1.ends.is_empty());
        let p = Plan { rows: 7, width: NonZeroUsize::new(4).unwrap() };
        assert!(Batches::check(&vec![3, 7], &p).is_err());
        if let Some(path) = std::env::var_os("CQ_BATCH_CERTIFICATE") {
            let ends = format!("{:?}", best.ends).replace(',', ";");
            std::fs::write(path, format!("Example selected : check 7 4 0 {ends} = true. Proof. reflexivity. Qed.\n")).unwrap();
        }
    }
}
