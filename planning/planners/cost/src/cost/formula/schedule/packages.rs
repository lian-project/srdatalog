//! Independently linkable vocabularies for the existing planner and targets.
//! The spelling of a word is not the name of a serialized tuning field.
use super::super::PlanConstraints;
pub use super::relations::JoinOrder;
use super::{
    CodegenPlan, Domain, Library, Origin, PlannerInput, Request, Requests, Result, Statement,
};
use syn::{Ident, LitInt, parse::Nothing};

// This is the numeric request understood by the planner, not an
// enumeration of the domains that may occur in a schedule.
impl Request for PlanConstraints {
    type Output = CodegenPlan;

    fn bind(&mut self, input: &PlannerInput) {
        self.input_hash
            .get_or_insert_with(|| input.input_hash.clone());
    }

    fn requires_output(&self) -> bool {
        !self.variants.is_empty()
    }

    fn validate(&self, input: &PlannerInput) -> Result<()> {
        self.validate(input).map(|_| ())
    }

    fn check(&self, output: &CodegenPlan) -> Result<()> {
        // Elaboration.v:solve_exact describes the intersection upstream.
        // Recheck each pinned observation on the final, edited assembly.
        self.check_rules(output)
    }
}

macro_rules! coordinate {
    ($ty:ty, $name:ident, $key:ty, $value:ty, |$request:ident, $k:pat_param, $v:ident| $body:expr) => {
        pub enum $name {}
        impl Domain for $name {
            type Key = $key;
            type Value = $value;
            const LOWER: Option<fn(&mut Requests, $key, $value) -> Result<()>> =
                Some(|requests, $k, $v| {
                    let $request = requests.require::<$ty>();
                    $body;
                    Ok(())
                });
        }
    };
}

coordinate!(PlanConstraints, Valuation, usize, String, |r, id, value| r
    .valuations
    .insert(id, value));
coordinate!(PlanConstraints, InputHash, (), String, |r, (), value| r.input_hash =
    Some(value));

#[cfg(feature = "stock")]
mod stock;
#[cfg(feature = "stock")]
pub use stock::*;

pub fn core() -> Result<Library> {
    let mut lib = Library::default();
    lib.define("original", super::projection)?;
    lib.define("rule", |_, args| {
        if let Ok(ordinal) = syn::parse2::<LitInt>(args.clone()) {
            let n = ordinal.base10_parse::<usize>()?;
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { source_rule, .. } if *source_rule == n),
            ))
        } else {
            let label = syn::parse2::<Ident>(args)?.to_string();
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { source_label: Some(s), .. } if *s == label),
            ))
        }
    })?;
    lib.define("delta", |_, args| super::relations::delta(args))?;
    lib.list_property(
        "join_order",
        Some(Statement::project::<JoinOrder>(|_, hole| crate::cost::orders::first_reads(hole))),
        super::relations::join_order,
    )?;
    lib.projection(
        "valuation",
        Statement::project::<Valuation>(|_, hole| Ok(hole.vo_hash.clone())),
    )?;
    for (name, seed) in [("seed", true), ("recursive", false)] {
        lib.define(name, move |_, args| {
            syn::parse2::<Nothing>(args)?;
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { seed: s, .. } if *s == seed),
            ))
        })?;
    }
    Ok(lib)
}
