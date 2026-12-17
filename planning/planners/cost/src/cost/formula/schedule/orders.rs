//! A policy chooses a proposal procedure, not a compiler pass or an order
//! constraint. Both automatic and manual schedules use the same domain.
use super::{Domain, PlannerInput, Request, Requests, Result, Statement, error};
use cq_cost_model::{Model, Proposals};
use std::{convert::Infallible, marker::PhantomData};

/// A composition crate supplies the analysis. Every invocation receives the
/// current model, even when a manual order caused a fresh valuation.
pub trait OrderPolicy: 'static {
    fn validate(&self, input: &PlannerInput) -> Result<()>;
    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>>;
}

impl Statement {
    /// Select the analysis for this solve. Use `OrderPolicy::proposals` to
    /// distribute work across rules; joint analyses can share one context.
    pub fn order_policy<P: OrderPolicy + Clone + Eq>(policy: P) -> Self {
        Self::global::<Policy<P>>((), policy)
    }
}

struct Policy<P>(PhantomData<P>);
impl<P: OrderPolicy + Clone + Eq> Domain for Policy<P> {
    type Key = ();
    type Value = P;
    const LOWER: Option<fn(&mut Requests, (), P) -> Result<()>> = Some(|requests, (), policy| {
        // Same-typed policies have already met by equality. Distinct types
        // cannot both own the solve, regardless of their registration order.
        let search = requests.require::<OrderSearch>();
        if search.0.is_some() { return Err(error("conflicting order policies")); }
        search.0 = Some(Box::new(policy));
        Ok(())
    });
}

#[derive(Default)]
pub(in crate::cost::formula) struct OrderSearch(Option<Box<dyn OrderPolicy>>);
impl OrderSearch {
    pub(in crate::cost::formula) fn policy(&self) -> Option<&dyn OrderPolicy> { self.0.as_deref() }
}
impl Request for OrderSearch {
    // This request selects a solver, not a postcondition on emitted code.
    type Output = Infallible;
    fn requires_output(&self) -> bool { false }
    fn validate(&self, input: &PlannerInput) -> Result<()> {
        self.policy().ok_or_else(|| error("missing order policy"))?.validate(input)
    }
    fn check(&self, output: &Infallible) -> Result<()> { match *output {} }
}
