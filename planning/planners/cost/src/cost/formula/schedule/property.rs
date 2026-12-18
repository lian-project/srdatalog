//! Equality constraints on observable properties of individual rule versions.
//! The property type identifies the decision. Its report key is only a codec.
use super::{Domain, Library, Names, Origin, Requests, Result, Statement, Target, error};
use super::super::{CodegenPlan, PhysicalPlan, PlanConstraints, native::printer::Printer};
use proc_macro2::TokenStream;
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::{any::Any, fmt::Display, sync::Arc};

/// A package supplies both a decision and its observation on the result.
/// `parse` and Display must round-trip in the defining namespace. `reported`
/// must agree with `selected` after residualization. Neither law is inferred
/// from Rust types. A private non-macro result can instead implement Request.
pub trait RuleProperty: 'static {
    type Value: Clone + Eq + Display + Serialize + Send + Sync + 'static;
    type Plan: 'static;
    const NAME: &'static str;
    const FIELD: &'static str = Self::NAME;
    fn parse(names: Names<'_>, args: TokenStream) -> Result<Self::Value>;
    fn validate(target: Target, origin: &Origin, value: &Self::Value) -> Result<()>;
    fn output(plan: &CodegenPlan) -> Option<&Self::Plan>;
    fn selected(plan: &Self::Plan, variant: usize) -> Option<Self::Value>;
    fn reported(plan: &PhysicalPlan, variant: usize) -> Result<Option<Self::Value>>;
}

impl<P: RuleProperty> Domain for P {
    type Key = usize;
    type Value = P::Value;
    const LOWER: Option<fn(&mut Requests, usize, P::Value) -> Result<()>> =
        Some(|requests, variant, value| {
            requests.require::<PlanConstraints>().variants.entry(variant).or_default().insert::<P>(value)
        });
}

impl Library {
    pub fn rule_property<P: RuleProperty>(&mut self, original: Option<Statement>) -> Result<()> {
        let literal = |names: Names<'_>, args| Ok(Statement::constrain::<P>(P::parse(names, args)?));
        match original {
            Some(projection) => self.property(P::NAME, Some(literal), projection),
            None => self.define(P::NAME, literal),
        }
    }
}

impl<'a> Printer<'a> {
    /// The operation is qualified, its value is lexical to the same package.
    pub fn rule_property<P: RuleProperty>(&mut self, namespace: &'a str) {
        self.rule(move |rule, out| {
            if let Some(value) = P::reported(rule.plan, rule.variant)? {
                let sep = if namespace.is_empty() { "" } else { "::" };
                out.push(format_args!("{namespace}{sep}{}({value})", P::NAME));
            }
            Ok(())
        });
    }
}

trait Binding: Any + Send + Sync {
    fn field(&self) -> &'static str;
    fn json(&self) -> serde_json::Result<serde_json::Value>;
    fn validate(&self, target: Target, origin: &Origin) -> Result<()>;
    fn check_plan(&self, variant: usize, plan: &dyn Any) -> Result<()>;
    fn check_output(&self, variant: usize, output: &CodegenPlan) -> Result<()>;
    fn agrees(&self, other: &dyn Binding) -> bool;
}

struct Pin<P: RuleProperty>(P::Value);

impl<P: RuleProperty> Pin<P> {
    fn check(&self, variant: usize, plan: Option<&P::Plan>) -> Result<()> {
        let observed = plan.and_then(|p| P::selected(p, variant));
        if observed.as_ref() != Some(&self.0) {
            return Err(error(format!("variant {variant}: {} constraint not satisfied", P::NAME)));
        }
        Ok(())
    }
}

impl<P: RuleProperty> Binding for Pin<P> {
    fn field(&self) -> &'static str { P::FIELD }
    fn json(&self) -> serde_json::Result<serde_json::Value> { serde_json::to_value(&self.0) }
    fn validate(&self, target: Target, origin: &Origin) -> Result<()> {
        P::validate(target, origin, &self.0)
    }
    fn check_plan(&self, variant: usize, plan: &dyn Any) -> Result<()> {
        // This provider can discharge only observations on its own plan.
        // All properties are mandatory again on the final assembly below.
        if let Some(p) = plan.downcast_ref::<P::Plan>() { self.check(variant, Some(p)) } else { Ok(()) }
    }
    fn check_output(&self, variant: usize, output: &CodegenPlan) -> Result<()> {
        self.check(variant, P::output(output))
    }
    fn agrees(&self, other: &dyn Binding) -> bool {
        (other as &dyn Any).downcast_ref::<Self>().is_some_and(|other| self.0 == other.0)
    }
}

/// Sparse conjunction. Only present fields are serialized, in stable order.
/// A wire key collision never identifies two distinct property types.
#[derive(Clone, Default)]
pub struct RuleConstraints(Vec<Arc<dyn Binding>>);

impl RuleConstraints {
    pub fn one<P: RuleProperty>(value: P::Value) -> Self {
        Self(vec![Arc::new(Pin::<P>(value))])
    }
    pub fn get<P: RuleProperty>(&self) -> Option<&P::Value> {
        let i = self.0.binary_search_by_key(&P::FIELD, |b| b.field()).ok()?;
        (&*self.0[i] as &dyn Any).downcast_ref::<Pin<P>>().map(|p| &p.0)
    }
    pub fn insert<P: RuleProperty>(&mut self, value: P::Value) -> Result<()> {
        self.add(Arc::new(Pin::<P>(value)))
    }
    fn add(&mut self, pin: Arc<dyn Binding>) -> Result<()> {
        match self.0.binary_search_by_key(&pin.field(), |b| b.field()) {
            Ok(i) if self.0[i].agrees(&*pin) => (),
            Ok(_) => return Err(error(format!("conflicting rule constraints for `{}`", pin.field()))),
            Err(i) => self.0.insert(i, pin),
        }
        Ok(())
    }
    pub(in crate::cost::formula) fn meet(mut self, other: &Self) -> Result<Self> {
        for pin in &other.0 { self.add(Arc::clone(pin))?; }
        Ok(self)
    }
    pub(in crate::cost::formula) fn validate(&self, target: Target, origin: &Origin) -> Result<()> {
        self.0.iter().try_for_each(|pin| pin.validate(target, origin))
    }
}

impl Serialize for RuleConstraints {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        let mut out = serializer.serialize_map(Some(self.0.len()))?;
        for pin in &self.0 {
            out.serialize_entry(pin.field(), &pin.json().map_err(serde::ser::Error::custom)?)?;
        }
        out.end()
    }
}

impl PlanConstraints {
    pub(in crate::cost::formula) fn check_plan(&self, plan: &dyn Any) -> Result<()> {
        for (&variant, pins) in &self.variants {
            for pin in &pins.0 { pin.check_plan(variant, plan)?; }
        }
        Ok(())
    }
    pub(in crate::cost::formula) fn check_rules(&self, output: &CodegenPlan) -> Result<()> {
        for (&variant, pins) in &self.variants {
            for pin in &pins.0 { pin.check_output(variant, output)?; }
        }
        Ok(())
    }
}
