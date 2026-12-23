//! The macro ABI owns the pipeline; its provider owns the physical decisions.
//! Retain the latter by type, not by reparsing the pipeline or its JSON report.
use super::{PlanConstraints, Result, error, schedule::Requests};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::any::Any;

/// A borrowed column of the public JSON report. Private data need not be
/// serializable. Column names have no role in selecting or checking a plan.
pub type Column<T> = (&'static str, fn(&T) -> &dyn erased_serde::Serialize);

/// A provider can use any product of decision types, including the plans of
/// other packages. Only the declared projections appear in the wire format.
pub trait PlanReport: Sized + 'static {
    const COLUMNS: &'static [Column<Self>];

    /// Project only the provider's own bound requests, never solver state.
    /// This describes an already checked output; it cannot discharge a pin.
    fn tuning(_: &Requests) -> Result<PlanDetails> { Ok(PlanDetails::default()) }
}

trait Payload {
    fn as_any(&self) -> &dyn Any;
    fn tuning(&self, requests: &Requests) -> Result<PlanDetails>;
    fn len(&self) -> usize;
    fn field(&self, index: usize) -> (&'static str, &dyn erased_serde::Serialize);
}

impl<T: PlanReport> Payload for T {
    fn as_any(&self) -> &dyn Any { self }
    fn tuning(&self, requests: &Requests) -> Result<PlanDetails> { T::tuning(requests) }
    fn len(&self) -> usize { T::COLUMNS.len() }
    fn field(&self, index: usize) -> (&'static str, &dyn erased_serde::Serialize) {
        let (name, project) = T::COLUMNS[index];
        (name, project(self))
    }
}

/// One opaque report follows the assembly through validation and selection.
/// Moving it into the result neither copies decisions nor evaluates projections.
#[derive(Default)]
pub struct PlanDetails(Option<Box<dyn Payload>>);

impl PlanDetails {
    pub fn new<T: PlanReport>(value: T) -> Result<Self> {
        for (i, &(name, _)) in T::COLUMNS.iter().enumerate() {
            if matches!(name, "report" | "pipeline" | "pipeline_hash" | "tuning" | ""
                | "input_hash" | "variants" | "join_orders" | "valuations")
                || T::COLUMNS[..i].iter().any(|&(other, _)| other == name)
            {
                return Err(error(format!("invalid or duplicate plan report field `{name}`")));
            }
        }
        Ok(Self(Some(Box::new(value))))
    }

    pub fn get<T: PlanReport>(&self) -> Option<&T> {
        self.0.as_deref()?.as_any().downcast_ref()
    }
}

/// Keep the numeric solver request separate from provider-specific inputs.
#[derive(Serialize)]
pub struct Tuning {
    #[serde(flatten)]
    pub constraints: PlanConstraints,
    #[serde(flatten)]
    pub details: PlanDetails,
}

impl Tuning {
    pub(super) fn new(constraints: PlanConstraints, report: &PlanDetails, requests: &Requests) -> Result<Self> {
        let details = match &report.0 {
            Some(provider) => provider.tuning(requests)?,
            None => PlanDetails::default(),
        };
        Ok(Self { constraints, details })
    }
}

impl Serialize for PlanDetails {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        let len = self.0.as_deref().map_or(0, Payload::len);
        let mut map = serializer.serialize_map(Some(len))?;
        if let Some(data) = &self.0 {
            for i in 0..len {
                let (name, value) = data.field(i);
                map.serialize_entry(name, value)?;
            }
        }
        map.end()
    }
}
