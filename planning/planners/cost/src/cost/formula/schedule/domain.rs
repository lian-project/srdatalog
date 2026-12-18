//! A domain is identified by its Rust type, not a spelling, wire field or
//! allocation address. Its coordinates and values are independently typed.
use super::{PlannerInput, Result, error};
use std::{
    any::{Any, TypeId, type_name},
    collections::{BTreeMap, btree_map::Entry},
};

/// `meet` must denote intersection. Reject the empty set. Equal denotations
/// must have identical lowering, irrespective of order or repeated assertions.
/// Domain values represent nonempty restrictions; absence means unconstrained.
pub trait Domain: 'static {
    type Key: Ord + Clone + 'static;
    type Value: Clone + Eq + 'static;

    /// A solver-facing domain interprets a solved coordinate exactly once.
    /// Independent writes must commute. Pass-only domains instead use `read`.
    const LOWER: Option<fn(&mut Requests, Self::Key, Self::Value) -> Result<()>> = None;

    fn meet(left: &Self::Value, right: Self::Value) -> Result<Self::Value> {
        if *left == right {
            Ok(right)
        } else {
            Err(error(format!(
                "conflicting constraints for {}",
                type_name::<Self>()
            )))
        }
    }
}

/// A compiler owns the interpretation of its request and the check on its
/// result. No serialization or central enumeration of request types.
pub trait Request: Default + 'static {
    type Output: 'static;
    /// Capture export-local identities before validating a solved request.
    fn bind(&mut self, _input: &PlannerInput) {}
    fn validate(&self, input: &PlannerInput) -> Result<()>;
    /// A logical requirement already discharged by the solver can apply
    /// to several unrelated output types. Physical requirements cannot.
    fn requires_output(&self) -> bool {
        true
    }
    fn check(&self, output: &Self::Output) -> Result<()>;
}

struct EntryPoint {
    value: Box<dyn Any>,
    bind: fn(&mut dyn Any, &PlannerInput) -> Result<()>,
    check: fn(&dyn Any, &dyn Any) -> Result<()>,
}

#[derive(Default)]
pub struct Requests(BTreeMap<TypeId, EntryPoint>);

impl Requests {
    /// Only available while interpreting the intersection, never to a selector.
    pub fn require<T: Request>(&mut self) -> &mut T {
        let entry = self
            .0
            .entry(TypeId::of::<T>())
            .or_insert_with(|| EntryPoint {
                value: Box::<T>::default(),
                bind: |x, input| {
                    let request = x.downcast_mut::<T>().unwrap();
                    request.bind(input);
                    request.validate(input)
                },
                check: |x, output| {
                    let request = x.downcast_ref::<T>().unwrap();
                    if !request.requires_output() {
                        return Ok(());
                    }
                    let value = output.downcast_ref::<T::Output>().ok_or_else(|| {
                        error(format!(
                            "{} requires output {}",
                            type_name::<T>(),
                            type_name::<T::Output>()
                        ))
                    })?;
                    request.check(value)
                },
            });
        entry.value.downcast_mut().unwrap()
    }

    pub fn get<T: Request>(&self) -> Option<&T> {
        self.0.get(&TypeId::of::<T>())?.value.downcast_ref()
    }

    // Requests.v: discharge_exact. Each check is a predicate over the
    // same input/output. Neither order nor side effects may carry evidence.
    pub(super) fn bind(&mut self, input: &PlannerInput) -> Result<()> {
        self.0
            .values_mut()
            .try_for_each(|r| (r.bind)(&mut *r.value, input))
    }

    pub(in crate::cost::formula) fn check(&self, output: &dyn Any) -> Result<()> {
        self.0
            .values()
            .try_for_each(|r| (r.check)(&*r.value, output))
    }

    pub(in crate::cost::formula) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

struct Cell<V> {
    value: V,
    consumed: bool,
}

type Table<D> = BTreeMap<<D as Domain>::Key, Cell<<D as Domain>::Value>>;

struct Column {
    name: &'static str,
    entries: Box<dyn Any>,
    unread: usize,
    lower: Option<fn(Box<dyn Any>, &mut Requests) -> Result<()>>,
}

impl Column {
    fn table<D: Domain>(&mut self) -> &mut Table<D> {
        self.entries
            .downcast_mut()
            .expect("table indexed by its domain type")
    }
}

/// A consumer can observe a solved decision repeatedly but cannot change it.
/// Construction, merging and final accounting are private to the elaborator.
pub struct Decisions(BTreeMap<TypeId, Column>);

impl Decisions {
    pub(super) fn new() -> Self {
        Self(BTreeMap::new())
    }
    pub(super) fn assert<D: Domain>(&mut self, key: D::Key, value: D::Value) -> Result<()> {
        let column = self.0.entry(TypeId::of::<D>()).or_insert_with(|| Column {
            name: type_name::<D>(),
            entries: Box::new(Table::<D>::new()),
            unread: 0,
            lower: if D::LOWER.is_some() {
                Some(lower::<D>)
            } else {
                None
            },
        });
        // Elaboration.v: solve starts at the first assertion, not at
        // an invented default. Empty intersection must stop this path.
        match column.table::<D>().entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(Cell {
                    value,
                    consumed: false,
                });
                column.unread += 1;
            }
            Entry::Occupied(mut slot) => {
                let merged = D::meet(&slot.get().value, value)?;
                slot.get_mut().value = merged;
            }
        }
        Ok(())
    }

    pub fn read<D: Domain>(&mut self, key: &D::Key) -> Option<&D::Value> {
        let column = self.0.get_mut(&TypeId::of::<D>())?;
        let table: &mut Table<D> = column
            .entries
            .downcast_mut()
            .expect("table indexed by its domain type");
        let cell = table.get_mut(key)?;
        if !cell.consumed {
            column.unread -= 1;
            cell.consumed = true;
        }
        Some(&cell.value)
    }

    pub(super) fn finish(self) -> Result<Requests> {
        let mut requests = Requests::default();
        for col in self.0.into_values() {
            if let Some(lower) = col.lower {
                lower(col.entries, &mut requests)?;
            } else if col.unread != 0 {
                return Err(error(format!(
                    "{} unconsumed decision(s) for {}",
                    col.unread, col.name
                )));
            }
        }
        Ok(requests)
    }
}

fn lower<D: Domain>(entries: Box<dyn Any>, requests: &mut Requests) -> Result<()> {
    // Requests.v: lower_exact is an obligation on the domain author.
    // Rust checks type identity; it cannot show that `apply` preserves
    // all previous requirements or that two interpretations commute.
    let apply = D::LOWER.expect("registered domain interpreter");
    for (key, cell) in *entries.downcast::<Table<D>>().expect("typed domain table") {
        apply(requests, key, cell.value)?;
    }
    Ok(())
}
