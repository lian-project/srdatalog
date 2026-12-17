//! A domain is identified by its Rust type, not a spelling, wire field or
//! allocation address. Its coordinates and values are independently typed.
use super::{Result, error};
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

struct Cell<V> {
    value: V,
    consumed: bool,
}

type Table<D> = BTreeMap<<D as Domain>::Key, Cell<<D as Domain>::Value>>;

struct Column {
    name: &'static str,
    entries: Box<dyn Any>,
    unread: usize,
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
        });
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

    // The stock adapter runs last. Move its values into the backend request.
    pub(super) fn take<D: Domain>(&mut self) -> impl Iterator<Item = (D::Key, D::Value)> + use<D> {
        self.0
            .remove(&TypeId::of::<D>())
            .into_iter()
            .flat_map(|column| {
                let table = *column
                    .entries
                    .downcast::<Table<D>>()
                    .expect("table indexed by its domain type");
                table.into_iter().map(|(key, cell)| (key, cell.value))
            })
    }

    pub(super) fn finish(self) -> Result<()> {
        if let Some(column) = self.0.values().find(|col| col.unread != 0) {
            return Err(error(format!(
                "{} unconsumed decision(s) for {}",
                column.unread, column.name
            )));
        }
        Ok(())
    }
}
