//! The thread's staging for final downloads.
//!
//! A staged download page-locks two chunks on first use and releases them
//! with its `OutputStaging`. Like the thread's pool and the module caches
//! that retain it, the staging outlives one program: a program run again on
//! the thread, or once per window of its input, locks and releases nothing.
use gpu_relational_runtime::{OutputStaging, Pool};
use std::{
    cell::RefCell,
    ops::{Deref, DerefMut},
    sync::Arc,
};

thread_local! {
    static KEPT: RefCell<Option<(Arc<Pool>, OutputStaging)>> = const { RefCell::new(None) };
}

/// A pool's staging, kept by the thread again when dropped.
pub struct Staging(Option<(Arc<Pool>, OutputStaging)>);

/// The staging this thread kept for `pool`, or a new one that has allocated nothing.
pub fn staging(pool: &Arc<Pool>) -> Staging {
    let kept = KEPT.with(RefCell::take).filter(|(owner, _)| Arc::ptr_eq(owner, pool));
    Staging(Some(kept.unwrap_or_else(|| (pool.clone(), OutputStaging::new(pool)))))
}

impl Deref for Staging {
    type Target = OutputStaging;

    fn deref(&self) -> &OutputStaging {
        &self.0.as_ref().expect("held until drop").1
    }
}

impl DerefMut for Staging {
    fn deref_mut(&mut self) -> &mut OutputStaging {
        &mut self.0.as_mut().expect("held until drop").1
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        // A thread that is exiting keeps nothing.
        let _ = KEPT.try_with(|kept| kept.replace(self.0.take()));
    }
}
