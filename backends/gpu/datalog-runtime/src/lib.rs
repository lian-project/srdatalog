//! GPU execution strategies for checked Datalog programs.
//!
//! These strategies consume `gpu_relational_runtime` snapshots and return
//! results to the same publication path as ordinary Sequence evaluation.
pub mod cycle;
pub mod bitvector_closure;
pub mod output;
pub mod pointer_jumping;
pub mod union_project;
