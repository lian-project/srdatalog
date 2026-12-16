//! GPU execution strategies for checked Datalog programs.
//!
//! Both strategies consume `gpu_relational_runtime` snapshots and return
//! results to the same publication path as ordinary Sequence evaluation.
pub mod sweep;
pub mod union_project;
