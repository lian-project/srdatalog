#![recursion_limit = "2048"]
//! CPU-par (Rayon) instantiations of the Polonius program variants under the
//! two progress modes mini_linq offers: synchronous rounds (every hole reads
//! the round's committed snapshot; the DOOP mini-par pipeline) and
//! `schedule(asynchronous)` (member batches commit individually, no global
//! step barrier; `backends/parallel/tests/asynchronous.rs`). Both use the
//! delta-first driver. `record` only adds the plan dump.

macro_rules! modes {
    ($($variant:ident: $sync:ident, $asynchronous:ident, $tag_sync:ident, $tag_asynchronous:ident;)+) => {
        $(
            polonius_shared::polonius_engine!($sync, $variant, pipeline {
                seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
                storage_rewrites = [cq_datalog_parallel::shard_storage(layouts(sharded))];
                round = [::polonius_plans::record($tag_sync), cq_datalog_parallel::partition(threshold = 64)];
                print = cq_datalog_parallel::print_rounds;
            });
            polonius_shared::polonius_engine!($asynchronous, $variant, pipeline {
                seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
                fork = ::cq_datalog::passes::fork(timing = none;);
                storage_rewrites = [cq_datalog_parallel::shard_storage];
                round = [cq_datalog_schedule::schedule(asynchronous), ::polonius_plans::record($tag_asynchronous), cq_datalog_parallel::partition(threshold = 0, grain = 2)];
                print = cq_datalog_parallel::print_rounds;
            });
        )+
        pub type Run = fn(polonius_shared::Facts, polonius_shared::Bodies) -> polonius_shared::Results;

        /// `(variant, mode)` names accepted by [`select`].
        pub const RUNS: &[(&str, &str)] = &[$((stringify!($variant), "sync"), (stringify!($variant), "relational")),+];

        pub fn select(variant: &str, mode: &str) -> Option<Run> {
            match (variant, mode) {
                $(
                    (stringify!($variant), "sync") => Some($sync),
                    (stringify!($variant), "relational") => Some($asynchronous),
                )+
                _ => None,
            }
        }
    };
}

modes! {
    guarded: run_guarded_sync, run_guarded_asynchronous, par_guarded_sync, par_guarded_relational;
    linear: run_linear_sync, run_linear_asynchronous, par_linear_sync, par_linear_relational;
}
