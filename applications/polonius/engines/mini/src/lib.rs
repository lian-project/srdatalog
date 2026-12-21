#![recursion_limit = "1024"]
// `record` only adds the plan dump (POLONIUS_PLAN_DUMP); the Round is unchanged.
// Program variants are described in `polonius_shared::mini_engine`.

/// Every instantiation: `name: program variant, driver label, seminaive arguments, plan tag`.
/// `written` is the default pipeline (each semi-naive variant reads its delta
/// where the rule writes it); `delta-first` is `seminaive(driver(delta_first))`,
/// the GPU benchmarks' advice; `planned-<dataset>` is `delta-first` plus the
/// `plan(...)` directives cq-cost emitted from a completed-run calibration on
/// that dataset (`design-notes/polonius/minilinq/calibration/<variant>-delta-first-<dataset>/
/// calibration/calibration.orders.dl`), pasted verbatim.
macro_rules! instantiate {
    ($($name:ident: $variant:ident, $driver:literal, ($($seminaive:tt)*), $tag:ident;)+) => {
        $(
            polonius_shared::polonius_engine!($name => cpu, $variant, pipeline {
                seminaive = ::cq_datalog::passes::seminaive($($seminaive)*);
                round = [::polonius_plans::record($tag)];
            });
        )+
        pub type Run = fn(polonius_shared::Facts, polonius_shared::Bodies) -> polonius_shared::Results;

        /// `(variant, driver)` names accepted by [`select`].
        pub const RUNS: &[(&str, &str)] = &[$((stringify!($variant), $driver)),+];

        pub fn select(variant: &str, driver: &str) -> Option<Run> {
            $(if (variant, driver) == (stringify!($variant), $driver) { return Some($name); })+
            None
        }

        /// The program body `select(variant, driver)` compiles (without its pipeline).
        pub fn source(variant: &str, driver: &str) -> Option<&'static str> {
            $(if (variant, driver) == (stringify!($variant), $driver) { return Some($name::SOURCE); })+
            None
        }
    };
}

instantiate! {
    run_guarded: guarded, "written", (driver(written_order);), mini_guarded;
    run_guarded_delta_first: guarded, "delta-first", (driver(delta_first);), mini_guarded_delta_first;
    run_ordered: ordered, "written", (driver(written_order);), mini_ordered;
    run_ordered_delta_first: ordered, "delta-first", (driver(delta_first);), mini_ordered_delta_first;
    run_linear: linear, "written", (driver(written_order);), mini_linear;
    run_linear_delta_first: linear, "delta-first", (driver(delta_first);), mini_linear_delta_first;
    // calibration/guarded-delta-first-fmt34
    run_guarded_planned_fmt34: guarded, "planned-fmt34", (
        driver(delta_first);
        plan (I15 , order (path_begins_with_var @ 1 , path_maybe_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (I16 , order (path_accessed_at @ 2 , cfg_edge @ 1 , path_maybe_uninitialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L1 , order (cfg_edge @ 1 , var_maybe_partly_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L6 , order (use_of_var_derefs_origin @ 1 , var_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L7 , order (drop_of_var_derefs_origin @ 1 , var_drop_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L10 , order (origin_body @ 2 , universal_region @ 3 , point_body @ 1 , cfg_node @ 0) , difference (at_merge)) ;
        plan (N3 , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N9 , order (placeholder_origin @ 1 , subset @ 0 , placeholder_origin @ 2) , difference (at_merge)) ;
    ), mini_guarded_planned_fmt34;
    // calibration/guarded-delta-first-syn
    run_guarded_planned_syn: guarded, "planned-syn", (
        driver(delta_first);
        plan (I15 , order (path_begins_with_var @ 1 , path_maybe_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (I16 , order (path_accessed_at @ 2 , cfg_edge @ 1 , path_maybe_uninitialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L1 , order (cfg_edge @ 1 , var_maybe_partly_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L6 , order (use_of_var_derefs_origin @ 1 , var_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L7 , order (drop_of_var_derefs_origin @ 1 , var_drop_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L10 , order (origin_body @ 2 , universal_region @ 3 , point_body @ 1 , cfg_node @ 0) , difference (at_merge)) ;
        plan (N9 , order (placeholder_origin @ 2 , subset @ 0 , placeholder_origin @ 1) , difference (at_merge)) ;
    ), mini_guarded_planned_syn;
    // calibration/linear-delta-first-fmt34 (I15-L7 are already written smallest atom first)
    run_linear_planned_fmt34: linear, "planned-fmt34", (
        driver(delta_first);
        plan (L10 , order (origin_body @ 1 , universal_region @ 0 , point_body @ 2 , cfg_node @ 3) , difference (at_merge)) ;
        plan (N3 , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N3s , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N9 , order (placeholder_origin @ 2 , subset @ 1 , placeholder_origin @ 0) , difference (at_merge)) ;
    ), mini_linear_planned_fmt34;
}
