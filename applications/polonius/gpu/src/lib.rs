#![recursion_limit = "2048"]
#![allow(non_snake_case, unused_variables)]

// `record` only adds the plan dump (POLONIUS_PLAN_DUMP) and returns the Round unchanged.
// Every Polonius column is already a u32 id (rustc's interned facts), so the
// device receives the input codes directly and no dictionary is needed.
// Program variants are described in `polonius_shared::mini_engine`.
macro_rules! gpu_variant {
    (
        $name:ident, $variant:ident, $tag:ident,
        seminaive { $($seminaive:tt)* },
        schedule [ $($schedule:tt)* ],
        bind { $($bind:tt)* }
        $(, print { $($print:tt)* })?
    ) => {
        polonius_shared::polonius_engine!($name, $variant, pipeline {
            seminaive = ::cq_datalog::passes::seminaive($($seminaive)*);
            storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                sequence = ::mini_linq::passes::sequence;
                decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
                stage = ::cq_gpu_sequence::stage;
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [$($schedule)* ::cq_gpu_datalog::bind_round($($bind)*), ::polonius_plans::record($tag)];
            print = ::cq_gpu_datalog::print_rounds$(($($print)*))?;
        });
    };
}

// The M1 pipeline: delta-first driver, grouped head cursors, default (whole) waves.
gpu_variant!(run_guarded, guarded, gpu_guarded,
    seminaive { driver(delta_first); }, schedule [], bind { binding = 5, head_cursor });
gpu_variant!(run_ordered, ordered, gpu_ordered,
    seminaive { driver(delta_first); }, schedule [], bind { binding = 5, head_cursor });
gpu_variant!(run_linear, linear, gpu_linear,
    seminaive { driver(delta_first); }, schedule [], bind { binding = 5, head_cursor });
// Evaluation-mode alternatives of `guarded` (same rounds, other host checks):
// legacy per-attempt count checks instead of head cursors, and one wave per hole.
gpu_variant!(run_guarded_legacy, guarded, gpu_guarded_legacy,
    seminaive { driver(delta_first); }, schedule [], bind { binding = 5 });
// cq-cost advice from completed CPU runs (minilinq/calibration/<variant>-delta-first-fmt34), adopted
// through the seminaive pass as `srd-doop` does; delta_first stays for unadvised variants.
gpu_variant!(run_guarded_planned, guarded, gpu_guarded_planned,
    seminaive {
        driver(delta_first);
        plan (I15 , order (path_begins_with_var @ 1 , path_maybe_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (I16 , order (path_accessed_at @ 2 , cfg_edge @ 1 , path_maybe_uninitialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L1 , order (cfg_edge @ 1 , var_maybe_partly_initialized_on_exit @ 0) , difference (at_merge)) ;
        plan (L6 , order (use_of_var_derefs_origin @ 1 , var_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L7 , order (drop_of_var_derefs_origin @ 1 , var_drop_live_on_entry @ 0) , difference (at_merge)) ;
        plan (L10 , order (origin_body @ 2 , universal_region @ 3 , point_body @ 1 , cfg_node @ 0) , difference (at_merge)) ;
        plan (N3 , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N9 , order (placeholder_origin @ 1 , subset @ 0 , placeholder_origin @ 2) , difference (at_merge)) ;
    }, schedule [], bind { binding = 5, head_cursor });
gpu_variant!(run_linear_planned, linear, gpu_linear_planned,
    seminaive {
        driver(delta_first);
        plan (L10 , order (origin_body @ 1 , universal_region @ 0 , point_body @ 2 , cfg_node @ 3) , difference (at_merge)) ;
        plan (N3 , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N3s , delta (subset @ 0) , order (cfg_edge @ 1 , subset @ 0 , origin_live_on_entry @ 2 , origin_live_on_entry @ 3) , difference (at_merge)) ;
        plan (N9 , order (placeholder_origin @ 2 , subset @ 1 , placeholder_origin @ 0) , difference (at_merge)) ;
    }, schedule [], bind { binding = 5, head_cursor });
gpu_variant!(run_guarded_per_hole, guarded, gpu_guarded_per_hole,
    seminaive { driver(delta_first); }, schedule [::cq_datalog_schedule::schedule(per_hole),], bind { binding = 5, head_cursor });

// Bit-vector closure: the same M1 pipeline, with every linear-recursion stratum
// (I2, I13, I14, L3, L5, P3, P5 by shape) evaluated as one per-key closure.
gpu_variant!(run_guarded_sweep, guarded, gpu_guarded_sweep,
    seminaive { driver(delta_first); }, schedule [], bind { binding = 5, head_cursor },
    // GPU-WorkSharing: no version keeps an expansion pool; none of the 34
    // versions runs shorter with one (design-notes/explore/cutset, F4, F5).
    print { recursion(bitvector_closure), work_sharing() });

pub type Run = fn(polonius_shared::Facts, polonius_shared::Bodies) -> polonius_shared::Results;

/// GPU program name, CPU `polonius-mini` variant with the same rules.
pub const VARIANTS: &[(&str, Run, &str)] = &[
    ("guarded", run_guarded, "guarded"),
    ("ordered", run_ordered, "ordered"),
    ("linear", run_linear, "linear"),
    ("guarded-legacy", run_guarded_legacy, "guarded"),
    ("guarded-sweep", run_guarded_sweep, "guarded"),
    ("guarded-per-hole", run_guarded_per_hole, "guarded"),
    ("guarded-planned", run_guarded_planned, "guarded"),
    ("linear-planned", run_linear_planned, "linear"),
];

pub fn select(variant: &str) -> Option<(Run, &'static str)> {
    VARIANTS.iter().find(|(name, _, _)| *name == variant).map(|&(_, run, rules)| (run, rules))
}
