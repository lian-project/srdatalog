//! The full ddisasm extraction (`datalog_ddisasm_full`) instantiated with the
//! same GPU pipeline as the 23-rule `ddisasm-gpu` benchmark. Numeric columns
//! hold PatchedWindow32 word codes (`cq_word`); generated device callables decode, look
//! up and intern through the captured [`gpu_relational_runtime::word::DeviceWords`]
//! handle of the evaluation's resident dictionary.
#![recursion_limit = "4096"]
#![allow(non_snake_case, unused_variables)]

pub mod engine {
    macro_rules! build_engine {
        ($($stratify:tt)*) => {
            datalog_ddisasm_full::ddisasm_full_engine!(evaluate, ::gpu_relational_runtime::word::DeviceWords, pipeline {
                $($stratify)*
                seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
                round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
                // GPU-WorkSharing: no version keeps an expansion pool. On cvc5,
                // coqidetop and z3 the pool shortens three of about 267 versions by
                // 1.5-4.5 ms each and lengthens the rest (design-notes/explore/cutset, F4, F5).
                print = ::cq_gpu_datalog::print_rounds(work_sharing());
            });
        };
    }

    #[cfg(feature = "shared-filters")]
    include!(concat!(env!("OUT_DIR"), "/plan.rs"));
    #[cfg(all(feature = "shared-filters-force", not(feature = "shared-filters")))]
    build_engine!(stratify = ::cq_datalog::passes::stratify(shared_filters(force)););
    #[cfg(not(any(feature = "shared-filters", feature = "shared-filters-force")))]
    build_engine!();
}
