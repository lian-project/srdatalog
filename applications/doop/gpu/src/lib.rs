#![recursion_limit = "2048"]

#[cfg(feature = "manual-joins")]
pub mod manual;

#[cfg(feature = "capture-joins")]
mod capture;

/// The dataset's process-global dictionary is the only symbol representation.
/// Device kernels receive its integer codes and never resolve strings.
pub struct DoopSymbols;

impl gpu_relational_runtime::SymbolCodec<doop_shared::IStr> for DoopSymbols {
    fn code(value: &doop_shared::IStr) -> u32 {
        value.code()
    }

    // DECODE P: datalog output printer invokes DoopSymbols only for final host answer symbols.
    fn decode(code: u32) -> doop_shared::IStr {
        // DECODE P: process-global symbol code inversion restores the final DOOP host answer handle.
        doop_shared::IStr::from_code(code)
    }
}

/// The engine with its round printer: `print_rounds`, or with hand-written
/// rule holes under the `manual-joins` feature.
macro_rules! engine {
    // D1 rule A (DL-KeyFactorization) only for the generated default program: it
    // factors VPT_LoadArray@3 (#129), −17…−45% fixpoint; with manual-joins that
    // hole is the hand kernel and factoring the rest costs +1.8…+2.4%
    // (R10Factor.md, r10/factor2@2254d756 vs stack 2).
    () => { engine!(@emit [factorize_deltas;] [] []); };
    ($kind:ident ($($label:literal => $path:path $([$($read:literal),* $(,)?])?),+ $(,)?)) => {
        engine!(@emit [] [, legacy($($label),+)] [, $kind($($label => $path $([$($read),*])?),+)]);
    };
    (@emit [$($factor:tt)*] [$($legacy:tt)*] [$($hooks:tt)*]) => {
        doop_shared::doop_engine!(run, pipeline {
            seminaive = ::cq_datalog::passes::seminaive(
                driver(delta_first);
                $($factor)*
                plan(VPT_Cast, delta(reachable), order(reachable, assigncast, varpointsto, heapallocation_type, supertypeof));
                plan(VPT_Cast, delta(varpointsto), order(varpointsto, assigncast, reachable, heapallocation_type, supertypeof));
                plan(AIPT_Store, delta(varpointsto@2), order(varpointsto@2, storearrayindex, reachable, heapallocation_type@5, componenttype, varpointsto@3, heapallocation_type@4, supertypeof));
                plan(AIPT_Store, delta(varpointsto@3), order(varpointsto@3, storearrayindex, reachable, heapallocation_type@4, varpointsto@2, heapallocation_type@5, componenttype, supertypeof));
                plan(VPT_LoadArray, delta(varpointsto), order(reachable, loadarrayindex, varpointsto, var_type, heapallocation_type, componenttype, arrayindexpointsto, supertypeof));
                plan(VPT_AssignLocal, delta(varpointsto), order(reachable, assignlocal, varpointsto));
                plan(VPT_LoadField, delta(instancefieldpointsto), order(loadinstancefield, reachable, varpointsto, instancefieldpointsto));
                plan(IFPT_Store, delta(varpointsto@3), order(storeinstancefield, reachable, varpointsto@3, varpointsto@2));
                plan(SFPT_Store, delta(varpointsto), order(storestaticfield, reachable, varpointsto));
                plan(Reachable_SpecialCall, delta(varpointsto), order(specialmethodinvocation_base, varpointsto, instruction_method, reachable, methodinvocation_method, thisvar));
                plan(CallGraphEdge_SpecialCall, delta(varpointsto), order(specialmethodinvocation_base, varpointsto, instruction_method, reachable, methodinvocation_method, thisvar));
                plan(VPT_SpecialCall, delta(varpointsto), order(specialmethodinvocation_base, varpointsto, instruction_method, reachable, methodinvocation_method, thisvar));
            );
            storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage(symbols(IStr => [0] crate::DoopSymbols))];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                sequence = ::mini_linq::passes::sequence;
                // Grouped heads reuse a phase hint; other holes keep their own growth slack.
                // Root tiles are sized at launch to fill the device (GPU-DynamicRootTiles).
                // With relational heads (c1b75718) dynamic root tiling measured 0.953x [0.923, 0.960]
                // of the time without dynamic root tiling on Cassandra (P6b).
                decompose = [
                    ::cq_gpu_sequence::decompose(codecs [
                        CodecToken {
                            codec_id: Some(0),
                            codec: Some(crate::DoopSymbols),
                            ordered: true,
                            levels: [[host], [host, device], [host, device, block], [host, device, block, lane]],
                        }
                    ]),
                    ::cq_gpu_sequence::output(reserve_previous),
                    ::cq_gpu_sequence::roots(spread),
                ];
                stage = ::cq_gpu_sequence::stage;
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor $($legacy)*)];
            // VPT_LoadField@3 (#132) leaves the polled expansion pool for
            // bulk-synchronous resume passes (R10WideTail). Only #128 and
            // #132 offer work in pass 1, so they run three passes; no rule
            // offers in pass 2 and an empty pass costs ~2.7 us per launch,
            // so the rest run two (R10Shape-data/trace, `cq_frontier`).
            // GPU-BalanceLevels + GPU-BalanceOutput: authored until the planner
            // decides which levels carry a split kernel (planner-redo DESIGN
            // §3.3); every other version keeps the fsplit schedule.
            // GPU-WorkSharing: the versions whose expansion pool pays for
            // itself, authored until degree evidence decides. On kotlin, soot,
            // scala and jython each runs longer with no pool (IFPT_Store@3
            // 18 -> 219 ms of kernel time on kotlin); every other generated
            // version runs shorter or the same without one
            // (design-notes/explore/cutset, F4 and F6).
            print = ::cq_gpu_datalog::print_rounds(
                resume_passes("VPT_Cast@0", "VPT_Cast@4", "AIPT_Store@2", "AIPT_Store@3",
                         "VPT_LoadArray@2" => 3, "VPT_LoadField@2", "VPT_LoadField@3" => 3),
                balance_expansions("VPT_AssignLocal@2", "VPT_LoadField@3"),
                work_sharing("IFPT_Store@2", "IFPT_Store@3", "VPT_Assign@0", "VPT_Assign@1", "VPT_LoadArray@3") $($hooks)*
            );
        });
    };
}

#[cfg(not(any(feature = "manual-joins", feature = "capture-joins")))]
engine!();

// The printer binds the hand-written hole's inputs by these descriptions, in
// this order (its parameter order; `manual::READS`), not by layout numbering.
#[cfg(all(feature = "manual-joins", not(feature = "capture-joins")))]
engine!(manual(
    "VPT_LoadArray@3" => crate::manual::vpt_load_array_delta_index[
        "delta arrayindexpointsto", "heapallocation_type[0, 1]", "supertypeof[0, 1]", "reachable[0]",
        "componenttype[0, 1]", "var_type[0, 1]", "varpointsto[0, 1]", "loadarrayindex[0, 1, 2]"
    ]
));

// The offline oracle always comes from a generated kernel, even if both
// features are enabled.
#[cfg(feature = "capture-joins")]
engine!(observe(
    "VPT_LoadArray@3" => crate::capture::observe,
    "VPT_SpecialCall@3" => crate::capture::observe,
    "VPT_LoadField@3" => crate::capture::observe,
    "varpointsto@3" => crate::capture::observe,
    "VPT_Cast@4" => crate::capture::observe,
    "VPT_Cast@0" => crate::capture::observe,
    "Reachable_SpecialCall@3" => crate::capture::observe,
    "reachable@3" => crate::capture::observe,
    "CallGraphEdge_SpecialCall@3" => crate::capture::observe,
    "callgraphedge@3" => crate::capture::observe,
    "varpointsto@0" => crate::capture::observe,
    "VPT_Assign@0" => crate::capture::observe,
    "VPT_Assign@1" => crate::capture::observe,
    "VPT_AssignLocal@0" => crate::capture::observe,
    "VPT_LoadField@0" => crate::capture::observe,
    "VPT_SpecialCall@0" => crate::capture::observe,
));
