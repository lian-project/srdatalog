//! Whole-program GPU Datalog through the ordinary checked Datalog pipeline.
//!
//! Configure `storage_rewrites = [::cq_gpu_datalog::device_storage]`, then
//! `cq = pipeline { structures = [::cq_gpu_datalog::bind_inputs,
//! ::cq_gpu_sequence::bind_runs]; decompose = [::cq_gpu_sequence::decompose];
//! stage = ::cq_gpu_sequence::stage;
//! grade = ::cq_gpu_sequence::machine_grade;
//! print = ::cq_gpu_sequence::translate_arena; };`, register
//! `terminals = [::cq_gpu_sequence::translate_arena => batch]`, and select
//! `round = [::cq_gpu_datalog::bind_round(binding = 4)]` and
//! `print = ::cq_gpu_datalog::print_rounds`. The zero-based binding ordinal
//! identifies the first Structures rewrite in this queue (add one for each
//! preceding surface/physical rewrite). Checked construction records the input
//! bindings and arena ABI. Printing attaches the originating rule to the terminal.
//! `bind_round(binding = 4, head_cursor)` certifies that the registered batch
//! terminal accepts the grouped output ABI. Only a replay-safe head whose
//! launches share one publication epoch receives `head; &mut *__cq_gpu_arena`
//! and returns `Option<CandidateBatch>` (`None` means appended). Other holes
//! keep the original batch ABI, as do all holes in expansion-counter builds.
//! `bind_round(binding = 4, head_cursor, legacy("Load@3"))` requests the
//! original batch ABI for that version's head and phase. It is not an
//! execution mode and cannot bypass the rule checks. `observe(...)` printer
//! hooks are rejected: a host callback cannot observe an in-progress rule.
//! `device_storage(symbols(T => Codec), ratio(4), ratios(Edge => 2, Reach => 8))`
//! sets optional codecs and geometric run-maintenance ratios (at least two).
//! Unlisted relations use `ratio`, defaulting to four. Subtree views share
//! their base's runs; only independently maintained relations can be named.
//! `first_launch(count)` turns off the room a writer gets from the sizes of its
//! inputs before it has a count of its own; the default is `first_launch(inputs)`.
//!
//! Closed inputs and codec values for rule expressions are prepared before SCC
//! entry. At expansion, GPU Datalog checks authored expressions and the selected
//! Sequence placement, including seed holes. A rule that would evaluate rows
//! through a host adapter is a compile error; there is no fallback mode.
//!
//! This contract does not yet make the whole executor resident. Writer lanes can
//! use multiple streams; engine-owned bit-vector closure operators and round
//! control can still transfer data or synchronize before the final download.
//! Supported columns are i8/i16/i32/i64/u8/u16/u32 with at most 128 packed bits
//! per row. Round observer callbacks, recorded phase timing, host execution
//! certificates and unit-valued existential negation keys are rejected explicitly.
pub use cq_gpu_datalog_core::{bindings, print, storage};
pub use cq_gpu_datalog_macros::{bind_inputs, bind_round, device_storage, print_rounds};
