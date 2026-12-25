# SRDatalog GPU backend

The [Datalog printer](datalog/src/print.rs) emits checked rounds of GPU
Sequence work. [`gpu-datalog-runtime`](datalog-runtime/src/lib.rs) adds
[per-key closure](datalog-runtime/src/bitvector_closure.rs) and
[union projection](datalog-runtime/src/union_project.rs). The generated code
also uses MiniLinq's [`gpu-relational-runtime`](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/relational-runtime/src/lib.rs)
for radix layouts, candidate batches, word dictionaries and the device pool.
These are two direct dependencies, not interchangeable crate names. See the
[DOOP manifest](../../applications/doop/gpu/Cargo.toml) for a complete example.
Cargo fetches the MiniLinq revision pinned by this workspace; no sibling
MiniLinq checkout is required.

## Build and run

The [GPU manifest](Cargo.toml) pins [cuda-oxide](https://github.com/Lian-Project/cuda-oxide)
and [RCCL](https://github.com/Lian-Project/rccl) by commit and lists the local
patches. Use the exact cuda-oxide revision from that manifest. Set the
`backend` path in [the wrapper configuration](.cargo/cuda-oxide.toml) to your
built `librustc_codegen_cuda.so`.
See [MiniLinq's CUDA setup](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/README.md#build-and-run) for the compiler
and CUDA toolkit requirements. Run from `backends/gpu` with that environment
active. Replace `sm_89` with the architecture of the target GPU.

```sh
cargo oxide test --arch sm_89 -- --release -p gpu-datalog-runtime --test union_project --test first_launch
cargo oxide test --arch sm_89 -- --release -p cq-gpu-datalog --test propagation
```

The [propagation fixture](datalog/facade/tests/propagation.rs) exercises the
round printer. The [union projection fixture](datalog-runtime/tests/union_project.rs)
compares the output against exact signed tuple sets. The
[first-launch fixture](datalog-runtime/tests/first_launch.rs) checks the room a
writer gets before it has a count, and shows why a partial attempt must never be
admitted. Run GPU tests serially.

[Pipeline](#whole-program-gpu-datalog) · [Counters](#lookupexpand-child-counters) ·
[ddisasm](#ddisasm-dataflow-benchmark) · [DOOP](#doop-points-to-benchmark) ·
[Prepared field-flow inputs](#srdatalog-field-flow-doop-on-prepared-integer-inputs)

Measurements below describe the named historical revisions, not the current
checkout. Links to archived harnesses and results refer to the
[pre-split tree](https://github.com/Lian-Project/mini-linq/tree/1ad380f70e). Commands are reproduction
instructions, not evidence that a build passed.

### Whole-program GPU Datalog

`cq-gpu-datalog` runs a Datalog program on the device through the ordinary
Datalog pipeline (`CK-DL-DeviceStorage`, `P-DL-Gpu`):

```rust
pipeline {
    seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
    storage_rewrites = [::cq_gpu_datalog::device_storage];
    cq = pipeline {
        physical = [::cq_gpu_sequence::capture_constants];
        structures = [
            ::cq_gpu_datalog::bind_inputs,
            ::cq_gpu_sequence::bind_runs,
            ::cq_gpu_sequence::select_catalog,
        ];
        stage = ::cq_gpu_sequence::stage;
        sequence = ::mini_linq::passes::sequence;
        decompose = [
            ::cq_gpu_sequence::decompose,
            ::cq_gpu_sequence::output(reserve_previous),
            ::cq_gpu_sequence::roots(spread),
        ];
        grade = ::cq_gpu_sequence::machine_grade;
        print = ::cq_gpu_sequence::translate_arena;
    };
    terminals = [::cq_gpu_sequence::translate_arena => batch];
    round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
    print = ::cq_gpu_datalog::print_rounds;
}
```

This configuration follows [`../../applications/doop/srd-gpu/src/lib.rs`](../../applications/doop/srd-gpu/src/lib.rs);
[`../../applications/doop/gpu/src/lib.rs`](../../applications/doop/gpu/src/lib.rs) additionally declares its symbol codec.
`reserve_previous` and `roots(spread)` are explicit benchmark choices, not
implicit defaults. Waves run in order on one stream: the former
`lanes(streams = K)` rewrite (CPU worker threads, one buffer per hole per lane)
was removed on 2026-11-19 as a departure from the recorded round design.
With dynamic root tiles (`roots(spread)`, GPU-DynamicRootTiles), a single-chain dispatch also shares its expansions
(GPU-WorkSharing, `cq_gpu_sequence_runtime::share`): once some block waits
with nothing to steal, a block whose expansion has more than 32 batches left (256
children each) publishes the expansion's block state to a pool slot, and idle
blocks copy it and claim half of what is left. The kernel holds one copy of
the chain: a block resuming a published range passes through the enclosing
levels once with dead lanes until it reaches that site, so there is no
duplicated code and no device call. These kernels declare
`#[launch_bounds(256, 3)]`: the share paths otherwise about double the
registers ptxas picks and halve the resident blocks. Before this, only the
first expansion was shared (GPU-RootShare), so a small first expansion with a
large later one ran on one block while the rest of the GPU waited.

For guarded linear propagation `R(k,x) :- R(k,y), E(y,x), !Stop(k,x)`
over input edges, `print_rounds` can switch from sparse rounds to a per-key
closure without a program annotation. The cost planner records this as
`adaptive` on the step variant and replays `recursion(adaptive, 1, 3)` for
the selected variant indices. A factor, split or resume-pass schedule keeps
its own rounds. Graph ranges with no crossing edges can reuse bitmap bits
for keys local to different ranges. Unsupported packing, shallow propagation
and over-budget matrices fall back to rounds.

For controlled comparisons, `recursion(rounds)` (`sweep: false` in planner
tuning) keeps rounds; `recursion(bitvector_closure)` (`sweep: true`) requests immediate
whole-graph closure where legal. In a binary with closure candidates,
`GPU_DATALOG_SWEEP=0` forces rounds, `1` forces immediate whole-graph bit-vector closure,
and `partition` requests immediate partitioned bit-vector closure. Leave it unset to
measure the compiled policy. Keep the expansion sharing settings identical.

For linear propagation with tests at the **departing** point, the adaptive
driver can also walk several edges from newly admitted rows before publishing
them. It needs an existing full index starting with the edge source. It checks
the projected guards at each hop, stops at duplicate work and publishes every
intermediate. Ordinary delta rules still cover branches, later edges and new
seeds. Observed rounds and explicit ordinary schedules keep their original
execution. The hop budget adapts to frontier width and previous gains. Set
`GPU_DATALOG_WALK=0` to compare against ordinary propagation without disabling
other closure strategies. `GPU_DATALOG_TRACE_ROUNDS=1` reports the attempted
budget, input rows and additional admissions under `gpu_datalog_walk`.

For affine recursion, a narrow frontier can instead expose a second join
dimension: distance from each fresh row. A warp probes up to 32 successive
positions against current indexes in parallel. Only the consecutive prefix
with a witness at **every** position is admitted. A missing witness stops
speculation, not ordinary rule evaluation. This requires an invariant stride,
unchanged keys, and no dependence on the preceding row's other outputs.
Set `GPU_DATALOG_PREFIX=0` to disable just this strategy; `GPU_DATALOG_WALK=0`
disables both. `GPU_DATALOG_TRACE_ROUNDS=1` reports `gpu_datalog_prefix`
with the attempted distance, seeds and actual extra admissions.
+
+For a recursive step through two indexed relations, wrap the evaluation in
+`gpu_datalog_runtime::expansion::with_joined_walks(|| evaluate())` to try
+bounded chains of witnessed joins. This is opt-in and thread-local. Each
+step uses the preceding result; ordinary evaluation still covers other
+witnesses. `GPU_DATALOG_PREFIX=0` also disables these joined walks.

`print_rounds(counts)` returns one `usize` per declared output, in declaration
order (a scalar for one output, a tuple for several). It waits for final writes
but does not download answer rows. Use it to compare cardinalities, not to
establish tuple equality. With `GPU_DATALOG_PHASES=1`, compare `fixpoint`
between plans; `output` no longer includes answer transfer and decoding.

`print_rounds(resume_passes("rule@delta", ...))` selects bounded, two-launch
expansion for those generated rule versions (`GPU-ResumePasses`), instead
of asking idle blocks to poll for work. The first launch saves unfinished
ranges and their live parent values in at most 256 slots; when full, the
producer finishes inline. The second launch partitions the saved batches
by remaining length and appends to the same output cursor. Both launches
must finish before publication; an output-capacity shortfall still uses the
ordinary replay protocol. Unknown labels or an ineligible terminal are
errors. This balances batch count, not the cost of further joins within a
batch: DOOP selects six measured
versions explicitly in [`../../applications/doop/gpu/src/lib.rs`](../../applications/doop/gpu/src/lib.rs).

A dynamically tiled single-chain dispatch whose first step expands a radix or run lookup
keyed by root columns first runs a generated compaction kernel (GPU-CompactRoots):
it decodes only the key columns of each root row, tests membership in that
provider, and appends matching positions with one atomic per warp. The
dispatch then reads its root through that list, with its domain and dynamic root
tile taken from the device count, so no barrier-heavy expansion scans run for
rows that expand to nothing. Most DOOP rule versions driven by a large delta
are of this kind (nearly all delta rows miss). Measurements and the lab
kernels behind it are in [`../../experiments/join-lab/DESIGN.md`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/experiments/join-lab/DESIGN.md).

At a set-admitted rule
`H(g,m) :- D(g,y), R(y,m)` the [Round binding pass](datalog/src/union_project.rs)
records `UnionProject` with the actual versioned layout names, driver witness
column and output order. The variables must be distinct; guards, additional
reads, computed outputs and multiplicity-sensitive terminals do not qualify.
The [runtime](datalog-runtime/src/union_project.rs) samples at most 1,024
driver edges and uses grouped union when estimated bag cardinality reaches
`2,000,000 + 4 * driver_rows`. Below that capacity a grouped head can first
try ordinary append when the single writer's upper bound fits `u32`
and the driver fits the pilot's 8 MiB speculative edge budget. Larger
drivers sample first unless a proven bound already rules out grouped union.
If the group runs short or overflows, it discards the trial and repeats
selection with the pilot enabled. The union ORs every matching run's exact word
fragments. Large invocations can compare and intern entire source lists;
other groups are processed in bounded stripes. A single stripe uses a full
scan when counting and publishing its bitmap reads no more bytes than the
estimated uncompressed output. Otherwise the kernels visit marked tiles
and clear them for reuse by the next stripe. Output groups can occupy
either head column, independently of which driver column supplied the witness.
See `gpu_union_plan` under `GPU_DATALOG_TRACE_KERNELS=1` for the selected rules.
Historical measurements of the assignment specialization and crossover are in
[`../../experiments/join-lab/DESIGN.md`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/experiments/join-lab/DESIGN.md).

`bind_round` records `round_shared(leader, depth)` when multiple pure rule
versions in the same publication epoch share a versioned, alpha-equivalent
positive join prefix (DL-SharedJoinPrefix). The checker resolves the actual scan/layout hosts, column
permutations, codecs, changing occurrence, projections, and remaining suffix
of each branch. The GPU printer materializes live `u32` columns once per
witness, without deduplication; branches keep their original head arenas and
admission. For the eight-atom virtual-dispatch prefix this stores `(heap,
invocation, target)` per `methodlookup` witness. Only the VPT branch expands
`thisvar`, including zero or multiple matches. No source hook is required.
At the final set projection only, a direct branch can skip a previously
emitted packed key. Collisions evict rather than suppress different keys;
zero always emits. A short attempt cannot populate the cache. Expansion
counters use the original unshared enumerations.

`doop-gpu` authors 12 rule-version orders (`plan(...)` in
[`../../applications/doop/gpu/src/lib.rs`](../../applications/doop/gpu/src/lib.rs); evidence in
`/data/design-notes/join-lab/plan-advice.md`): e.g. the cast rule probes
`heapallocation_type` by the bound heap before expanding `supertypeof` (95.65%
fewer children), and jython's field load starts from the static load
relation (2.49 s -> 0.28 s). The same schedule sets
`ratios(varpointsto => 2)` for every input to merge its sorted runs earlier.
The cost planner keeps the written orders: its
static evidence has no recursive row or round facts.

Admission maintenance: subtraction tests a capped (2 GiB) exact membership
cache of committed two-field keys before falling back to run searches;
single-range candidate batches are sorted from a shared view instead of being
copied first (132.7 GB less on jython); a hole's capacity hint adds half its
last count (at most 256 MiB) so growing holes stop rerunning; the final
stratum no longer trims the pool.

Generated kernels: a membership test whose bound keys are the complete
physical key searches each run once for the exact word instead of two
interval bounds (GPU-RadixExactMember; scala -118 ms, prepared SRD scala
-492 ms), and a shared dispatch keeps only its root count plus 32 helper
blocks, so tiny selected domains no longer have hundreds of blocks polling the
steal queue (95% of sampled warp time on a two-row launch).

The GPU Structures stage validates target support without inheriting the CPU
batching policy. GPU batches are selected by Sequence decomposition; explicit
unsupported Structures witnesses, stages and join filters are rejected rather
than silently discarded.

`bind_round` records complete input-layout and arena argument packets before
printing. Its zero-based invocation ordinal names the binding rewrite after
plan, index demands, lower, capture constants, and select in this queue.
Update that ordinal when inserting preceding phases; aliases do not change
ownership. `head_cursor` opts the batch terminal into a grouped arena argument
for heads whose producers may replay on unchanged inputs. With
`head_cursor, legacy("rule@delta", ...)`, the named versions and their
head/phase peers remain on per-hole reservations. Without `head_cursor`, all
terminals receive the ordinary arena argument. The printer rejects missing
owners and altered binding records.
`device_storage(ratio(8))` overrides the geometric maintenance ratio; omission
records four. The ratio is printed in Storage and passed to every run state.
A writer that has not run yet has no count to size its output by. Storage
records `first_launch { inputs }`: its room is estimated from the sizes of its
inputs. `device_storage(first_launch(count))` records `count` instead. Then
nothing is reserved, and a writer that finds no idle room in its arena counts
its output and runs again. Results are the same.
`GPU_DATALOG_TRACE_KERNELS=1` prints each estimate and the room it got as
`gpu_datalog_first_launch` (a view reserves in every round it changes). This
trace also makes private writers read back at once.

Device Storage records every provider, initializer, layout state, candidate
container, arena and scratch policy; the printer composes only those records.
Inputs upload once and are admitted into the canonical layout; each round
issues the recorded waves in order and, after each member's recorded
publication wave, computes fresh = unique candidates minus the committed
canonical layout, appends it to every full layout, builds NEW from it and
moves NEW to the delta; outputs read the canonical layout once. All programs on one thread share
`gpu_relational_runtime::thread_pool()` (device 0), so the runtime's thread-local
caches never pin a finished program's pool.
Admission normally sorts one portion at a time, reading contiguous input
directly and permuting it if required. For wide words (>64 bits), a set
remembers the previous nonempty bag's candidate and distinct counts **before**
subtracting committed keys. Bags below 262,144 rows always sort. At 8× or
greater previous duplication and at most 2,097,152 previous distinct rows,
admission can hash the whole bag first. Its distinct capacity is the next
power of two covering twice the previous distinct count, limited before
rounding to one quarter of the current rows and at most 2,097,152. A cold bag
or a ≥16× jump in candidates can try that maximum at ≥67,108,864 rows.
Bags exceeding 32-bit row indices always sort; `GPU_DATALOG_HASH_ADMIT=0`
disables hash admission.

Each 64-bit table slot holds a fingerprint and a one-based index into the
immutable bag; only **full packed-key equality** identifies a duplicate.
The table has two slots per distinct output position. If either output
capacity or the 128-probe budget is exhausted, no partial result survives:
admission sorts the retained batches instead. On success only the distinct
rows are permuted and sorted, then committed keys are subtracted as usual.
Candidate batches are released after admission.

The layout comparison on RTX 6000 Ada used three-lane keys and
`next_power_of_two(2 * distinct)` slots. Median of three interleaved CUDA
event samples after warmup, including clear, insert/count and extraction,
excluding the subsequent sort (milliseconds):

| Candidates / distinct | Order | Index + fingerprint | Inline key |
|---|---|---:|---:|
| 300M / 1.4M | clustered | 9.24 | 9.33 |
| 300M / 1.4M | scattered | 31.95 | 26.93 |
| 25M / 21M | clustered | 12.92 | 14.35 |
| 25M / 21M | scattered | 13.43 | 14.28 |

Inline won the scattered, high-duplication case, but used 32 rather than
8 bytes per slot. The index layout needs neither a busy state nor a
second key publication: readers can inspect the immutable representative
immediately after the slot CAS.

Under GPU-CallerOwned, eligible rules writing the same head share one buffer,
a cursor and a sticky failure flag. Heads publishing together validate in
one readback. A short head replays before any of those publications. For a
retry and for the next hint in that phase, reserve 1.5 times the observed
count (round up), with at most 64 MiB of extra rows. On a retry only, a
multi-writer recursive head starts from at least 1 MiB before headroom.
A discarded speculative count does not size the retry. Headroom alone never
pushes a reusable slot over the 1 GiB retention limit. Each attempt can use
the entire slot it leases; only the validated prefix is published.
`GPU_DATALOG_TRACE_ROUNDS=1` reports `head_replays` (heads retried, not
kernel launches) alongside `readbacks`. Ungrouped terminals keep hole-local hints.
Completed strata release cached Sequence scratch. Only non-final strata
consider returning wholly unused pool chunks to the driver under
`release_at_stratum_boundary`. Layout states and views retain their published
owners; trimming never invalidates live device views.

Memory comes from two tiers (`gpu_device_columns::TieredMemoryResource`):
blocks under 64 MiB are suballocated from the pool, larger ones are single
stream-ordered driver allocations (`cuMemAllocAsync`), the allocator the
runtime's sort scratch already uses. Full layouts of one relation with the
same column order share one device state (DL-DeviceSharedOrder), and the DOOP
engines select each membership-only canonical layout's order among the orders
already read (`cq_datalog_canonical::canonical(ordered)`, DL-CanonicalOrder),
so a relation stores one sorted run set per distinct order its joins use.

Host-control (per-round fixed cost). The vendored `rccl-memory` pool
(`vendor/rccl-memory`, 317e8bf + event deferral) records no per-free event while
only the default stream allocates; the first peer-stream use publishes one fence.
Switches still default off, read once per process:

* `GPU_DATALOG_ARENA_GIB=<n>`: one fixed `n`-GiB pooled arena serves requests of
  ≥64 MiB; misses and fragmentation spill to the driver tier. 16 on the 48 GB Ada.
  Off by default: the reservation is held for the whole process, so a workload
  whose largest allocations exceed the remaining memory would run out.
* `GPU_DATALOG_BATCH_ZEROS=1`: zeroed buffers of ≤256 B are slots of a 64 KiB slab
  zeroed by one memset (one memset per 256 control records, no per-record alloc).

Symbol columns are declared with
`device_storage(symbols(IStr => MyCodec))`, where
`MyCodec: gpu_relational_runtime::SymbolCodec<IStr>` supplies a process-fixed,
injective `code(&IStr) -> u32` mapping and its `decode(u32) -> IStr` inverse.
Use the same type spelling as the relation declaration; the compiler does not
resolve Rust aliases. Upload/download performs the conversion on the host.
The declared codec map is a printable Storage field, independent of opaque
provider types; `RadixDirectoryRun<W, u64, ()>` has no logical-schema metadata.
Closed guard, binding and selection expressions are host captures, evaluated
once per invocation on demand for a nonempty dispatch input. Invocation-local
`OnceCell` values retain captures across retries and dispatches; symbols use
the column's codec, and kernels receive only integer parameters.
Query-level answer gates are recorded separately and short-circuit before later
captures, inputs or GPU work; false gates publish empty rows or arena batches.
Host upload subplans reuse once-bound inputs and captures. Closed relational
constraints with no row operands capture one host Boolean result. Grouped output
with a query answer gate is currently rejected before printing.
`capture_constants` is a checked Physical rewrite before provider selection:
literal atom arguments become fresh columns, equality guards, then a projection
that removes those columns. `bind_runs` never changes the Physical program.

Set `GPU_DATALOG_TRACE_ROUNDS=1` to print metadata/count readbacks for each
stratum seed and fixpoint round. This includes candidate dispatch attempts,
admission counts and layout canonicalization counts, not final row downloads.
`GPU_DATALOG_TRACE_MEMORY=1` additionally records pool current/peak allocation,
reserved/cached bytes, per-relation accepted/layout/arena ownership footprints,
and each hole's candidate rows and retry capacities. Layout footprints include
shared backing allocations and must not be summed as physical pool usage.
Radix controls, merge partitions, selection counts and native runtime scratch
allocate through the same RCCL pool and are included in its counters.
Enable the `gpu-relational-runtime/radix-counters` Cargo feature to emit separate
setup/fixpoint counters for canonical, layout and occurrence sorts, merges,
grouping readbacks, descriptors and offset materialization. With the feature
disabled, recording, resetting and tracing are no-op stubs, with no runtime
enable check. Radix `passes` counts planned 8-bit digit equivalents (small
tile kernels may fuse them); `bytes` models radix input/output traffic, not
measured DRAM bandwidth, and excludes gather/compaction/histogram/copies.
Run counters/profilers separately from timing.

Device Storage records each complete-codec active-bit expression, the
`native_keys_or_lanes` sort form, implicit-unit set offsets, and certified
admitted-row permutations. Canonical sorted/unique input is adopted; each
other admitted order is sorted once and shared by full/delta views.
Widths come from declared scalar/codec metadata, never observed row maxima.
The ordinary occurrence API keeps materialized group offsets; a full-key
`new_set(pool, params, active_bits)` publication carries an explicit set witness.

Slice E's 2026-11-02 matched five-pair measurements versus `1b1540bc`,
same-source linker-shuffle controls, radix-work counters and exact exports are
recorded in [`../../benchmarks/gpu/compare/p4-gpu-e.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/p4-gpu-e.results.json).
The combined change is retained at fixpoint ratios 0.96599/0.95177/0.96163
for xalan/batik/Cassandra; sort counts stay unchanged while active radix
passes shrink and unit-offset materialization disappears. All 104 TPC-H
advised/automatic SF1/SF10 cases are exact. Its separate advised H05 SF10
performance ceiling already fails on pristine baseline (951.291 ms versus
current 952.262 ms); those executable nonzero exits remain recorded.

For kernel attribution, build with `CQ_GPU_SEQUENCE_DUMP=/existing/directory`.
The Sequence printer writes each checked program under its exact kernel module
name (`*.sequence`), including its providers, scan, expansions, grades and output
protocol. Run with `GPU_DATALOG_TRACE_KERNELS=1` to record layout descriptor
identities and run lengths, input rows/run counts, every dispatch attempt's
capacity and candidate count, and per-relation admission counts. Combine this
with `GPU_DATALOG_TRACE_MEMORY=1` to associate invocations with Round hole IDs.
These diagnostics neither download candidate rows nor change plans; diagnostic
printing is excluded from performance measurements. Admission is shared by all
holes for a head, so admitted rows are attributed to that head/round, not
arbitrarily to an individual hole.

```sh
cargo oxide test --arch sm_89 -- --release -p cq-gpu-datalog --test oracle
GPU_DATALOG_PROBE_NODES=2048 GPU_DATALOG_PROBE_CASES=tc_left,tc_right,same_generation \
  cargo oxide test --arch sm_89 -- --release -p cq-gpu-datalog --test oracle timing -- --ignored --nocapture
```

### Radix-backed Datalog runtime

`gpu-relational-runtime` provides `Packing`/`Column` encodings and ordinary
`RadixDirectoryRun<W, u64, ()>` full-key sets on the resident-column `Pool`.
Every Datalog layout publishes a typed
`RadixLayout<(all physical row columns), (), W, u64, ()>` view, including
EDB, canonical, secondary, delta and frozen negative layouts. The recorded
`radix_relation` provider uses `NativeAbi::RadixRelation`; the logical
key/payload split is a prefix boundary, not a split into radix item columns.
[`datalog/src/storage.rs`](datalog/src/storage.rs) records and independently
checks the contract; [MiniLinq's radix-directory run](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/relational-runtime/src/radix_directory_run.rs)
and [layout](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/relational-runtime/src/layout.rs) modules implement it.
The narrowest word is u64, u128, or `[u64; L]` for larger schemas.
Array lanes are most-significant first; native u128 keeps
its native in-memory lane order. Integer columns use their full declared width;
signed columns flip the sign bit, and the first tuple column occupies the most
significant packed bits. `prefix_range` returns inclusive bounds, including the
maximum word without overflow.

Canonical `fresh` sorts, deduplicates and subtracts all accepted complete keys
on-device without changing state, returning an immutable `SortedBatch`.
Separate `append_sorted` publication requires a sorted, unique batch disjoint
from accepted keys. All secondary layouts derive from that same admitted
batch: bijective column permutation preserves uniqueness and cardinality,
but sorting must restore the new order. Negative projections independently
deduplicate, since projection need not be injective. Recorded delta moves
are unchanged. Maintained views use `republish(&state)`; initial construction
uses `from_sorted(pool, packing, params, batch)`, and delta replacement uses
`with_sorted(batch, params)` to retain kernels and field descriptors.
Final output uses `publish_rows` ([publication code](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/relational-runtime/src/publish.rs)): rows in
key order, decoded on all host threads straight into the result, the longest
run streamed through pinned staging; `to_rows` remains for diagnostics and
the Sequence host fallback. Full-key views require the state/snapshot's
construction-only set witness, established by `new_set` and preserved by set
append/replacement. Occurrence publication into that state is rejected;
unit item columns alone are not a uniqueness certificate.

Each `DeviceState` records `offset: u64`, `offset_layout: implicit_unit`,
`item_sources: none`, `construction: full_key_set`, complete-codec `active_bits`,
`sort: native_keys_or_lanes`, certified `admitted_order`, `read: key_prefix`,
ratio, `radix_bits`, merge-tile rows, block threads and permutation threads.
`radix_bits` defaults to zero (no directory) but legal
configured values are accepted. `RadixDirectoryRunParams` consumes explicit settings:
ratio is at least two, merge tiles contain at least one row, and compiled
run/permutation kernels require 256 threads. Unsupported geometry is rejected
rather than adjusted. The checker validates token/ABI, complete ordered
schemas/codecs, state and initializer agreement, legal settings, cardinalities,
canonical/layout references, scratch policy and exact source erasure; it never
replays realization or requires its default choices. Full keys are retained
regardless of directory resolution; unit item columns alone do not establish
set uniqueness. The former public `DeviceRuns`/`DeviceLayout` APIs have no
compatibility aliases.
Work is ordered on the owning pool's stream. GPU Datalog runs every wave on the
program pool's one stream (the legacy default stream).
Packed permutation, wide-word radix gather, admission membership and wide merge
size their grid-stride launches from the loaded kernel's CUDA occupancy,
capped by the work domain; they do not assume a particular device's grid cap.

### Lookup/Expand child counters

Build with `CQ_EXPANSION_COUNTERS=1` to instrument GPU Sequence and CPU pull
expansions. This is a **compile-time** opt-in; build scripts track its presence,
so rebuilding without it restores the uninstrumented generated code. Do not
use a counter build for timings. No Rust expression or Rust type is inspected.

```sh
CQ_EXPANSION_COUNTERS=1 cargo oxide build --arch sm_89 -- --release -p srd-doop-gpu
# Run the usual xalan command, saving stderr as counters.log.
```

GPU counters sum `u64` children at each fused range expansion **before**
downstream closing predicates/lookups. The block leader adds the collective
child count, never one atomic per lane/child. Deferred range publication counts
the same children without materializing them. Only the successful capacity
attempt is reported; overflow attempts are not observations. Static IDs are
the checked Sequence program/module, publication definition, and expansion
ordinal in its emitted chains. Datalog uses the source rule label when present
(otherwise head/hole), plus the checked delta variant and runtime round number;
no new scheduling advice is inferred.

`cq_expansion` stderr records contain `rule`, `variant`, `iteration`, `program`,
`definition`, `stage`, and `children`. `cq_expansion_output` contains the
definition's closing output and `admitted`. For Datalog, `admitted` is the
rule's distinct output absent from the **pre-round** accepted relation, measured
on-device without mutating admission state. Two rules can contribute the same
fresh tuple, so these per-rule counts must not be summed as relation growth.
This diagnostic adds sort/subtraction work; ordinary admission is unchanged.

In counter builds only, `GPU_DATALOG_TRACE_KERNELS=1` also enables existing
arena event timing around each hole and emits `gpu_datalog_hole_timing` records
with rule/variant/iteration/hole, kernel, total GPU, and wall milliseconds.
The previous arena timing mode is restored after each hole. These fenced,
instrumented timings support attribution, not the uninstrumented paired
`GPU_DATALOG_PHASES=1` fixpoint comparisons.

### ddisasm dataflow benchmark

`ddisasm-gpu` instantiates the same 23-rule program as the CPU MiniLinq
runner. The GPU uses a per-evaluation dictionary: it encodes all input identities
and constants by signed i64 order, rejects more than $2^{32}$ distinct values,
and decodes the u32 answers before comparison. No address arithmetic is done.
Run from `backends/gpu`, with the GPU build environment active:

```sh
cargo oxide build --arch sm_89 --materialize-cubin -- --release -p ddisasm-gpu
GPU_DATALOG_PHASES=1 "${CARGO_TARGET_DIR:-target}/release/ddisasm-gpu" \
  "$DATA" --meta "$CONSTANTS_JSON"
```

Default mode compares all 11 output tuple sets (not just cardinalities).
`--meta` is optional when `DATA/str2num.json` is present; use the matching
`<dataset>_consts.json` otherwise. `--gpu-only` skips CPU evaluation and
comparison but still reports output counts. Set `GPU_DATALOG_PROFILE=1` on a
separate GPU-only run for per-hole attribution; use unprofiled runs for timing.

**EDB setup attribution (RTX 6000 Ada, z3).** `GPU_DATALOG_PROFILE=1`
fences the stream at each boundary and charges wall time to the *previous*
boundary. Previously, the next relation's host packing and upload were
charged to the preceding `append`; the reported 4.38 s was not append time.
These are separate profiled runs of the old and typed packers, using the
same boundaries on all 28 EDBs (126,925,665 input rows):

| Setup wall seconds, one profile each | Before | After |
|---|---:|---:|
| State initialization and host input expressions | 0.010 | 0.011 |
| Host row packing | 3.165 | 0.678 |
| Staged H2D upload (allocation, host copy and completed transfer) | 0.590 | 0.628 |
| Canonical admission, including permutation and sort/unique | 0.063 | 0.063 |
| Secondary orders: permutation and known-unique sort | 0.008 | 0.008 |
| Full-layout publication and temporary-buffer teardown | 0.085 | 0.090 |
| **Profiled setup total** | **3.921** | **1.479** |

`ScalarTuple::pack_row` uses the checked storage types in declaration order.
Their widths, sign biases and lane positions are compile-time constants,
including the u32 representation of a symbol codec. It does not build an
`i128` field array or check a dynamic schema for each row. Full-row
sort/unique is unchanged (0.060 s in each profile); duplicate raw
bindings still cannot reach a CQ hole. Packing the host word vector and
transferring it through pinned staging are now the largest setup costs.
CSV parsing and ddisasm's identity encoding are outside this phase.

Unprofiled z3 setup was **3.858 → 1.572 s** in one before/after pair
and **4.166 → 1.435 s** in one reverse-order pair (numbers shown old →
new). All 11 counts matched the reference on every run. These are setup
measurements, not an end-to-end speedup: the separate output phase ranged
from 0.39 to 2.66 s across the four runs. Logs and the locked runner:
`/data/design-notes/ddisasm-port/setup/`.

**Loop-invariant selections (coqidetop address SCC).** `ddisasm-gpu` selects
`seminaive(driver(delta_first); hoist_invariants;)`. The shared
`stratify::invariants` pass moves each filtered frozen atom of a recursive
rule into a helper relation in an earlier stratum, with a checked DL-Source
certificate. A filter is a closed selection constant such as `meta.load`, or a
locally bound frozen negation. Frozen joins stay in the rule, so each helper
holds at most as many rows as its input. In R16 (`DefUsedForAddress` through stack
memory), the `ArchMemoryAccess(meta.load, …, meta.none, …)` and
`(meta.store, …)` selections become persistent device relations. Previously, the
hole re-stored and re-indexed three filtered semijoin providers (`r3/r4/r8`)
in each of coqidetop's 552 address rounds. It now consists only of probes into
the four maintained layouts (`flatten lookup` ×4, no `store` lets). The same
opt-in also factors the register SCC's `RegDefUseUsedInBlock` / `!RegDefUseDefinedInBlock`
filter (rule 8). Native `--gpu-only` fixpoint, 3 runs each, baseline/hoisted
medians: coqidetop **1,337.7 → 765.6 ms**, cvc5 611.3 → 596.8, lean4
447.9 → 421.6, z3 1,158.4 → 1,054.6 ms. coqidetop, cvc5 and lean4 matched all 11
complete CPU output sets. Logs, runners and nsys round ledgers are in
`/data/design-notes/ddisasm-port/hoist/` (coqidetop address SCC: median 105 → 19
kernels per round).

#### Full extraction (`ddisasm-full-gpu`)

`applications/ddisasm-full/src/generated.rs` is the pinned 1,523-line
Soufflé `ddisasm.dl` (156 ordinary clauses, 99 inputs, 37 outputs) as one
`datalog!` program. It began as a mechanical translation and is now
maintained by hand, rules and atom order included. Logical types are interned `u32`
symbols, `u64` unsigned/address, `i64` number, and each `stack_var`
record as two columns; stored columns hold PatchedWindow32 word codes (`cq-word`,
`u32`/`i32`): low 32 bits inside the window, ranked or interned dictionary
codes in two bands next to 2³¹. To the engine these are identity columns;
the rules decode (`words.dec_*`), match computed keys by
`words.lookup_*` (absent words match nothing) and store computed values by
`words.intern_*` through the captured `gpu_relational_runtime::word::DeviceWords`
handle. Byte-reading functors are joins on a host memory
image `mem(ea,width,unsigned,signed)` (`full/mem/<dataset>/mem.facts`),
`range` (DL:697) is an equality-only recursive walk (no `for`), and the
`value_reg` subsumption is dropped (insert-only; Steps minima still match).
Bodies keep positive atoms as one contiguous prefix so
`driver(delta_first)` can lead with each version's delta.
`applications/ddisasm-full/gpu` instantiates it with the pipeline above:

```sh
cargo oxide build --arch sm_89 --materialize-cubin -- --release -p ddisasm-full-gpu
"$CARGO_TARGET_DIR/release/ddisasm-full-gpu" FACTS_DIR MEM_FACTS [--out DIR]
```

For a paired measurement, compare the default build with `--features
shared-filters-force` (ablation only). Repeated constant-filtered recursive
inputs become private sets. Empty sets suppress consumer launches; maintaining
them can also add rounds. Use the complete `gpu_evaluation_ns` interval,
including setup, maintenance and all rounds. Count `gpu_datalog_round` records
in a separate `GPU_DATALOG_TRACE_ROUNDS=1` run. Compare the decoded answer
sets, not counts, and hash a canonical serialization of the sorted sets.

`--features shared-filters` selects offline measured advice, never force
(even if both features are present). Set `CQ_FILTER_COMPILER_HASH` to the
compiler/toolchain and target machine identity and `CQ_FILTER_TRAINING` to
a comma-separated **training only** manifest of distinct dataset digests.
Use `sha256:` plus 64 lowercase hex digits for every digest. Build once without
`CQ_FILTER_PROFILE` to print the scope and keep the original. Then set
`CQ_FILTER_PROFILE` to an absolute JSON path containing that `scope` object
and `pairs`, a list of `{dataset_hash, incumbent, shared}` records. Each arm
has `evaluation_ns`, `rounds` and `output_hash`. Only matching scope and
outputs, complete coverage of at least two training inputs and a strict
whole-evaluation win in every pair select the rewrite. Do not use held-out
measurements to select the policy. Missing evidence keeps the original.

On cvc5, the GPU completes one seed plus 1,058 steps. All 37 decoded
outputs, including the nonminimal `value_reg` Steps, match the insert-only
CPU port as complete tuple sets. The independent Soufflé oracle keeps one
minimum Steps per key; `applications/ddisasm-full/compare.py` applies
that distinct comparison. Both ports insert 108 positive dictionary words
beyond the statically ranked inputs.

The Sequence runtime keeps at most 16 idle exact-length scratch buffers per
element type on the active pool. Previously, changing relation sizes retained
old scratch until query teardown. With memory diagnostics enabled, cvc5
now peaks at 2.13 GB live rather than exhausting the device at step 887.
Evidence: `/data/design-notes/round10/R10Ddisasm.md` (including native vs
diagnostic execution), `/data/design-notes/ddisasm-port/codec/codec.md`.

### DOOP points-to benchmark

`doop-gpu` instantiates `doop_shared::doop_engine!` with the GPU pipeline above.
It uses the shared fact loader and compares all 26 complete output tuple sets
against `doop-mini`; it does not substitute a separate points-to program.
The loader owns the global string dictionary and precomputes method descriptors.
`DoopSymbols` implements `SymbolCodec<IStr>` using that dictionary's stable u32
codes; no string operations run on the GPU.
The storage declaration explicitly assigns `DoopSymbols` codec id 0. The
pipeline's decomposition catalog supplies an ordered `CodecToken` for that id
at `[host]`, `[host, device]`, `[host, device, block]` and
`[host, device, block, lane]`; declaring a codec in storage alone does not
authorize its use at machine levels.
Closed symbolic answer expressions retain their answer-slot logical identity
after capture hoisting. The GPU carrier recorder uses that identity's codec
for arena metadata instead of requiring `IStr` itself to implement `Scalar`.

The 2026-11-02 codec-admission repair built `doop-gpu` and `srd-doop-gpu`
with materialized sm_89 cubins (Gate time **81.25 s**). Cassandra matched
all **26/26 complete DOOP output tuple sets** (Gate time **251.97 s**,
including shared-lock wait). The SRD xalan executable also completed
(Gate time **256.53 s**, including lock wait); that invocation reports counts,
not an external exact-tuple comparison. These are correctness/build gates,
not controlled performance measurements.

The benchmark selects the target-independent seminaive advice
`seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););`.
For each recursive variant whose changing occurrence lies in the first
uninterrupted positive prefix, the planner leads with that delta and then
prefers connected positive reads, breaking ties by source position. It records
the complete source-occurrence permutation before selecting storage layouts.
The independent Seminaive checker checks bijection, prefix barriers, delta
substitution and exact inverse-permutation erasure; Storage checks keys in
recorded execution order. Rust and negative clauses are never crossed. Seeds
and variants with a delta beyond such a barrier retain written order. This is
explicit program advice, not a GPU-specific Datalog compiler or printer rule;
the default seminaive policy remains written order.

DOOP also explicitly selects the checked GPU refinement
`::cq_gpu_sequence::output(reserve_previous)` advice after GPU decomposition.
This changes only the recorded terminal capacity protocol; it does not alter
the rule order, dispatch geometry, candidate bag, or admitted tuple sets.

```sh
GPU_DATALOG_TRACE_ROUNDS=1 cargo oxide run --arch sm_89 --bin doop-gpu -- /tmp/doop-data/cassandra
```

Fact loading and CUDA context creation are outside the reported evaluation
time; input upload, device layout construction, fixpoint execution, output
download and symbol decoding are included. Full-set comparison is outside the
timer. Pass `--gpu-only` to skip the CPU reference and exact comparison when
measuring GPU execution alone. Set `GPU_DATALOG_PHASES=1` to report synchronized
setup, fixpoint, and output phase times on stderr; disabled phase marks add no
stream synchronization.

Set `GPU_DATALOG_PROFILE=1` for a wall-clock breakdown of the fixpoint, printed
as `gpu_datalog_profile` records at its end: seconds, entries and rows per
(stratum, phase, relation, step). Phases are `holes` (per rule version as
`Label@delta#hole`), `admit`, `orders` and `publish`; steps
are the admission and publication operations (`hash/unique`, `hash/fallback`,
`sort/portion-unique`, `subtract`, `merge`, ...). Every boundary synchronizes the stream, so a
profiled run is slower than an unprofiled one and is not a timing sample.

#### One recursive writer before admission

Build `doop-gpu` with `single-profile` to time individual invocations of
the ordinary generated plan. The default build emits no probes. Use the
`#hole` numbers from that plan and the step round numbers from
`GPU_DATALOG_TRACE_ROUNDS`. For example, from `backends/gpu`:

```sh
cargo oxide build --arch sm_89 -- --locked --release -p doop-gpu --features single-profile
export SINGLE_ROUNDS='119:187 129:226'
mkdir -p gate
GPU_DATALOG_PROFILE=1 SINGLE_GATE_DIR=gate target/release/doop-gpu /tmp/doop-data/scala --gpu-only
```

`SINGLE_ROUNDS` is a whitespace-separated list of unique `hole:round`
pairs. A missing, skipped or shared-prefix invocation has no independent
dispatch clock; the diagnostic fails if any requested pair was not observed.
Do not combine this feature with `capture-joins`.

The tab-separated stderr records are:

- `single_profile Label@delta#hole round delta_rows seconds`: context-synchronized
  host time around one dispatch attempt. Sum all attempts for the same pair.
- `single_distinct hole round candidate_rows distinct_rows seconds`: once per
  validated writer. Immediately after a grouped dispatch, read the end cursor
  and failure flag together. If the prefix is valid, copy only this writer's
  packed interval on device. A detached batch already owns the interval, so
  the empty private set can read it directly without an extra staging copy.
  Sort and deduplicate at full word width before the next writer runs. The
  clock includes the end read when needed, allocation, device copies and
  synchronization, not sorter construction or export.
  Only report the measurement after the whole head passes validation. A retry
  discards the previous measurement, even if only a sibling overflowed.

This is **not** the change to the relation. Neither old rows nor sibling
outputs are subtracted. A set-producing operator can already have removed
duplicate witnesses. With `SINGLE_GATE_DIR` set, each `hole-round.u32`
contains the distinct rows in candidate column order as little-endian
`u32` fields; values must fit. Use a fresh directory for validation.
For timing, omit `SINGLE_GATE_DIR`, add the two clocks within each process,
then take the median across measured processes after a separate warm run.
Do not use this instrumented run to time the whole fixpoint.

#### Relational heads (2026-10-31)

Historical `c1b75718` comparison. Later same-workload P6b acceptance
([planning record](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/doc/PLANNING-REDESIGN.md), 2026-10-31) records Cassandra
fixpoint **1.668 → 1.205 s**, four streams versus one, ratio
**0.723 [0.702, 0.765]** over five locked pairs, with all **26/26 outputs exact**.
This is a fixpoint comparison, not an update to the evaluation-time rows below.
The following Cassandra sections retain separate older toolchain, loading,
code-generation and scheduling experiments; they are not today's performance.

Since contract 7 (`0124315f`) every Rust expression is opaque, and Rust that
reads a codec-encoded column must run at host (BE-RustRepresentation). The DOOP
source wrote every head as an Ascent copy (`varpointsto(*heap, *to) :- ...`),
so each head column became an opaque binding `__cq_k_j: IStr = (*x)` over a
Symbol-encoded column. Placement put it at host, mid-pipeline where its
variable is bound: all 155 holes downloaded complete rows, ran the copy at
host, and re-encoded and uploaded the result (`upload_numeric_columns`) every
dispatch. Before contract 7, `capture_binding` recognized `*x`; at `4944b917`
no hole had a host stage.

The DOOP source now writes heads as variables (`varpointsto(heap, to)`), a
relational projection; Datalog fork projects batch key-hole columns as plain
variables; and each Round hole records its answer ownership
(DL-AnswerOwnership: a host-interface head variable defined by a positive atom
is borrowed, everything else owned), which CPU admission uses to build owned
keys and rows. All 155 Sequence programs have no host stage.

Cassandra, `--gpu-only`, five interleaved pairs against main (`aad2670d`
binary), RTX 6000 Ada, other CPU work running:

| | main | relational heads | new/main, mean (bootstrap 95% CI) |
|---|---:|---:|---:|
| fixpoint (median) | 6.849 s | 1.942 s | 0.284 (0.276–0.292) |
| GPU evaluation (median) | 7.133 s | 2.251 s | 0.315 (0.306–0.324) |
| minor page faults / max RSS | 663K–767K / 2.39 GB | 435K / 1.74 GB | |

One exact-comparison run matched `doop-mini` on all 26 outputs. Nsight Systems
fixpoint windows (profiled 8.16 s → 2.29 s): 307K → 34.5K kernel launches,
device-to-host 1,392 → 0.2 MB, host-to-device 1,719 → 8.5 MB, `encode` /
`numeric_bounds` launches 44,439 → 7 each. `4944b917` measured
2.12–2.14 s fixpoint in the same session. Per-hole attribution of the
regression (top holes, main vs `4944b917`), the paired timings and the profile
summaries are in
[`../../benchmarks/gpu/compare/doop_cassandra.relational_heads.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_cassandra.relational_heads.results.json).

#### Historical delta-driven rule scheduling (2026-10-26, `2bfb7f23`)

On Cassandra with Rust 1.99.1, CUDA 13.0 and `sm_89` cubins, paired untraced
runs measured **9.602122 s → 3.672471 s** GPU evaluation (2.61×), matching all
26 output sets exactly. Nsight Systems measured summed GPU kernel time
**7.720946 s → 1.895041 s** (4.07×). Profiling is reported separately:
the corresponding instrumented evaluation times were 10.038853 s and 4.484224 s.

The five formerly hottest step kernels all scanned full `reachable` before
their selected delta occurrence. Kernel `_124` (hole 123, cast propagation,
delta `varpointsto`) enumerated compatible types and heaps before its delta
test. Its representative full scan had 2,686 rows: only eleven useful 256-row
outer tiles on 142 SMs, although 2,272 blocks were launched. Descendant work
stayed within those blocks. Nsight Compute measured 15.95 ms, 0.01% DRAM
throughput and 90.71 million executed warp instructions—not a bandwidth-bound
scan. The delta-driven plan replaces reverse heap enumeration with a full-key
heap-allocation check; the representative launch fell to 199.01 µs and
2.94 million instructions, without relaxing exactness or changing tiling.

| Kernel suffix / Round hole | Selected delta / rule | Before kernel sum | After kernel sum |
|---|---|---:|---:|
| `_124` / 123 | `varpointsto` / cast | 4.080474 s | 0.065991 s |
| `_137` / 136 | `varpointsto` / virtual receiver | 0.554450 s | 0.117876 s |
| `_144` / 143 | `varpointsto` / virtual reachability | 0.502598 s | 0.102994 s |
| `_146` / 145 | `varpointsto` / virtual callgraph | 0.463852 s | 0.102617 s |
| `_133` / 132 | `instancefieldpointsto` / field load | 0.416583 s | 0.347589 s |

All 8,370 hole/round candidate counts and head-admission records agreed before
and after; the main component still took 179 step rounds. Full CQs, exact
before/after module names and checked Sequence plans, all per-launch input
run sizes for these five holes, admission counts and full-set evidence are in
[`../../benchmarks/gpu/compare/doop_cassandra.delta_driver.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_cassandra.delta_driver.results.json).
The remaining largest kernel is the instance-field delta variant; this change
does not claim to eliminate its signature-key expansion skew.

#### Earlier measurements (2026-10-26, `9245cdb5`)

Cassandra validation matched all 26 outputs exactly. An untraced release run
measured GPU evaluation **11.809409 s**, sequential mini **4.269240 s**, versus
the prior 15-thread mini-par reference **1.28 s** (GPU/reference **9.226×**).
These are end-to-end evaluation times, not kernel-only timings.

With the maintained upstream-based fork pins, Rust 1.99.1, and CUDA 13.0,
the Cassandra release validation again matched all 26 full-tuple outputs.
That run measured GPU evaluation **25.274430 s** and sequential mini
**4.176412 s** (GPU/prior mini-par reference **19.745648×**).
This is slower than the preceding local-patch measurement; no speedup is
claimed for the toolchain migration.

The instrumented run recorded a **232,744,960-byte pool allocation peak** and
**528,482,304-byte maximum pool reservation**, excluding native CUDA library
scratch. The main recursive stratum used 179 step rounds, with 53–109 metadata
readbacks per step; all strata totaled 16,553 metadata readbacks. Exact per-round
counts, full output cardinalities and memory snapshots are recorded in
[`../../benchmarks/gpu/compare/doop_cassandra.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_cassandra.results.json).

The initial 7.44-GB allocation failure was a correctness bug, not retained
multi-gigabyte relation state: a dynamic-u128-mask device miscompilation corrupted
permuted keys and inflated the `returnvar` join to 929,428,430 candidates.
Constant lane shifts fix the permutation; the corrected hole emits 33,667
candidates using 269,336 bytes. Runtime differential tests cover that regression
and the explicit wide-row merge path required beyond RCCL's 16-byte key limit.

#### Historical ahead-of-time cubin loading (2026-10-26, `7901fb3f`)

The `sm_89` AOT run preserves exact full-tuple results for all 26 Cassandra
outputs. The 13-program Datalog oracle and all fixtures passed, as did the three
Datalog packages (54 tests, two opt-in probes ignored), all 14 `run_holes` tests,
and both nonempty/empty `printer-smoke` cases.

| Measurement | PTX before | AOT cubin after |
| --- | ---: | ---: |
| Cold GPU evaluation | approximately 27 s (prior observation) | 10.463490 s |
| Warm GPU evaluation, unprofiled | 11.857853 s | 10.422113 s |
| Nsight `cuModuleLoadData`, 158 calls | 5.588267898 s | 0.163992571 s |
| Median module load | 35.210215 ms | 0.765312 ms |
| Nsight kernel time, 52,489 launches | 7.731254122 s | 8.793091834 s |
| Executable size | 22,623,200 bytes | 21,204,400 bytes |

The cold cubin run immediately followed `rm -rf ~/.nv/ComputeCache`; warm was
the next execution. The cache remained an empty 4-KiB directory after the
plain, instrumented and profiled runs. Warm end-to-end evaluation fell **12.1%**,
and profiled module-loading time fell **97.1%**. Kernel time increased, so this
is a loading improvement, not a claim of faster kernels. Nsight and preload
instrumentation are separate runs with observer overhead.

Driver interception recorded every image and its loader stack:

| Load IDs | Calls | PTX bytes/image before | Cubin bytes/image after | Loader |
| --- | ---: | ---: | ---: | --- |
| 1 | 1 | 11,210,914 | 4,816,608 | Generic runtime kernel set: merged PTX before, build-time linked cubin after |
| 2–3 | 2 | 2,632,192 | 1,353,888 | Anchored Sequence runtime crate, `load_bundle` |
| 4–158 | 155 | 8,421,855 | 3,360,992 | Per-hole loaders, anchored DOOP crate, `load_bundle` |

The 155 hole loads are byte-identical **crate-wide** images, not separate
per-hole PTX and not the full merged image. Load count was intentionally left
unchanged. Every after-image was an ELF cubin passed to `cuModuleLoadData`;
there were **zero PTX loads**, no other `cuModuleLoad*` variants, and no modules
requiring runtime compilation. Ordinary loads take `load_bundle`'s Cubin branch;
the generic loader selects `__cuda_oxide_linked`. PTX sizes exclude the trailing
NUL; cubin sizes are the file-backed ELF extent.

The maintained cuda-oxide pin adds build-time cross-crate nvJitLink support,
weak-ODR device definitions, fail-closed cubin/IR pairing and regression tests.
Compile-only IR is excluded from final host images rather than copied during
runtime bundle discovery. The CLI remains `--materialize-cubin --arch sm_89`;
the workspace enables that mode by default. No per-crate source attributes or
local dependency patches are required.

Full per-load sizes, hashes, timings, loader paths, fork revisions and
verification results are in
[`../../benchmarks/gpu/compare/doop_cassandra.aot_cubin.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_cassandra.aot_cubin.results.json).
The temporary profiles and intercepted images from that historical measurement
have been removed; the JSON retains their measurements and image identities.

#### Historical AOT code-generation repair (2026-10-26, `14ec44d2`)

The initial AOT mode changed more than module loading: it forced
`CUDA_OXIDE_EMIT_NVVM_IR=1`, replacing LLVM 23's `internalize,default<O2>`/`llc`
PTX pipeline with the legacy libNVVM optimizer and nvJitLink LTO. The resulting
integer/control-flow code was larger. It was not an optimization-level,
debug-information, math-mode, or register-cap flag mismatch.

The exact former PTX was recovered from the retained executable (SHA-256
`e047023e2b4acc3730fc1135dc41d824c7a2fc9dd8c6e06bd24e2146317ac06b`).
CUDA 13 `ptxas -arch=sm_89 -O3` produces instruction-identical SASS to the
driver's cached `cuModuleLoadData` cubin for all five hot kernels:

| Kernel suffix | Registers, PTX / initial AOT | Stack bytes, PTX / initial AOT | SASS instructions, PTX / initial AOT | Dynamic shared bytes | Resident blocks/SM, both |
| --- | ---: | ---: | ---: | ---: | ---: |
| `_124` | 64 / 64 | 16 / 0 | 1,920 / 2,592 | 34,896 | 2 |
| `_137` | 128 / 123 | 24 / 0 | 3,384 / 4,800 | 67,696 | 1 |
| `_144` | 128 / 120 | 8 / 0 | 2,992 / 4,264 | 39,024 | 2 |
| `_146` | 128 / 120 | 8 / 0 | 3,040 / 4,328 | 55,408 | 1 |
| `_133` | 62 / 48 | 0 / 8 | 1,544 / 2,152 | 24,656 | 3 |

Counts include terminal padding NOPs. Static shared memory is zero and block
size is 256 throughout. PTX `_124` and `_137` have 16-byte spill stores/loads;
the initial AOT versions eliminate those spills but are nevertheless slower.
The initial AOT `_133` has 8-byte spill stores and 16-byte spill loads.
The disassembly's `CALL.REL.NOINC` instructions are intra-kernel control flow,
not evidence of newly outlined device helpers. Neither image requests `-G`,
line information, or a register cap.

Nsight Compute on the same `_124` launch (2,272 blocks, fixed 915-MHz SM clock)
measured **19.02 ms** with the initial AOT code versus **15.94 ms** with the
PTX-assembled code. Both use 64 registers and have 33.33% theoretical occupancy,
limited by shared memory. The slower code actually has higher achieved
occupancy, 23.34% versus 18.63%; occupancy loss is not the cause.

Materialization now preserves ordinary PTX code generation and assembles it
ahead of time with provenance-checked `ptxas`. Generic cross-crate PTX uses the
same shared merger as the nonmaterialized loader, but runs during the build.
NVVM/LTOIR inputs retain their required compiler route. Runtime images still
contain only cubins, while compile-only inputs remain linker-excluded.
The rebuilt fixed cubins have instruction-identical SASS and identical resource
usage to the original driver-JIT kernels for every row in the table above.

The rebuilt Cassandra profile again matched all 26 complete output tuple sets:

| Measurement | Original PTX JIT | Initial NVVM AOT | Fixed PTX AOT |
| --- | ---: | ---: | ---: |
| Kernel time, 52,489 launches | 7.731254122 s | 8.793091834 s | **7.722568032 s** |
| Module loading, 158 calls | 5.588267898 s | 0.163992571 s | **0.119942920 s** |
| Warm GPU evaluation, unprofiled | 11.857853 s | 10.422113 s | **9.314324 s** |

The fixed kernel time meets the original 7.73-second target and is 12.17% below
the regressed AOT measurement. `_124` accounts for 4.079973207 s over 306
launches. Profiled end-to-end GPU evaluation is 10.334188 s; the separate
unprofiled warm run is 9.314324 s and also matches all outputs exactly.
The three required Datalog packages pass **54 tests** (two opt-in probes
ignored), and `cq-gpu-sequence --test run_holes` passes **14 tests**.

The fork revisions used for that historical measurement were cuda-oxide
`d89093b8149b93c63324c5a0e687a097061f117c` and RCCL
`67f06e4ad723d6fefb7222bbead01ea94a20f29b`. Artifact identities, per-kernel
resource/SASS comparisons, compiler flags, Nsight Compute counters, and
verification results are recorded in
[`../../benchmarks/gpu/compare/doop_cassandra.aot_codegen.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_cassandra.aot_codegen.results.json).

### SRDatalog field-flow DOOP on prepared integer inputs

`srd-doop-gpu` is separate from the 26-output `doop-gpu` benchmark above.
It instantiates `srd_doop_shared::srd_doop_engine!` from
`applications/doop/srd`: the field-flow query has 37 inputs, 85 source
rules, and 43 output relations. Prepared integer IDs and `meta.json` constants
are passed unchanged; there is no symbol codec or alternate GPU query body.
The pipeline uses `device_storage`, `delta_first`, `capture_constants`,
`select_catalog`, `reserve_previous`, `roots(spread)`, `translate_arena`
and `print_rounds`, like `doop-gpu`.
Each rule keeps its SRDatalog name as a label. Join orders come from the
planner's connected default; SRDatalog's `with_plan` orders are not emitted
unless `translate.py --plans` is used, which turns every `with_plan` into
`plan(Label, [delta(R@k),] order(...))` seminaive advice (see the
`cq-datalog` facade docs; a `var_order` becomes a connected atom order, delta
first). Translated as atom-at-a-time orders they measured slower on the delta
versions (batik 9.1 s -> 21.3 s fixpoint). `block_group` and the other kernel
pragmas are not lowered; `generated.schema.json` records `source_plans` and,
with `--plans`, `unlowered_plan_flags`. Build with
`--features default-query` for SRDatalog's default (non-field-flow) program,
82 source rules and 40 outputs, which is what its default benchmark runs.

The translation comes directly from `build_doopdb_program(meta, field_flow=True)`
in SRDatalog `fab849f672d43af2a6a1e8a1727ec065201e3720`; multihead splitting
is the only rule transformation. `generated.schema.json` records the source
SHA-256, relation schemas, and 91 expanded rules. Regenerate from the repository
root with `python3 applications/doop/srd/translate.py --srd-repo PATH --field-flow`.
The CPU engines use that same generated macro and loader:

```sh
cargo test --release --manifest-path ../../Cargo.toml -p srd-doop-harness -p srd-doop-mini -p srd-doop-mini-par --features phase-timing
cargo build --release --manifest-path ../../Cargo.toml -p srd-doop-harness -p srd-doop-mini -p srd-doop-mini-par --features phase-timing
../../target/release/srd-doop-mini PREPARED --export OUTPUT
../../target/release/srd-doop-mini-par PREPARED --threads 15
```

The CPU fixture checks all 43 IDBs, including recursive field flow, split
multihead rules, negative method modifiers, duplicate inputs, and unreachable
stores. The optional CPU phase instrumentation reports per-round evaluation,
admission, and publication times; their sum is not the whole evaluation wall time.

From this workspace, with the build environment above:

```sh
cargo oxide build --arch sm_89 -- --release -p srd-doop-gpu
./target/release/srd-doop-gpu \
  /data/doop-bench/doop-vs-srdatalog-20261026/fresh-corpus/prepared/xalan \
  --gpu-only --export /tmp/srd-doop-gpu-xalan
cargo oxide test --arch sm_89 -- --release -p srd-doop-gpu --test exactness -- --test-threads=1
```

Use `prepared/batik` in place of `prepared/xalan` for Batik. The shared harness
accepts `--gpu-only` explicitly; this standalone executable never runs a CPU
reference, even when that flag is omitted. `--export DIRECTORY` writes complete
output relations for external exact tuple comparison; counts alone are not an
exactness check. Evaluation includes upload, GPU execution, and output
materialization, excluding input loading, CUDA context initialization, and
export. `GPU_DATALOG_PHASES=1` enables the GPU setup/fixpoint/output split.
The small shared field-flow fixture test asserts every one of the 43 output
relations against explicit expected tuples and requires CUDA. Run GPU jobs
serially. These commands describe how to build and verify, not recorded results.

### Authored Datalog Lookup/Expand experiments

The SRD GPU engine uses order-preserving decomposition by default and offers
mutually exclusive `advice-aipt`, `advice-load`, `advice-fieldflow`, and
`advice-dispatch` features for individually authored experiments.
Compare order-preserving decomposition and decomposition plus one authored
advice separately. `cq_gpu_sequence::decompose` realizes the recorded CQ
construction without relational replanning.

`advice-aipt` requests an intersection of source heaps with compatible heaps
(and the symmetric baseheap site in the source-heap delta variant). `advice-load` moves VarType and
the baseheap intersection before array contents only in the Reachable-delta
variant. The controls add membership lookups before full expansion: FieldFlow
on its ReachableLoadInstanceField/VarPointsTo deltas, virtual dispatch on its
ReachableInstruction delta. True min-driven controls are rejected by the current
packed-layout prefix contract: FieldFlow needs a field-first candidate prefix;
dispatch's canonical `(descriptor, simplename, heap)` prefix differs from its
packed `(simplename, descriptor, heap)` order. No layout or type is inferred.

**MinDriven support is provider-specific.** The P3.2 experiment exposed a
historical silent fallback to one provider's range followed by membership.
That fallback was rejected, then P4-GPU slice B (`af735660`, 2026-11-01)
added real minimum-candidate selection over recorded two-level radix layouts
with a Candidates read on every side. The current rejection boundary is
documented in [`realize.rs`](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/sequence/core/src/realize.rs), not a blanket
target-wide prohibition. The historical packed `DeviceLayout` experiment
results here are not evidence for the slice-D radix relation cutover;
`advice-aipt` and `advice-load` are not evidence of a realized min-driven plan.
See [MiniLinq's triangle example](https://github.com/Lian-Project/mini-linq/blob/HEAD/backends/gpu/README.md#authored-advice-and-rejection-boundaries)
for dated paired evidence. CPU min-driven support is unchanged.

Build each variant separately, e.g.
`cargo oxide build --arch sm_89 -- --release -p srd-doop-gpu --features advice-fieldflow`.
For timing, omit `CQ_EXPANSION_COUNTERS`, set `GPU_DATALOG_PHASES=1`, and use the
`phase<TAB>fixpoint` record rather than the harness's outer evaluation total.
Counter builds are separate; relation counts must match all 40 reference
relations on every run (the factored program also exposes three helper outputs).

#### Cost-oracle default-program comparison

The `advice-cost` feature is combined with `default-query` and is mutually
exclusive with every authored advice feature. Its generated directives are
applied without filtering or fallback. Regenerate advice from the cost oracle
on the selected prepared corpus before building the advised binary.
The [historical comparison harness](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/doop_pod.py)
compared that binary with a separately built
`default-query` binary and prebuilt SRDatalog default-program libraries.
All three must expose exactly the same 40 derived relations and equal counts.
Samples are fresh processes, interleaved in rotating engine order, reporting
synchronized fixpoint seconds separately from process wall time and peak RSS.
This workflow checks counts, not full tuple equality.
The oracle's declared row-work cost model is retained in the generated file;
these are cost-advised orders applied to the GPU, not a claim that the cost
model measures GPU time. The written-order label denotes this GPU compiler's
existing `driver(delta_first)` pipeline without extra directives, not a change
to literal source-body order. `--profile` ran the two binaries with
`GPU_DATALOG_PROFILE=1` and kept each sample's `stderr.log`; its fixpoint seconds are not timing samples.

## Historical measurements

**Later same-workload evidence (P6b, 2026-10-31):** the
[planning record](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/doc/PLANNING-REDESIGN.md) records locked four-stream
fixpoint results of **0.905 s xalan** and **1.580 s batik**, versus one-stream
**1.046 s / 1.947 s**, with paired ratios **0.865 [0.852, 0.892] /
0.811 [0.800, 0.816]** and **43/43 relations byte-identical**. These supersede
the P3.2/P3.3 snapshots as later recorded timings of this workload, not as
measurements of every subsequent revision. Raw P6b captures are referenced by
the planning record under `/data/p6b-work`; the summary is checked in, but this
README audit did not revalidate those external captures.

**Host preparation follow-up (2026-11-02):** against rebuilt main `20101707`,
five interleaved locked pairs measured xalan **0.912370 → 0.904628 s**
(paired ratio **0.99133 [0.98154, 1.00028]**) and batik
**1.609418 → 1.588257 s** (**0.98519 [0.97691, 0.98829]**).
The 26-output Cassandra workload measured **1.331751 → 1.311806 s**
(**0.98218 [0.95805, 1.02116]**). Only batik is statistically faster;
xalan and Cassandra are neutral. GPU-ProgramLaunch records and caches the
validated launch envelope per compiled CUDA entry/context, including opaque
callable specialization; emitted scalar-ABI wrappers retain the same grid
caps and count/failure readbacks. All timed samples had exact relation counts.
The dated P6b plan entry records the separate setup attribution and artifacts.
Complete sorted exports matched **43/43** relations for both xalan and batik;
both binaries matched the CPU's **26/26** complete Cassandra output sets.
The comparison checked duplicate-free exported counts as well as tuple hashes.

**Fresh paired run (2026-11-02/03, `44bf82bc` vs `c1b75718`):** see
[`../../benchmarks/gpu/compare/bench-2026-11-02.md`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/bench-2026-11-02.md). GPU TPC-H advised ran
on a RunPod RTX 6000 Ada ([`../../benchmarks/gpu/compare/pod_bench_2026_11_02.py`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/pod_bench_2026_11_02.py)),
because a foreign tenant occupied the local GPU. Every query was exact. SF1
geomean was **1.085 [1.033, 1.120]** (5 pairs) and SF10 **1.023 [1.000, 1.054]**
(4 pairs). Unadjusted increases: h09 2.52/2.34, h21_positive 2.07/2.09, h10
1.55/1.61, h03 1.26/1.22, h04 1.15/1.16. Improvements: h12 0.456/0.423, h11 SF10
0.416, h02 SF10 0.735. A second pod session timed `doop-gpu` xalan/batik
(26/26 exact against `doop-mini`). Fixpoint cur/ref was xalan 0.239 [0.150,
0.599] and batik 0.724 [0.482, 0.836]. Treat both as low confidence: the same
binary varied up to 10x between fresh processes (xalan reference 3.8–31.4 s),
cause not established. Live SRDatalog and `srd-doop-gpu` were not part of the pod
runs (no SRD toolchain or prepared corpus there). A later local comparison is
recorded below; do not mix its field-flow program with the historical SRD
default-query references.

These historical ratios use mismatched boundaries: current includes terminal
host downloads in build/total, while the reference excludes them. They are
biased against current and do not establish execution regressions. Current
reports separate final `download_ms` and expose executed stage accounting.
**Fresh local SRD comparison (2026-11-03):**
[`../../benchmarks/gpu/compare/srd-local-2026-11-03.md`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/srd-local-2026-11-03.md) measures
unmodified `dbe4c2cb` against live SRDatalog `fab849f` on the same RTX 6000 Ada
and the same 43-IDB field-flow corpus. Xalan fixpoint medians are **0.880 s**
(`srd-doop-gpu`) and **1.187 s** (SRD), ours/SRD **0.741 [0.598, 0.943]**,
five rotating paired rounds. First samples matched all 43 complete IDB sets;
later samples checked exact counts and seeded actual tuples. Batik completed
one exact observation (**1.929 / 1.844 s**) before the user stopped further
runs: no Batik ratio or CI is claimed. End-to-end figures are explicitly
boundary-confounded and shown phase-by-phase, without a speedup ratio.
The separate 26-output `doop-gpu` workload has no ratio against SRD.
These are the latest live observations; the Oct 26 **default-query** ranges
remain historical, not paired field-flow evidence. The report also records
the default planner's late root-bound eligibility test in two array-store
delta variants; no planner or production code changed in this measurement.

#### P3.2 DOOP measurements (2026-10-30)

This is the historical P3.2 checkpoint (`7a1c19df`, 2026-10-30), before
P3.3 order-preserving cutover and P6b root sharing/multistream execution.
The baseline and control timings below remain evidence of that experiment,
not current GPU timings. For later xalan/batik fixpoint results see the
SRDatalog section below; no old measurements have been overwritten.

Five interleaved process-isolated pairs per comparison and dataset, alternating
AB/BA; `nvidia-smi` confirmed no competing compute process before every run.
Every run matched all 40 reference counts in
`/data/doop-bench/srd-{xalan,batik}-fullclock/*/report.json`.
Times below are uninstrumented fixpoint milliseconds, median [95% percentile
bootstrap CI, 20,000 resamples, seed 3202]. Advice speedups are medians of paired
ratios against the **decomposition-only** baseline, not against automatic plans.

**The AIPT and array-load timing rows below are historical measurements of the
pre-rejection sequential fallback, not measurements of realized min-driven
intersections.** The lookup-only controls and baseline configurations are
historical measurements too. The counter discrepancy below motivated rejecting
unsupported min-driven plans rather than silently accepting them.

| Whole-program baseline comparison | xalan ms | batik ms |
|---|---:|---:|
| P3.2 automatic Sequence plan (historical) | 1587.5 [1585.1,1669.9] | 5401.7 [5396.7,5420.9] |
| Decomposition-only, no rule advice | 1489.6 [1482.2,1493.4] | 4380.6 [4368.2,4385.1] |
| Paired automatic/decomposition-only speedup | 1.070 [1.064,1.124] | 1.234 [1.231,1.238] |

Each row below is a separate paired experiment; its local decomposition-only
baseline is reported rather than hiding between-batch variation. Together with
the automatic baseline above these expose all three configurations.

| Advised rule(s) | Dataset | Decomposition-only baseline ms | Advised ms | Paired speedup [95% CI] |
|---|---|---:|---:|---:|
| AIPT_Store | xalan | 1485.5 [1483.9,1491.4] | 1525.1 [1523.9,1528.0] | 0.974 [0.971,0.978] |
| AIPT_Store | batik | 4377.4 [4364.9,4378.1] | 4457.6 [4453.2,4466.3] | 0.981 [0.980,0.982] |
| VPT_LoadArray, Reachable delta only | xalan | 1481.2 [1479.0,1484.1] | 1484.0 [1480.8,1486.6] | 0.998 [0.995,1.002] |
| VPT_LoadArray, Reachable delta only | batik | 4361.8 [4359.6,4371.6] | 4369.4 [4365.0,4374.4] | 0.998 [0.997,1.001] |
| FieldFlow lookup-only control | xalan | 1488.7 [1487.4,1492.5] | 1500.9 [1497.3,1503.6] | 0.992 [0.989,0.997] |
| FieldFlow lookup-only control | batik | 4383.4 [4373.4,4411.3] | 4419.7 [4405.5,4428.2] | 0.993 [0.990,0.996] |
| VirtualDispatch_MultiHead_0/1/2 lookup-only control | xalan | 1483.4 [1481.5,1488.4] | 1495.0 [1487.4,1496.0] | 0.992 [0.991,1.001] |
| VirtualDispatch_MultiHead_0/1/2 lookup-only control | batik | 4379.8 [4361.1,4381.8] | 4383.9 [4378.9,4400.8] | 0.997 [0.995,1.001] |

The three virtual-dispatch heads are changed together, so their fixpoint timing
is one shared treatment, not three independent timings. The supported controls
are neutral/slightly slower. The historical AIPT slowdown and array-load neutral
result cannot establish the performance of a real minimum-candidate
intersection. Do not automate the offline skew estimates on this evidence.

An explicitly exploratory earlier run kept automatic Sequence planning and
applied the array-load order to **every** delta variant: xalan 1587.8→1520.0 ms,
paired 1.051 [1.039,1.070]; batik 5433.1→3239.4 ms, paired
1.679 [1.662,1.935]. That result changes delta drivers and permits subsequent
replanning; it is not evidence for the isolated Reachable-delta intersection.

Counter totals below are identical in default, decomposition-only, and the
corresponding pre-rejection advised/control configuration. “Largest” sums each
variant's largest stage total over iterations; “fresh” sums per-variant distinct
output absent from the pre-round state, **not** additive relation growth.

| Rule | Dataset | Largest preclosing (all three configurations) | Fresh output | Largest/fresh |
|---|---|---:|---:|---:|
| AIPT_Store | xalan | 58,410 | 2,426 | 24.08 |
| AIPT_Store | batik | 4,716,422 | 6,461 | 729.98 |
| VPT_LoadArray | xalan | 451,014 | 44,459 | 10.14 |
| VPT_LoadArray | batik | 35,709,707 | 1,636,178 | 21.83 |
| FieldFlow_rule | xalan | 612,069 | 30,685 | 19.95 |
| FieldFlow_rule | batik | 3,762,782 | 256,357 | 14.68 |
| VirtualDispatch_MultiHead_0 | xalan | 948,814 | 64,013 | 14.82 |
| VirtualDispatch_MultiHead_0 | batik | 9,778,922 | 333,602 | 29.31 |
| VirtualDispatch_MultiHead_1 | xalan | 948,814 | 14,359 | 66.08 |
| VirtualDispatch_MultiHead_1 | batik | 9,778,922 | 71,981 | 135.85 |
| VirtualDispatch_MultiHead_2 | xalan | 948,814 | 2,277 | 416.69 |
| VirtualDispatch_MultiHead_2 | batik | 9,778,922 | 11,757 | 831.75 |

AIPT's actual stage children, summed over iterations, explain the failed
prediction. Delta positions 0/1/2 are ReachableSortedIndex/base VarPointsTo/source
VarPointsTo; global variant IDs are 101/102/103. The historical advised stages
equal the automatic stages; decomposition-only omits their final closing stage.

| Dataset | Delta | P3.2 automatic / historical advised stage children | Decomposition-only stage children | Fresh | Traced GPU total ms: automatic / decompose / historical advice |
|---|---:|---|---|---:|---|
| xalan | 0 | 5,558; 1,829; 506 | 5,558; 1,829 | 506 | 7.483 / 6.860 / 6.913 |
| xalan | 1 | 8,772; 3,789; 560 | 8,772; 3,789 | 555 | 11.000 / 10.244 / 35.269 |
| xalan | 2 | 28,195; 44,080; 2,277 | 28,195; 44,080 | 1,365 | 14.459 / 13.394 / 14.135 |
| batik | 0 | 23,560; 5,759; 831 | 23,560; 5,759 | 824 | 12.115 / 11.384 / 11.440 |
| batik | 1 | 29,129; 2,606,058; 26,664 | 29,129; 2,606,058 | 1,062 | 123.583 / 109.614 / 169.092 |
| batik | 2 | 739,438; 2,086,804; 42,361 | 739,438; 2,086,804 | 4,575 | 50.594 / 47.168 / 48.236 |

In instrumented decomposition-only runs, AIPT accounts for 30.50/2888.65 ms
(1.06%) of xalan's traced fixpoint and 168.17/6535.08 ms (2.57%) of batik's.
Historical fallback advice raises those to 56.32/2934.41 ms (1.92%) and
228.77/6632.42 ms (3.45%). Even eliminating AIPT's whole GPU hole cost would
therefore remove only about 2.6% of the **traced** batik fixpoint, holding the
rest fixed; this is not a bound on uninstrumented wall time. The sourceheap
visit count did not fall by the offline 4.8×/15.4× estimate.

The targeted VPT_LoadArray Reachable-delta variant (75) produces zero fresh
output on both datasets: baseline stages are `[1434,0,0,0]` / `[3766,0,0,0]`;
historical advice adds the VarType stage, yielding `[1434,1434,0,0,0]` /
`[3766,3766,0,0,0]`. The large batik work is in variants 76/77, not this site.

Complete per-rule/per-variant stage totals, each iteration's children/largest/
fresh output, traced GPU milliseconds and fixpoint shares, paired raw timings,
confidence intervals, and the explicitly labelled exploratory runs are in
[`../../benchmarks/gpu/compare/p32-doop-advice.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/p32-doop-advice.json).
[`../../benchmarks/gpu/compare/p32-doop-llvm-identity.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/p32-doop-llvm-identity.json)
records final no-advice LLVM identity (6,250,872 bytes before and after; exact
normalized equality without reordering instructions).

### Radix runtime acceptance

Slice D's
2026-11-02 acceptance is recorded in
[`../../benchmarks/gpu/compare/p4-gpu-d.results.json`](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/p4-gpu-d.results.json): GPU runtime,
Datalog core/facade and Sequence suites pass; xalan and batik each match an
independent CPU reference on all **43 duplicate-free output tuple sets**,
and Cassandra matches all **26 complete tuple sets**. Root, quick (15 targets),
formal and API gates pass; all **46 CPU expansions are identical** to `b7e83c6f`.

Five interleaved process-isolated pairs per dataset held the GPU lock, then
the timing lock. Every sample checked complete answers. Times below are only
`GPU_DATALOG_PHASES=1` **fixpoint** means; exports are outside that interval.
The ratio is current/baseline, with a paired-bootstrap 95% confidence interval.

| Dataset | `b7e83c6f` seconds | Slice D seconds | Ratio [95% CI] |
| --- | ---: | ---: | ---: |
| xalan | 0.877541 | 0.886834 | 1.01059 [0.99901, 1.02241] |
| batik | 1.554275 | 1.525438 | 0.98145 [0.97875, 0.98556] |
| Cassandra | 1.112116 | 0.555870 | 0.49983 [0.48944, 0.51058] |

Xalan is neutral/slightly slower, not a demonstrated speedup. Batik is modestly
faster. Cassandra was repeated after rebuilding the baseline with the same
`oxide run` materialized-cubin workflow; the second series above retained the
improvement. Both series and executable hashes remain in the evidence.

Nsight Systems 2025.3.1 attribution covers **all process GPU work**, including
setup/output, not only fixpoint. These kernel totals cannot be subtracted from
paired wall time. Direct sort/lane-gather/unique-mark work and explicit layout
permutation/merge/metadata work were:

| Dataset | Sort/unique marks, before → after (ms) | Layout maintenance, before → after (ms) |
| --- | ---: | ---: |
| xalan | 227.111 → 227.019 | 18.504 → 25.971 |
| batik | 240.230 → 241.200 | 40.322 → 55.706 |
| Cassandra | 57.215 → 57.227 | 8.404 → 11.476 |

Shared scan/select kernels are reported separately rather than assigned
speculatively to uniqueness or admission. Sort/unique-mark instance counts
are unchanged. The new unit-offset metadata adds 4,269 / 7,085 / 3,132 launches
on xalan / batik / Cassandra. Cassandra's generated relational kernel time is
nearly unchanged, while observed module load/unload calls fall **158 → 6**;
its wall-time improvement is not a sort/unique optimization. Xalan/batik
relational kernel totals decrease, so this evidence does not motivate
nonzero-directory retuning merely to explain xalan's neutral total.

**Slice E:** target recorded active-bit/key-only sort specialization and
reuse or elimination of materialized unit offsets under an explicit checked
representation; then reduce repeated secondary-layout publication work.
Rank directory choices by matched build/read/maintenance cost, not the
provider's name. Per-command gate times and raw kernel attribution accompany
the results; historical measurements elsewhere remain historical.

### Pooled scratch allocation

Allocation acceptance on xalan (`doop-gpu ... --gpu-only`, GDB breakpoints at
`cuMemAlloc_v2` and `cuMemAllocAsync`, each recording size and `bt 8`):
base `2f3588aa` made 1,977 synchronous calls (1,968 radix-control allocations
and nine pool-growth calls) and 5,504 async calls (5,482 Datalog native scratch,
22 Sequence scratch). The pooled implementation made nine synchronous calls,
all RCCL pool growth at 1, 2, 4, 8, 16, 32, 64, 128 and 256 MiB, and zero async
calls. Full-mode cassandra and xalan comparisons matched all 26 full-tuple
output sets. The GPU had a foreign tenant; these are allocation and exactness
results, not performance measurements.

The archived [field-flow harness](https://github.com/Lian-Project/mini-linq/blob/1ad380f70e/benchmarks/gpu/compare/srd_query_benchmark.py)
records separate build, exact export and timed runs. For reproduction, use
the archived workspace rather than this repository's GPU target directory.
