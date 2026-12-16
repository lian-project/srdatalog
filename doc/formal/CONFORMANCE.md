# SRDatalog rule conformance

[Detailed conformance](conformance/datalog.md) compares written premises,
source checks and invariants. The [paper](compiler.tex) includes the
[incremental model](incremental.tex) and [compiler contracts](datalog.tex).
The [inventory](rules.tsv) maps implementation rules to unique local source
markers; abstract rules have no implementation claim.

From a Git checkout, run `python3 doc/formal/check.py` or `make -C doc/formal check`.
The gate follows the published TeX inputs, checks the rule inventory, local
conformance citations and statuses, and validates both [design anchors](DESIGN-ANCHORS.tsv)
and [decode markers](DECODE-SITES.tsv). Neither a sibling checkout nor a GPU is
needed. `make -C doc/formal pdf` uses latexmk to build `build/compiler.pdf`.
These checks do not establish compiler correctness or execute any query.

MiniLinq owns the [shared laws and proofs](https://github.com/lian-project/mini-linq/blob/main/doc/formal/README.md), including
CQ ordering, bounded CQ recursion, support, batch admission, snapshot reads,
compaction, device packing and launch occupancy. SRDatalog supplies the
recursive strategies and their checked consumption of those contracts.
Links to MiniLinq are references, not files read by this gate.

## Consumer findings

| Rule | Status | Code anchor | Invariant at stake | ✓ |
|---|---|---|---|---|
| CK-DL-Fork, P-DL-Gpu | stronger: reject execution certificates / observers / phase timing not named in the premises | `frontends/datalog/passes/fork/src/lib.rs:89-100`; `backends/gpu/datalog/src/print.rs:151-162` | checked Round subset | |
| SQ counters in round printing | unverified: opt-in preclosing child counts and rule attribution | `backends/gpu/datalog/src/print.rs` | Exclude capacity retries; per-rule fresh outputs may overlap | |

## Lowering and publication decisions

| Layer | Decision in code | Anchor | Missing rule / invariant | ✓ |
|---|---|---|---|---|
| Datalog printers (resolved: DL-LayoutProtocol, exact) | typed Storage/Round protocol records grouped-map entry/default-reset versus bulk extend/push/clear; printers consume it without provider-name tests | `frontends/datalog/languages/dl-storage/src/lib.rs` (`LayoutProtocol`); `frontends/datalog/print/src/lib.rs` (`delta_rebuild`) | maintenance protocol is a recorded Storage fact, conditional on provider laws | ✓ |
| Datalog parallel printer (resolved: P-DL-PublicationOrder, exact) | early and phase-barrier publication execute the recorded operation vector; only distinct layouts within one operation overlap, and each operation joins before the next | `backends/parallel/print/src/publication.rs` (`operations`, `layout_phase`) | recorded publication order is executed without owner sorting | ✓ |
| Datalog fork (resolved: DL-PlanningOwner, exact) | named phase resolution records `Hole.plan`; authored order targets it and missing/conflicting ownership is rejected | `frontends/datalog/passes/fork/src/lib.rs` (`check_planning_owner`); `frontends/datalog/facade/configuration/src/lib.rs` (`resolve`) | planning-invocation ownership is a recorded index like `Hole.lower` | ✓ |
| GPU Datalog bindings (resolved: DL-DeviceBindings, exact) | `bind_round(binding = N)` records the owner and complete input/arena invocation packets; printer checks and consumes them unchanged, including aliased macro paths | `backends/gpu/datalog/src/bindings.rs` (`compile_with`, `check`); `backends/gpu/datalog/src/print.rs` (`compile`) | Round contains the actual invocation before printing | ✓ |
| GPU Datalog codecs (DL-DeviceSymbols) | source `symbols(T => [7] C)` preserves ids; omitted ids in `symbols(T => C)` are interned once across advice. Storage retains named logical/codec_id/codec records; input schemas copy ids and checkers never re-intern | `backends/gpu/datalog/src/storage.rs` (`Symbols::from_program`); `frontends/datalog/languages/dl-storage/src/lib.rs` (`DeviceStorage`) | logical codec ids come from declarations, not provider spelling | |
| GPU Datalog maintenance | Resolved ratio advice defaults to four and is passed to each runtime constructor | `backends/gpu/datalog/src/storage.rs` (`Advice`) | CK-DL-DeviceStorage; exact under the MiniLinq DL-DeviceRatio and GPU-RadixPublish laws | ✓ |

## Dialect separation

The historical audit at `ee2b0c9f` applied MiniLinq's
[DIA-Zero](https://github.com/lian-project/mini-linq/blob/main/doc/formal/composition.tex) to every language, including comments
and emitted paths. Datalog extends the relational core; Datalog-parallel
extends Datalog; GPU Datalog extends Datalog and GPU CQ. Workloads compose
these groups. The entries below are findings from that audit, not a new
lexical census or a claim that package separation proves this property.

| Group | Rule | Code anchor | Premises as written | What the code does | Status | Invariant |
|---|---|---|---|---|---|---|
| Datalog → Datalog-parallel | MiniLinq DIA-Zero | `frontends/datalog/languages/dl-storage/src/provider.rs:81-89,130-133`; `frontends/datalog/languages/dl-round/src/lib.rs:647,785-787`; `frontends/datalog/facade/cq-datalog/Cargo.toml:42-44` | A base names no extension | Base Storage grammar has `ShardedHash`, `SortedSubtract`, `TaskHasher` and emits `::cq_datalog_parallel_runtime::{ShardedLayout,RunLayout}`; base Round accepts `self_dedup` only as `per_task` with `rayon_sharded`; the base facade dev-depends on three parallel crates | **failing** | The parallel extension is invisible to base Datalog |
| Datalog → GPU Datalog | MiniLinq DIA-Zero | `frontends/datalog/languages/dl-storage/src/lib.rs:44-50,157`; `frontends/datalog/passes/fork/src/lib.rs:215-232` | A base names no extension | Base Storage embeds `DeviceStorage` records; base Fork rejects in-plan admission when device storage is present | **failing** | Device storage is a GPU Datalog record |
| Datalog → CQ features | MiniLinq DIA-Zero | `frontends/datalog/facade/cq-datalog/Cargo.toml:15,26,28`; `frontends/datalog/facade/macros/Cargo.toml:32` | Siblings name each other only as declared bases | Datalog facade depends on `own-push` and optionally on `cq-cost`; the Datalog macro depends on `cq-rewrite-passes` | **failing** | Datalog declares only core as base |
| planners → Datalog, Datalog-parallel, GPU | MiniLinq DIA-Zero | `planning/planners/cost/Cargo.toml:18-22,36`; `planning/planners/cost/src/export.rs:529-541` | Siblings name each other only as declared bases | `cq-cost` depends on five Datalog crates and the parallel partition crate, and checks device storage and `rayon_sharded` execution tags | **failing** | The planner emits choices through language grammars only |
