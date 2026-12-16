<p align="center"><img src="https://raw.githubusercontent.com/lian-project/.github/main/profile/lian.svg" width="88" alt="Lian Project"></p>
<h1 align="center">SRDatalog</h1>
<p align="center">Compile recursive rules over Rust data. Run them until no new facts appear.</p>

**0.5.0-alpha.1 · Rust** — [Quick start](#quick-start) · [Rust API](#use-it-from-rust) · [Planner](#where-planning-happens) · [GPU](backends/gpu/README.md) · [Specification](doc/formal/compiler.tex)

SRDatalog is an insert-only Datalog engine. Its compiler checks stratification, builds semi-naive rounds and asks [MiniLinq](https://github.com/lian-project/mini-linq) to compile the relational queries inside each rule. The default backend runs on a single CPU thread. Parallel CPU and experimental CUDA pipelines are explicit choices.

## Quick start

Install [rustup](https://rustup.rs/). The repository pins the toolchain and the exact MiniLinq revision. No sibling checkout, server, CUDA toolkit or external dataset is required for the CPU example.

```sh
git clone https://github.com/lian-project/srdatalog.git
cd srdatalog
cargo run --locked -p cq-datalog --example reach
```

The example prints `1`, `2`, `3`, `4` on separate lines. The cycle between `2` and `3` contributes each node once. The disconnected edge from `8` to `9` contributes neither endpoint.

## Use it from Rust

For a new 2024-edition crate **beside** this checkout, put these entries under `[dependencies]` in `Cargo.toml`. The macro expands into code naming `mini_linq` and `cq_storage`, so both must be direct dependencies from the same revision as the compiler.

```toml
cq-datalog = { path = "../srdatalog/frontends/datalog/facade/cq-datalog" }
mini-linq = { git = "https://github.com/lian-project/mini-linq.git", rev = "dca33858af7714fb18bd94e07051361a1a2ee2a7" }
cq-storage = { git = "https://github.com/lian-project/mini-linq.git", rev = "dca33858af7714fb18bd94e07051361a1a2ee2a7" }
```

```rust
use std::collections::BTreeSet;

fn main() {
    let edges = [(1_i32, 2_i32), (2, 3), (3, 2), (3, 4), (8, 9)];
    let seeds = [(1_i32,)];
    let reached: BTreeSet<_> = cq_datalog::datalog! {
        struct Reachability;
        relation Edge(src: i32, dst: i32) = (edges);
        relation Seed(node: i32) = (seeds);
        relation Reach(node: i32);
        output Reach;
        Reach(*x) :- Seed(x);
        Reach(*y) :- Reach(x), Edge(x, y);
    }.collect();
    assert_eq!(reached, BTreeSet::from([(1,), (2,), (3,), (4,)]));
}
```

Input declarations bind Rust collections of tuples. The first rule seeds `Reach`; the second derives new nodes. `*y` copies the bound integer into the output row. Answers are sets, not ordered streams. Here `BTreeSet` makes the assertion independent of iteration order.

| Task | Entry point |
| --- | --- |
| Write a recursive query or customize a pipeline | [`cq_datalog::datalog!` and `DatalogConfiguration`](frontends/datalog/facade/cq-datalog/src/lib.rs) |
| Partition scans and shard admission across CPU workers | [Parallel pipeline and examples](backends/parallel/src/lib.rs) |
| Export checked plans and evaluate candidate orders | [`cq-cost`](planning/planners/cost/src/main.rs) |
| Read analysis rules and find runners | [Applications](applications/README.md) · [Query Catalog](https://github.com/lian-project/queries/blob/main/catalog/README.md) |
| Run CodeQL predicate ports | [Blocks and dominance](applications/codeql-blocks) · [SSA and Stage 1](https://github.com/lian-project/queries/tree/main/codeql) |
| Inspect compiler contracts | [Source, Strata, Incremental, Storage and Round](frontends/datalog/languages) |
| Compare execution strategies | [Paired cycle example](backends/parallel/examples/paired_cycle.rs) · [Evaluation harness and paper](https://github.com/lian-project/evaluation) |

## Where planning happens

SRDatalog decides which rule variants run, which delta drives them and which layouts survive between rounds. [Fork](frontends/datalog/passes/fork/src/lib.rs) records a separate MiniLinq query and pipeline for each rule variant. A pipeline can select a different relational planner or supply checked order advice for that query only. Conflicting advice is rejected, not silently merged.

MiniLinq owns join planning, the reusable cost model, physical operators and GPU storage. SRDatalog owns recursive cost integration, round scheduling, admission and specialized sweep and union/project kernels. A standalone MiniLinq query does not load this engine.

A private transitive closure used only to ask which vertices reach themselves can run as [cycle membership](frontends/datalog/languages/dl-round/src/cycle.rs). A self-loop counts, an empty path does not. An observable closure still needs ordinary rounds. See the [relational proof](doc/formal/proofs/routes/Diagonal.v); run `make -C doc/formal proofs` with Rocq installed.

## Contributing

Run the checks for the affected boundary from the repository root:

```sh
python3 tools/check_sources.py  # Python 3.11+; checks all three lockfiles
cargo test --locked -p cq-datalog-fork --test correspondence --test round
cargo test --locked -p cq-datalog --test execution
cargo test --locked -p cq-datalog-parallel --test parallel
cargo test --locked -p cq-cost --test export
cargo doc --locked --no-deps -p cq-datalog -p cq-datalog-parallel -p cq-cost
```

[CI](.github/workflows/ci.yml) covers host-side compilation and semantics. Device execution needs the [GPU toolchain](backends/gpu/README.md). For a MiniLinq API change, land its contract upstream first, then update the revision in the root, GPU and full-DOOP planner manifests, their locks and the example above. Keep input generation, rule definitions, timing and answer validation separately identifiable in benchmark reports.

## History and license

The Rust engine's file history was filtered from [the integrated tree at `1ad380f70e`](https://github.com/lian-project/mini-linq/tree/1ad380f70e28abd732b12e15d5d4a3807a089808). Filtered commits have different IDs. For earlier experiments cite the original revision, not a rewritten hash. This alpha identifies the Rust implementation, not a release of the earlier Python or Nim engines.

Licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
