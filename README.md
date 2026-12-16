<p align="center"><img src="https://raw.githubusercontent.com/lian-project/.github/main/profile/lian.svg" width="88" alt="Lian Project"></p>
<h1 align="center">SRDatalog</h1>
<p align="center">Compile recursive rules over Rust data. Run them until no new facts appear.</p>

**0.5.0-alpha.1 · Rust** — [Quick start](#quick-start) · [Rust API](#use-it-from-rust) · [Planner](#planner-usage) · [GPU](backends/gpu/README.md) · [Specification](doc/formal/compiler.tex)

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

## Planner usage

**Just run the query:** use `datalog!` as above. Supply the rules and input tuples, including any starting facts such as `Seed`. The compiler plans the joins and schedules the rounds. Change `edges` or `seeds` between calls without writing `plan(...)`, choosing passes or running a planner command.

**Optimize for a dataset:** use `cq-cost` offline. It generates a pipeline for the whole program, not every possible executable. It does not load raw tuples, run the query or automatically replan when the inputs change. A *seed run* here means a completed example run of the same program, not the `Seed` relation.

### Generate a pipeline from input statistics

From the repository root, build the CLI and export the default CPU plan. `query.dl` contains the body of `datalog!` starting at `struct`, not the surrounding Rust function. Export and check work without data.

```sh
cargo build --locked -p cq-cost
cost=target/debug/cq-cost
compiler_hash="sha256:$(sha256sum "$cost" | cut -d' ' -f1)"
"$cost" export --language datalog --source query.dl \
  --compiler-hash "$compiler_hash" --out plans.json
"$cost" check --plans plans.json
```

For cost-based decisions, use a **matching pair** of `plans.json` and `evidence.json`. The latter contains dataset statistics and target costs, not the tuples. Bind it to the input relations and columns with `declared_evidence` **before export**, or use a runner that writes both files. A plain export alone is not enough. See the [reachability example](frontends/datalog/tests/calibration_workflow.rs) for collecting statistics, binding them and exporting the pair in Rust.

```sh
mkdir -p formulas
"$cost" formula --plans plans.json --evidence evidence.json \
  --out formulas/reach.json --pipeline pipeline.rs
```

`formula` generates the whole pipeline, including rule orders. No separate advice step is required. To inspect the decisions or list the degree statistics needed for variable ordering:

```sh
"$cost" advise --plans plans.json --evidence evidence.json --target cpu \
  --out costs.json --advice orders.dl
"$cost" orders --plans plans.json --evidence evidence.json --requests requests.json
```

### Plan from a seed run

Run the same rules on representative data with the `planner-calibration` feature and [`calibration::measure`](planning/planners/cost/src/calibration.rs). The [Polonius runner](applications/polonius/engines/mini/src/bin/polonius-calibrate.rs) shows how to save the seed plan, input statistics and measured degree facts. With those files under `seed/`, build a profile, then generate the pipeline using the **new input's** plan and evidence:

```sh
"$cost" profile --plans seed/plans.json --evidence seed/evidence.json \
  --calibrated seed/calibration/calibration.facts.json --out profile.json
"$cost" formula --plans plans.json --evidence evidence.json \
  --profile profile.json --out formulas/reach.json --pipeline pipeline.rs
```

Use `--observed observed.json` with `profile` for measured relation sizes, alone or alongside `--calibrated`. A profile supplies estimates, not starting tuples or answers. It cannot be transferred to a different program.

### Run the generated pipeline

In the Rust example above, replace the opening `cq_datalog::datalog! {` with these lines, leaving `struct Reachability;` through `.collect()` unchanged:

```rust
cq_datalog::with_plan! {
    cpu, reach;
    cq_datalog::datalog() pipeline {}
```

Build your application with `CQ_DATALOG_FORMULAS="$PWD/formulas" cargo run`. The slot `reach` selects `reach.json` at compile time. Keep only trusted formula reports in this directory, not `plans.json`, profiles or raw pipeline files. With no matching report, `pipeline {}` uses the defaults. A selected report for the wrong target or source fails compilation. Plain `datalog!` does not look up reports.

### Tune one decision and compare

Keep the generated pipeline as a baseline. Edit a copy of its **tuning settings**, not the query or emitted pass text. For example, inspect the rule variants with `jq`, then force push delivery for CPU variant `1` while leaving join order to the planner:

```sh
jq '.report.holes[].origin | select(.kind == "rule") |
    {variant, source_rule, source_label, seed, original_delta}' formulas/reach.json
jq '.report.input_hash as $hash | .tuning |
    .input_hash = $hash | .variants["1"].delivery = "push"' \
    formulas/reach.json > tuning.json

mkdir -p tuned
"$cost" formula --plans plans.json --evidence evidence.json \
  --tuning tuning.json --out tuned/reach.json --pipeline tuned.rs
jq '.serial["1"]' tuned/reach.json
```

Use the `variant` from the first command, not a rule number or array index. If the baseline used `--profile profile.json`, pass it again. The planner checks `input_hash` and rejects unknown variants or settings for the wrong target. `basis: "pinned"` confirms the override. Run the same application with `CQ_DATALOG_FORMULAS="$PWD/tuned" cargo run`.

| Setting in `variants["1"]` | Effect |
| --- | --- |
| `"keep_order": true` | Retain the order recorded in `plans.json`, not the previous optimizer winner |
| `"delivery": "pull"` or `"push"` | Select how a serial CPU rule delivers rows |
| `"grain": 64`, `"inline_below": 128` | Set parallel CPU scan grain and inline threshold |
| `"spread": true`, `"reserve_previous": false` | Control GPU root distribution and reservation from the previous publication |

Remove a pin to let the planner decide again. See the [tuning schema](planning/planners/cost/src/cost/formula/tuning.rs) for all settings.

To compare both builds, use identical inputs and execution conditions, verify their answers and record timings in a [campaign](planning/planners/cost/src/cost/formula/feedback.rs). Hash the exact bytes of each candidate file, including any final newline. `compare` reads those measurements; it does not benchmark the candidates. Pass the baseline first:

```sh
"$cost" compare --plans plans.json --runs campaign.json \
  --candidate pipeline.rs --candidate tuned.rs --out chosen.json
```

## Where planning happens

SRDatalog decides which rule variants run, which delta drives them and which layouts survive between rounds. [Fork](frontends/datalog/passes/fork/src/lib.rs) records a separate MiniLinq query and pipeline for each rule variant. A pipeline can select a different relational planner or supply checked order advice for that query only. Conflicting advice is rejected, not silently merged.

The [offline planner](planning/planners/cost/src/cost/formula.rs) builds a `pipeline { ... }` program separately from the rules. For example, two delta variants of one recursive rule can use different join orders and [parallel scan policies](planning/planners/cost/src/cost/formula/parallel.rs). Storage and Fork receive the same variant mapping. Changing those choices does not require rewriting the query.

Planner authors compose passes in Rust with MiniLinq's [typed routes and choices](https://github.com/lian-project/mini-linq/blob/dca33858af7714fb18bd94e07051361a1a2ee2a7/compiler/cq-stage/src/route.rs). `Route<A, B, O>` connects input and output languages while retaining the observation `O` the consumer requires. `Choice::or` replaces the first alternative only when both costs are known and the second is cheaper. Shared work such as building one index for several rules must be priced jointly. The selected pipeline runs through the [pass protocol](https://github.com/lian-project/mini-linq/blob/dca33858af7714fb18bd94e07051361a1a2ee2a7/doc/formal/composition.tex) and [Datalog checks](doc/formal/datalog.tex). A low cost is not proof that a rewrite preserves answers.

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
