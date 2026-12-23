<p align="center"><img src="https://raw.githubusercontent.com/lian-project/.github/main/profile/lian.svg" width="88" alt="Lian Project"></p>
<h1 align="center">SRDatalog</h1>
<p align="center">Compile recursive rules over Rust data. Run them until no new facts appear.</p>

**0.5.0-alpha.1 · Rust** — [Quick start](#quick-start) · [Rust API](#use-it-from-rust) · [Planner](#planner-usage) · [Pipeline DSL](doc/pipeline.md) · [GPU](backends/gpu/README.md) · [Specification](doc/formal/compiler.tex)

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
mini-linq = { git = "https://github.com/lian-project/mini-linq.git", rev = "7503cfacb5b552df53de22622a5c4baecd818f48" }
cq-storage = { git = "https://github.com/lian-project/mini-linq.git", rev = "7503cfacb5b552df53de22622a5c4baecd818f48" }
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
| Inspect compiler contracts | [Source, Strata, Seminaive, Storage and Round](frontends/datalog/languages) |
| Compare execution strategies | [Paired cycle example](backends/parallel/examples/paired_cycle.rs) · [Evaluation harness](https://github.com/lian-project/evaluation) |

## Planner usage

**Just run the query:** use `datalog!` as above. Supply the rules and input tuples, including any starting facts such as `Seed`. The compiler plans the joins and schedules the rounds. Change `edges` or `seeds` between calls without writing `plan(...)`, choosing passes or running a planner command.

**Optimize for a dataset:** use `cq-cost` offline. It generates a pipeline for the whole program, not every possible executable. It does not load raw tuples, run the query or automatically replan when the inputs change. A *seed run* here means a completed example run of the same program, not the `Seed` relation.

**Find the fastest correct build:** [work through Polonius](#tuning-a-program-analysis-polonius). Collect input statistics, print the plan, change one recursive join, then compare release builds against all 22 output relations. The lowest estimated cost is a starting point, not a measured win.

**Search compiler and rule choices together:** `cq-compile --emit pipeline` combines the compiler graph and rule strategy in [one bounded search](doc/pipeline.md#searching-across-export). `--emit plans` instead exports one exact graph for inspection with `cq-cost`. See [parallel CPU and GPU graph results](doc/pipeline.md#parallel-and-gpu-graph-results) for target-specific requirements. Neither option is required to run a query.

**Tune a physical decision without writing a schedule:** add `--explore delivery:0` to `cq-cost plan` or `cq-compile --emit pipeline`. Add `--bind delivery:0=push` to force the streaming implementation. The [physical search guide](doc/pipeline.md#physical-search-from-the-cli) explains variant numbers, parallel scans, GPU plans, and replay on DDisasm.

**Shorten long recursions on a GPU:** a round costs about 0.1 ms per relation even if it derives a handful of rows. Profile the program once with `GPU_DATALOG_PROFILE=1`, then let `cq-compile --run run.txt --choose` [take several steps per round](doc/pipeline.md#letting-a-run-choose) where that pays. The answers do not change.

**Control compilation directly:** the planner emits the same `pipeline { ... }` language you can write before `struct` in `datalog!`. For example, to prioritize the changing input in recursive rules and stream results into admission, insert this block before `struct Reachability;`:

```rust
pipeline {
    seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
    cq = pipeline {
        print_input = structures;
        print = ::cq_datalog::passes::print_push;
    };
}
```

The [pipeline DSL guide](doc/pipeline.md) covers every outer and nested phase, rule and delta selectors, per-variant routes, scheduling, target-specific knobs and the Rust API for composing new planner policies.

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
"$cost" plan --plans plans.json --evidence evidence.json \
  --out formulas/reach.json --pipeline pipeline.rs
```

`plan` generates the whole pipeline, including rule orders. No separate advice step is required. To inspect the decisions or list the degree statistics needed for variable ordering:

```sh
"$cost" advise --plans plans.json --evidence evidence.json --target cpu \
  --out costs.json --advice orders.dl
"$cost" orders --plans plans.json --evidence evidence.json --requests requests.json
```

### Schedule selected rules and let the planner fill the rest

Write a separate `strategy.dl` file. For a recursive rule `Transitive: Reach(*x,*z) :- Reach(x,y), Reach(y,z);`, stream just the version driven by the **second** occurrence:

```text
rule(Transitive) {
    delta(Reach@1) { require execution_model == push; }
}
```

```sh
"$cost" plan --plans plans.json --evidence evidence.json \
  --schedule strategy.dl --out formulas/reach.json --pipeline pipeline.rs
```

`delta(Reach@1)` names the second occurrence of `Reach` in the rule body. `@1` is its zero-based clause index. For a relation that appears only once, write its name alone. `delta` selects **which input supplies new rows**, not which input is read first. `require execution_model == push` sends each result to its consumer; `pull` lets the consumer request the next row.

To **edit a generated plan**, run `plan` with `--save-schedule selected.dl`, then edit the file and pass it back with `--schedule selected.dl`. For example, a rule `Path(x,z) :- Edge(x,y), Reach(y,z)` can specify `require join_order == [Reach, Edge];`. The planner can check and price a complete positive-atom permutation even when its search did not propose it. Use `original(join_order);` to retain first reads or `original(valuation);` to retain partial reads as well. Delete a constraint to let the planner choose. No compiler passes are required in a query plan. See [scheduling and extending the planner](doc/pipeline.md#offline-schedules).

To let the planner choose between named alternatives, bind a finite parameter and match its value in `strategy.dl`:

```text
rule(Transitive) {
    delta(Reach@0) { reach::left <- {iter, stream}; match reach::left  { iter => { require execution_model == pull; } stream => { require execution_model == push; } } }
    delta(Reach@1) { reach::right <- {iter, stream}; match reach::right { iter => { require execution_model == pull; } stream => { require execution_model == push; } } }
}
```

```sh
"$cost" plan --plans plans.json --evidence evidence.json --schedule strategy.dl \
  --bind reach::right=stream --save-selection selection.json \
  --out formulas/reach.json --pipeline pipeline.rs
```

Omit `--bind` for both choices to be automatic. Replace `--bind … --save-selection …` with `--replay-selection selection.json` to resolve those same names without searching alternatives again. Reordering arms is safe; a changed input or residual pipeline fails replay. To execute without invoking the planner at all, use `pipeline.rs`. See [selection and scoring](doc/pipeline.md#named-choices-and-replay) before comparing implementations: the default score is a work bound, not elapsed time.

### Plan from a seed run

Run the same rules on representative data with the `planner-calibration` feature and [`calibration::measure`](planning/planners/cost/src/calibration.rs). The [Polonius runner](applications/polonius/engines/mini/src/bin/polonius-calibrate.rs) shows how to save the seed plan, input statistics and measured degree facts. With those files under `seed/`, build a profile, then generate the pipeline using the **new input's** plan and evidence:

```sh
"$cost" profile --plans seed/plans.json --evidence seed/evidence.json \
  --calibrated seed/calibration/calibration.facts.json --out profile.json
"$cost" plan --plans plans.json --evidence evidence.json \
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

Build your application with `CQ_DATALOG_FORMULAS="$PWD/formulas" cargo run`. The slot `reach` selects `reach.json` at compile time. Keep only trusted formula reports in this directory, not `plans.json`, profiles or raw pipeline files. A matching report **replaces** the entire inline pipeline; without one, `with_plan!` uses the inline fallback. A selected report for the wrong target or source fails compilation. Plain `datalog!` does not look up reports.

### Tune one decision and compare

Use `--schedule`, not the old numeric `--tuning` JSON input. For the transitive closure example, force push on just the left delta, leaving join order open:

```sh
printf '%s\n' 'rule(Transitive) { delta(Reach@0) { require execution_model == push; } }' > tuned.dl
mkdir -p tuned
"$cost" plan --plans plans.json --evidence evidence.json \
  --expected-input-hash "$(jq -r .report.input_hash formulas/reach.json)" \
  --schedule tuned.dl --out tuned/reach.json --pipeline tuned.rs
jq '.serial' tuned/reach.json
```

Keep the same `--profile` if one was used. `basis: "pinned"` confirms the override. Run the same application with `CQ_DATALOG_FORMULAS="$PWD/tuned" cargo run`.

| Schedule statement | Effect |
| --- | --- |
| `require execution_model == push;` | Select serial CPU delivery for a rule version |
| `execution_costs(pull => price(0,3), push => price(1,1));` | Map each serial model to its startup and per-work prices at program scope |
| `require grain_size == 64; require sequential_threshold == 128;` | Set parallel CPU scan grain and inline threshold |
| `require distribute_roots == true; require reserve_previous_output == false;` | Control GPU root distribution and reservation |
| `require expansion_strategy == resume_passes(3);` | Require three GPU launches to process and resume expansion work |

`join_order` uses source relation names. `original(valuation);` retains the recorded valuation. Delete a constraint to reopen that decision.

`require` states an equality, not an assignment. The planner must satisfy
all requirements together. Regenerate older call-style schedules with
`--save-schedule`, or [migrate their property constraints](doc/pipeline.md#properties-values-and-search).

To compare both builds, use identical inputs and execution conditions, verify their answers and record timings in a [campaign](planning/planners/cost/src/cost/formula/feedback.rs). Hash the exact bytes of each candidate file, including any final newline. `compare` reads those measurements; it does not benchmark the candidates. Pass the baseline first:

```sh
"$cost" compare --plans plans.json --runs campaign.json \
  --candidate pipeline.rs --candidate tuned.rs --out chosen.json
```

### Tuning a program analysis: Polonius

Polonius propagates borrow constraints over a control-flow graph. This example uses
the [guarded serial CPU program](applications/polonius/shared/src/mini_engine.rs).
No compiler passes or Rust edits are needed. Run the Bash blocks in one shell
from the repository root with `jq` installed. Set `DATA` to one body with
18 comma- or tab-separated **integer** `.facts` files (not raw rustc names)
or a [batched `.u32le` directory](applications/polonius/shared/src/loader.rs).

<details>
<summary>No dataset yet? Create a small input to check the workflow, not the speedup.</summary>

```bash
DATA=$(mktemp -d)
touch "$DATA"/{loan_killed_at,known_placeholder_subset,var_defined_at,var_dropped_at}.facts
touch "$DATA"/{use_of_var_derefs_origin,drop_of_var_derefs_origin,child_path}.facts
touch "$DATA"/{path_moved_at_base,path_accessed_at_base}.facts
printf '0,1\n1,2\n2,3\n2,4\n4,1\n' > "$DATA/cfg_edge.facts"
printf '1\n2\n3\n' > "$DATA/universal_region.facts"
printf '1,2,0\n2,3,1\n' > "$DATA/subset_base.facts"
printf '1,1,0\n' > "$DATA/loan_issued_at.facts"
printf '1,1\n2,2\n3,3\n' > "$DATA/placeholder.facts"
printf '2,1\n' > "$DATA/loan_invalidated_at.facts"
printf '1,0\n2,1\n' > "$DATA/path_assigned_at_base.facts"
printf '1,2\n2,3\n' > "$DATA/path_is_var.facts"
printf '2,1\n3,0\n' > "$DATA/var_used_at.facts"
```

</details>

**1. Capture the input and a reference answer.** Start with the built-in
delta-first driver. Supply an independent reference digest file if available;
otherwise the first run below checks subsequent builds for regressions against
the incumbent, not for independent correctness.

```bash
set -eo pipefail
: "${DATA:?set DATA to the Polonius fact directory}"
unset CQ_DATALOG_FORMULAS
mkdir -p target
run=$(mktemp -d "$PWD/target/polonius.XXXXXXXX")
cost=target/debug/cq-cost
slot=polonius.run_guarded_delta_first
cargo build --locked -p cq-cost --bin cq-cost
cargo build --locked -p polonius-mini --features calibration --bin polonius-calibrate
cargo build --locked --release -p polonius-mini --bin polonius-mini
cp target/release/polonius-mini "$run/stock.bin"
"$run/stock.bin" "$DATA" --write-digests "$run/reference.tsv"
target/debug/polonius-calibrate "$DATA" "$run/input" baseline \
  --digests "$run/reference.tsv"
```

The collector exports the loaded sets and their statistics, then executes the
program with instrumentation. Its declared CPU row costs (`h = m = 1`) are
not elapsed times. For repeated runs, [build a profile](#plan-from-a-seed-run)
from a representative completed run and add `--profile profile.json` to
`args` below. Keep the **current** input's plans and evidence. Do not time
the collector.

**2. Generate and print the whole plan.** The `.dl` is for editing, the JSON
report is for `with_plan!`, and the `.rs` is the generated macro configuration.

```bash
args=(--plans "$run/input/plans.json" --evidence "$run/input/evidence.json")
mkdir "$run/auto" "$run/tuned"
"$cost" plan "${args[@]}" --out "$run/auto/$slot.json" \
  --save-schedule "$run/auto.dl" --pipeline "$run/auto.rs"
cat "$run/auto.dl"
sed -n '/^rule(N3) {/,/^}/p' "$run/auto.dl"
jq '.report.holes[].origin | select(.source_label == "N3")' "$run/auto/$slot.json"
```

**3. Change one decision using facts about the relations.** Read `N3` as:

```text
subset(a,b,q) :- subset(a,b,p), cfg_edge(p,q),
                 origin_live_on_entry(a,q), origin_live_on_entry(b,q).
```

When only a few new `subset` tuples arrive per round and most points have
one successor, start from that delta and look up successors by `p`. Starting
from all `cfg_edge` rows instead can be cheaper if many new pairs share each
point and the graph is small. The two liveness tests use different origins:
`@2` tests `a`, `@3` tests `b` (zero-based body positions). Test the one
that rejects more pairs first. Neither changing the first read nor swapping
the tests changes which atom supplies new tuples.

On the small input, the generated schedule starts from `subset`. Here is the
entire edit. It tries scanning edges first, not a different delta or delivery
mode. Do not append a second, conflicting order.

```diff
 rule(N3) {
     delta(subset) {
-        require join_order == [subset, cfg_edge, origin_live_on_entry@2, origin_live_on_entry@3];
+        require join_order == [cfg_edge, subset, origin_live_on_entry@2, origin_live_on_entry@3];
         require execution_model == pull;
     }
 }
```

Apply that change (or the reverse if the planner started with `cfg_edge`).
If neither prefix matches, edit `tuned.dl` by hand before replanning.

```bash
sed '/^rule(N3) {/,/^}/ {
  s/require join_order == \[subset, cfg_edge,/require join_order == [cfg_edge, subset,/
  t
  s/require join_order == \[cfg_edge, subset,/require join_order == [subset, cfg_edge,/
}' "$run/auto.dl" > "$run/tuned.dl"
if diff -u "$run/auto.dl" "$run/tuned.dl"; then
  echo 'No change: edit the N3 block in tuned.dl first.' >&2
  exit 1
else
  test "$?" = 1
fi
"$cost" plan "${args[@]}" --schedule "$run/tuned.dl" \
  --out "$run/tuned/$slot.json" --pipeline "$run/tuned.rs"
```

If the saved version has `original(valuation);` instead, **replace it**
with the desired `require join_order == [...];`. A valuation can also encode partial
reads; this is then a different experiment. For a new dataset, a short file
containing just `rule(N3) { delta(subset) { require join_order == [subset, cfg_edge,
origin_live_on_entry@2, origin_live_on_entry@3]; } }` lets the planner
reconsider everything else. For a fixed experiment, keep the complete file.

**4. Measure the builds, not the planner.** Compile without calibration.
The default `guarded` / `delta-first` runner reads the slot above at build
time. Copy each executable before Cargo replaces it. Check the 22 digests on
every run. Keep hardware, compiler, input and worker count fixed.

```bash
for name in auto tuned; do
  test -s "$run/$name/$slot.json"
  CQ_DATALOG_FORMULAS="$run/$name" cargo build --locked --release \
    -p polonius-mini --bin polonius-mini
  cp target/release/polonius-mini "$run/$name.bin"
done
sample() {
  "$run/$1.bin" "$DATA" --digests "$run/reference.tsv" |
    awk -v name="$1" '$1 == "mini_evaluation_seconds" {print name, $2; seen=1}
                      END {if (!seen) exit 1}'
}
for name in stock auto tuned; do sample "$name"; done  # warm-up, not recorded
for i in {1..7}; do
  if (( i % 2 )); then order=(stock auto tuned); else order=(tuned auto stock); fi
  for name in "${order[@]}"; do sample "$name"; done
done > "$run/seconds"
for name in stock auto tuned; do
  awk -v n="$name" '$1 == n {print $2}' "$run/seconds" |
    sort -n | awk -v n="$name" 'NR == 4 {print n, $1, "s median"}'
done
```

`mini_evaluation_seconds` includes input binding, the fixed point and output
collection; it excludes parsing, compilation and digest checks. Keep the
lowest **repeatable** median within your memory budget (the runner also
prints `vm_hwm_kib`). Keep the incumbent if the difference is within run-to-run
noise. Confirm on a second representative input before adopting a general
policy. Preserve the winning binary, report, schedule, input identity, profile
and samples together. To reuse the binary, run it directly on compatible
facts; setting `CQ_DATALOG_FORMULAS` at runtime does not change it.

## Where planning happens

To develop a compiler optimization rather than tune a rule, see [scheduling compiler passes](doc/pipeline.md#scheduling-compiler-passes). An offline graph can introduce a private IR and return to the same checked interface. Ordinary queries do not need a graph or a new dependency.

SRDatalog decides which rule variants run, which delta drives them and which layouts survive between rounds. [Fork](frontends/datalog/passes/fork/src/lib.rs) records a separate MiniLinq query and pipeline for each rule variant. A pipeline can select a different relational planner or supply checked order advice for that query only. Conflicting advice is rejected, not silently merged.

The [offline planner](planning/planners/cost/src/cost/formula.rs) builds a `pipeline { ... }` program separately from the rules. For example, two delta variants of one recursive rule can use different join orders and [parallel scan policies](planning/planners/cost/src/cost/formula/parallel.rs). Storage and Fork receive the same variant mapping. Changing those choices does not require rewriting the query.

Planner authors compose passes in Rust with MiniLinq's [typed routes and choices](https://github.com/lian-project/mini-linq/blob/7503cfacb5b552df53de22622a5c4baecd818f48/compiler/cq-stage/src/route.rs). `Route<A, B, O>` connects input and output languages while retaining the observation `O` the consumer requires. `Choice::or` replaces the first alternative only when both costs are known and the second is cheaper. Shared work such as building one index for several rules must be priced jointly. The selected pipeline runs through the [pass protocol](https://github.com/lian-project/mini-linq/blob/7503cfacb5b552df53de22622a5c4baecd818f48/doc/formal/composition.tex) and [Datalog checks](doc/formal/datalog.tex). A low cost is not proof that a rewrite preserves answers.

MiniLinq owns join planning, the reusable cost model, physical operators and GPU storage. SRDatalog owns recursive cost integration, round scheduling, admission and specialized bit-vector closure and union/project kernels. A standalone MiniLinq query does not load this engine.

A private transitive closure used only to ask which vertices reach themselves can run as [cycle membership](frontends/datalog/languages/dl-round/src/cycle.rs). A self-loop counts, an empty path does not. An observable closure still needs ordinary rounds. See the [relational proof](doc/formal/proofs/routes/Diagonal.v); run `make -C doc/formal proofs` with Rocq installed.

## Contributing

Run the checks for the affected boundary from the repository root:

```sh
python3 tools/check_sources.py  # Python 3.11+; checks all three lockfiles and planning kernel dependencies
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
