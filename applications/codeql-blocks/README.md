# CodeQL control flow

[Query Catalog](https://github.com/lian-project/queries/blob/main/catalog/control-flow.md) · [All applications](../README.md)

[Blocks](gpu/ql/Blocks.ql) and [DominanceEdges](gpu/ql/DominanceEdges.ql) export C++ control-flow relations. Read the [block rules](../../planning/planners/portfolios/datalog/codeql_gpu.rs), [ancestor closure](gpu/src/linear.rs.in) and [GPU runner](gpu/src/main.rs). The [SSA and Stage 1 programs](https://github.com/lian-project/queries/tree/main/codeql) live in the Queries repository.

Run `codeql-blocks-gpu ENCODED_DIR linear|stride|contract|all [REPS]` to load the graph once and rotate the selected plans between repetitions. By default the runner materializes the answers and checks every row against CodeQL on each plan's first run.

For a counts-only comparison, build `codeql-blocks-gpu` with `--features counts` and run, for example, `codeql-blocks-gpu ENCODED_DIR all 3`. The runner reports all nine named output sizes without downloading the answer rows or reading reference outputs. It fails if any plan or repetition differs from the first run. Equal counts do not prove equal answers.
