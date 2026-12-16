# CodeQL control flow

[Query inventory](https://github.com/lian-project/workloads/blob/main/catalog/control-flow.md) · [All applications](../README.md)

[Blocks](gpu/ql/Blocks.ql) and [DominanceEdges](gpu/ql/DominanceEdges.ql) export C++ control-flow relations. Read the [block rules](../../planning/planners/portfolios/datalog/codeql_gpu.rs), [ancestor closure](gpu/src/linear.rs.in) and [GPU runner](gpu/src/main.rs). The [SSA and Stage 1 programs](https://github.com/lian-project/workloads/tree/main/codeql) live in Workloads.
