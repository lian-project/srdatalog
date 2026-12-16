# Application queries

Choose a program to see its inputs, outputs, rules and runners in the [query inventory](https://github.com/lian-project/workloads/blob/main/catalog/README.md). The same query can run on different engines; plans are not separate analyses.

| Application | What to read |
| --- | --- |
| [CodeQL control flow](codeql-blocks/) | [Blocks](codeql-blocks/gpu/ql/Blocks.ql) and [DominanceEdges](codeql-blocks/gpu/ql/DominanceEdges.ql) export C++ control-flow relations. |
| [DOOP points-to analysis](doop/) | [Micro rules](doop/shared/src/mini_engine.rs) consume Java facts. |
| [Full DOOP translation](doop-full/) | [Translate](doop-full/translate.py) an external DOOP program, then [run the comparison](doop-full/bench.py). |
| [ddisasm slice](ddisasm/) | Read the [Datalog rules](ddisasm/src/mini_engine.rs) and [comparison driver](ddisasm/src/main.rs). |
| [Full ddisasm translation](ddisasm-full/) | [Generated rules](ddisasm-full/src/generated.rs) come from the [translator](ddisasm-full/translate.py). |
| [Polonius borrow checking](polonius/) | The [Naive rules](polonius/shared/src/mini_engine.rs) consume [Rust facts](polonius/shared/src/loader.rs). |
| [Correctness programs](oracle/) | Start with [named programs](oracle/shared/src/programs.rs) and the [comparison harness](oracle/src/harness.rs). |

[CodeQL SSA and Stage 1](https://github.com/lian-project/workloads/tree/main/codeql) are standalone consumers of this engine.
