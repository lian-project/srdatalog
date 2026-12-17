# Full DOOP translation

[Query Catalog](https://github.com/lian-project/queries/blob/main/catalog/doop.md) · [All applications](../README.md)

[Translate](translate.py) an external DOOP program, then [run the comparison](bench.py). Context-insensitive, object-sensitive and call-site-sensitive programs are distinct entries. [Source loader](source.py) · [Answer oracle](oracle.py) · [Smaller workloads](../doop).

With `--gpu --advice plans.json evidence.json INPUT_HASH`, pass `--schedule strategy.dl` instead of numeric `--tuning constraints.json`. Use the same schedule as `cq-cost plan` for the captured GPU stage. Repeat `--bind SITE=ARM` to pin named choices, for example `--bind extend::execution_model=stream`. The planner ranks the remaining alternatives deterministically as `cq-cost plan` does; pin more choices if there are over 64 plans. `--profile history.json` works with either mode.
