# Full DOOP translation

[Query Catalog](https://github.com/lian-project/queries/blob/main/catalog/doop.md) · [All applications](../README.md)

[Translate](translate.py) an external DOOP program, then [run the comparison](bench.py). Context-insensitive, object-sensitive and call-site-sensitive programs are distinct entries. [Source loader](source.py) · [Answer oracle](oracle.py) · [Smaller workloads](../doop).

With `--gpu --advice plans.json evidence.json INPUT_HASH`, use the same `--schedule strategy.dl` as `cq-cost plan` for the captured GPU stage. Omit the schedule for automatic planning. Repeat `--bind SITE=ARM` to pin named choices. The planner ranks the remaining alternatives deterministically as `cq-cost plan` does; pin more choices if there are over 64 plans. `--profile history.json` works with or without a schedule.
