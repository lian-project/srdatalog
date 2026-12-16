# DOOP points-to analysis

[Query inventory](https://github.com/lian-project/workloads/blob/main/catalog/doop.md) · [All applications](../README.md)

[Micro rules](shared/src/mini_engine.rs) consume Java facts. The [sequential](src/main.rs), [parallel](parallel) and [GPU](gpu) drivers share that program. The alternative [default](srd/src/generated_default.rs) and [field-flow](srd/src/generated.rs) translations have different output schemas. See also [full DOOP](../doop-full).
