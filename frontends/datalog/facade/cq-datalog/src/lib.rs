//! Insert-only Datalog implemented above the ordinary MiniLinq compiler.
//!
//! Each stage has its own checked language: Source, Strata, Seminaive,
//! Storage and Round. The terminal printer executes ordinary CQ holes against
//! borrowed hosts and admits each candidate by an anti-join with its
//! relation's canonical layout (an ordinary all-column-keyed layout) and
//! insert-if-absent into that layout's NEW version for the round.
//! Datalog owns its pipeline configuration without changing core CQ planning.
//!
//! Consumers declare direct `mini-linq` and `cq-storage` dependencies, just as
//! ordinary generated CQ programs do. Fx is supplied through this facade;
//! no direct `rustc-hash` dependency is needed for the default pipeline.
//!
//! ```
//! let edges = [(0_i32, 1_i32), (1, 2), (2, 3)];
//! let seeds = [(0_i32,)];
//! let result = cq_datalog::datalog! {
//!     struct Reachability;
//!     relation Edge(x: i32, y: i32) = (edges);
//!     relation Seed(x: i32) = (seeds);
//!     relation Reach(x: i32);
//!     output Reach;
//!     Reach(*x) :- Seed(x);
//!     Reach(*y) :- Reach(x), Edge(x,y);
//! };
//! assert_eq!(result.into_iter().collect::<std::collections::BTreeSet<_>>(),
//!     [(0,), (1,), (2,), (3,)].into_iter().collect());
//! ```
//!
//! An optional named `pipeline { ... }` selects Datalog phases:
//! `surface = [..]; stratify = pass; specialize = pass; seminaive = pass;`
//! `storage = pass; storage_rewrites = [..]; fork = pass; round = [..];`
//! `print = pass;`. `specialize` (DL-Specialize) turns constant and repeated-
//! variable atoms into view relations; Storage, Round and the printers keep
//! each view as filtered layouts maintained in its base's publication.
//! Omitted phases use the base defaults, including `surface_if_let`.
//! `surface = [];` explicitly disables surface expansion.
//! The offline cost planner can emit `stratify(shared_filters("source hash",
//! "target hash"))` to share a recursive input filtered by a fixed relation
//! across rules. Only for A/B measurements, request the checked alternative
//! with `stratify = ::cq_datalog::passes::stratify(shared_filters(force));`.
//! Maintenance and extra rounds can outweigh fewer probes. This precedes
//! specialization and plan advice: clause positions refer to the factored
//! rules. Programs with round observers retain the original rules.
//! Select the embedded CQ compiler with `cq = pipeline { plan = pass; ... };`
//! inside that configuration. Its resolved queue is recorded on each hole.
//! Embedded holes default to `sequence`, `sequential`, and `translate_pull`
//! after Structures representation and vectorization. Custom Sequence terminals
//! explicitly select `sequence` and `grade` in their CQ configuration;
//! terminal-only custom choices retain Structures input.
//! [`DatalogConfiguration`] exposes the same resolution to Rust callers.
//!
//! Each rule hole records `consumer canonical`: its result belongs to exactly
//! one checked admission owner for its head relation. Frozen-key holes have
//! their own canonical key-set consumer. Every CQ input is unconditionally a
//! set of distinct complete rows. Raw IO deduplicates before this boundary;
//! Datalog binding inserts each input set into its relation's layouts.
//! Round checks admission owners, host origins and layout maintenance directly
//! from the supplied records; it never regenerates Fork's output to justify
//! these obligations. Opaque providers must still obey their recorded
//! collection, membership and maintenance laws.
//!
//! Raw CQ entry remains fact-free; Fork records facts in the selected lower
//! argument packet. `Hole.lower` records that invocation's ordinal, and Round
//! checks its parsed context exactly equals `Hole.facts`. Fork's explicit
//! `lower = N` argument selects a custom lowering invocation by ordinal;
//! custom flat queues must declare that owner explicitly.
//! The named CQ `plan` phase is recorded as `Hole.plan`; custom flat fork
//! queues supply `plan = N`. Authored Datalog order requires that owner with
//! empty planner arguments; incompatible advice is rejected, never skipped.
//! Checked scan renaming updates declared relational evidence while preserving
//! consumer context. Once recorded in Physical, that context travels in an exact
//! explicit `context { consumer = canonical };` envelope.
//! Reentering a factful CQ IR requires that envelope: missing or extra facts
//! are rejected, and matching pass arguments do not replace it. Per-hole
//! rewrites and both pull and push terminals preserve this checked boundary.
//! Sharded execution also preserves owners and facts; candidate buffers do not
//! become new set boundaries, and shard admission remains responsible for
//! full-row uniqueness before publication.
//! Parallel execution may record `ShardCertificate.self_dedup = Some(per_task)`
//! to deduplicate candidates within each task before global admission.
//! Partitioned scans repeat the policy in `Execution.self_dedup`, checked only
//! with `rayon_sharded`; a rule without a partitionable scan is one task.
//! Frozen-key holes are excluded. The task-local collector uses `HashTable<usize>`
//! indices into an owned `Vec`, shares the admission hasher, preserves first
//! occurrence order, and returns that vector without row cloning or CQ
//! result canonicalization. The collector alone does not eliminate retained pull
//! result materialization; checked push selection streams into it directly.
//! These checked realization records erase without changing the CQ or context
//! facts. The optimization is never the canonical owner: cross-task duplicates
//! and old rows still require global admission. Sequential execution has no
//! such annotation or local dedup state.
//!
//! Opt into bounded frozen-filter materialization with
//! `arguments { hoist_invariants; };` before the named pipeline or program.
//! Each frozen positive atom of a recursive rule that follows a changing
//! occurrence and filters (a closed selection constant such as `meta.load`, or
//! a locally bound frozen negation) becomes a helper computed once in an earlier
//! stratum; frozen joins are never materialized, so each helper is bounded by its
//! input. The checked transformation runs between Strata and Seminaive, before
//! semi-naive expansion. Direct `passes::seminaive!` entries accept the same
//! argument. The `hoist-invariants` Cargo feature enables this policy by default;
//! ordinary CPU builds retain the unmodified scheduling policy.
//!
//! Per-rule join orders use CQ `plan(order(...))` selectors on labelled rules.
//! A rule is labelled as `Label: head :- body;`. The seminaive pass accepts
//! `plan(Label, order(R, S@2, ...));` for every version of a rule and
//! `plan(Label, delta(R@k), order(...));` to override one semi-naive version.
//! Selectors count original rule-body clauses from zero, including guards
//! and bindings, never clauses inserted by CQ normalization. Named whole
//! atoms run first; unnamed atoms retain written priority.
//! Whole atoms may cross checks and bindings if all their inputs are available.
//! Only orders with partial reads are confined to the first contiguous positive
//! interval. Unadvised versions keep `driver(..)` and their original CQ planning behavior.
//!
//! Step entries use the same CQ syntax: `R@k(bound_columns)` is a lookup,
//! a partial read introducing one variable is a VariableAtATime subatom, and `R@k` is
//! the full read. Every named partial occurrence needs an explicit full read.
//! For example `plan(Step, order(R@0, S@1(y), S@1, T@2));`.
//! Add exact intersection sites with
//! `plan(Step, order(...), min_driven(S@1, T@2));`; multiple `min_driven(...)`
//! sites are accepted. This requires a direct `cq-rewrites` dependency.
//! Step/site advice preserves occurrences with CQ `no_reduce`, and runs the
//! ordinary WF-VO, selected CK-LookupExpand, PH-MinDriven and PH-KeyProjection checks.
//! Unsupported backend decisions fail rather than falling back silently.
//! GPU experiments preserve these orders with `cq_gpu_sequence::decompose`
//! in the decomposition phase; Sequence does not replan relational decisions.
//!
//! Admission placement (ADM-InPlan): a planned CPU hole automatically
//! anti-joins its candidates with the head's committed canonical layout inside
//! its plan (`!C(x̄)`) when recorded fan-out follows the written head-binding
//! level. CQ schedules that negation after the actual bindings, even if reads
//! reorder. Otherwise the committed probe stays at admission. In-plan
//! admission keeps the round-local insert-if-absent.
//! `plan(Label, difference(at_merge));` explicitly keeps the committed probe at admission;
//! `plan(Label, difference(at(level k)));` pins the in-plan read after the
//! k-th positive read (1-based, at or after the read binding the last head
//! variable; needs a planning invocation). `difference(..)` combines with
//! `delta(..)`, `order(..)` and `min_driven(..)`, and `order` is optional when
//! it is given. GPU Datalog records `admit` for every hole and rejects
//! `difference(at(..))`.
//!
//! Select streaming push holes with
//! `cq = pipeline { print = ::cq_datalog::passes::print_push; print_input = structures; };`.
//! Rule answers are passed directly to canonical admission, and negation keys
//! directly to their key-set provider, without a printer-owned result buffer.
//! The default registry recognizes both pull and push terminals; custom paths
//! declare their interface with `terminals = [my::printer => push];`.
//! A checked Round rewrite may change a hole's interface together with its
//! pipeline and lowering ordinal, but the selected terminal must match the
//! unchanged registry. It cannot add registry entries or alter the hole's
//! context facts, canonical owner, or CQ meaning.
//! Parallel partition selects push for rule holes whose terminal is exactly
//! registered `::mini_linq::passes::translate_pull` with empty arguments, provided
//! `::cq_datalog::passes::print_push` is also registered. It preserves custom
//! terminals, authored terminal arguments, and all frozen-key holes. This
//! applies with or without task-local deduplication, including no-scan rules.
//! The partition checker restores only that allowed terminal/interface change
//! before requiring exact erased correspondence; it never changes the registry.
//! Parallel and phase-timed execution retain their explicit candidate storage.
//!
//! Datalog defaults to unkeyed Fx hashing for layout maps and key sets (the
//! canonical layouts included) and negation key sets. Checked context facts eliminate
//! dedup representations in the generated rule holes, so the default queue
//! installs no CQ dedup retype rewrite.
//! This assumes trusted inputs: Fx is not collision-attack resistant.
//! For adversarial input, select keyed hashing at the Storage boundary; Storage
//! records negation key-set providers, which fork copies into Round:
//! ```ignore
//! pipeline {
//!     storage_rewrites = [cq_datalog_hasher::hasher(keyed)];
//! }
//! ```
//! Explicit `hasher(fx)` remains available. CQ canonical
//! boundaries use sort strategies rather than retypable set providers; discharged
//! holes require no additional canonicalization strategy.
//!
//! Round evaluation waves can be selected with a direct `cq-datalog-schedule`
//! dependency and `round = [cq_datalog_schedule::schedule(by_head)]`.
//! Advice `whole` groups all holes in each phase, `per_hole` uses singleton
//! waves, and `by_head` groups holes by their output relation. Explicit advice
//! such as `strata(0 { seed [0] step [0] [1] })` replaces only the listed
//! components. Every wave reads the committed snapshot; progress stays
//! synchronous and answers are unchanged.
//!
//! Resume authored IR at its next pass, not at a separate front-end macro:
//! `cq_datalog::passes::seminaive! { pipeline {
//! cq_datalog::passes::storage, cq_datalog::passes::fork,
//! cq_datalog::passes::print_rounds }; <strata program> }`.
//! For authored Seminaive text, enter [`passes::storage!`] instead.
//! Every direct entry accepts `arguments { ... }; pipeline { ... }; <IR>`.
//! Storage records full and delta layouts separately; a derived, returned or
//! negated relation's canonical layout is one of its full layouts keyed by
//! every column, any other input names an ordinary read layout, and every layout
//! keyed by all columns is a payload-free `HashSet` by default.
//! Full layouts, the canonical one included, receive per-admitted-row
//! insertions. Each demanded delta
//! layout is batch-built once at seed publication and once at every subsequent
//! publication, replacing the previous run even when the new delta is empty.
//! The next round's holes share that immutable grouped host rather than
//! building private indexes. Keyed delta reads and later zero-key probes use
//! these layouts; only a first-position unkeyed delta remains a `Vec` scan.
//! Neither layout selection nor publication reorders written atoms or guards.
//!
//! The opt-in `phase-timing` Cargo feature is for profiling, not normal builds.
//! It prints per-round `evaluation_ns`, `admission_ns`, and `publication_ns` to
//! stderr. The named default fork records `timing = phases;` in Round.
//! To separate those phases it materializes candidates; use an uninstrumented
//! build for regression measurements. Direct pass entries select timing with
//! explicit fork arguments, independently of the named entry's defaults.
//!
//! `output A, B;` returns a tuple of owned `Vec::IntoIter`s in the written
//! output order, even when dependency order differs. One output still returns
//! its owned iterator directly. Outputs must be distinct declared EDBs or IDBs.
//! EDB outputs are deduplicated and cloned into owned rows without consuming
//! their host bindings. An EDB-only program does not require any rules.
//! Literals in positive atoms use CQ's filtered-relation occurrences, including
//! string literals against `String` columns. All heads, including recursive
//! heads, accept Rust expressions and body `let` bindings (for example
//! `Path(*x, *z, *length + 1)` with a preceding `where length < 10` predicate).
//! A `String` head constant is written `"java.lang.String".to_owned()`, while
//! an `&'static str` column can return a literal directly.
//! Relational selections use `where` with bare query variables, for example
//! `where x == y`, `where x >= 2`, or `where x != constants.excluded`.
//! Closed Rust operands are evaluated once on the host. Row-dependent calls,
//! arithmetic, and string methods remain opaque Rust `if` expressions.
//! Bodies also accept `for pattern [: ItemType] in expression`, using an irrefutable Rust
//! pattern and a pure finite `IntoIterator`, for example
//! `Reach(next) :- Reach(x), where x < 4, for next in [*x + 1, *x + 1];`.
//! Generated bindings are available to later clauses and heads, as with `let`;
//! duplicates collapse at Boolean insertion. Rust expressions are pure and
//! total by premise and are placed wherever their free variables are bound;
//! they do not impose a written-order chain.
//! Refutable patterns use `if let pattern = expression`, for example
//! `Value(x) :- Optional(o), if let Some(x) = *o;`. A failed match drops the
//! valuation; a successful match makes every pattern binding available to
//! later clauses and recursive or non-recursive heads. Patterns without
//! bindings, such as `if let Kind::A = *kind`, act as filters.
//! This is Datalog-only sugar for `for (bindings, ...) in match expression {
//! pattern => Some((bindings, ...)), _ => None }` (using qualified `Option`
//! variants); no bindings use `Some(())` and `for ()`. It inherits generators'
//! purity, totality, and free-variable placement premises. The default surface
//! pass lowers it before the
//! Source contract; Source and every subsequent checked IR contain only the
//! ordinary `for` form.
//! Termination is the caller's responsibility: copying positive-atom columns
//! preserves a finite domain, but computed recursive values can grow without
//! bound even when every individual generator is finite. Evaluation runs until
//! no new tuples are admitted; a divergent run
//! does not produce a denoted result. Rust expressions must be total and pure
//! for the least-fixpoint interpretation to apply.
//! Rust keywords used as logical names must be renamed (`type_`, `super_`,
//! `ret`) or use a legal raw identifier such as `r#type`.
//!
//! `!Modifier("abstract", method)` filters the completed input by its constant
//! columns and projects only distinct bound variables. Repeated-variable
//! equalities, as in `!Pair(x,x)`, are checked while preparing the key set, not
//! at each rule invocation. Identical projections, constant filters and equality
//! patterns share one borrowed key set per stratum, outside recursive rounds.
//! Wildcards are omitted; an all-constant/wildcard atom uses an existence key.
//! Rule holes declare the completed borrowed key set as a CQ input and use
//! `!K(args)`, lowered to an anti-join with native host membership rather than a
//! Rust membership guard. An existence key is read as `!K(_)`. No key set or
//! membership index is rebuilt per hole invocation.
//! Closed Rust expressions such as `symbol("abstract")` are also supported;
//! parenthesize a captured constant name to distinguish it from a logical variable.
//! Key-hole literals remain in their atom and become occurrence constants.
//! Nonliteral constant expressions compare after scanning the completed relation,
//! so an owned value such as `String::from("static")` is not moved through a
//! fanout iterator closure. Only borrowed variable columns enter the key set.
//! Negative constants cannot reference rule-local bindings or opaque macros.
//!
//! # Oracle and performance commands
//!
//! Run from the repository root, one command at a time. Select the sequential
//! Datalog consumer group explicitly rather than the entire shared workspace:
//!
//! ```sh
//! packages="-p cq-datalog -p cq-datalog-configuration -p cq-datalog-macros
//! -p cq-datalog-support -p cq-datalog-surface-if-let -p cq-datalog-stratify
//! -p cq-datalog-seminaive -p cq-datalog-storage -p cq-datalog-hasher
//! -p cq-datalog-schedule -p cq-datalog-fork -p cq-datalog-print-rounds
//! -p cq-datalog-print -p cq-datalog-testkit -p cq-datalog-test-passes
//! -p cq-lang-datalog-source -p cq-lang-datalog-strata -p cq-lang-datalog-seminaive
//! -p cq-lang-datalog-storage -p cq-lang-datalog-round -p datalog-oracle
//! -p oracle-shared -p oracle-ascent -p oracle-mini -p oracle-mini-keyed
//! -p datalog-doop -p doop-shared -p doop-ascent -p doop-mini -p doop-mini-keyed
//! -p datalog-ddisasm"
//! cargo test $packages --locked
//! cargo run --release --locked -p datalog-oracle -- golden
//! cargo run --release --locked -p datalog-oracle -- golden --write
//! cargo run --release --locked -p datalog-oracle --features counters -- counters
//! cargo run --release --locked -p datalog-oracle -- bench
//! cargo test $packages --all-features --locked
//! cargo test --locked -p cq-datalog --features counters --test counters -- --nocapture
//! cargo run --release --locked -p cq-datalog --features counters --example layout_mismatch
//! ```
//!
//! CSV goldens are generated by sequential Ascent, not by this compiler.
//! The default golden command compares complete canonical CSV bytes; only the
//! explicit `--write` flag replaces checked-in files. Correctness tests compare
//! full answer sets against Ascent and a feature-local naive evaluator.
//! Golden encoding and byte comparison use `cq-testkit`'s public helpers.
//! The `golden` feature enables those helpers without requiring DuckDB.
//!
//! Counters are opt-in; `bench` rejects counters-enabled builds. Counters describe
//! the ordinary CQ runtime: Datalog-owned fast-hashed full-layout insertions
//! (canonical layouts included) and delta-run batch builds are not counted as core
//! index builds. Compatible borrowed keys probe both grouped host kinds
//! natively; counter regressions require zero per-hole fallback builds.
//! `layout_mismatch` measures native host probing versus a fallback for the
//! other column, checking identical complete answers in both cases.
//! Benchmarks use sequential Ascent and five-run medians; inputs are loaded
//! before timing, evaluation includes index construction, and canonical answer
//! sorting occurs after timing. Build first and do not compile concurrently
//! with a timing run.
//! Rule holes retain their projected heads; widening them is unnecessary.
//! Checked `consumer canonical` facts assign the returned set boundary to
//! admission, eliminating unnecessary per-hole result canonicalization and
//! `return canon`. Discharged host facts also let CQ infer uniqueness from
//! canonical inputs. Internal canonicalization needed by intermediate operators
//! remains; this is not an instruction to erase every deduplication operation.
//!
//! # DOOP engine features
//!
//! The `datalog-doop` package retains the `doop` CLI. Its default Cargo features
//! enable all three engines: `mini`, `mini-keyed`, and `ascent`. For a single-engine
//! build, disable defaults and explicitly select the matching engine feature:
//!
//! ```text
//! cargo run --release --locked -p datalog-doop --no-default-features --features mini -- /tmp/doop-data/cassandra --engine mini
//! cargo run --release --locked -p datalog-doop -- /tmp/doop-data/cassandra --check
//! ```
//!
//! `--check` requires all three comparison features (`mini,mini-keyed,ascent`);
//! selecting only one engine cannot provide the full comparison.
//! `doop/shared` (`doop-shared`) owns facts, interning, loading, the common
//! harness, and engine-source macros without instantiating a heavy engine.
//! Separate `doop/engines/{mini,mini-keyed,ascent}` crates (`doop-mini`,
//! `doop-mini-keyed`, and `doop-ascent`) instantiate the engines. CLI features
//! select those optional dependencies; `phase-timing` forwards instrumentation
//! only to enabled engines rather than enabling additional engines.
//! Fetch published facts with `python3 applications/doop/fetch.py cassandra`
//! from the repository root; generated facts remain outside the repository.

pub use cq_datalog_configuration::DatalogConfiguration;
pub use cq_datalog_macros::datalog;
pub use cq_datalog_macros::{plan_template, with_plan};
#[cfg(feature = "planner-calibration")]
pub use cq_cost::calibration;
pub use cq_lang_datalog_seminaive as seminaive;
pub use cq_lang_datalog_round as round;
pub use cq_lang_datalog_source as source;
pub use cq_lang_datalog_storage as storage;
pub use cq_lang_datalog_strata as strata;
pub use rustc_hash;

/// Codegen partitioning helpers used by the terminal printer.
///
/// Rustc ignores modules nested in functions when assigning codegen units.
/// These module-level definitions give captured printer bodies distinct homes.
#[doc(hidden)]
pub mod __codegen {
    macro_rules! partitions {
        ($($name:ident),* $(,)?) => {$(
            pub mod $name {
                #[inline(never)]
                pub fn run<T, R>(storage: T, evaluate: impl FnOnce(T) -> R) -> R {
                    evaluate(storage)
                }
            }
        )*};
    }
    partitions!(
        partition_0,
        partition_1,
        partition_2,
        partition_3,
        partition_4,
        partition_5,
        partition_6,
        partition_7,
        partition_8,
        partition_9,
        partition_10,
        partition_11,
        partition_12,
        partition_13,
        partition_14,
        partition_15,
    );
}

/// Direct checked entries, each consuming its source IR and a continuation.
pub mod passes {
    pub use cq_datalog_macros::{
        fold_projection, fork, seminaive, lower_valuation, print_rounds, restore_physical, restore_structures, min_driven_before,
        specialize, storage, stratify, surface_if_let, unfold,
    };
    pub use own_push::push_into as print_push;
}
