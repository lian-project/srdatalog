# SRDatalog rule conformance

[Detailed conformance](conformance/datalog.md) compares written premises,
source checks and invariants. The [paper](compiler.tex) includes the
[incremental model](incremental.tex) and [compiler contracts](datalog.tex).
The [inventory](rules.tsv) maps implementation rules to unique local source
markers; abstract rules have no implementation claim.

From a Git checkout, run `python3 doc/formal/check.py` or `make -C doc/formal check`.
The gate follows the published TeX inputs, checks the rule inventory, local
conformance citations and statuses, and validates both [design anchors](DESIGN-ANCHORS.tsv)
and [decode markers](DECODE-SITES.tsv). Neither a sibling checkout nor a GPU is
needed. `make -C doc/formal pdf` uses latexmk to build `build/compiler.pdf`.
These checks do not establish compiler correctness or execute any query.

MiniLinq owns the [shared laws and proofs](https://github.com/lian-project/mini-linq/blob/main/doc/formal/README.md), including
CQ ordering, bounded CQ recursion, support, batch admission, snapshot reads,
compaction, device packing and launch occupancy. SRDatalog supplies the
recursive strategies and their checked consumption of those contracts.
Links to MiniLinq are references, not files read by this gate.

## Compiler calculus

Run `make -C doc/formal proofs` from SRDatalog. The calculus is an executable,
intrinsically typed language embedded in Rocq, not a specification inferred
from Rust. Its theorem is about **all** terms of an admitted signature, not
just the examples below. Pure terms, implementation relations and owned
commands use different judgments; equalities do not cross these boundaries
automatically.

### 1. Terms and equality

A signature supplies a set of sorts and a family of generators `Op A B`.
[Terms](proofs/calculus/Language.v) have this grammar, with `p ;; q` read
left to right:

```text
A, B ::= atom s | one | A ** B
p, q ::= prim op | ident | discard | first | second | p ;; q | fan p q
```

`Tm Op A B` means a term returning `B` with free variables in context `A`.
A model interprets each sort as a type and each generator as a total
function. `one` denotes the singleton, `**` a product, `fan p q` the pair
of results on the same input. Equality is pointwise, not syntactic identity.
The cartesian laws justify copying and discarding **values**. They would
not justify duplicating a destructive update, a launch or an allocation.

Substitution is precomposition. `bind r t = fan ident r ;; t` evaluates the
body in an extended context. Under a binder `lift s` acts on the old
context and keeps the newest variable. `subst_bind` proves
`s ;; bind r t ≃ bind (s ;; r) (lift s ;; t)`. This is a first-order let,
not a general recursive or higher-order binder.

A [presentation](proofs/calculus/Equations.v) adds typed equations `L`.
`Derives L A B p q` closes these under equivalence, typed one-hole contexts
and equalities valid in every model of the signature. `sound` requires a
proof that the particular model satisfies all generators of `L`. A false
law cannot be used to certify a compiler for a model that violates it.

An [interpretation](proofs/calculus/Interpretation.v) replaces operation
symbols with terms on the same sorts. `fuse` proves that successive
expansions compose by substitution, with **syntactically identical**
results. `Sum` combines signatures sharing sorts without shadowing;
`conserveLeft` and `conserveRight` preserve each included expansion.
This is not permission to add arbitrary equations: `transport` requires
the interpreted target models to satisfy the source laws.

### 2. Rewriting and choice

A [script](proofs/calculus/Strategy.v) is indexed by its *actual input term*.
Its meaning is a finite, nonempty binary tree of terms, not a mutated plan.

| Form | Meaning |
|---|---|
| `stay p` | Offer `p`. |
| `rewriteBy d` | Offer the right side of an equality proof whose left side is the input. |
| `branch l r` | Keep both alternatives on the same input. |
| `within k s` | Run `s` at the typed hole and plug each result back into `k`. |
| `andThen s k` | Replace each leaf `q` by the results of `k q`. |

`derives_all` proves every leaf equal to the input in the presentation.
[Manual selection](proofs/calculus/Alternatives.v) follows an exact path;
a prefix or a trailing instruction fails. Paths are relative to the given
tree, not stable identifiers across changed strategies. `best` minimizes
any natural-number price of the **whole** target, choosing the left branch
on ties. `minimum` proves optimality only over the offered tree. Neither
search completeness nor accuracy of the estimate follows. Exhaustive
enumeration can be exponential.

### 3. Representation change

A [translation](proofs/calculus/Translation.v) maps each source sort `s`
to a target interface `F s`, possibly a product. A relation `R` connects
source and target values of each sort and lifts componentwise to products.
For every generator `o : A → B`, each offered realization `u` must prove

```text
R_A(x, y)  ⇒  R_B(⟦o⟧ x, ⟦u⟧ y).
```

`fundamental` extends this obligation by induction to all terms, taking the
product of alternatives at different occurrences. `plans` combines it with
script soundness: every compiled leaf implements the original term.
`stages` composes representation relations through an existential intermediate
value. A simulation alone says nothing about whether related inputs exist;
a concrete encoder must establish that separately. It also does not equate
two target programs syntactically or predict their running times.

### Worked extension

[Logical](proofs/calculus/Logical.v) defines ordered streams and semijoins.
Selection on a left row commutes with membership filtering; the proof
preserves order and duplicates. [Indexed](proofs/calculus/Indexed.v) defines
a separate machine with scans, bitmap probes and a proved bitmap builder.
Neither imports the other. [SemiJoin](proofs/calculus/SemiJoin.v) supplies
the relation, encoder and compilation clauses. A right table is a pair of
keys and an agreeing bitmap; the bitmap is already built at query entry.
The example chooses how to **read** it, not whether to build or maintain it.

The script branches on pushing selection under the inner of two semijoins.
Each join independently offers a scan and a probe, yielding eight programs.
`mixed` and `reversed` compute two different combinations under different
input prices and compare each automatic winner with the exact manual term.
`results` proves equality of output lists for every input and every price.
The estimator is a second interpretation of the physical syntax, not part
of the correctness argument.

### 4. Owned effects and reordering

[Commands](proofs/calculus/Resources.v) are partial state transformers
`X × H → option (Y × H)` with a locality proof. The store `H` is threaded
separately; `fan` can copy an input value but cannot fork an owned store.
`liftPure` embeds a term without changing the store. `sequence` threads
the resulting store into the next command; `loop` repeats a command up to
a bound, failing rather than returning an unfinished answer.

Write `h ⊕ r = w` for a disjoint split of the store. Locality requires

```text
c(x,h) = Some(y,h')      h ⊕ r = w
──────────────────────────────────────────────────
∃ w'. c(x,w) = Some(y,w')  and  h' ⊕ r = w'.
```

`frame` lifts a total-correctness triple from an owned fragment to any
disjoint invariant. Failure on a fragment need not persist on a larger
store. In the exclusive partial-map instance, `exclusive` rules out two
owners of one cell. `commute` permits reordering **when each command
succeeds on its own disjoint fragment**. Both serial orders produce the
same respective results and pointwise equal final stores. This proves
neither arbitrary parallel execution nor hardware memory ordering.

### 5. Recursive semantics and legal driver changes

[Iteration](proofs/calculus/Iteration.v) formalizes the inflationary
[reference semantics](incremental.tex) for one positive component. Facts
can carry relation tags. With seed `S` and monotone `F` satisfying
`F(∅) = ∅`, the reference starts at `∅` and iterates
`G(R) = R ∪ S ∪ F(R)`. The owned state starts at `(S,S)`.

A driver `D` reads a committed snapshot `R` and its delta `Δ`. Its contract
is **coverage**, not equality with a full scan:

```text
R = old ∪ Δ   ⇒   F(R) = F(old) ∪ D(R,Δ)
fresh = D(R,Δ) ∖ R
publish(R,Δ) = (R ∪ fresh, fresh)
```

The history invariant includes `F(old) ⊆ R`. Thus admission erases the
difference between already-accounted-for derivations. `round` proves
agreement with the reference at every step and freshness against the
previous committed set. `quiescent` and `least_fixed` establish leastness,
not merely stability.

[Positive](proofs/calculus/Positive.v) derives coverage for a finite family
of witnesses per possible fact. A witness lists the recursive premises of
a valuation whose fixed inputs have passed. It may repeat a premise or
overlap other witnesses. The delta driver requires every premise in `R`
and at least one in `Δ`. Nonrecursive valuations belong to the seed. This
is set semantics; candidate multiplicities and work are not preserved.

[Owned iteration](proofs/calculus/Owned.v) computes each transition from
one immutable cell snapshot before replacing the cell. The caller must
supply a finite list containing **all reachable reference facts**, not just
the seed. Each nonempty fresh set strictly decreases the number of missing
entries. `total` proves that the list length plus one publication suffices,
including the final empty delta. No termination claim follows without that
envelope. `isolated` preserves an arbitrary disjoint frame.

[Recursive planning](proofs/calculus/RecursivePlan.v) keeps two levels of
choice distinct: a `Script` may rewrite a producer by pure equality;
manual, minimum-price and snapshot-dependent selection may instead choose
among producers proved to cover the same recursive operator. The latter
are interchangeable **at this admission boundary**, not in every context.

[ClosureExample](proofs/calculus/ClosureExample.v) exercises overlapping
nonlinear derivations, an unseeded cycle, a switch from full to delta,
a separate framed cell, missing ownership, insufficient fuel and an empty
domain. It also computes a fact on which raw driver outputs differ.

### 6. Physical representation and materialization

[Materialization](proofs/calculus/Materialization.v) separates the
representation of a logical set from the observations its consumers need.
For a layout `L : Layout A S`, write `p ~ s` when state `s : S` represents
facts `p : Facts A`. A batch `xs : d` enumerates the members of `d` exactly
once, in any order. The provider owes two laws:

```text
xs : p                           ⇒  p ~ result(load xs)
p ~ s, xs : d, p ∩ d = ∅         ⇒  p ∪ d ~ result(maintain s xs)
```

A `Reader L spec` proves a separate observation law for each capability.
An exact membership probe, for example, must answer `p(x)` whenever
`p ~ s`. The representation theorem alone grants no efficient probe,
ordered iteration, or access to the original input order.

`together` pairs two layouts over the same logical facts, forking their
load and maintenance computations. `materialized` maintains a view through
another layout. Its `View` must map exact batches to exact batches, preserve
disjointness and distribute over disjoint union. This admits `selection`;
a many-to-one projection cannot in general reuse this maintenance proof.
[Layouts](proofs/calculus/Layouts.v) instantiates the interface with a
duplicate-free row list and an incrementally extended dense bitmap.

### 7. Parallel composition and synchronization

[ForkJoin](proofs/calculus/ForkJoin.v) gives a small-step semantics to
finite computations reading an immutable snapshot. Tasks are atomic, total
functions. They produce private values, not writes to a shared accumulator.

- `ready a` is a completed result.
- `task f` evaluates `f` on the region's immutable input.
- `fork l r` lets either side step. It joins two completed values in branch order.
- `await t k` steps `t` until it returns `a`; only then may `k a` run.

`progress` excludes stuck unfinished terms. Every step preserves `result`
and decreases `ticks` by exactly one. `finishes` constructs a complete
trace; `completed` proves that **every** complete trace returns that same
value. Ticks count abstract reductions, not latency or processor work.
`commit` relates a completed trace to the corresponding exclusive store
update. The atomic replacement is a semantic boundary, not a proof of a
particular implementation of atomic memory operations.

[Partition](proofs/calculus/Partition.v) requires the concatenated chunks
to be a permutation of the scan, counting occurrences. With an independent
emitter per occurrence, `bag` proves the same output multiset as the
unpartitioned scan. With a task-local collector preserving only membership,
`collected` guarantees only support. `admission` still eliminates global
duplicates and subtracts committed membership to produce an exact fresh
batch. In particular, per-task deduplication cannot replace admission.

### 8. From a physical load to a least fixed point

[Publication](proofs/calculus/Publication.v) represents one publication
domain by full layouts, current delta rows and delta layouts. The physical
image contains no extra logical membership oracle. The producer must prove
that its physical scan implements the candidate support of a covering
driver. The schedule then:

1. Evaluates partitions against the same image and joins their results.
2. Admits fresh rows through a proved membership reader.
3. Maintains all full layouts and waits for them to finish.
4. Replaces the delta rows and rebuilds the delta layouts even on an empty
   batch. Only a completed image may feed another round.

`simulation` relates the physical result to `advance`. `all_runs` proves
that every completed execution from a valid state represents the least
fixed point and an empty delta. `from_load` additionally constructs a
terminating execution from an exact seed batch when the caller proves a
finite envelope for reference iteration. The bound is the envelope length
plus one publication. This is a bound on rounds, not worker steps.

[PhysicalExample](proofs/calculus/PhysicalExample.v) instantiates these
proofs on the nonlinear recursive example with a full bitmap, an even-row
view, a separate delta index, reordered chunks and an empty chunk. Two
witnesses emit the same fact. The example checks that it enters the next
delta once, that the final delta index is cleared, that incomplete and
repeated scans fail the partition obligation, and that finishing the right
worker first cannot release a consumer early.

### 9. A typed language for composing compilers

[Pipeline](proofs/calculus/Pipeline.v) connects the preceding judgments.
The client chooses a specification type `S`. A stage `A` declares an
artifact type and a relation `A(s,x)` saying that artifact `x` realizes
specification `s`. Two stages need not share an IR, an implementation
type, or an equality test. A pass `f : A → B` supplies finite nonempty
alternatives and proves one obligation:

```text
for every s and x, A(s,x) ⇒ for every y offered by f(x), B(s,y).
```

The specification is a parameter of this judgment, not data the compiler
must pass between stages. There are five structural forms:

- `identity` offers the input unchanged.
- `invoke f` applies a proved generator. A new generator requires no edit
  to the grammar, evaluator or soundness proof.
- `p >>> q` expands every result of `p` through `q`. The intermediate
  stage must match. Use this when later choices depend on earlier ones.
- `alternative p q` retains both branches at the same source and target.
- `fanout p q` takes the product of independent choices about the same
  source. The pair realizes the specification only if both halves do.
  This is compiler composition, not a runtime fork.

`Pipeline.sound` proves the obligation for every program. `associative`
and `distribute_after` preserve the exact ordered tree, a stronger result
than preserving the set of possible outputs. It preserves positional
addresses, including the tie order. Other reorderings need separate proofs.
A pass is total on its artifact type. This calculus has no failed branch
or general backtracking operator; restrict applicability with input stages
and proofs rather than emitting a bogus candidate.

[Realization](proofs/calculus/Realization.v) supplies two instantiations.
`translation` lifts the pure representation-changing compiler with a
source term as specification. For recursive compilation the specification
is a candidate driver. A logical expression must generate its support
from any pointwise agreeing snapshot. A plan combines a proved rewrite,
two independently chosen membership providers, optional materialization
and a partition/collector certificate. `synchronize` binds those choices
to a worker and publication program. Its proof discharges the physical
simulation premises. `Code` packages the full and delta types with load,
round and observation operations; it does not carry the search tree.

[Reschedule](proofs/calculus/Reschedule.v) is a separate target-to-target
pass. A `JoinPolicy` may realize a typed pair differently at each depth if
it preserves the completed pair in branch order. `transport` relates
executions across changed traces, not necessarily equal tick counts.
The example replaces forks with sequential awaits. Load and round
policies need not be the same.

### 10. Planning, partial decisions and replay

[Decision](proofs/calculus/Decision.v) ranks whole artifacts, carrying
the winning price up the tree. `recommend` returns the exact address and
artifact together. `exact_replay` proves that following the address returns
that artifact, not merely one with equal answers. `complete` restricts the
tree to a supplied prefix before ranking. `optimal` proves minimality only
within that subtree. Addresses are relative to one ordered program, not a
portable plan format. Exhaustive search can still be exponential.

The [executable compiler](proofs/calculus/CompilerExample.v) combines six
binary decisions: existential fusion or witness materialization, full
representation, extra filtered view, delta representation, scan schedule
and join realization. The query-specific fusion law and both storage
providers are outside the transformation language. The two occurrences
of `storagePlans` make independent choices.

```coq
fanout optimize (fanout (fanout fullPlans storagePlans) schedules) >>>
invoke (@synchronize nat nat C.domain _ _ model (atom request) (atom truth) input output Nat.eq_dec) >>>
alternative identity (invoke (reschedule sequential sequential))
```

Inside that module, `plans := enumerate compiler tt` is the common tree.
`tt` selects the fixed source expression, **not** the input facts.

```coq
recommend overhead plans
complete overhead plans [takeRight; takeRight; takeLeft]
follow plans chosen
execute c C.domain [0]
```

The second expression pins the unfused query, row-list full state and
extra view. The planner chooses the remaining three decisions. The third
requires an exact path; missing or surplus decisions fail. The last runs
a selected residual with the seed `[0]`, without invoking the planner.
`run_correct` proves success and leastness given the envelope, seed and
driver laws. The deterministic evaluator uses the denotation of each
worker region, not a parallel runtime.

The example prices only abstract reductions during initialization and
the first round. It ignores work within a task, so some genuinely different
implementations tie. It is a test of the planning semantics, not a hardware
cost model. `from_seed` covers every successfully replayed plan, independent
of price.

### 11. Symbolic decision binding

[Parameters](proofs/calculus/Parameters.v) defines a finite tree independently
of the replay interpreter. A leaf returns an artifact or fails. A parameter
has a key, a finite domain and a continuation for each response. A declaration
`k <- {a,b}; rest` binds the response once; `match k` is case analysis in
`rest`, **not** another decision. Multiple uses therefore agree by construction.
A later domain may depend on a previous response. Substitution of a continuation
at the successful leaves gives sequencing. `interpret_subst` proves that
interpreting this substitution is symbolic bind, including failure and trace.

For each fixed specification the denotation of a function is a **Kleisli
arrow** `A → Tree B`. `result` and `subst` obey left identity, right identity
and associativity (`subst_left`, `subst_right`, `subst_assoc`). The equality
here is structural: same failures, results, keys and ordered domains, with
equivalent children for each in-domain response. It does not require
functional extensionality. `subst_congruent` respects this equality, and
`equivalent_paths` and `equivalent_replay` transfer it to both interpreters.
These are laws of the tree computation, not a claim that distinct receipt
keys are preserved by arbitrary substitution or that ranking is a monad.

`paths` enumerates successful leaves with their binding lists. For a
duplicate-free receipt, `enumeration_exact` proves **both directions**:
exact replay returns `x` iff some path to `x` is a permutation of the receipt.
`coherent` proves such paths cannot disagree on the result. The theorem
does not say that every tree is well formed. `valid` requires nonempty,
duplicate-free domains; exactness excludes repeated keys on the path.
The Rust linker also checks scope, usage and exhaustiveness. A failed check
in exploration is an error, not permission to discard the branch and keep
searching. The path theorem concerns successful leaves, not error policy.

[Symbolic](proofs/calculus/Symbolic.v) models named alternatives separately
from the positional tree interpreter. An environment maps a site to an arm.
A term returns an artifact and the list of sites it consumed, or fails.
Generators do not receive the environment. A product concatenates the
consumed lists. Choice consults one site and resolves only the selected
subterm. Exact replay requires unique bindings and a permutation between
the consumed list and the environment's keys; no unused bindings survive.

`reorder_arms`, `nested_congruence`, `parallel_congruence` and `congruence`
allow changing the order of unique alternatives under enclosing terms.
`reorder_receipt` handles a different order of the bindings. `residual`
then proves equality of the selected artifact and its deterministic emitted
projection. `checked_execution` transfers the execution theorem to any
exact proposal once the term's local semantic obligations are established.
Neither arbitrary edits to a named arm nor a collision-resistant hash is
assumed to prove program equivalence.

The [offline implementation](../pipeline.md#named-choices-and-replay)
checks for overlapping declarations and permits the same key in disjoint
arms. `Space` and `Search` use the same active declarations for enumeration
and replay. A fragment consumes only its active keys; an inactive occurrence
cannot reserve a key for itself or reject its use by a continuation.
The model's exactness theorem concerns complete assignments, not optimality
of proposal generation.

**Dependent choices.** `Symbolic.bind` shares the binding environment and
concatenates consumed sites in execution order. `bind_left`, `bind_right`
and `bind_assoc` prove the monad laws for `same` (equal resolution, including
failure and the trace). `bind_then` embeds a deterministic partial pass.
`exact_bind` splits a complete receipt between a prefix and its value-dependent
continuation. `bind_rule` composes their local semantic obligations.
[Search](../../planning/schedule/src/symbolic/search.rs) checks a static
fragment when reached, rejecting reuse of an active name. Only complete
paths satisfying the pins are ranked. The laws concern exact resolution,
not callback side effects, enumeration cost, diagnostics or a proof of
the Rust interpreter.

**Checked outcomes.** [Outcomes](proofs/calculus/Outcomes.v) instantiates
the same tree with a sum of artifacts and errors. A failed check ends that
path with an error and its prefix receipt. Unlike an absent path it can
invalidate selection. `checked_failure` characterizes exactly which prefix
and continuation errors survive restriction to partial pins; `checked_replay`
relates exact consumption to these paths, including errors. A false eligibility
predicate omits a valid candidate without pricing it. An error in a matching
leaf, eligibility check or price aborts selection. `collected` excludes any
such error from a successful collection. `selected_minimal` proves that a
returned winner is no worse than any eligible candidate in the supplied
paths under a total transitive ordering of (cost, canonical receipt). It
does not prove completeness of a producer or accuracy of its prices.

[ScheduleExample](proofs/calculus/ScheduleExample.v) models the maximum
wave width of a particular recursive program. `make -C doc/formal linker`
also runs the [parsed Rust schedule](../../planning/planners/datalog/examples/support/outcomes.rs)
from Datalog source through stratification, incrementalization, storage,
fork, dependent batching and a width check. It compares exact and selected
outcomes to Rocq for 25 binding maps, including an invalid prefix,
a late checked failure, an ineligible result, a tie and non-prefix pins.
Successful Rust outputs are compared as whole Round programs against
directly specified schedules. Rocq compares receipts, failures and width,
not the internal representation of those Round programs.

### 12. Partial transformations and package boundaries

[Contracts](proofs/calculus/Contracts.v) adds a deterministic partial arrow
between two `Pipeline.Stage` objects with a common specification type.
For each specification `s` the package author must establish:

```text
realizes A s x   prepare s x = Some w   transform x w = Some y
validate s w y = true
---------------------------------------------------------------
realizes B s y
```

`acceptance` characterizes success in both directions. A witness is local
to a single arrow. `link_exact` requires an accepted intermediate artifact;
`reassociate` preserves both success and rejection. `confinement` proves
that focusing on one component of a product leaves its complement unchanged.
`scoped_link` permits composing before or after focus. `selected` transports
the invariant of a named symbolic family across the partial arrow.

The frame theorem assumes a product representation. A shared index, an ABI
or publication protocol spanning both components also needs a joint check.
The Rust [contract API](../../planning/schedule/src/contract.rs) implements
the protocol, not the proof of the displayed implication. A Rust goal
carries operational context, not the full mathematical specification.

`guard_exact` interprets a postcondition as the partial identity restricted
to its satisfying artifacts. In particular, `waves::batch[k]` is a producer
and `waves::max_width[k]` is a check, not a directive to that producer.
The [package](../../planning/planners/datalog/src/waves.rs) uses an intermediate
representation of the ordered visits of each synchronous phase. Its relation
is equality with the concatenation of that phase's waves; admission and
publication still require the Round checks and DL-WaveCommute.

`alternative_observation` allows a package-private stage `I` on one branch:
`A → I → B` and `A → B` agree on every observation determined by the common
specification, when both succeed. It does not equate rejection, cost, or
generated code. `identical_emission` requires the stronger premise that the
residuals agree (including rejection) at the deterministic emitter's input.
Changing the observation, for example making multiplicity visible, requires
a new proof for that observation.

### 13. Decision intersection and route elaboration

[Elaboration](proofs/calculus/Elaboration.v) also models a linked constant
environment `Name → option (Σ i, V i)`. A consumer specifies the expected
sort `i`, a predicate on `V i` and an interpretation producing an arrow
for each satisfying value. `resolves_exactly` requires both successful
typed lookup and that predicate. `same_binding` proves invariance under
renaming or extension preserving the binding. `constant_sound` transports
the resulting arrow's preservation law. These results assume fully
qualified names and lawful interpretations. They do not certify the
Rust resolver, a declaration's claims, or the implementation of a provider.
The [EDSL](../pipeline.md#identifier-meanings) resolves lexical names before
checking operation-specific premises. A dynamic use (such as a particular
keyed read) must also pass the arrow's own checks.

[Elaboration](proofs/calculus/Elaboration.v) interprets a domain value as
a set of admissible implementations. At each coordinate, the package must
prove that `meet` denotes intersection. The initial restriction is the first
assertion; absence of assertions leaves that coordinate unconstrained.
`solve_exact` characterizes the result by conjunction, `order_independent`
proves invariance of the denotation under permutation and `conflict`
excludes any solution after rejection. Equal denotations need not have
equal concrete representations; deterministic lowering also requires the
consumer to respect that equivalence.

A route is a list of arrows whose input and output ports are existentially
packaged. `elaborates_exactly` proves that elaboration yields a typed arrow
if and only if the declared endpoints and every adjacent port agree.
The model uses the empty list as the identity for induction; the surface
language requires at least one operation. `elaboration_sound` transfers the
arrow law to any accepted result. These statements assume lawful arrows;
they do not certify Rust's `Any` representation, a package's validators or
the correctness of the stock backend adaptation.

### 14. Graph ownership

[Graph](proofs/calculus/Graph.v) separates two judgments. A well-typed
observation preserves the input and adds an independently justified
result. `diamond_exact` characterizes observing, consuming the original
representation, then joining the two results. `diamond_sound` derives
preservation from the three package laws.

The [stock compiler graphs](../pipeline.md#compiler-passes-and-analyses)
use the smaller `b <- inspect(&x); y <- assemble(x, b); return y;`
shape. `observe_join_fusion` equates its result to running the inspection
once and, only on success, passing the original owner and its observation
to the consumer. This equality includes rejection. It assumes the abstract
arrows; it does not prove a particular target implementation correct.

`Graph.Optimization` maps each input to a term of alternative outputs
at the same specification. `deterministic` embeds a partial arrow and
`sequence` composes two such families by symbolic bind. `segment_sound`
covers exact replay through an optimization between deterministic segments.
At a branching boundary the graph checker requires a single live owner.
The extension must justify its output law for each admitted input; Rust
checks the ports and ownership discipline, not that semantic law.

`Graph.Body A B` is the first-order, intrinsically typed core. A function
maps an input in `A` to a finite computation over `B`. `ret` returns the
input, `call` requires a local preservation argument, `letBind` composes
through an arbitrary intermediate stage, and `bindParameter` passes the
selected response to its continuation. `body_sound` derives preservation
for every successful interpretation; `planned_function` gives both replay
and preservation for every enumerated path with unique keys. Product stages
model multiple live values. These theorems are not a proof of parsing,
name resolution, the compilation of Rust slot indices into products, or
the preservation obligation of a particular external pass.

[Scoped](proofs/calculus/Scoped.v) gives a separate big-step semantics
for named declarations, matches and sequencing over linked computations.
`scoped` checks freshness and compares the match labels with the declared
domain up to permutation. `runs` records a declaration once. Reading its
value contributes no binding. `lower_correct` proves both directions:
in a conforming lexical environment the source executions are exactly
the paths in the lowered `Body`, with the same output and ordered receipt.
`closed_schedule` derives exact replay and specification preservation for
a closed, scoped execution with distinct receipt keys. Static scope alone
does not ensure that separately linked components never reuse a key.
The model starts after linking artifact ports, not at Rust token parsing.

`nested` lifts a child optimization at a different specification type.
Projection must establish the child goal and plugging a realization of that
goal into the same parent must preserve its specification. `nested_exact`
characterizes replay by **the same receipt** and a successful plug, not an
independent local selection. [Rule focus](../../planning/planners/datalog/src/focus.rs)
uses the Round and MiniLinq rewrite contracts and checks the serialized
annotation against its original input. These runtime checks are not a
machine proof of the two compiler-specific hypotheses.

The ownership judgment numbers the input and fresh outputs in definition
order. A borrow requires a live slot and a move spends it. A join checks
the second slot after spending the first. `at_most_once` excludes double
moves and `distinct_operands` excludes self-joins of one owner. For a
closed graph, `closed_graph` proves that consuming the sole remaining
result accounts for every defined slot exactly once.

[Linker](proofs/calculus/Linker.v) starts with numbered operands and the
signatures supplied by registration. `accepts` runs on port names;
`fetch` runs on values without checking their types again. `accepts_ready`
proves that every accepted instruction can retrieve its operands in order
with their required predicates, for **every** legal output of its
predecessors. This excludes a second move and requires no outstanding
owner when starting a dependent search. `cleared` and `rebase` justify
discarding a spent prefix and restarting numbering at zero; `pop_result`
justifies returning the last slot rather than resolving the name again.
Given the local implementation laws, `execute_sound` establishes the
output predicate and `Linker.link` constructs a `Graph.Body` usable by
the named elaboration above. This is partial correctness: a pass may fail.

After `make -C doc/formal proofs`, `make -C doc/formal linker` compares
the Rust and Rocq linkers. It enumerates all graphs of up to three wave
operations with earlier operand names, trying every return name and one
undefined name. It also parses a schedule with different domains under
one key in disjoint arms. Rocq checks the ordered Rust receipts and outputs
against `Parameters.paths` and the replay results against `Symbolic.resolve`.
The Rust check compares static and dependent search for all 25 combinations
of missing, available and unknown labels, both as pins and as receipts.
This bounded comparison is not a proof of Rust name
resolution, `TypeId` or `Any`, alias freedom inside artifacts, or GPU execution.

**Scope.** This semantics models fork/join parallelism with snapshot reads
and exclusive publication. It does not model arbitrary shared writes,
inter-worker communication, concurrent reclamation, GPU memory ordering or
the Rust memory model. It does not translate the production IR or certify
the macro emitter; neither the production pipeline nor the Rust policy
interpreter is an instance of these proofs.

### 15. Implementation, constraints and finite search

[Policy.v](proofs/routes/Policy.v) takes a goal `g`, a plan `p` and an
implementation judgment `implements(g,p)` supplied by the target. The goal
can include the logical specification and any context needed to check a
whole plan. A constraint `C` is a predicate, not a generator of plans:

```text
admissible(g,p)  ⇔  implements(g,p) ∧ C(g,p)
projects(view,required)(g,p)  ⇔  view(g,p) = required
original(view,initial)(g,p)   ⇔  view(g,p) = initial(g)
```

`intersection_spec` combines constraints by conjunction. Conflicting
equalities on the same projection exclude every plan at that goal.
`original(join_order);`, `original(valuation);` and `original(execution_model);`
each compare **one** observation with its original value for that goal.
If first-read order is a function of the valuation, `original_projection`
transfers valuation equality to order equality. `order_not_valuation`
exhibits why the converse need not hold. `replace_original` transfers a
projected equality to a replacement plan with the same observation, but
requires separate proofs of implementation and the remaining constraints.

For example, a rule version pairs a source rule with an optional delta
occurrence. A seed has none. After resolving a name to occurrence `i`
within the rule, `delta_spec` and `delta_focus` say that a focused
`join_order(...)` requires equality with the list of first reads of
reorderable positive atoms only when this version has delta `i`.
`delta_need_not_be_first` shows that a later read is consistent with the
focus. `join_order_independent` makes the constraint insensitive to plan
changes preserving that list. Neither result grants implementability.

**Validation and search.** Given separate Boolean checks deciding the
implementation judgment and the constraint, `validation_exact` checks a
plan without consulting proposals or ranking. `validated_exact` retains
exactly the admissible members of an arbitrary finite proposal list.
`search_sound` and `search_complete` show that the selector returns an
admissible member whenever one is supplied. `search_failure` excludes only
admissible members of **that list**. By `missed_plan`, any admissible plan
in the face of such failure was omitted and succeeds as a manual singleton.
`manual_exact` and `reuse_witness` show that the same checks accept a prior
winner again for the same goal and constraints. Including it alongside
new proposals guarantees success, not that it wins again.

[Symbolic search](../../planning/schedule/src/symbolic.rs) uses `validate`
and `select_where` on complete assignments. The implementation first replays
a typed proposal. A constraint returning false removes that result before
pricing. A broken binding, failed compiler contract or evaluation error
aborts rather than being treated as false. The finite-search theorems
concern successful evaluations, with cost and binding order as the ranking.

`search_optimal` assumes that the goal's Boolean “no worse than” comparison
is total and transitive. The winner is then no worse than every admissible
supplied plan. No ordering law is needed for validation, membership or
failure. There is no claim about omitted plans or prediction accuracy.

**Lowering.** A partial lowering receives the goal and selected plan.
`lowering_exact` requires both selection and lowering to succeed; failure
of the latter does not imply search failure. Given a simulation law for
implemented plans, `lowering_sound` proves target realization and retains
an admissible source witness. A projected constraint holds on the target
only under an additional observation-preservation law (`lowering_projection`).
These are abstract obligations, not a certification of Rust name resolution,
validators, proposal generation, cost models, lowering or generated code.

## Consumer findings

| Rule | Status | Code anchor | Invariant at stake | ✓ |
|---|---|---|---|---|
| CK-DL-Fork, P-DL-Gpu | stronger: reject execution certificates / observers / phase timing not named in the premises | `frontends/datalog/passes/fork/src/lib.rs:89-100`; `backends/gpu/datalog/src/print.rs:151-162` | checked Round subset | |
| SQ counters in round printing | unverified: opt-in preclosing child counts and rule attribution | `backends/gpu/datalog/src/print.rs` | Exclude capacity retries; per-rule fresh outputs may overlap | |

## Lowering and publication decisions

| Layer | Decision in code | Anchor | Missing rule / invariant | ✓ |
|---|---|---|---|---|
| Datalog printers (resolved: DL-LayoutProtocol, exact) | typed Storage/Round protocol records grouped-map entry/default-reset versus bulk extend/push/clear; printers consume it without provider-name tests | `frontends/datalog/languages/dl-storage/src/lib.rs` (`LayoutProtocol`); `frontends/datalog/print/src/lib.rs` (`delta_rebuild`) | maintenance protocol is a recorded Storage fact, conditional on provider laws | ✓ |
| Datalog parallel printer (resolved: P-DL-PublicationOrder, exact) | early and phase-barrier publication execute the recorded operation vector; only distinct layouts within one operation overlap, and each operation joins before the next | `backends/parallel/print/src/publication.rs` (`operations`, `layout_phase`) | recorded publication order is executed without owner sorting | ✓ |
| Datalog fork (resolved: DL-PlanningOwner, exact) | named phase resolution records `Hole.plan`; authored order targets it and missing/conflicting ownership is rejected | `frontends/datalog/passes/fork/src/lib.rs` (`check_planning_owner`); `frontends/datalog/facade/configuration/src/lib.rs` (`resolve`) | planning-invocation ownership is a recorded index like `Hole.lower` | ✓ |
| GPU Datalog bindings (resolved: DL-DeviceBindings, exact) | `bind_round(binding = N)` records the owner and complete input/arena invocation packets; printer checks and consumes them unchanged, including aliased macro paths | `backends/gpu/datalog/src/bindings.rs` (`compile_with`, `check`); `backends/gpu/datalog/src/print.rs` (`compile`) | Round contains the actual invocation before printing | ✓ |
| GPU Datalog codecs (DL-DeviceSymbols) | source `symbols(T => [7] C)` preserves ids; omitted ids in `symbols(T => C)` are interned once across advice. Storage retains named logical/codec_id/codec records; input schemas copy ids and checkers never re-intern | `backends/gpu/datalog/src/storage.rs` (`Symbols::from_program`); `frontends/datalog/languages/dl-storage/src/lib.rs` (`DeviceStorage`) | logical codec ids come from declarations, not provider spelling | |
| GPU Datalog maintenance | Resolved ratio advice defaults to four and is passed to each runtime constructor | `backends/gpu/datalog/src/storage.rs` (`Advice`) | CK-DL-DeviceStorage; exact under the MiniLinq DL-DeviceRatio and GPU-RadixPublish laws | ✓ |

## Dialect separation

The historical audit at `ee2b0c9f` applied MiniLinq's
[DIA-Zero](https://github.com/lian-project/mini-linq/blob/main/doc/formal/composition.tex) to every language, including comments
and emitted paths. Datalog extends the relational core; Datalog-parallel
extends Datalog; GPU Datalog extends Datalog and GPU CQ. Workloads compose
these groups. The entries below are findings from that audit, not a new
lexical census or a claim that package separation proves this property.

| Group | Rule | Code anchor | Premises as written | What the code does | Status | Invariant |
|---|---|---|---|---|---|---|
| Datalog → Datalog-parallel | MiniLinq DIA-Zero | `frontends/datalog/languages/dl-storage/src/provider.rs:81-89,130-133`; `frontends/datalog/languages/dl-round/src/lib.rs:647,785-787`; `frontends/datalog/facade/cq-datalog/Cargo.toml:42-44` | A base names no extension | Base Storage grammar has `ShardedHash`, `SortedSubtract`, `TaskHasher` and emits `::cq_datalog_parallel_runtime::{ShardedLayout,RunLayout}`; base Round accepts `self_dedup` only as `per_task` with `rayon_sharded`; the base facade dev-depends on three parallel crates | **failing** | The parallel extension is invisible to base Datalog |
| Datalog → GPU Datalog | MiniLinq DIA-Zero | `frontends/datalog/languages/dl-storage/src/lib.rs:44-50,157`; `frontends/datalog/passes/fork/src/lib.rs:215-232` | A base names no extension | Base Storage embeds `DeviceStorage` records; base Fork rejects in-plan admission when device storage is present | **failing** | Device storage is a GPU Datalog record |
| Datalog → CQ features | MiniLinq DIA-Zero | `frontends/datalog/facade/cq-datalog/Cargo.toml:15,26,28`; `frontends/datalog/facade/macros/Cargo.toml:32` | Siblings name each other only as declared bases | Datalog facade depends on `own-push` and optionally on `cq-cost`; the Datalog macro depends on `cq-rewrite-passes` | **failing** | Datalog declares only core as base |
| planners → Datalog, Datalog-parallel, GPU | MiniLinq DIA-Zero | `planning/planners/cost/Cargo.toml:18-22,36`; `planning/planners/cost/src/export.rs:529-541` | Siblings name each other only as declared bases | `cq-cost` depends on five Datalog crates and the parallel partition crate, and checks device storage and `rayon_sharded` execution tags | **failing** | The planner emits choices through language grammars only |
