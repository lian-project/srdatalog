# SRDatalog rule conformance

[Detailed conformance](conformance/datalog.md) compares written premises,
source checks and invariants. The [paper](compiler.tex) includes the
[semi-naive model](seminaive.tex) and [compiler contracts](datalog.tex).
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
[reference semantics](seminaive.tex) for one positive component. Facts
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

#### When can a different algorithm replace a whole component?

The observation matters. In ascending order of freedom:

| Observation | What a replacement must preserve | Example |
|---|---|---|
| Candidate bag | Each witness with its multiplicity | Reusing a traversal for several consumers |
| Admitted round | The same new set in this round, under the history invariant | Full versus delta evaluation |
| Saturated state | The least closed set, not the intermediate frontiers | Finishing a sparse prefix by a graph traversal |
| Consumer result | Only the specified observation of the final state | The diagonal of a private transitive closure |

The last two contracts do not justify a substitution into a context that
records the earlier observations. In particular, the graph test below is
**not** a test of `covers` in `RecursivePlan`.

#### Views, observations and recursive state

[Determinacy](proofs/calculus/Determinacy.v) distinguishes a view `G`, a
query `Q` and a rewriting language. On reachable inputs, equal views must
give equal answers. `rewriting_iff_determines` characterizes this by a
functional relation on the image, **not** a program in the language.
`monotone_language_limit` separates the two. To update a view without
consulting the original state, each action must preserve view equality.
`fgh_run` and `fgh_observe` use an executable commuting step; for a common
alphabet of total actions `behavioral_coarsest` characterizes the coarsest
stable equivalence preserving every future observation. For the Stage 1
distinct-value threshold, a capped count works for fresh insertions but
not arbitrary repeated ones. Three distinct representatives suffice. This
models the observation, not the application's bit-table algorithm.

[Provenance](proofs/calculus/Provenance.v) makes that future-observation
test executable for one Boolean output of a positive ground program. In
[positive Boolean provenance](https://doi.org/10.1145/1265530.1265535),
a list of conjunctions denotes alternative sufficient sets of input facts.
After seeing `P`, replace each conjunction `C` by `C \ P` and absorb
supersets. For example, `(a AND b) OR (c AND d)` becomes `b OR (c AND d)`
after `a`. The answer is still false, but inserting `b` now distinguishes
this state from an empty database. Once `a` and `b` are present the empty
conjunction absorbs all other alternatives. False (no alternatives) and
true (an empty conjunction) must not be confused.

* `residual_spec` evaluates the remaining requirements on any further
  input `D` exactly as the original query on `P ∪ D`. `residual_product`
  commutes this operation with conjunction from `Unfolding`. This is set
  semantics: absorption would lose witness multiplicities in a bag.
* `future_test` either returns a separating insertion sequence from one
  residual antichain or proves agreement for **all** insertion sequences.
  If a positive formula holds where another fails, a single satisfied
  clause suffices: deleting other facts cannot make the second formula true.
  `state_exact` and `necessary` identify the coarsest information needed by
  any self-maintained state for this observation. Equivalence is semantic,
  not list equality, a space bound or a prediction of execution cost.
  `stored` and `answer` implement the existing `Layout` and `Reader` laws;
  the update also tolerates repeated inputs.
* `symbolic_spec` interprets each finite iteration, with input facts
  separate from the recursive carrier. `recursive_test` compares the
  bounded closures. For a complete enumeration of recursive facts,
  `symbolic_least` identifies these with the least model for every input.
  This is not a grounding proof or a method for changing negative inputs.
  Expanding proof alternatives may be exponential or worse; this is a
  reference decision procedure, not part of the Rust planner.

[DerivativeViews](proofs/calculus/DerivativeViews.v) synthesizes another
representation of exactly that information. For every subset `W` of a
single clause, build the ordinary positive query `Q_W(P) = Q(P ∪ W)`
by erasing the atoms in `W`. Store which queries are true, in fixed
schema order. For any future batch `D`, `lookup_exact` answers `Q(P ∪ D)`
by testing whether a stored true `W` is included in `D`. A proof of the
answer can always supply such a `W`: keep just its missing inputs.
An insertion `a` updates each column `W` by this same lookup on `W ∪ {a}`,
without reading the database. `two_representations` proves equality of
these tables exactly when the residual formulas are equivalent. This
minimizes information, **not** column count: the construction may enumerate
exponentially many subsets of a clause.

For one Boolean output and arbitrary insertions, `unary_exact` decides
when **the answer bit alone** suffices. Either the empty input already
proves the answer or each clause contains some fact that alone proves it.
Then the update is OR with the singleton answer. This is semantic, not
a syntactic ban on joins: `a OR (a AND b)` qualifies, `a AND b` does not.
It does not apply to fresh-only protocols, restricted inputs, deletions,
or to several output bits that can help maintain each other.

[PositiveRewriting](proofs/calculus/PositiveRewriting.v) instead asks
whether an **existing finite family** of named positive views will do.
For each sufficient clause `C` of the target query, evaluate all the views
on just `C`. Require every name true there, and take the disjunction over
clauses. `least_cover` shows this is the least monotone overapproximation
on tables of view names. `positive_iff` proves exact positive rewriting
is possible iff inclusion of true view names implies inclusion of answers.
This is stronger than equality-based determinacy. For example, storing
`a`, `a OR b`, `a AND b` determines `b`, but `{b}` makes fewer views true
than `{a}` and has the opposite answer. Decoding needs negation.

`failure_spec` either certifies the generated rewrite or returns two
finite input databases witnessing this obstruction. It checks proofs of
the required views by conjunction, not all subsets of a global input
domain. `recursive_reader` applies the test to a finite ground closure.
`maintainable_iff` tests each stored column after each insertion mentioned
in that column; other insertions leave it unchanged. All updates read the
same old table. `layout` and `reader` realize accepted choices using the
ordinary materialization contracts. Storing just `a AND b` passes the
reader test but fails maintenance. The result is complete for positive
Boolean formulas over those names, not arbitrary Rust, non-ground Datalog
or cost-optimal selection. Proof expansion can be exponential.

[ViewSelection](proofs/calculus/ViewSelection.v) connects synthesis to
reuse. `synthesized` proves that the derivative family always passes both
positive checks. For a given finite catalogue, remove every column whose
next value cannot be expressed using the current columns. Repeat until
stable. A removed column cannot work in any smaller family, because a
positive rewrite over fewer names also works with more names available.
This does **not** mean adding a column preserves self-maintenance: the
new column has its own update obligations. For example, `abc` can use
`ab`, `ac`, `bc` to update, but none of those pairs can update using only
these four columns. First the pairs disappear, then `abc` does.

[Catalogue](proofs/calculus/Catalogue.v) proves this elimination rule
once, for any update test that remains successful when more views are
available. `greatest_spec` gives the greatest self-maintainable subfamily
by inclusion. By `feasible`, testing the requested answer once
on this result decides whether **any** subfamily works. This avoids a
powerset search over the catalogue for feasibility, not the cost of each
rewriting check. It neither ranks feasible alternatives nor changes
planner policy.

[CanonicalViews](proofs/calculus/CanonicalViews.v) lifts the clause
profile construction to relations. Interpret each variable of one source
clause as a distinct value and its body as a database. Evaluate each
catalogue query there. Turn every resulting view tuple into a read, using
the original variables, and keep the source head. `calls_spec` proves
that enumeration is exact. `least_cover` shows that every query over
views that preserves homomorphisms and covers the source must contain
this candidate. In contrast to Boolean profiles, a homomorphism may
identify distinct values; checking inclusion of named bits alone is not
the relational test.

[RelationalRewriting](proofs/calculus/RelationalRewriting.v) expands
the candidate with fresh witnesses per call, retaining shared projected
arguments. `complete` proves the reverse containment check succeeds iff
some union of conjunctive queries over these views is exact on every
database. The source is a union of positive, variable-only conjunctive
clauses. Each catalogue entry is a single such clause with every head
variable bound in the body. `range_restricted` proves that a successful
rewrite also binds every output variable if the source does. This is
not assumed of the generated candidates. Name existential variables explicitly;
`None` in the existing containment matcher is not a fresh variable.
Local witnesses matter: two uses of `V(x) :- Edge(x,y)` suffice for
`Edge(x,u), Edge(z,v)` projected to `(x,z)`, but cannot enforce `u = v`.
The construction enumerates tuples of source variables and is a Rocq
reference algorithm, not a planner pass.

[BatchRewriting](proofs/calculus/BatchRewriting.v) reduces nonrecursive
insert maintenance to that same test. Give the old and incoming relations
separate names. In each output clause independently choose old or incoming
for **each occurrence**, so a self-join includes both mixed cases. The
available views are now two catalogues: projections or joins on the old
database, and queries on the incoming batch (possibly identity views).
`synthesize` decides whether a union of conjunctive queries over those
catalogues can produce the next answer and gives that query. `joint`
decides the same question for all stored views reading one old snapshot.
`transition` and `replay` use the same commuting-step law as the ground
case: starting with any extensionally correct table, the generated
queries maintain all its rows across every finite batch sequence.
An old two-edge path relation alone is insufficient even with all incoming
edges: a single old edge may be invisible until a new edge arrives.

This is set semantics with arbitrary, possibly overlapping insertions.
It computes the full next answer, not a minimal delta or a physical
schedule. The reference expansion has `2^n` arms for `n` occurrences;
it is not a proposal to emit that many runtime variants. No claim here
for deletions, negation, or maintaining a recursive least fixed point.

[RelationalSelection](proofs/calculus/RelationalSelection.v) applies
the same elimination rule to relational views. `rewriting_iff` proves
the analogue of the Boolean inclusion test: every map of values carrying
all view rows from one database into another must also carry every answer
row. This is necessary and sufficient here for a union of conjunctive
queries over the views. `provides_iff` checks that one catalogue can
reconstruct every relation of another. It compares meanings, not slot
numbers: removing an old view also shifts the incoming batch slots.

`substitute` lets two mutually reconstructible catalogues exchange their
maintenance programs by **resynthesis**. The old state must provide the
inputs of the original programs, and the new results must suffice to
reconstruct the replacement state. The incoming catalogue only needs to
supply the old incoming information. For example, storing both an edge
relation and its column reversal is redundant. Either one suffices for
a two-edge path, but dropping both at once can lose even the ability to
update the path. Recheck the remaining family after each removal.

With fixed incoming views, `feasible` decides if **any** subcatalogue
admits both an exact reader for the query and simultaneous batch updates
for every stored view. `selected_replay` proves the synthesized reader
returns the query result after every finite insertion history. The
greatest subcatalogue is a feasibility bound, not a minimum-storage or
minimum-time plan. All claims use the same fragment as `BatchRewriting`.

The batch and single-insertion tests need not eliminate views in the
same order. For `abc` with only the three pairs available, inserting
`b` and `c` together can expose an old `a` invisible in every pair.
`mixed_batch` rejects the triple immediately. `cascade` shows a genuine
second round: incoming edges expose only their sources. A stored full
edge relation cannot be updated. Once it is dropped, a new mark can no
longer be joined with old sources to maintain the marked-source view.

[RecursiveViews](proofs/calculus/RecursiveViews.v) lifts a one-round
view equation to a positive recursive program. A snapshot contains all
facts, including seeds. One round adds every consequence of the rules
on that snapshot. Every satisfying valuation uses finitely many rows,
so a match on the union of the increasing rounds already holds in one
finite round. Thus the union is the least model (`least_model`), and
taking a conjunctive view commutes with that union (`observe_limit`).
Neither statement needs a finite grounding. If the stored state stops
changing, its eventual answer is already exact (`stop`), even if the
hidden state has not stabilized. This does not guarantee termination.

[ConjunctiveRound](proofs/calculus/ConjunctiveRound.v) constructs the
round equation for any proposed conjunctive view. Each occurrence
independently reads an old row or a rule conclusion of the same arity.
Give different occurrences disjoint local variables, equate the rule
head to the call arguments, then solve all equalities across the entire
branch. For `R(x) :- Edge(x,w)`, two calls `R(x), R(y)` do not have
to share `w`. Conversely an arm `Pair(x,x) :- R(x)` forces both columns
of `Pair(u,v)` to agree, including in other reads and the output.
`next_exact` proves that the resulting union gives precisely the view
on the next snapshot. This is one round, not recursive inlining. The
number of branches is the product of the per-occurrence choice counts.

[RecursiveSelection](proofs/calculus/RecursiveSelection.v) applies the
same relational rewriting test to that union as to a final query.
`compile_complete` characterizes existence of an inflationary UCQ
round on the views, for **every** base snapshot. A failure does not
exclude a program that works only on reachable states or preserves only
the final result. `choice` eliminates a view if either its recursive
round or its external insertion update cannot be expressed. The two
tests must succeed on the same remaining catalogue. `feasible` proves
that testing the reader there decides whether **any** proposed subset
admits all three programs. The compiled round omits the old arm because
insertion already retains it. Dropping it from the *test* would be
wrong: `Reach(x,y) :- Reach(x,y), Guard(x)` adds nothing, even when the
contribution of this rule alone cannot be read without the hidden guard.

For single-relation projections, [ProjectionMaintenance](proofs/calculus/ProjectionMaintenance.v)
can instead project the heads of matching rules directly. `projection_test`
proves that this cheaper test accepts exactly the same catalogues,
including catalogues that also contain joins.

For `Reach(x,z) :- Reach(x,y), Edge(y,z)`, the destination of `Reach`
and both columns of `Edge` suffice, even when new seeds expose only
destinations. Storing only edge sources loses the next destination.
`RecursiveSelection.selected` combines external batch maintenance, recursive closure and
a final reader: from the previous materialized result and just the
incoming views of each batch, it gives the same answer after any finite
history as evaluating from scratch with all new seeds. It assumes the
stored state represents **all selected views** at the old least model,
not just the answer. The compiled readers, updates and round programs
are reference constructions, not a semi-naive execution schedule.

[FactoredRound](proofs/calculus/FactoredRound.v) accepts a proposal for
temporary views in two steps: compute them on the next snapshot from the
old stored views, then reconstruct the desired views from the temporary
ones. For example, if `Reach` has an old and a derived arm, compute its
new table once and join that table with itself instead of distributing
the four combinations through `Reach(x,y), Reach(y,z)`. `sufficient`
proves this implies success of the direct test. The converse need not
hold for a given proposal, so rejection invokes the direct test. The
batch update is checked in either case. `same_catalogue` proves that
this decision preserves the exact selected list, including order and
multiplicity. `rounds` proves both plans agree with the base program
at every finite round. A successful proposal avoids expanding the
stored views for the recursive test; it does not remove the worst-case
cost of testing temporary views, batch updates or the final reader.

`Source.checked` connects the [Rust exporter](../../frontends/datalog/passes/stratify/examples/factor_proof.rs)
to this semantics. `certified_round` uses the emitted definitions and
calls, not a second expansion of the original query. Evaluating private
heads **on the current snapshot** and immediately consuming them gives
one inflationary step of the serialized positive clauses. `Source.compare`
uses those definitions plus supplied views as the proposed intermediate
catalogue in `rounds`. At each finite round, reading the selected views
from this local evaluation agrees with the chosen two-stage or direct
plan. The selection theorem requires named clauses and well-formed views;
the local certificate also handles wildcards. Neither equates these round
numbers with the ordinary Rust private-IDB schedule.
`make projection-fold` checks a recursive `within_rule` example against
`accepts`: the emitted projection and the input relations suffice without
storing `Reach`; the inputs alone fail as temporary views, although the
direct one-round rewrite succeeds. This is not a batch feasibility claim.

The opt-in [Rust selector](../../frontends/datalog/passes/stratify/src/fold_projection/maintenance.rs)
implements the decision and optional program synthesis. It enumerates
homomorphisms on canonical databases and deduplicates projected tuples
instead of enumerating the active domain to the power of each arity.
Each wildcard becomes a separate variable. Each producer use has fresh
locals; repeated head variables induce equalities across the whole branch.
[CanonicalEvaluation](proofs/calculus/CanonicalEvaluation.v) proves that
for each expansion it suffices to test its distinguished tuple. The
right-hand side can merge old and incoming rows **after** expansion
(`batch`), or run one inflationary step using only producers of predicates
in the view (`round`). Producers still read the full old expansion.
The left-hand products are streamed, not eliminated. A single work limit
covers failed matches, direct fallback, pruning and final query testing.
No prefix decision is published on exhaustion.

[MaintenanceClosure](proofs/calculus/MaintenanceClosure.v) interprets
the [generated program](../../frontends/datalog/passes/stratify/src/fold_projection/maintenance/synthesis.rs)
as simultaneous positive equations. Immutable old and batch inputs
supply the seed, never the recursively growing relations. `least_state`
eliminates private relations at the **least solution**, not at each
round. `selected` proves exact retained views, private results and
answers after any finite insertion history, starting with all retained
views of the previous least model and receiving the specified views of
each batch. This is not a deletion, cost or iteration-count guarantee.

`make maintenance` compares Rust's selected list, query decision and
temporary-view acceptance with Rocq on the resolved clauses, including
cascade, lost witnesses, duplicate projections, repeated heads and
fallback. For feasible examples it also reads back the emitted Source
and checks mutual UCQ containment for each seed, private definition,
recursive equation and reader. The [planner guard](../../planning/planners/datalog/src/views.rs)
requires feasibility without changing Source; `views::maintenance`
deliberately starts a different program. The [CPU comparison](../../frontends/datalog/tests/maintenance.rs)
checks both execution paths against full recomputation. The parser,
numbering, unit encoding of propositions, types, enumeration, unifier,
budget accounting and Rust implementation remain trusted; finite
comparisons are not extraction.

When `stored` is absent, [ColumnDemand](proofs/calculus/ColumnDemand.v)
derives a least set of presence and column requirements on a finite
schema. A query requests its head. A reached predicate requests its
defining bodies, including repeated variable positions. A demanded
head position also requests that variable's bindings. `infer_exact`
and `infer_least` concern these implications, **not** minimality among
semantically equivalent queries.

[DependencyClosure](proofs/calculus/DependencyClosure.v) specializes
`GroupMemo.walk` to a finite cover. `closure_exact` and `closure_least`
justify the [shared solver](../../planning/dependencies/src/lib.rs):
reverse the root and child enumerations for a stack, use the dense
membership array for the visited set, and skip hits without expanding
them. Only membership is compared. `source_exact` starts with immediate
successors, as in [Source](../../frontends/datalog/languages/dl-source/src/lib.rs):
a diagonal entry needs a nonempty cycle. The Source test compares every
three-vertex graph to transitive closure. `closure_simulation` lifts a
provider's local preservation law to a sequence of updates. This is a
sufficient condition, not an assumption that independently matching
each projected column suffices to match a row.

For conjunctive requirements, [HornReplay](proofs/calculus/HornReplay.v)
checks a trace from its seeds, set equality of the resulting facts and
closure under every rule. `check_sound` and `check_complete` characterize
least solutions. `restart` permits discarding rules whose outputs are
already present, not discarding rules merely because they are blocked.
[HornSchedule](proofs/calculus/HornSchedule.v) adds a fixed subsequence of
drivers. `exchange` moves a ready automatic rule forward without losing
feasibility. `schedule_exact` relates complete scheduling to an arbitrary
legal interleaving; `schedule_check` connects even a partial, quiescent
success to the least-solution checker. `checked_updates` lifts a provider's
joint simulation premise to the resulting demand set.

[HornCounters](proofs/calculus/HornCounters.v) accounts for the indexed
[implementation](../../planning/dependencies/src/horn.rs) one automatic
rule at a time: each premise occurrence subscribes once, a first insertion
pays for all copies, and only the transition to zero enqueues a nonempty
rule. Empty bodies start ready. Fired rules stay off. The heap minimum
corresponds to scanning remaining positions in increasing order.
[HornAgenda](proofs/calculus/HornAgenda.v) lifts these per-position laws to
every step. `minimum` identifies the next observable heap choice;
`equivalent` proves identical traces, remaining positions, known facts and
refusals for the indexed model and the scan. It models a heap by its
multiplicities, not by Rust's particular binary tree.
[HornTrace](proofs/calculus/HornTrace.v) proves an additional property
not implied by saturation: for distinct in-range drivers, a complete
trace is a permutation of *all* positions, its driver subsequence is
exactly the requested order, and every premise holds when read. In
particular it cannot drop or duplicate a check with no conclusions.
[Whole-atom advice](../../frontends/datalog/passes/seminaive/src/lib.rs)
uses positive reads as drivers, and requires a complete trace even for
checks with no outputs. This does not change the order of the separate
partial-read or delta-first policies.

[HornEvaluation](proofs/calculus/HornEvaluation.v) connects readiness to
answers. A step reads its premises from the current valuation, adds a
tuple satisfying its clause relation and keeps every previously bound
value. `valuation` identifies these executions with jointly satisfying
valuations, and `answers` proves equality of projected sets with a safe
written execution. The relation at each occurrence must be fixed and use
only the reported inputs and simultaneous outputs. This covers tests,
generators and reads of a fixed delta; it does not prove Rust expressions
pure or preserve evaluation counts. For opaque Rust, the producer requires
all prior names not bound simultaneously. The [variant checker](../../frontends/datalog/languages/dl-seminaive/src/lib.rs)
also compares the visible name sets, since positive Horn premises alone
cannot exclude capture of a new binding. Rust syntax analysis, name
resolution and the clause interpretations remain trusted.

[OccurrenceTransport](proofs/calculus/OccurrenceTransport.v) connects that
driver subsequence to [Round serialization](../../frontends/datalog/languages/dl-round/src/planning.rs).
`whole` justifies streaming positive hole positions without a lookup table.
`steps` proves that translation through hole positions agrees with direct
translation to normalized positions, including repeated requests and
missing keys. `crossing` filters host guards from the complete driver trace.
The correspondence premise is an ordered bijection on surviving positive
**read entries**, not equality of clause numbers or uniqueness of relation
names. Export to source clauses is a different map. `split` proves that
two reads of the same delta have one first occurrence, for any position
of the payload re-read after the key scan. [Export](../../planning/planners/cost/src/export.rs)
retains both normalized paths. [Advice](../../planning/planners/cost/src/cost/advice.rs)
replays the rewrite and compares split variants; first reads alone cannot
certify the placement. `make horn` compares the Rust selector lists on a
repeated relation with a generated equality and checks a split export and
its first reads against Rocq. These are fixture comparisons, not proofs
of the MiniLinq normalizer, VO checker or physical implementations.

`replay_first` proves the online check in
[orders.rs](../../planning/planners/cost/src/cost/orders.rs) exact for
arbitrary owner traces: skip previously seen positions and consume one
required position at each new owner. It must end with no outstanding
positions. This validates a **projection**, not the full valuation.
`reuse_iff` characterizes when this check also permits reuse of a price:
the first-read projection must determine the price on legal valuations.
Even the number of reads fails this test (`read_count_not_determined`).
For an order-only pin on a retained import, `Search::check_replay` therefore
requests an explicit order if the projection differs, or rebuilds the
model on the target's replayed VO if only its phases differ. Each such
hole is fixed once for this refinement; a conflicting directive fails.
The new model retains the original evidence and the report identifies
the original export. This is not a proof of the estimator or its prices.
The stock incumbent check separately compares the complete checked VO text
produced by replay without the evidence attachment, after reconstructing
the target Round. Validating a consumed VO in isolation does not establish
this equality. The common solver checks the pinned variant and nested
steps before handing them to the backend. The same check applies to
a split delta even without a user pin. The target can rename a scan
(e.g. parallel chunks): when the VO text differs, first check exact
reconstruction in the target's namespace. Then compare the common
steps modulo positive relation names at corresponding normalized paths.
The upstream ordering attachment is not an executable step. This relies
on checked Fork bindings, VO coverage and unchanged normalized occurrence
identity. A provider must still preserve the selected trace through its
own lowering.

After `make proofs`, `make horn` extracts both schedulers and the replay checker
to OCaml (requires `ocamlopt`) and compares Rust's trace and closed facts
or first blocked driver and premise. Fixtures include compiler-derived
bindings, duplicate premises and conclusions, and every three-fact system
with one rule per head, every seed and every ordered driver subset.
This is differential testing, not extraction of the production Rust code.
It trusts the translation of clauses to implications, serialization,
bounded integer representation, extraction toolchain and Rust containers.
The simulation premise for a new consumer is not inferred by the solver.

[StagedDemand](proofs/calculus/StagedDemand.v) proves both directions
between saturation and the [compiler's two closures](../../frontends/datalog/passes/stratify/src/fold_projection/maintenance/demand.rs).
First follow body predicates, even for guards. Seed all equalities of
reached arms and query output bindings. Then follow the first binding
for each demanded producer output. [BindingEdges](proofs/calculus/BindingEdges.v)
proves that any other binding is already required by equality.
`make maintenance` compares inferred slots before elimination against
both Rocq computations and checks the resulting equations as for
explicit catalogues. Numbering reached columns by dense offsets, the
Rust traversal and its correspondence to the source syntax remain
trusted, not extracted.

[ColumnSimulation](proofs/calculus/ColumnSimulation.v) proves that
row-wise inclusion on the inferred projections suffices for query
inclusion. `step_transfer` pulls an arbitrary joint observation back
through one round. `DependencyClosure.joint_simulation` lifts that
local proof to repeated steps for any set containing its own pullback.
`history` and `future_answers` then use recursive restart to cover
different insertion histories: compare the initial closures and each
pair of batches on the inferred projections. Applying inclusion in
both directions gives equal answers. `StagedDemand.consumers` permits
taking the union of separately inferred requirements, **not** joining
separately projected answers. A matching row must agree on **all**
requested columns together.
`recover` fills in forgotten single-use variables without disturbing
joins or requested outputs. Bodies must be named with the declared
arities; the compiler gives each wildcard a fresh name. This result
does not promise that a particular incoming interface supplies the
necessary updates. Inference only proposes views to the same checker.

[MaintenanceBehavior](proofs/calculus/MaintenanceBehavior.v) connects
validated representations to `Determinacy.behavioral`. Even different
original snapshots and different insertion histories give the same
future answers if their initial stored observations and corresponding
incoming observations agree. `emitted_answers` applies this to search
results. `current_not_future` exhibits a query whose current answer is
not by itself sufficient state for the next insertion.

[RepresentationSearch](proofs/calculus/RepresentationSearch.v) fixes the
original positive program, batch views, stored proposals and observed
query. Keys are ordered subsets of **positions**, including distinct
copies of equal clauses. `normalize_views` identifies positional
elimination with `RecursiveSelection.choose`; `interior` proves
contraction, monotonicity and idempotence. `query_failure` excludes
every subset below an unreadable normal form. From the normalized full
catalogue, delete one position and normalize again. For any feasible
target still contained, a deletion outside it preserves containment
and strictly decreases size. `search_exact` gives precisely the
feasible canonical keys. `same_answers` compares different private
states only when each is initialized from the same original database
and receives the corresponding views of the same batches.

[GroupMemo](proofs/calculus/GroupMemo.v) proves coverage without
duplicate expansions, cutoff and preservation of minimum price over
eligible **complete** implementations, not local cost substitution.
`memo_minimum` instantiates this for representation search. The finite
bound of two to the number of proposals is on expansions, not the
cost of normalization, code generation or physical planning. No
estimate is used as a pruning bound. [Search::group](../../planning/schedule/src/symbolic/search.rs)
uses an iterator stack in place of a pending list, remembers rejected
and redirected raw inputs as well as successful keys, and streams
implementations to the continuation. This relies on deterministic
idempotent normalization and a fixed context; membership in a group
does not by itself license a cache hit. The [provider](../../planning/planners/datalog/src/views.rs)
uses positional bit strings, retaining dense slots only inside an
implementation. `make maintenance` also compares the visited keys
and supported round implementations against Rocq. This is not a
proof of the Rust traversal, evidence bindings, cost estimates or
tie breaking. Unknown prices and replay use the existing planner policy.

[Elimination](proofs/calculus/Elimination.v) needs **less** than a commuting
step. Freeze lower strata and include seeds in `A` and `B`. For monotone
equations `X ≥ B(X,Y)` and `Y ≥ A(X)`, `elimination_iff` gives exactly
`X* = μX.B(X,A(X))`, `Y* = A(X*)`. `not_lockstep` rules out inferring
round equality. `liveness_paths` and `phi_paths` specialize this law to
CodeQL SSA, one variable at a time. Read seeds survive a failed destination
guard. The initial dominance frontier of writes, in contrast, must already
pass the liveness guard. The reconstructed frontier itself is unfiltered.

[Unrolling](proofs/calculus/Unrolling.v) drops the premise that the
equation has no self-dependency, and that it belongs to a component at all.
`B p q` is one round of the rules in which the calls to be replaced read `q`.
`unfold_anywhere` gives `lfp (B p p) = lfp (B p (B p p))` for **any** choice
of positive calls. It covers eliminating a relation, unrolling a rule into
itself and inlining a lower relation. `unfold_stratified` adds negation, also
inside a substituted definition, and keeps the source ranks. `rules_unchanged`
states the law for lists of ground clauses that may call themselves, with
an independent choice per occurrence. `half_the_rounds` compares rounds when
all changing calls are replaced; the other results say nothing about them.
`unread_definition` justifies dropping a definition nobody reads.
`doubled_step_alone` shows that the unrolled step without the copies of the
seeds loses facts. `closed_states_differ` shows that the rules agree on
their least model only: facts must not be added to the relation from outside.

[Unfolding](proofs/calculus/Unfolding.v) proves `unfolding_iff` for finite
families of ground conjunctive witnesses after evaluating frozen literals.
Empty conjunctions are seeds; each occurrence independently chooses a
definition. [Substitution](proofs/calculus/Substitution.v) proves the
non-ground step. `unfold_occurrence` extends and restricts valuations
for an arbitrary scoped continuation. `unfold_rule` distributes one call
over its definitions; `ground_occurrence` connects the two models **given**
a correct grounding. `repeated_output` reduces a head such as `A(x,x)`,
called as `A(u,v)`, to one with distinct projections in a caller that
reads `v` as `u`; `repeated_splice` adds the substitution of its body.
A clause `let y = e(x)` is a constraint, the graph of the pure function `e`
on `y` and `x`, so the same laws move it between rules. It cannot define a
variable the caller has bound before the call: `apart_splice` receives the
value under a fresh name and compares the two.
`wildcard_capture` and `dropped_join` refute removing
freshness and closed-output restrictions, respectively.

The [Rust rewrite](../../frontends/datalog/passes/stratify/src/unfold.rs)
checks distinct named actuals, freshens unbound locals per
occurrence, renames both sides of equalities and all predicate variables,
and checks both the caller and producer scopes for closed operands.
A repeated output renames the caller too, with the same function.
`computed` admits a `let` of one plain variable whose expression has no
binder, macro or attribute. Every plain path in it is then a free use, and
`Renaming` replaces the variables among them. Host names of a definition
must not meet a variable of the caller. That renaming preserves types is
left to rustc: the printers bind every variable of a Rust clause by reference.
`forward` excludes other uses of a forwarded actual. `Calls::select` reads
the calls to replace off the dependency graph. `Calls::replaced` checks that
an eliminated relation left the recursion and that an inlined one has no
positive call; an unrolled one calls itself again. The original definitions
remain while an output or a rule, including a negation, reads them. The
standalone entry checks both
contracts; stage runners check the boundaries and the callback checks each
new intermediate rule against the unchanged schema and recomputes the
signed graph in list order. Unaffected rules and labels are moved unchanged;
a label cannot be duplicated. Replacing calls only shortcuts paths, so a
previously acyclic relation cannot acquire a recursive evidence obligation.
The proof assumes well-typed pure total terms, fixed interpretations,
correct grounding, stratification and termination. It does not verify the
Rust parser, free-variable analysis, fresh-name generator or expansion
loop. `make unfolding` reifies a Rust splice with a wildcard, a closed
output, a join and frozen negation, and checks it against `splice_iff` for
all interpretations of those tables. Three more callers, translated from the
source rules and the Rust result, are checked against `repeated_splice`,
`apart_splice` and `splice_iff`: a repeated output, a computed output bound
before the call, and a chain of computed values. It also compares the executed
[SSA fragment](../../frontends/datalog/tests/unfold.rs) with Rocq on
three blocks, fixed predecessor and frontier graphs, and all 512 subsets
of first references, reads and writes. The Stage 1 reverse-flow fragment
tests the distinction between filtered recursion and unfiltered output.
Unrolled walks (twice, four times, and after eliminating a second recursion)
and inlined per-key graphs are executed against the original rules on all
512 graphs with three nodes, and chains of computed ranks on 8192 inputs.
This is testing, not a proof of the Rust code.

[`views::strides`](../../planning/planners/datalog/src/strides.rs) adds no
rule. Every option it lists is this rewrite applied to named relations, zero
or more times, so the answers rest on the argument above. Its price is an
estimate from one run of the source and no premise of any rule. `in_turn`
withholds the price where a rule joins two growing relations: the law covers
those rules, but nothing measured estimates them.

[ProjectionFold](proofs/calculus/ProjectionFold.v) treats the reverse
direction: when can a consumer use an existing recursive relation instead
of repeating its joins? `projection_fold_sound` checks equality of sets of
projected clause classes. `projection_coverage_iff` proves necessity for
the law **uniform over all interpretations of those classes**, not for
equivalence on a particular schema with extra constraints.
The [Rust pass](../../frontends/datalog/passes/stratify/src/fold_projection.rs)
numbers variables by first occurrence and checks producer coverage and
column identity. [ProjectionRules](proofs/calculus/ProjectionRules.v)
checks the positive rules themselves. `aligns_spec` proves head-first
backtracking equivalent to existence of a head-preserving map with body
inclusion. Each `_` becomes its own existential in the Rust matcher and
exported clauses. The theorem also permits literal `None` positions, which
map only to `None`. Clause inclusion transports valuations in one direction;
the checker requires union coverage in both directions. `checked_fold` uses
`reuse_fixed` to lift this result to positive recursive systems.
`checked_family` proves simultaneous substitution for one unchanged producer.
`checked_forest` also permits chains and multiple producers. Its certificate
checks projected rule coverage and decreasing ranks on **new reads only**.
Each producer must describe the whole original equation, including rules
removed by another choice. `cyclic_failure` shows why checking individual
edges alone is insufficient. `matching_exact` proves that selecting every
consumer arm equivalent to a projected producer arm covers the union iff
some subset does, under `aligns`. `projections_discover_exactly_the_removable_unions`
compares discovery and the actual removed labels with exhaustive subsets
and all two-element databases for five binary arms with at most two variables.
`surviving_prefix` and `covered_project`
justify checking prefixes and isolated positions before trying a joint
column map. `check_aliases` proves that pointwise equal
producer bindings preserve the check, including bounds. This permits
skipping aliases **only in existence tests**, not when comparing costs.
`Parameters.ParameterTrie.visit_exact` proves that pruning a finite
label tree by a pin gives the same ordered leaves as filtering after
flattening. It assumes a well-formed parameter and does not verify the
Rust stack or the generator. The [graph operation](../../planning/planners/datalog/src/views.rs)
excludes paths back to the consumer before offering the next choice.
The proof does not certify the Rust enumerator or completeness for arbitrary
equivalent queries.
[ViewExtension](proofs/calculus/ViewExtension.v) proves the complementary
case of introducing a relation. `union_requirements` characterizes the
columns needed at all calls. `checked_program` lifts local reconstruction
to preservation of the original least solution under a positive context.
[The pass](../../frontends/datalog/passes/stratify/src/factor.rs) checks
the caller variables against the head and every read outside each selection,
including skipped reads and other calls. `checked_permuted_program` pairs
each consumer with an independently supplied body and requires a permutation
of its expansion. `Certificate.checked` takes separate original and emitted
rules. It checks read multiplicities, owners, result columns and the actual
argument order after erasing hidden variables from the witness. The emitted
semantics cannot inspect hidden variables. The [offline exporter](../../frontends/datalog/passes/stratify/examples/factor_proof.rs)
takes the two serialized programs. Standalone reconstruction returns source
positions in definition order only after matching the entire suffix.
The exporter uses these positions for hidden names, not for arguments of
emitted calls. `make projection-fold` runs this same command. It covers a
key needed only by an intervening read and two interleaved calls sharing a
key under different variable names, and a reversed three-read caller
whose two uses of one relation must also be permuted.
[Stratified](proofs/calculus/Stratified.v) proves that taking one least
fixed point per stratum yields the unique stable model of the reduct.
`reduct_map` compares least models at every frozen interpretation, with
the same fact map for negative reads and answers. `compose` chains these
comparisons. `reuse_certificate` uses the identity for a projection forest
with positive reducts and no extra producer clauses. `factor_map` uses
inclusion into the enlarged vocabulary. `transport` freezes negative reads
at the projection of the **target** result. Each exported `certified_stratified`
therefore allows different source and target strata. In that theorem the
unchanged rules, positive reducts and stratification are parameters.
[SignedRules](proofs/calculus/SignedRules.v) discharges those obligations
for positive and negative reads, closed parameters and pure `where`
predicates. The same host interpretation supplies each closed value
and interprets each predicate on its ordered arguments, including in
the four DOOP certificates. Rust interns the syntax; Rocq neither
evaluates Rust nor checks purity. `run_rules` interprets one list of all
public rules without consulting the rewrite witness. `accounts` separates
plain positive statements from the signed context by inspecting negative
reads, parameter bindings and predicates. It compares both subsequences
in order, with multiplicity. `checked_middle` identifies the intermediate
operator with the factor input at every interpretation. `checked_program`
uses `regroup_original` and `regroup_public` to transport both endpoints,
uses `index_definitions` to identify the emitted private clauses with
the indexed templates only after checking their head IDs in declaration
order, checks both rank assignments (including private definitions and calls),
restricts input to declared EDB predicates and excludes extra producer
arms. `certified_program` compares the resulting programs on all original
facts without stratification hypotheses. It does not verify SCC discovery.
`joint_certificate` groups the factor input by
predicate, checks those equations together with the removed arms and
proves the resulting intermediate operator equivalent to the factor
input with the redirections retained. `make projection-fold` exports
the three Source programs for a recursive example below negation. Rocq
accepts the composition and rejects a reversed projection even when the
factor step alone is valid. The schedule expansion test checks the seven
surviving rows. `certified_joint` interprets the emitted single-read
clauses, not abstract images, in the final equations. `checked_image`
checks every producer head width, the column order and repeated output
columns; repeated named input variables would filter rows and are
rejected. `bounded_lfp` only needs agreement on subsets of the abstract
least model. The original producer equations supply row witnesses there,
including a valuation for extending wildcard matches. Producers must be
derived, with no input facts. `partition_ok` checks both flat lists of
positive variable clauses against the proposed partition, including
duplicate clauses and their owner IDs. The parser, identification of
opaque unchanged context and translation into numbered clauses remain
trusted. Neither the partition nor abstract projections occur in the
final program operator.
[LiveCounts](proofs/calculus/LiveCounts.v) relates the discovery counter
in [factor.rs](../../frontends/datalog/passes/stratify/src/factor.rs) to
that liveness check. Count named argument positions, not atoms. Entering
the first use adds one live variable; entering the last removes one.
Both events can occur at the same position. `push_many` and `pop_many`
preserve the invariant in both directions. `selected_live` identifies a
nonzero counter with a binding used in the rest of the clause or its head.
[LiveColumns](proofs/calculus/LiveColumns.v) proves in `caller_read`
that injective renaming lets every caller use the template's occurrence
counts. `factor_columns` relates the ordered result to `ViewExtension.required`.
`make projection-fold` also compares the **ordered** emitted helper heads
against those computed by Rocq. This assumes dense first-use numbering;
the independent expansion check still has to recover a valid renaming.

`fewer_callers` proves monotonicity of the required columns under caller
inclusion for fixed templates. The planner validates the selected positions
and grouping directly. Standalone validation without a receipt may backtrack
over ambiguous self-joins. The comparison also reifies all
three DOOP virtual dispatch callers and each of the three pairs, checks
each expansion against the original body, proves the resulting instances
and checks that every projected column is needed by a selected caller.
This checks neither the Rust parser nor enumeration or completeness of
the Rust search. In particular the proof checks the resulting permutation,
not the choice of a representative among symmetric matches.

`make projection-fold` exports the actual DOOP producer clauses and removed
rules with their original variable identities, not class numbers. It checks
the replacement column, proves the original and renamed-main cases, and
rejects the wrong column and an edge without a reachable-caller premise.
It also extracts the projected slots and removed rules from a joint
two-consumer selection, checks them with `checked_family`, checks all
16 acyclic selections of three interchangeable predicates against
`checked_program` with independently computed path lengths, and executes
recursive examples with duplicate witnesses, repeated columns and other
consumers. For the three-predicate fixture `checked_program` proves
monotonicity and checks both inclusions between each producer and the
union of retained and removed clauses at its original head. No assumption
about producer completeness is required for this positive fragment.
The Rust parser, reification, typed direct
copies, correspondence to the surrounding equations and their monotonicity
remain premises. No bag or round equivalence is claimed.

[FiniteClosure](proofs/calculus/FiniteClosure.v) uses `Iteration.reference`
on an enumeration containing every fact. For monotone `F`, `close(S)` is
the least superset of `S` closed under `F`. Repeated entries are harmless.
`restart` proves that starting again from any `P` between `S` and `close(S)`
gives the same saturation. `local_saturation` proves that replacing the
step of one group by its entire closure preserves the least common solution
with another group. Neither theorem proves fair scheduling, race freedom,
or profitability.

[Propagation](proofs/calculus/Propagation.v) fixes the unchanged columns
of a row as a key. `guarded_paths` identifies `FiniteClosure.close` with
reachability from that key's seeds. The guard applies to the **destination
of each edge**, never to initial membership. `switch_after_prefix` permits
a handoff from sparse rounds under the two inclusions above. With the edge
itself as seed and no guards, `positive_paths` proves both left and right
extension compute the same nonempty paths. `cycle_members` then uses
[Diagonal](proofs/routes/Diagonal.v): only the diagonal can be replaced
by membership in a nontrivial SCC or a self-loop.

In [Round](../../frontends/datalog/languages/dl-round/src/propagation.rs),
`recognize` checks the point, edge orientation and guard permutations;
`transitive_closure` additionally checks the exact seed and endpoint.
[Cycle replay](../../frontends/datalog/languages/dl-round/src/cycle.rs)
checks private use and supported types. The planner and printers use the
same two writer references. [Sweep eligibility](../../frontends/datalog/passes/optimizations/src/lib.rs)
is separate: at most one positive guard fits the current mask, and automatic
selection requires an input edge and a guard on a keyed relation.
`make propagation` compares recognized column assignments on small graphs
with the executable closure. The proof assumes the correct per-key inputs;
neither source recognition, packing nor device iteration is verified by it.

[HornClosure](proofs/calculus/HornClosure.v) specializes this to `Positive`'s
nonempty witnesses. Frozen predicates have already been evaluated; ground
facts with no recursive premises are supplied as seeds. For a **fixed**
finite system, the checks quantify over every initial set of facts:

- `entails P Q` checks every implication of `Q` by closing its premises under
  `P`. `equivalent_exact` checks both directions. To test redundancy, compare
  the original rules with the rules after deletion.
- `obstruction` looks for a head `b` with enabling premises `W` such that
  no `a` in `W` derives `b` by itself. `counterexample` certifies a reported
  failure. `additive_exact` and `graph_exact` prove that absence of such a
  witness is equivalent both to preservation of binary unions by closure
  and to reachability in a fixed graph on the facts. `graph_correct`
  constructs one such graph using singleton closures.
- `a → b, a ∧ b → c` passes: it has the same closure as `a → b, a → c`
  even though the first step differs. Remove `a → b` from the first system
  and the check returns `c` with the two indispensable joint premises.

This is an executable reference decision procedure, not a recommendation to
ground a query or materialize the reachability relation at planning time.
It does not decide equivalence for all databases, or for a restricted family
of legal seeds. A negative result need not rule out a different encoding,
a richer seed computation, or a consumer-specific replacement.

Key partitioning has a different proof. `slice_round` allows a subset of
facts whenever each retained head keeps every recursive premise of every
one of its witnesses. Restricting the rules and seeds then preserves **each
reference round** on that subset, even for nonlinear rules. Slices may
overlap; this theorem does not license counting the overlap twice.

For example, in Polonius `N5` moves a loan between origins at a point and
`N6` moves it along a control-flow edge. With `subset`, liveness and kills
frozen, each enabled transition needs only one recursive fact. They form
one graph per loan on `(origin, point)`; the kill test is at the **source**
and the liveness test at the **destination**. This reasoning does not
authorize the current GPU bit-vector closure: `dl-round/src/propagation.rs`
recognizes one step with one changed column and a binary frozen edge. The limit of
one positive guard in `datalog-runtime/src/bitvector_closure.rs` belongs to its mask
construction, not to graph reachability. Conversely, Polonius `N2` composing
two `subset` facts can require both. Its generator-edge formulation needs
a separate argument about the generators, not just a scheduling change.

[SupportReduction](proofs/calculus/SupportReduction.v) uses the **same**
positive witness semantics for semijoin pruning, with eliminated rows as
facts. Each occurrence-tagged row needs a match in every required support
group. An empty group seeds a deletion; a nonempty group gives an implication
from loss of all its members. No groups means no reason to delete. The
complement of the least loss closure is the greatest locally supported set,
also obtained by a quiescent delta run satisfying the iteration invariant.
For the positive `AtomOrder` fragment, the input rows bound the computation
and every complete valuation survives. On the Boolean triangle `x = y`,
`y = z`, `z ≠ x`, no row is deleted but no valuation exists. Thus this
does not prove global consistency, nor that a particular partial or two-pass
MiniLinq schedule computes the full local closure.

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

[ViewProjection](proofs/calculus/ViewProjection.v) separates two conditions
on filtering rows and projecting their columns. Projection always distributes
over union. Transporting disjoint batches without readmission requires
injectivity on the retained rows, and with decidable row equality this is
also necessary. Fixing a column before dropping it gives a `View`; dropping
a free bit can both duplicate a batch and turn a fresh row into a known key.
Thus partitioning the computation and appending its outputs as fresh facts
are different permissions.

#### Sharing work by key

[Factorization](proofs/calculus/Factorization.v) treats a scan as a bag
of occurrences. Given a key `k(r)`, a pure computation `W(k)` over one
snapshot, and an arbitrary continuation `emit(r,w)`, `factor` proves

```text
for r in rows:                 for k in distinct(map key rows):
  for w in W(k(r)):              for w in W(k):
    emit(r,w)                      for r in rows with key k: emit(r,w)
```

equal **up to permutation**, not sequence equality. The proof constructs
the groups, including repeated rows, and uses `exchange` to commute two
independent enumerations. Delta factorization carries the group; payload
rejoin must recover the same group from the same changing relation.
The continuation may still depend on the entire row. A distinct-key scan
alone is insufficient even for sets if a discarded payload affects output.

The same `exchange` interchanges a list of sinks and a common traversal:
tag outputs by sink, and keep every witness. `cache_exact` characterizes
reuse for arbitrary pure consumers of witnesses: every read at a key
must return the same bag as its cached lookup. In contrast, a projected
union can use `union_support` and `distinct_keys` when only membership
is observed: two equal witnesses can produce one result instead of two.
This composes with `Partition.admission`, not with a count of candidates.

[MaterializationPlan](proofs/calculus/MaterializationPlan.v) lifts both
laws to a publication epoch. A hole is a scheduled occurrence, not a
rule name. Tag outputs by admission owner. `shared` requires each
continuation to factor through the live columns of the same prefix; a
buffer must retain one row per witness, including equal projections.
`fused` exchanges witness and branch order under the same premise.
`projected_union` permits duplicate elimination only for membership.
`substitute` lifts membership through both the witness enumeration and
the collection of groups. Given a partition of the occurrences,
`epoch_admission` therefore allows ordinary and projected singletons
alongside shared groups. A consumer counting candidates needs the
stronger `epoch_bag` premise. Stale snapshots and changed owners have
explicit counterexamples.

[LiveColumns](proofs/calculus/LiveColumns.v) derives the cut for a sequence
of pure probes. Each reads leading keys and binds a consecutive block of
fresh IDs. A head reads its fields in order, possibly with repetitions.
Keep the head and probe inputs whose IDs precede the cut, in first-binding
order. `row_exact` characterizes agreement on this **one row**; `least`
separates every missing column over unrestricted Boolean rows. The
implementation is [live_columns](../../frontends/datalog/support/src/lib.rs),
also used for private set relations. `reads_suffice` propagates agreement
through every probe; `cut` gives an executable unpacking and `shared_bag`
instantiates `MaterializationPlan.shared` with tagged outputs. The
[GPU checker](../../backends/gpu/datalog/src/shared.rs) obtains the width
by counting fresh payloads. `make witnesses` compares its projection
against Rocq on 100 combinations of cuts and heads, including a probe
with no payload. These are host tests. Physical lookup, codec correctness,
the snapshot and faithful lowering are premises, not consequences.

[WitnessObservation](proofs/calculus/WitnessObservation.v) distinguishes
this row layout from information about a **collection** of witnesses.
`independent_iff_marginals` says that arbitrary independent continuations
distinguish exactly the per-sink projections, each as a bag or a set.
The pairs `(0,0),(1,1)` and `(0,1),(1,0)` agree on both single-column
bags but not on the joint bag. Adding a sink reading both invalidates
that equivalence. `dedup_iff` permits deduplicating a shared buffer for
all such continuations exactly when no sink observes multiplicity or
the buffer already has no duplicates. This is not a necessity claim
about a particular suffix that can discard its input.

`cached_admission` allows a final set projector to omit a key already
emitted for this owner, either in this successful attempt or in a previous
publication. Its premise is history inclusion, not equality of candidate
bags. The [GPU emitter](../../backends/gpu/datalog/src/shared_emit.rs) keeps
a separate table per projection. Only equal nonzero full keys hit. A short
witness or output lease cannot update the table, and a successful projection
is retained across sibling retries. The proof models the order of these
events, not CUDA atomic semantics, allocation or the generated Rust.
`compact_refines` derives the history premise from a direct-mapped table
with arbitrary slot collisions and uncacheable keys. `short_attempt` leaves
the table untouched. `committed_attempt` permits distinct permutations
of the deciding atomic events and output reservations, bounds the live
prefix, and gives both fresh membership and the next table invariant.
`epoch_admission` requires group equivalence only on absent keys, so a
cached projection can compose with ordinary branches and projected unions.
The event model assumes a per-slot order consistent with the returned full
keys and successful outputs retained through publication.

The [GPU binder](../../backends/gpu/datalog/src/bindings.rs) decodes
one evaluation per terminal, checks the required projected unions and
checks the arena independently. [Shared replay](../../backends/gpu/datalog/src/shared.rs)
reconstructs groups in schedule order within each publication cut.
Union priority and deepest-prefix selection are policies, not premises
of these theorems. The proof assumes local equivalences and the partition;
it does not derive them from Rust syntax or verify the emitted kernels.

These are laws about enumerations. They do not verify Rust dependency
analysis, storage order, equality of physical snapshots, or the GPU
implementations. In particular, sharing across a publication needs a
separate proof that the observed reads have not changed.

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

[Eligibility](proofs/calculus/Eligibility.v) relates ranking to manual
validation. `assess_validate` factors assessment into validation and
pricing; `assess_rejected` makes rejection independent of price. In Rust,
`Space::validate` and `Search::validate` consume an exact receipt before
applying the predicate. `rank` uses the same check after restricting by pins.
Missing or surplus bindings are structural errors, not `Ok(None)`. A failed
computation or predicate returns an evaluation error, not a rejected plan.
`validated_exact` specifies the validated result of a given exact path.
`selected_agreement` shows that the selected receipt covers the pins and
validates to the same artifact **on the same tree with the same predicate**.
The winning path needs unique keys; Rust checks this before accepting a
receipt. No ordering laws are needed for agreement. Changing a resource
budget can invalidate a receipt without changing the generated code.
Determinism of the Rust producer and predicate remains an obligation.

**Bounded selection.** [BoundedSelection](proofs/calculus/BoundedSelection.v)
applies `scan` to the ordered list of terminal outcomes **after** pin
restriction, **before** eligibility. This is the contract of
`Search::constrain` followed by `policy::plan`. `scan_spec` relates the
one-pass implementation to collection on the allowed prefix. `prefix_error`
and `overflow` distinguish an earlier error from the first unassessed row;
`no_partial` rules out publishing any successful answer on overflow, including
an empty optimum. `within_budget` identifies the left fold with
`Outcomes.select` under totality and transitivity of the comparison.
`selected_agreement` requires unique winning keys for exact replay;
`selected_minimal` compares only the eligible, matching paths. A known
static product has a different error precedence: `preflight_spec` and
`preflight_precedence` permit rejecting it before any candidate evaluation.
Rust only needs to observe that the count exceeds the limit, not compute
the whole cardinality. Neither theorem bounds domain discovery, checks
Rust closures or reasons about failure to link a graph.

**Anytime selection.** `policy::anytime` uses `prefix`, not `scan` or
`preflight`. At zero it does not enter the traversal. Otherwise `rank_matching`
unwinds **after** assessing the last allowed match; the static interpreter
takes the same prefix of `Space::candidates`. `prefix_spec` and `anytime_spec`
identify the accumulator, error precedence and completion bit with selection
on `firstn` after restriction. `completed` recovers full selection only
when the end was observed. `no_incumbent` excludes eligible rows only in
that prefix. `anytime_agreement` and `anytime_minimal` give exact validated
replay (unique keys) and prefix optimality. `improves` compares successful
incumbents for nested prefixes of the same traversal and ranking, not
elapsed times or distinct evidence. The Rust emitter can still fail; a
cutoff flag neither certifies an emitter nor suppresses a reached error.

[ScheduleExample](proofs/calculus/ScheduleExample.v) models the maximum
wave width of a particular recursive program. `make -C doc/formal linker`
also runs the [parsed Rust schedule](../../planning/planners/datalog/examples/support/outcomes.rs)
from Datalog source through stratification, semi-naive expansion, storage,
fork, dependent batching and a width check. It compares exact replay,
validated replay and selection to Rocq for 25 binding maps, including an invalid prefix,
a late checked failure, an ineligible result, a tie and non-prefix pins.
The same comparison runs all 25 pin maps at limits 0 through 7 against
`BoundedSelection.search` and `BoundedSelection.anytime` (200 judgments
each, including the completion bit for the latter). Successful Rust outputs are
compared as whole Round programs against directly specified schedules.
Rocq compares receipts, failures and width, not the internal representation
of those Round programs.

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

[ValueTerms](proofs/calculus/ValueTerms.v) models the parsed value tree
shared by `Names::evaluate::<T>` and `Names::evaluate_term::<T>`:
a Boolean or unsigned literal, a constant path, or a constructor path
applied to zero or more value trees. A binding has one nominal result
sort. A constructor additionally declares an ordered list of input sorts
and a partial function from their typed tuple to that result. A bare
constant and a nullary call are distinct. The host supplies literal
classes and bounds; for Rust unsigned types (`u8`, `u16`, `u32`, `u64`,
`u128`, `usize`) a literal must fit and any suffix must match the expected
type (`unsigned_exact`). No equality on arbitrary argument values is needed.

`evaluation_exact` equates successful evaluation with a derivation of the
typed value and its arguments. Each argument starts in the **constructor's**
package, not the caller's; an explicit qualifier changes the binding and
hence the scope for its own children. `type_sound` and `ill_typed` connect
evaluation to static typing. `wrong_sort`, `wrong_form` and `wrong_arity`
exclude a mismatched result, misuse of a constant or constructor, and too
few or too many arguments. A well-typed builder may still reject its tuple.
`denote_relinked` and `decision_relinked` traverse all qualifiers and
require preserved bindings, including the builders. `substitute_argument`
permits equal denotations at any position in a decision; `decision_exact`
assumes the intersection law.

A statement `require expansion_strategy == resume_passes(3);` looks up
the property first. Its sort and package supply the expectation and
lexical scope for the right side. For one resolved property `P`, selected
versions `S` and right side `t`, `check_exact` gives the following condition
on a plan `a`:

```text
∃ v. evaluates(package(P), t, sort(P), v)
     ∧ ∀ s ∈ S. observe(P, s, a) = Some(v)
```

`wrong_rhs` and `rejected_clause` distinguish a binding error from an
unsatisfied predicate. `conjunction` requires **all** statements on the
same plan. `missing_observation` rules out absent values; `scoped_conflict`
excludes unequal pins on the same property when their selections overlap.
This model starts after selection and subject resolution. `indexed_property`
takes a source reference as the index in `require size_ratio(R) == 4;`.
`list_property` resolves the source references in `require join_order == [R, S];`
per rule (§15); they are not constructor arguments. The separate `name[graph]`
form embeds a graph, not a value tree. Neither source resolution nor graph
parsing is proved by `ValueTerms`. Rust accepts a bounded fragment (tuple
arities 0–12 and at most 64 argument levels). The
[implementation](../../planning/schedule-graph/src/terms.rs) links the
entire tree before invoking builders, whereas `denote` is a partial function
without effects. They need not report errors in the same order.
The model is not extracted Rust and
does not certify `syn`, downcasts, host type registrations or builder purity.

`table_total` applies after evaluating keys and values. `Names::table`
checks the entry count, resolves keys against the supplied finite domain
and rejects an already occupied slot. With lawful key equality these checks
give one value per domain key, independently of the key spelling. The proof
does not certify the implementation of Rust `Eq` or the serial cost model.

[Elaboration](proofs/calculus/Elaboration.v) interprets a domain value as
a set of admissible implementations. At each coordinate, the package must
prove that `meet` denotes intersection. The initial restriction is the first
assertion; absence of assertions leaves that coordinate unconstrained.
`solve_exact` characterizes the result by conjunction, `order_independent`
proves invariance of the denotation under permutation and `conflict`
excludes any solution after rejection. Equal denotations need not have
equal concrete representations; deterministic lowering also requires the
consumer to respect that equivalence.

[Requests](proofs/calculus/Requests.v) connects solved coordinates to
compiler-owned requests. `lower_exact` requires each **successful** update
to denote the previous restrictions conjoined with the new one.
`lower_permutation` equates the denotations of successful permutations;
it does not establish that all orders succeed. An interpreter must also
preserve definedness under permutation. `discharge_exact` characterizes
the final checks as conjunction on one artifact. It makes no claim about
the order of error messages.

Correspondence with the [Rust interpreter](../../planning/planners/cost/src/cost/formula/schedule.rs):

- `Statement::focus_with` restricts the current set of rule versions by
  a fallible predicate. `Statement::constrain_with` computes one value per
  selected version, never a replacement scope or a key supplied by the
  package. Both use the export's read-only `RuleSource`. Correct mapping
  from authored to specialized clauses is a Datalog obligation, not a
  consequence of the intersection theorem. The `partition` test compares
  external selection and order resolution against `delta` and `join_order`.

- `Decisions::assert` inserts the first assertion and calls `Domain::meet`
  on repetitions (`Elaboration.solve`). `bind_with` finishes every assertion
  before specializing passes. `Decisions::finish` rejects unread pass-only
  coordinates and invokes `Domain::LOWER` once per solved key, not per use.
  The typing and isolation of these tables rely on Rust and `TypeId`.
- [`RuleProperty`](../../planning/planners/cost/src/cost/formula/schedule/property.rs)
  specializes `Domain` to singleton equality on a rule version. A solved
  pin is lowered once. Numeric conjunction requires the same nominal type
  and equal value; a report-key collision between types is a link error,
  not identification of their domains. A provider can check a partial
  projection before lowering. `check_rules` checks **every** observation
  after edits, rejecting missing observations. The package owes agreement
  between `selected` and `reported`, and evaluation of its printed values.
  `application_rule_property_is_checked_printed_and_replayed` and the
  parallel and GPU integration tests exercise this boundary, not a general
  proof of those laws.
- `Requests::bind` binds an export and invokes each request's `validate`.
  `Schedule::realize` checks all edit ports before running the solver,
  lowering, ordered edits and typed transformation (§30).
  `Requests::check` checks the resulting output type
  and each applicable postcondition (`Contracts.guard_exact`). A request
  claiming `!requires_output()` owes a proof that input validation and the
  solver already establish the obligation. `PlanConstraints` claims this
  only in the absence of physical pins. Its order requirements are still
  resolved by the Datalog solver. The direct numeric API borrows one such
  request. `Schedule::from_requests` accepts an already solved product,
  bypassing intersection but using the same binding and output checks.
  `StockConstraints` requires an output for recursion and ratio pins, not
  for prices. The batch provider's `LaneLimit` intersects upper bounds by
  minimum and checks the emitted width. Neither `PlanReport::tuning` nor
  membership in a report proves the invocation queue implements a decision.
- `Library::proposals` binds one nonempty finite parameter per applicable
  family (`Parameters.parameter`); `Planner::select` applies pins, rechecks
  each reached term, and prices eligible complete artifacts (`Outcomes.assess`).
  Replay checks the current predicate without using a price. The stock
  CLI has no additional application predicate after compiler checks.
  An inapplicable family contributes the identity, not a failing branch.
  Only the static product preflights the cap. `selection::candidates` can
  also consume an export reached by `Search::bind` (`Outcomes.bind`):
  the declarations are local to that continuation, and the accumulated
  path, not an intermediate winner, is restricted and priced. A failure to
  discover a domain is a structural error outside the finite-tree theorem.
- `native::register` fixes the provider's goal and graph endpoints before
  type erasure, keeping its output type (§30). Provider and solution
  identity checks, sole ownership before emission, and Rust
  namespace resolution are additional implementation conditions, not
  conclusions of `Linker`. Provider semantic laws, compiler costs, rendered
  schedule round trips and target-specific code generation remain unverified.
  `native::Package` links the same provider with its two libraries and
  renderers. `MacroPlanner::link` imports only the common Datalog vocabulary
  and that package. The [private packet test](../../planning/planners/cost/tests/support/native.rs)
  checks exclusion of stock definitions, printing and receipt replay.
  The [source guard](../../tools/check_sources.py) checks declared non-dev
  edges of `cq-dependencies`, `cq-schedule`, `cq-schedule-graph` and
  `cq-stage-schedule`, and resolved non-dev dependencies transitively.
  Only the stage adapter may reach the MiniLinq stage ABI. This is not
  dialect separation for `cq-cost` or proof of a package's semantic laws.

`make linker` also compares the external [batch policy](../../planning/planners/cost/tests/support/requests.rs)
with `Requests.batch` on all 27 pairs of assertions and candidate outputs
from `{0,8,32}`, and with `Requests.best` for unrestricted and two pinned
searches. The guard checks the observable size, score and binding, not
arbitrary handlers. The Rust tests check the guide's two export lists and
run its batch example. These are finite regression checks, not extraction
or a proof that Rust implements the definitions for every input.

#### Ordered local decisions and residualization

[Planning](proofs/calculus/Planning.v) and the
[Rust interpreter](../../planning/schedule/src/policy.rs) distinguish
the following operations. None requires a fixed compiler stage list.

| Rust operation | Model and implementation obligation |
| --- | --- |
| `Work::local`, `require`, `combine`, `quote` | `combine_union`, `total_extensional`, `charge_once`. A `BTreeSet` realizes membership modulo order and duplication. Prices must be pure, nonnegative and in the same units. `bounded_exact` describes the final bound; checked intermediate sums can fail early because no term is negative. Missing quotes and provider-defined products are additional Rust failure cases. |
| `Alternatives::new`, `extend`, `map`, `bind` | `nonempty`, `bind_order`, `bind_laws`. Head then tail represents `leaves`; the first continuation's entire tail precedes any later continuation. Finiteness, determinism and absence of observable effects are requirements on Rust iterators, not type guarantees. |
| `pin`, `try_select` | `pinned`, `stable_rank`, `first_minimum`. A pin substitutes a singleton before ranking. Strict comparison and known prices are necessary for replacement; unknown is not maximal. The cached head price assumes purity. A failing validator aborts, outside the pure ranking lemma. The minimum theorem uses naturals, not arbitrary floating-point estimates. |
| `policy::plan` | `selection_origin`, `selected_replay`, `published_replay`, `BoundedSelection.selected_agreement`. Both spaces rank eligible proposals by score then canonical bindings. Replay requires exact unique keys and current eligibility. `PlanError` distinguishes the host limit, checked errors, no eligible result and emission rejection. `Residualize` sees only the chosen artifact (`residual_identity`); equality needs the same projection and deterministic emitter. |
| `MacroProgram` | `MacroAssembly::encode` checks variant membership and the common terminal ABI, serializes and resolves the assembly. Fixed compilers do this before ranking. With backend choices, `Backend.selected_output` covers successful completion **after** selecting a checked packet. The residualizer publishes the checked bytes with their hash. Rust separately checks export and pipeline fingerprints. No theorem here proves a hash injective or this serialization faithful. |

`policy::plan_with_receipt` calls `policy::plan` before observing the emitted
result. `Planning.receipt_exact` relates a permutation of an eligible winning
path to its emitted value and both identities, for the same interpretation.
`selection::Mode::select` only decodes the wire receipt and adapts diagnostics.
Other hosts can use their own types with `Eq`; lawful equality, honest
observations and any hash collision assumptions remain host obligations.

[Joint macro planning](../pipeline.md#searching-across-export) uses
[`host::export`](../../planning/planners/datalog/src/host.rs) to observe the registered typed prefix, not to infer
a VO from an arbitrary call packet. The exporter validates the CQ/VO pairs,
origins and Round. `selection::exports` uses `Compiler::check_incumbent`
to validate the complete record before `check_input` and `check_incumbent`.
The latter receives `Incumbent` and must justify replay; there is no default.
Stock providers check the recorded target and use `Incumbent::reconstruct`.
`Provider::check_incumbent` is a partial identity on the export
(`Contracts.guard_exact`): the serial provider requires exact Round equality;
parallel and device providers reconstruct their physical programs before
comparison. A parallel certificate must also pass a guard **before**
projecting its Round, since omitted fields cannot be checked afterward.
A private provider owes the same preservation law. The Rust guards and
[host comparisons](../../tools/check_schedule_expansion.py) do not prove
that the provider implements the law for every input, or that the generated
code runs correctly on hardware. Specialization recovery must reproduce
the checked strata, not necessarily the original spelling of a decision.
These are executable acceptance checks, **not** a Rocq proof of the
compiler, the prefix observation, optimizer, macro reconstruction or timing.
`Mode::select` checks the selected export and emitted identities before
publication; provider-supplied identities are trusted, not equivalence proofs.

The serial package combines startup and evaluation charges; the parallel
package ranks complete scan settings before projecting manual fields.
The device package restricts factorization to eligible variants, reuses
only matching cuts, binds expansion to legal recursion and root placement,
then checks both writers for cycle replacement. Merge offers share the
same recorded-history or estimated publication model. These policies use
the ordered interpreter; the graph recognizers, target restrictions,
floating arithmetic, estimator accuracy and preservation by the resulting
machine code are **not** derived from `Planning.v`.

`make linker` compiles a third comparison emitted by
[policy.rs](../../planning/schedule/tests/policy.rs): all 64 three-offer
price vectors over `None`, 0, 1 and 2, repeated and distinct resource keys,
dependent enumeration order, and successful or rejected publication under
unrestricted and pinned search. The parallel fixture also executes the
manual example from [the guide](../pipeline.md#competing-inside-a-compiler-decision).
These checks guard the mapping above, not a source-level equivalence proof.

A route is a list of arrows whose input and output ports are existentially
packaged. `elaborates_exactly` proves that elaboration yields a typed arrow
if and only if the declared endpoints and every adjacent port agree.
The empty list is identity; a graph may return its sole input directly. `elaboration_sound` transfers the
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

`nested` lifts `C → D` at specification `T` to `P → Q` at `S`. None of
the four representations need coincide. In [Optimization::nested](../../planning/schedule/src/contract.rs)
`project` returns the child goal, source and frame (`extract_law`); `child`
supplies the computation; `plug` consumes its result, producing a candidate
and witness; `validate` tests the candidate against that witness and frame
(`checked_plug_exact`). `nested_resolve` preserves the ordered trace of
consumed sites. `nested_exact` characterizes replay by **the same receipt**
and successful reassembly. `nested_sound` assumes both `extract_law` and
`plug_law` as well as the child preservation law. Rust cannot prove them.

The [independent graph linker](../../planning/schedule-graph/src/graph.rs)
checks ports before constructing a typed `Function`. Its `Host` controls
specialization state, not the order of moves or search. `make -C doc/formal
optimization` compares the [guide's private graphs](../../planning/schedule-graph/tests/private.rs)
with `Graph.PackedRows.pack` for both tags, row counts 0–3 and both
placements, including rejection and the successful trace. This is bounded
agreement, not extraction. [Rule focus](../../planning/planners/datalog/src/focus.rs)
uses the Round and MiniLinq rewrite contracts and checks the serialized
annotation against its original input. For `Compiler::region` the child
changes stage, but the parent remains Round. Correct capture of the linked
input and demand and sufficiency of the later stage's rewrite checks remain
compiler obligations.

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
`require join_order == [R, S];` requires equality with the list of first reads of
reorderable positive atoms only when this version has delta `i`.
`delta_need_not_be_first` shows that a later read is consistent with the
focus. `join_order_independent` makes the constraint insensitive to plan
changes preserving that list. Neither result grants implementability.

A requirement can also guide **candidate construction**. For example, a
requested strategy can produce a plan absent from automatic proposals.
`ValueTerms.candidates_exact` considers automatic proposals together with
any finite list constructed from the requirements. Given successful binding
and an exact implementation check, a plan survives precisely when it is
in either list, implements the goal and satisfies every scoped equality.
The lists need not exhaust the legal plans. This is not a claim that Rust
enumerates two lists or that supplying a value makes it implementable.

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

### 16. Planning as analysis of implementation derivations

The analysis is over **the compiler's derivations**, not over the user's
input rows or the successive rounds of a recursive query. Its output must
include an executable witness. A sound overapproximation of possible plans
alone cannot supply one. The following model gives a sufficient condition
for retaining an optimum in a finite table even when the language admits
infinitely many plans. It is a specification and executable reference
checker, **not** a claim that the production optimizer is exhaustive.

#### Concrete semantics

[Deduction.v](proofs/calculus/Deduction.v) uses the existing
[Schedule.theory](proofs/routes/Schedule.v) without adding syntax. Fix the
linked rules, goal context, evidence, observations and target. A goal `g`
can contain required physical properties and scope. A rule `r` computes
ordered premises from `g`; a partial conclusion consumes their artifacts.
Different implementations may use different rules. Artifacts must retain
everything later consumers can distinguish, including any observable
sharing, order, provenance or manual decisions. A derivation is a finite
tree; its result can describe a DAG or a recursive machine.

Order tables `X : G → P(A)` by pointwise inclusion. The immediate
consequence operator `F` is `step`:

```text
a ∈ F(X)(g)  iff  some r has premises(g,r) = [g₁,…,gₙ],
                  some aᵢ ∈ X(gᵢ) for each position,
                  and conclude(g,r,[a₁,…,aₙ]) = Some a.
```

An empty premise list contributes one empty tuple. Repeated goals are
separate argument positions. Failure here means that a rule does not derive
an artifact, **not** that an arbitrary compiler error may be ignored.
`monotone`, `unfolding`, `least` and `finite_proof` give the following
equalities by membership, with no assumption of an acyclic grammar:

$$
P(g)=\{a\mid\exists d.\;\mathrm{replay}(d,g)=\mathrm{Some}(a)\}
    =(\mu F)(g)=\bigcup_{n\geq 0} F^n(\bot)(g).
$$

Every rule has finite arity, so the maximum of its children's proof depths
suffices. This does **not** bound all proof depths, prove termination of
enumeration, or admit circular justification. Correctness for the query
still requires `Schedule.rule_sound` for each linked rule.

#### What may a memo discard?

Write `x D_g y` when `x` can replace `y`. A sufficient proof is a preorder
at each goal plus `compatible`: whenever a rule succeeds on `ys`, replacing
each argument by a `D`-better one must let the **same rule** succeed with
a `D`-better result. The converse is unnecessary. `contextual` lifts the
local law through an arbitrary finite stack of enclosing rule applications
with fixed siblings. This proves substitutability in these contexts, not
that every safe replacement must pass the local test.

The abstraction records **covered** artifacts, not just representatives:

$$
\rho(X)(g)=\{y\mid\exists x\in X(g).\;x\,D_g\,y\}.
$$

`extensive`, `up_monotone` and `flatten` make this an upper closure
operator. The abstract domain consists of its closed sets, with inclusion
as concretization. `complete` proves backward completeness for this
particular abstraction; `abstract_fixed` and `abstract_least` give
least-fixed-point completeness on that domain:

$$
\rho F\rho=\rho F,\qquad \mu(\rho F)=\rho(\mu F).
$$

This is equality of coverage, **not** equality of plan sets. For example,
a covered plan may be an imaginary, expensive alternative. Never emit it
merely because it belongs to the closure.

#### A finite certificate and an executable winner

[PlanSearch.v](proofs/calculus/PlanSearch.v) takes a memo of **derivation
trees** per goal. `entries` reconstructs artifacts by replay. Let `M` be
the resulting relation. `provenance` gives `M ⊆ P`. For each goal,
`check` enumerates applicable rules and the ordered products of memoized
children. Every successful conclusion must have a retained replacement:

$$
F(M)\subseteq\rho(M).
$$

`check_exact` needs a complete list of applicable rules. Checking all goals
is a separate obligation: a finite list per goal does not imply finitely
many goals. With compatibility and transitivity, `coverage` uses leastness
to prove `P ⊆ ρ(M)`; `same_abstraction` gives `ρ(M) = ρ(P)`. A strategy
may construct the memo by any means. These theorems neither require a
particular worklist order nor guarantee a finite certificate exists.

At the root, a manual predicate must accept each replacement of an
accepted plan. For minimization the replacement must also be no worse
under the objective. `winner` filters **replayed entries**, then uses
`Policy.best`. `witness` and `sound` do not need saturation. With the
certificate and predicate law, `no_plan` rules out every eligible finite
derivation on failure. `optimal` additionally assumes a total transitive
ranking and the cost law; it compares against **all derivable** eligible
plans, not just those in the memo. This preserves an optimal value, not
every tied witness. A tie key or a pin on a discarded property must be
included in the observations and justified anew. The local incumbent
policy for unknown prices in §13 is not a total ranking in general.

[PlanSearchExample.v](proofs/calculus/PlanSearchExample.v) checks an
infinite family using the shared-build cost of `Planning.total`. A scan
costs 6; a probe costs 1 plus a common build of 8. A recursive copy rule
adds 1. Keeping only the cheaper stand-alone scan passes the local table
test under scalar comparison (`false_certificate`), yet yields 12 rather
than 10. `scalar_not_compatible` proves the precise failure: a second
probe has already paid for the build. Keeping distinct build lists and
comparing local work within each list suffices. The checked memo omits all
copies and one mixed order. `shared_minimum` and `manual_minimum` prove
global minima of 10 and 12 respectively with and without permission to
build; `no_circular_witness` excludes an unseeded copy cycle.

#### Production obligations

- [The current solver](../../planning/planners/cost/src/cost.rs) checks
  changed valuations through production compilation, rejects failed
  proposals and looks for missing provisions. A failure under one set of
  sibling choices cannot by itself justify eliminating the same subplan
  everywhere. A reusable exclusion needs a stable goal context and a
  proof of impossibility or a covering alternative. This model does not
  establish either for those heuristics.
- [Order refinement](../../planning/planners/cost/src/cost/orders.rs)
  distinguishes first reads from a complete valuation. A memo for a
  valuation pin cannot forget the later read phases just because an
  order-only consumer cannot observe them. A changed valuation, rule
  package, scope or cost environment requires rechecking the affected
  obligations. The model does not silently equate repricing with monotone
  insertion of facts.
- The reference checker is for partial **semantic** rules. A production
  adapter must distinguish inapplicability from broken bindings, compiler
  contract violations, incomplete evidence and resource limits. The last
  three are not proofs of infeasibility. A selected artifact still needs
  the lowering argument of §15. No Rust, GPU or measured-runtime optimality
  follows from these results.

#### Research basis

- [Liu et al., Enabling Incremental Query Re-Optimization, §2](https://arxiv.org/html/1409.6288v1#S2)
  separates recursive enumeration, estimation and selection. Our theorem
  concerns a fixed environment, not incremental maintenance under updates.
- [Eisner, Time-and-Space-Efficient Weighted Deduction, §2](https://aclanthology.org/2023.tacl-1.54/)
  treats ordered premises as hyperedges. We collect witnesses before
  choosing a ranking; no general sum/product law for physical cost is assumed.
- [Giacobazzi, Ranzato and Scozzari, Making Abstract Interpretations Complete](https://doi.org/10.1145/333979.333989)
  distinguishes completeness of operations from fixed-point completeness.
  Here the abstraction is derived from a replacement preorder.
- [Ji et al., Automating Thinning Theorem](https://arxiv.org/abs/2202.12208)
  studies deriving dynamic programs by discarding dominated partial results.
  [Roy et al., Efficient and Extensible Algorithms for Multi Query Optimization](https://arxiv.org/abs/cs/9910021)
  motivate why local cost alone is insufficient when subexpressions are shared.
- [Mell, Zdancewic and Bastani, Optimal Program Synthesis via Abstract Interpretation](https://doi.org/10.1145/3632858)
  use abstract bounds for search. A bound on a family is different from
  the replayable replacement used here; bounds alone are not witnesses.

### 17. Exact finite-state dynamic programming

[FiniteMemo.v](proofs/calculus/FiniteMemo.v) gives one constructive
sufficient condition for obtaining the certificate in §16. It does not
assume that the set of concrete artifacts or their costs is finite.
Fix finite, exhaustive catalogs of goals and interface keys and a finite
list of rules covering every applicable rule at each goal. These lists and
the partial rule operations must be computable. Let `G` and `K` denote
the two catalog lengths. A state is a pair `(goal, key)`, not a syntax
tree. A key describes what remains observable to a parent. An artifact
also carries a natural-number rank, which need not be its final price.

```text
x replaces y at g  iff  key(g,x) = key(g,y) and rank(x) ≤ rank(y).
```

Two separate conditions make this useful:

1. **Substitution.** Each rule remains applicable to better arguments
   and returns a result with the same key and no greater rank. This is
   the optimal-substructure condition (`compatible` in §16). For example,
   an access path may need to expose its available index to its parent.
2. **Nondecreasing rank along each child-to-parent edge.** A successful
   conclusion has rank at least that of each input (`superior`). This
   rules out improving cycles. It is sufficient, not necessary. Monotone
   substitution by itself does not imply this condition.

**Why a finite bound exists.** Write `X₀ = ∅` and `Xₙ₊₁ = F(Xₙ)`.
`progress` proves a disjunction for each result at depth at most `n+1`:
either it already has a replacement at depth at most `n`, or there is a
chain of `n+1` distinct states with witnesses of no larger rank. If every
child has a shallower replacement, apply substitution. Otherwise extend
a child's chain by the current state. If that state already occurs, use
its earlier witness; the rank inequality makes this replacement legal.
A chain longer than `G × K` is impossible. Thus `depth_bound` proves
`F(X_N) ⊆ ρ(X_N)` for `N = G × K`. By `bounded_witness`, every finite
derivation has a replacement by depth `N`. This is convergence of coverage,
not stabilization of the syntax or an arbitrary timeout.

**Executable algorithm.** [DynamicProgramming.v](proofs/calculus/DynamicProgramming.v)
starts with an empty table. In each of `N` synchronous layers, for every
goal and rule, it enumerates ordered products of the preceding layer's
rows at the premise goals. A successful conclusion stores its artifact
and a tree pointing to its child derivations. `prune` retains a minimum
rank representative per populated key (the first on ties). `materialize`
shares a layer between all lookups. The code uses lists for a transparent
reference semantics, not an optimized physical index.

- `cached` proves that every cached artifact agrees with replay.
  `precise` and `sufficient` sandwich the table between concrete reachability
  and coverage at every depth. `saturated` discharges the memo certificate
  of §16, rather than requiring the caller to supply a closed table.
- `solve` independently replays the final root trees, filters by the
  manual predicate, and ranks the remaining artifacts. `sound_solution`
  establishes replay, eligibility and validity **without** the finite-state
  laws, assuming the semantic rule laws. This does not make an incomplete
  catalog safe for proving absence.
- With the finite-state laws, eligibility must be preserved by replacement
  at the root. Then `infeasible` proves failure iff no eligible derivation
  exists. `exact_solution` also requires a total transitive final order
  respecting replacement. It certifies a minimum under that order, not
  measured runtime or identical emitted bytes across tied choices.
  A manual constraint distinguishing two entries in a bucket may require
  refining the key or changing the grammar **before** pruning.

**Cost of the reference search.** [PlanComplexity.v](proofs/calculus/PlanComplexity.v)
bounds one layer by `G × K` retained rows and the number of rule-conclusion
attempts over all layers by

$$
N\,G\,R\,\max(1,K)^b ,
$$

where `R` bounds the listed rules per goal and `b` bounds arity.
`product_bound` counts the empty tuple for nullary rules too.
`evaluation_bound` counts candidate tuples, not CPU instructions. It
excludes per-rule work, list scans, key comparison, storage of witness
trees and final replay. A goal may encode a subset of relations, making
`G` exponential in query size. This is a decidability and search bound for
the stated class, not a polynomial-time solution to general join ordering.

**Positive and negative checks.** [DynamicProgrammingExample.v](proofs/calculus/DynamicProgrammingExample.v)
constructs the memo for §16's grammar from scratch. The key says whether
the only shared build is absent; rank counts local work. The root charges
8 once if a build is present. Automatic search picks two probes at 10;
the no-build pin selects two scans at 12. A local-work budget of 1 admits
no pair. An unseeded copy cycle yields no witness. In contrast, the
`Discount` grammar has one state, a leaf of rank 2 and a monotone unary
rule that subtracts one down to zero. One layer returns 2, but two more
applications yield 0. `Discount.rejected` proves why the bound does not
apply. This counterexample is decidable; it refutes the proposed depth
bound without the extra hypothesis, not decidability.

This construction supplies a reference solver for admitted grammars. No
proof here establishes that the production Rust optimizer's state keys,
estimates, exclusions or cross-rule resource interactions meet these laws.

### 18. Positive conjunctive queries: exact atom orders

[Residual.v](proofs/calculus/Residual.v) specializes §17 to finite transition
systems. A move contributes a nonnegative integer and has one successor.
Stopping is allowed only at a final state. `characterization` proves both
directions between tree replay and executing a list of moves. `optimal`
and `impossible` therefore quantify over **all executable sequences**,
not only the ones the algorithm happened to retain. The state must determine
every legal continuation and charge. A prefix-dependent resource such as
a shared first-use fee generally requires additional state.

[AtomOrder.v](proofs/calculus/AtomOrder.v) instantiates this recurrence for
a body of positive, variable-only atoms with one full read per occurrence.
For `n` occurrences there are exactly `2^n` pending subsets. Bound variables
are the union of the complement's variables. A read uses precisely the
source columns whose variables are already bound. First drain the earliest
fully bound atom, otherwise prefer a connected atom if one exists. A manual
policy intersects these choices **before** minimization. An illegal choice
cannot become legal by pinning it. This is a restriction of the search
space, not a theorem that excluding Cartesian products preserves cost.

- `permutation` proves that each accepted sequence reads exactly the
  source occurrences, including distinct occurrences of the same relation.
- `all_orders` proves the enumeration oracle complete for those sequences.
  `minimum` proves optimality for any supplied natural-valued charge
  depending on the pending subset, occurrence and key. `no_order` decides
  emptiness of the constrained language.
- `answers` proves equality at every complete valuation under set semantics.
  A bucket is specified by equality of key projections, followed by the full
  tuple test. This is a relational specification, not a proof of a concrete
  hash table, iteration order, multiplicity, or emitted Rust.

**Executable boundary.** After `make -C doc/formal proofs`, run
`make -C doc/formal orders` (also included by `linker`).
`planning/planners/cost/tests/cost_enumeration.rs` exports actual orders
and `IndexDemand.key` columns from the pinned MiniLinq enumerator on five
small CQs with distinct relations. [OrderExample.v](proofs/calculus/OrderExample.v)
checks both inclusions and the minimum under a shared integer test metric.
Each Rust candidate also passes the production valuation contract.
The guard does not equate that metric with Rust's estimator.

The MiniLinq source boundary is `planning/planners/model/src/enumerate.rs`:
`demand`, `Problem::drain`, `moves`, `key`, `memoized`, and `Prepared::best`.
The reference fragment omits partial reads, constants, delta/frontier
versions, incumbents outside the generated space and cost-dependent filter
tie breaking. Rust also tracks previously demanded builds. The earlier
pairwise tolerance for comparing estimates is nontransitive. See §22 for
the revised ranking and the limits of the budgeted search guarantee.

### 19. Shared resources and first-use charges

[Shared.v](proofs/calculus/Shared.v) lifts any §18 residual graph through
a finite set of paid resource identities. A move requests zero or one
identity. The catalog lists permitted resources. Missing identities reject
the move **even if prepaid**. Every use still incurs its local work.
Only the first use of a not-yet-paid identity adds a construction charge.

For a trace `t`, let `D(t)` be its list of requests, `B` the already-paid
resources, `L(t)` the work of the base graph, and `C` the sum of build
charges over distinct identities (`Planning.total` with zero local work).
`account` and `quotation` prove equality of online execution and the
following independent, whole-trace definition:

$$
L(t) + C(D(t) \cup B) - C(B).
$$

Both reject exactly when the base path is illegal or the trace requests a
disallowed identity. No bounded arithmetic or order-dependent fee is used.
`minimum` and `infeasible` quantify over this whole-trace specification.
The reference table enumerates `|states| × 2^m` states for `m` catalog
entries, not a recommended allocation strategy for production.

#### Contextual comparison for local alternatives

[ObservationDemand.v](proofs/calculus/ObservationDemand.v) fixes the goal
and treats `Observation::then` and `pair` as deterministic, left-to-right
queries returning a value or an error. `then_demand` pulls a consumer's
relation back through the intermediate result. `pair_sufficient` needs the
right query only where the left succeeds. Independent consumers, in
contrast, require both answers separately (`shared_rewriting_iff`).
`strict_refinement` shows why adding a consumer can invalidate a memo key.
These are conditions on the providers, not an inference of purity or
sufficiency from Rust types.

`reconstruction` characterizes when a **specific** replayer suffices.
Fix the external facts and a partial projection from wrappers to records.
Assume rebuilding a successfully projected record gives an admitted wrapper
with that same projection. Then on accepted wrappers the record determines
an observation iff rebuilding preserves it. `projection_replay` transports
the observation through a fallible producer, preserving errors.
`validity_insufficient` separates legal choices from recoverable ones.
[`search_rounds`](../../planning/planners/datalog/src/lib.rs) applies the
projection before export. For [parallel execution](../../planning/planners/cost/src/cost/formula/parallel.rs),
the partition checker validates the evidence being dropped, then
`check_certificate` restricts the effective settings to those reconstructed
from Round. Omitted and explicit default chunk counts need not have the same
encoding. [ShardProjection.v](proofs/calculus/ShardProjection.v) proves
`recoverable_iff` on structurally checked certificates: the extra guard
accepts exactly when removing default budgets and identity owner entries
leaves the stock settings for the recorded progress. `round_determines_tasks`
instantiates `reconstruction` for this normalized observation. After `make
proofs`, `make shard-projection` compares the executable predicate against
Rust `check_certificate` on legal wrappers, including independent full and
delta permutations. Structural validation and the Rust-to-Rocq encoding are
trusted; the section rebuilds settings, not arbitrary graphs or generated code.

[WorkDominance.v](proofs/calculus/WorkDominance.v) characterizes a comparison
over **all** additional work `w`. For total nonnegative build fees,
`total(p + w) < total(q + w)` for every `w` iff the local work of `p` plus
the fees of `keys(p) − keys(q)` is less than the local work of `q`.
`strictly_dominates_separating` constructs a counterexample when the test
fails: provide exactly the builds of `q`. The non-strict version gives a
preorder compatible with composition. No such claim is made for resource
eviction, order-dependent fees, peak memory, parallel span or wall time.

[Pruning.v](proofs/calculus/Pruning.v) connects that result to
[`Alternatives::select_with_shared_work`](../../planning/schedule/src/policy.rs).
`test` models a successful `Work::strictly_dominates` check plus equal
observations. Unavailable fees on extra keys and unrepresentable local work
do not authorize removal. Nonnegative partial sums reaching the later
local work cannot yield a strict improvement, including when they overflow.
`cheaper_completion` proves the one direction needed for partial prices:
each priced omitted completion has a cheaper priced survivor. `pruned_scan`
uses an earlier survivor, not an arbitrary representative. `winner`
preserves the exact prefix and suffix selected by `Planning.scan`, even
with an unknown incumbent. Its suffix function depends only on the view;
each suffix witness includes its work. `through_view` compares against an
unpruned consumer of **full artifacts** given `Determinacy.implements` on
reachable offers. It needs a concrete rewriting, not merely the existence
of a determining view. Rust computes the union by borrowing
the two sets. It must use stable equality, deterministic fees and an
infallible suffix generator. All reached prefix observations still run in
order. The theorem concerns successful observations and local exhaustive
ranking, not search receipts or errors in arbitrary callbacks.

`make -C doc/formal pruning` compares Rust observations, retained prefixes
and ranked completions with Rocq on finite fixtures. Adding `u64::MAX − limit`
to each prefix moves the finite bound to Rust's overflow boundary without
changing the differences between priced candidates. This is a differential
check, not extraction or a proof of the Rust implementation.

[SharedOrder.v](proofs/calculus/SharedOrder.v) specializes the result to
positive CQ orders. A key is a provider identity and a list of bound
source columns. The caller must distinguish different physical providers.
Unkeyed CQ scans request nothing. `answers` preserves §18's relational
specification. In `R(a,b), R(b,c), R(c,d)` both forward probes use the
same build. After `0,1` and `1,0`, the same read remains, but its marginal
cost is respectively 1 and 6. Pending atoms alone are not a sufficient
memo key.

`make -C doc/formal shared` (included in `orders`) compares every full-atom
order and distinct key set for this self-join against pinned Rust candidates,
checks cold and prepaid prices for each and compares both minima. The
fixture uses §18's integer test work and build fees of 5 and 7. It exercises
the real demand generator, **not** Rust's floating-point estimator.

MiniLinq `planning/planners/model/src/rank.rs`, `Estimator::work`, checks
forbidden demands before looking up a bit, suppresses maintenance for
already shared indexes and charges a new identity only once. Its `bit`
interns identities into a `u64`; a rank beyond 63 returns no estimate.
That implementation limit is not a proof of infeasibility. The reference
model assumes an explicit catalog and prices, not dynamic interning,
relative costing or optimal coordination of multiple holes.

### 20. Projected reads and complete valuations

[PartialReads.v](proofs/calculus/PartialReads.v) models the positive,
variable-only, full-prefix fragment of MiniLinq's `Problem::moves` in
`planning/planners/model/src/enumerate.rs`. The search language does not
know the read modes. They belong to this particular transition system:

- Expansion consumes one pending occurrence and checks the entire row.
- Lookup keeps only previously bound columns. It requires a key containing
  a freshly introduced variable, and introduces nothing.
- Binding keeps those columns plus one previously unbound join variable.
  This choice requires the distinct-projection policy and at least two
  missing variables. An occurrence can bind more than once.

The phase limit counts **occurrences**, not reads. It is part of the
specified search space, not a timeout. Lookup order, the preceding partial
read and the last introduction restrict subsequent choices. Checks drain
before introducing another variable; as in §18, simultaneous ready
checks use source order. A check does not reset the lookup floor.

[Descending.v](proofs/calculus/Descending.v) proves a generic exact
enumeration and selection theorem for decreasing transition systems.
Here the rank is the number of pending occurrences plus the number of
unbound variables plus the remaining phase allowance. Every permitted step
strictly decreases this sum. `exact_paths` equates enumeration with the
inductive path judgment, and `optimal` and `impossible` quantify over
every path satisfying the supplied constraint. This is an exhaustive
oracle, not an assertion that two partial prefixes can be memoized together.

`coverage` proves that erasing projected reads leaves a permutation of the
source occurrences. `semantics` proves equivalence at any complete
valuation under relational set semantics: the full tuple witnesses every
early projection, and each pending occurrence must still be expanded.
Independent witnesses for projections do not suffice. For example, rows
`(0,1)` and `(1,0)` support zero in each column separately but not `(0,0)`.

`make -C doc/formal partial` (included in `orders`) compares full read
sequences from pinned Rust against [PartialExample.v](proofs/calculus/PartialExample.v).
It compares occurrence, mode, retained source columns and bound key for
each step, in both directions, and compares the minimum with an integer
test charge of nine for full unkeyed scans and one otherwise. The fixtures
cover a chain, a cycle and a multi-variable occurrence, both partial-read
policies and phase limits of zero, one and the number of occurrences.
Rust checks every candidate with the production valuation contract.

This does not certify Rust's cost estimates, memo equivalence, a separate
variable-order heuristic, multiplicities, nested scopes, delta reads or
physical execution. The proof is for the specified set semantics and
transition relation; the Rust comparison is a finite differential test.

### 21. When suffix memoization is sound

[Memoized.v](proofs/calculus/Memoized.v) implements top-down dynamic
programming on §20's decreasing transition systems. Two states with the
same key must agree on termination, offer the same moves and, on each
offered move, agree on both the incremental charge and the successor key.
`transport` proves by induction that every suffix from either state is
available at equal cost from the other. This is a **right congruence**;
prefix prices need not be equal. A constraint or cost depending on more
history must refine the state before using this algorithm.

The table stores an optimal suffix and price or a proved dead end, distinct
from a missing entry. `invariant` proves that threading the table from
one branch to the next preserves every entry's validity. `oracle` proves
agreement with exhaustive search on feasibility and minimum price, not on
the identity of a tied winner. The proof requires the initial rank bound;
the recursion parameter is not a timeout.

[PartialMemo.v](proofs/calculus/PartialMemo.v) instantiates this theorem
with §20's transition state and additive test work. `make -C doc/formal partial`
compares its minimum on all 18 configurations against the same Rust traces
as the exhaustive solver. The state includes phase histories and the
unbound variables. It does not claim that this key suffices for estimates
which also observe projections, shared builds or predicate statistics.

**First-source obligation.** In a star join, prefixes `0,1,2` and `1,0,2`
can leave the same pending atoms, bound variables and fresh variables.
A predicate on the shared variable may nevertheless use statistics from
different source columns. `preserved` proves that recording the first
binding, including absence, for every observed variable preserves equality
of those bindings under any common extension. In MiniLinq the relevant
sites are `planning/planners/model/src/rank.rs` (`Estimator::frames`) and
`enumerate.rs` (`Problem::key`, `memoized`, `replay`). The local MiniLinq
source and the pinned SRDatalog dependency are separate. The differential
test checks valuations and an integer metric, not the production estimator
or the floating-point comparator.

### 22. Numerical order and search budgets

[EstimateOrder.v](proofs/calculus/EstimateOrder.v) exhibits a counterexample
to treating pairwise relative closeness as equality. The comparison threshold
is one part in a billion. At that threshold 4,000,000,000 ties 4,000,000,003,
and 4,000,000,003 ties 4,000,000,006, but the endpoints differ.

The replacement theorem orders admissible prices by numerical rank. The
operation that prepends a charge must preserve order and remain defined
for cheaper suffixes whenever defined for a more expensive one. `minimum`
proves that discarding more expensive suffixes then remains safe even with
partial addition. It needs no associativity assumption. `checked_add`
discharges this contract for bounded natural numbers, **not** Rust `f64`.

The local MiniLinq valuation search now admits finite nonnegative estimates,
normalizes zero, uses `total_cmp` and breaks ties structurally. It accumulates
step prices from the suffix back to the root. The margin for replacing
an incumbent is separate. Rust tests exercise the rounding boundary at
`2^53`, forced checks, invalid estimates and overflow. The numerical proof
does not verify the machine arithmetic implementation or its calibration.

[Budget.v](proofs/calculus/Budget.v) refines §21's solver with a global
allowance. A cache hit is free. A miss reserves a slot before visiting
children, so active calls also count. `refinement` proves that successful
evaluation produces the unbounded table and answer, accounting exactly
for the unused allowance. `cutoff` proves that the exact branch completes
iff the allowance covers the unbounded table size. On exhaustion the
solver discards the incomplete search and starts a greedy walk at the root.

- `complete` inherits §21's correctness under its congruence premises.
  Only here can an empty result prove absence in the reference model.
- `heuristic` carries a legal witness and price, without an optimality claim.
- `unknown` carries no absence claim. The example has a feasible path even
  though the cheapest first move leads to a dead end.

MiniLinq `Problem::optimize` records the search strategy independently of
the optional winner. An unavailable Rust estimate is not evidence of logical
infeasibility, even if the attempted strategy was exact. The local checkout
and SRDatalog's Git pin still require separate verification.

### 23. Variable-order branch and bound

[VariableOrder.v](proofs/calculus/VariableOrder.v) concerns the local
MiniLinq `planning/planners/model/src/variables.rs` search, **not** the
valuation memo in §22. Its objective is the sum of prefix binding counts.
`lower_bound` allows a step to reduce bindings, even to zero. For integral
work it proves that no suffix reduces the accumulated price. Rust `Prefix`
uses finite nonnegative degrees and totals; applying the same inequality
to rounded addition remains a machine-arithmetic obligation.

`offer` takes an optional feasible lowering, represented by an ID and a
price. It rejects dominated duplicates and inserts after ties. `sorted`
preserves cost order. `skip_branch` proves that, given a full sorted list
and a lower bound at least its last price, processing **every** completion
of that branch leaves the list unchanged. `validate_first` shows why
discarding infeasible lowerings after taking the cheapest is incorrect.
The whole-rule ranking policies require a witness from `Prepared::ordered`
before a candidate can replace any entry. This checks readiness and
completion, not backend acceptance. Late-placement component searches
are not whole rules; they validate only after assembling the components.

`make variables` here compares a local sibling checkout (`MINI_LINQ` to
override) with executable `collect` after compiling `VariableOrder.v`.
It compares all 24 permutations of four variables, with and without a
binding prerequisite, at four shortlist widths. It is a finite comparison,
not a proof of Rust, degree collection, or enumeration completeness.

The 200,000-order cap is per search and counts completed orders examined,
not internal nodes. `truncated` records an unpruned branch left behind.
`different_objective` shows that index charges can reverse the ranking.
The 16-lowering list is now diagnostic only in the local sibling.

### 24. Pruning with a fixed cost function

[PhysicalCost.v](proofs/calculus/PhysicalCost.v) compares branch and bound
with an exhaustive scan **of the same finite stream**, with one fixed price
and tie policy. `valid` requires a lower bound on *every* candidate in a
skipped branch. `equivalent` proves the selected witness is unchanged under
this hypothesis. `minimum` proves its price is minimal in that stream.
The skip test is strict: a tie might change the witness. No bound means
scan the branch. Neither result applies to a budget cutoff.

`serial_branch` discharges the bound for natural-number prices of the form
`weight × (prefix work + remaining work) + additional index cost`. Both
extra terms are nonnegative. `invalid_bound` shows the failure when a
different implementation can cost less than that bound. There is no
machine-checked refinement of rounded `f64` operations here.

In the local MiniLinq sibling, `Physical::prune` uses the serial test only
with known charges, no factoring, and no active parallel comparison.
`Comparison` maintains the serial minimum even during parallel comparison:
missing expansion data switches the entire comparison to serial. Missing
index prices instead leave the prefix-work choice unpriced. Orders with
the same lowering can have different factored work. `make variables`
also compares four synthetic build prices on 24 orders against exhaustive
enumeration and Rocq. This checks cost comparison, not whether actual
index demands or degree estimates are correct.

`physical` means per-rule planning, not optimal runtime. The proof does
not cover generation of all legal plans, the search budget, separate
late-placement subproblems, or joint choices across rules sharing indexes.
The SRDatalog Git pin is separate from this sibling comparison.

### 25. Which orders does enumeration cover?

[VariableEnumeration.v](proofs/calculus/VariableEnumeration.v) separates
a variable permutation from its physical implementations. Fix the initial
bindings, a duplicate-free list of remaining variables, a predicate for
which variable may be bound next at each prefix, and an acceptance test
on the whole order. A scheduler may reorder the remaining variables but
must preserve their multiset. `coverage` proves both directions: the
unpruned traversal emits precisely the permutations satisfying the prefix
and final tests. `image` characterizes the resulting physical candidates:
each must come from at least one such order, and every implementation
returned by the supplied lowering for any such order is included.

**This does not prove that lowering covers every legal physical plan.**
`Examples.omitted_scan` exhibits `R(x), S(x)`. There is only one variable
permutation. A lowering that always scans `R` first misses the legal scan
of `S` followed by a probe of `R`. Proving a minimum over the image (§24)
would still leave this gap.

In MiniLinq, `Search::whole` pins the changing occurrence's variables and
`Search::extend` sorts proposed moves by expected degree. The theorem treats
proposal and acceptance as parameters, not proved implementations. It
assumes successful traversal without missing statistics, arithmetic
failure, pruning or budget cutoff. `make variables` compares the unpruned
Rust traversal with a separately specified connected-order predicate for
a five-variable rule with a pinned delta and a disconnected component.

`Prepared::ordered` also checks equality connectivity on the actual reads.
The degree proposer may not be the occurrence scanned, so proposal alone
does not certify VO-Order I3. The Rust test compares all permutations of a
three-read rule with and without a prerequisite. This is not the compiler's
full legality check: access windows, nested scopes and preprocessing remain
outside the equality-key model.

### 26. Full-read implementations of a variable order

[Lowering.v](proofs/calculus/Lowering.v) defines an inductive relation
`lowers` and executable `lower`. Skip a supplied variable. Otherwise choose
any occurrence containing it, emit its identity and add *all* its variables
to the supplied set. A pinned read is outside this relation: its variables
enter the initial set. Mandatory checks are not introducing reads.

`lower_exact` proves membership in the executable result iff the judgment
holds. `lower_nodup` excludes repeated occurrences within a trace;
`lower_coverage` accounts for every requested variable. `reverse_coverage`
is stronger: over **all permutations** of a domain the traces are exactly
those that introduce a fresh domain variable at every read and cover the
domain by the end. This is not a theorem that a particular prefix policy
in §25 permits the witnessing permutation, or that a backend accepts it.

The sibling MiniLinq `Model::lowerings` uses a bit set, an occurrence
stack and a visitor. `ReadOrders::Preferred` stops after the first trace;
`ReadOrders::All` explores siblings. Both keep the delta pin outside the
choice. `Prepared::ordered` drains checks and tests the resulting physical
order before pricing. The degree proposer is a logical estimate, not a
proof of the cost of scanning a particular occurrence. Late placement
still chooses its two variable orders separately. Its expanded search
uses the supplied variables before and at the changing read when lowering
the suffix, and has a separate limit on completed combinations.

`make variables` checks Rust traces against an independent partial-permutation
oracle and `Lowering.agrees` in both directions, ignoring traversal order.
The cases include identical occurrence schemas, a fixed prefix, missing
holders, and two different holder preferences. This guard is finite. It
does not prove the Rust traversal, costing, compiler acceptance, or runtime
equivalence. The Cargo Git pin and the explicit sibling comparison differ.

### 27. From introducing reads to a legal full order

[Replay.v](proofs/calculus/Replay.v) covers positive full reads with variable
columns, prerequisite sets and a fixed priority among simultaneous checks.
All occurrences are selectable and identified by normalized clause position.
`legal` describes full executions independently of any proposed order.
`follows` says how the checker consumes a list of suggested introductions:
insert ready checks without consuming suggestions, skip occurrences already
placed, and take the next pending suggestion. A missing introduction fails.
A disconnected read is allowed only when no **ready** connected read remains.

- `exact_replay`: the checker returns a particular execution iff it is legal
  and follows the suggestions. Fuel is the number of pending occurrences,
  not a planning budget.
- `permutation` and `answers`: if priority is a permutation of the body,
  every admitted execution reads each occurrence once and accepts exactly
  the same valuations as the original conjunction under `AtomOrder`'s
  set semantics, with a full tuple test after each key lookup.
- `coverage`: take **all** variable permutations and **all** introducing
  reads from §26, then replay. The result is exactly the legal full orders.
  For the reverse direction, erase the forced checks from a legal execution.
  Every remaining read supplies a fresh query variable; §26 constructs a
  witnessing variable order. This does not require a cost model.

In MiniLinq `Problem::full_order` implements replay, `Spec::eligible`
is shared with full-order search, and `Problem::drain` with no work
estimator gives deterministic priority. Unlike the source-order example
in `AtomOrder.choices`, priority here is a parameter. For these ready
positive atoms the Rust shape compares logical relation, delta flag,
bound-column vector (all true), then normalized clause. `make variables`
compares acceptance **and rejection**, completed occurrence order and key
columns on every partial permutation of seven small problems, including a
prerequisite cycle, a nullary atom, repeated columns and simultaneous checks.
Rust also compares the image against its full-read search and tries repeated
suggestions. This is a finite comparison, not extraction.

The result does not cover restricted variable proposals, delta pins,
partial reads, fixed columns, opaque steps, work-dependent check ordering,
source selector translation, backend code generation or cost optimality.
Those require additional hypotheses or separate proofs.

### 28. Order policies and source occurrence identities

[OrderPolicy.v](proofs/calculus/OrderPolicy.v) quantifies over the output of
any analysis. Assume a permutation of normalized clause IDs for check
priority and a left inverse from source IDs to the corresponding clauses.
`exact_order` proves that decoding, replay and projection accept exactly
legal full orders with the requested source IDs. `self_replay` proves the
nontrivial converse: hints for checks inserted automatically are harmless
because they are consumed only after they cease to be pending.
`preservation` derives equality of accepted valuations in §27's fragment,
without assuming the heuristic predicts performance correctly.

MiniLinq `Orders::recommend` accepts a complete order, not a trusted
`Candidate`. `Prepared::replay_order` resolves source occurrences within
the selectable prefix, runs the same admission check and compares the
projection. `make variables` compares this operation against the Rocq
fixture with non-contiguous, reordered source IDs, including duplicates,
unknown IDs, incomplete orders and misplaced checks. The Rust model may
also contain clauses outside the positive fragment; the theorem does not
establish that the exporter and all those extra steps implement it.

The stock measured policy and an external policy use the same model entry.
SRDatalog selects a policy via ordinary domain intersection and a typed
request. `cost::solve` owns revaluation and production exclusions. The
[external example](../../tools/order_policy.rs) checks an independent
derivation with `cq_schedule::replay`, then submits its order. The
implementation of an analysis, the source mapping, evidence provenance,
and the semantic laws of private witnesses remain provider obligations.
No theorem here certifies a cost model, the optimality of a recommendation
or the compilation of an arbitrary new IR.

### 29. Valuation policies

[ValuationPolicy.v](proofs/calculus/ValuationPolicy.v) separates the
generator's legal traces from two partial interpretations of each ordered
prefix: frame count and step charge. `value_error` distinguishes a reached
failure from a missing price. `selected` gives a legal winner of minimum
known price on the visited subfamily. `prefix_valid` requires monotone
checked addition with the same right association; `pruning` preserves
selection with strict lower-bound cuts and the same tie rule. `complete`
needs coverage of **all priced legal traces**, not just a budget. Neither
the theorem nor `Search::Exact` says a prediction is an accurate runtime
or that the eventual compiler choice minimizes the prediction.
`same_certificate` is conditional on replaying the same trace with the
same certificate function, including its evidence and already shared keys.

Correspondence with the sibling MiniLinq `cq-cost-model`:

- `rank::Pricing` supplies the two interpretations. `Estimator` checks
  external predictions and propagates errors; unknown steps cannot extend
  a priced prefix. Diagnostic listings are not themselves the search.
  `MemoWork::history_sensitive` prevents folding distinct ordered histories
  under the stock memo key. Function purity is a provider obligation.
- `enumerate::Traversal` owns candidate construction and accounting.
  A visitor can choose legal successors or reject completions, but not
  mark its own omissions safe. Its strict cost cut uses a right fold.
  The proof models a finite family of blocks, not Rust's recursion, memo
  table, floating-point implementation or precise callback visitation
  order. Previewing a legal successor can itself reach a callback error.
- `Optimizer::decide` handles adoption **after** search. The separate
  stock comparison of first-read fanout, compiler rejections, manual pins,
  and stratum-local priorities are not minimum-preservation theorems.
  `plan_hole` calls `BoundModel::cost` independently for the retained
  candidates. New estimates do not grant new evidence or IR permissions.

After building the calculus, `make valuation` (Python 3.11+, sibling
MiniLinq) runs the [external policy](../../tools/valuation_policy.rs) and
compares production search with `ValuationPolicy.fixture` on the two legal
orders of a real binary join: different winners, zero, unknown, no priced
completion and a reached error. It also runs the documented schedule,
checks shared and forbidden demands, recursive estimates without measured
sizes and the emitted CPU routes. This is a finite differential check,
not extraction or a proof of all external procedures.

### 30. Checked optimization families

[Optimization.v](proofs/calculus/Optimization.v) factors an input-dependent
search into preparation, generation of a finite tree of private artifacts,
analysis, lowering and validation. These correspond to the arguments of
[`Optimization::checked`](../../planning/schedule/src/contract.rs).
`Library::optimization` accepts that type rather than an arbitrary function
returning a search over the public output. The goal and both public ports
remain checked by the graph linker. Private artifacts and property witnesses
remain owned by the extension.

`preparation_failure` distinguishes failure to construct a choice domain
from a check that fails at a particular receipt. `coverage` characterizes
successful paths, not completeness of the generator. The `Laws` premises
are representation preservation on entry and exit, sound analysis of the
private artifact, and a final check establishing that the public artifact
realizes the same property. With those premises, `manual` and `automatic`
give preservation for exact replay and selection under partial pins.
`ranked` additionally needs a total, transitive comparison and ranges only
over generated, eligible paths. `same_ir` uses identical input and private
artifact, deterministic functions and a fixed emitter; it is not a
performance claim about different implementations of the same query.

`make optimization` after compiling the calculus compares Rust with
`check_chunks` on empty, oversized, reordered, missing and faithfully
lowered partitions. A postcondition compares both the flattened sequence
and the sizes, not just peak width. The [application example](../../planning/planners/datalog/tests/application.rs)
instead checks ordered visits and per-wave positive resource sums. CI
compares its selected CPU expansion with the direct schedule and executes
the result. The finite comparison does not prove that example's Rust,
the built-in provider implementations, or arbitrary extension code
satisfies `Laws`. In particular, a callback that always reports success
does not constitute a semantic proof.

#### Provider contracts and typed edits

[ProviderV1.v](proofs/calculus/ProviderV1.v) is imported with
`From Calculus Require Import ProviderV1.` Its `Provider` bundles the stages,
checks, relations, measurements and `Optimization.Laws` above.
`ProviderV1.preservation` quantifies over a separate `Generator`: **every**
successful generated path is certified, regardless of how it was chosen.
It does not require an enumeration of provider identities or private IRs.

[`Library::refine`, `Parent::refine`](../../planning/planners/cost/src/cost/formula/schedule.rs)
and [`selection::candidates`](../../planning/planners/cost/src/selection.rs)
implement one dependent refinement round. `Refinement.refined_exact`
decomposes a successful path into the parent solve, a child generated
from that solution and a solve of the concatenated clauses on the same
input. Rust retains the resolved parent scopes and rebuilds the decision
table, not the parent's selected report. An inapplicable family adds no
clauses or receipt key. A malformed site is a linking error outside the
tree model. `Refinement.selected_refinement` assumes a sound solver for
the constraints it discharges and proves satisfaction of both sets of
constraints, receipt provenance, pins, eligibility and price. Output
predicates still require separate checking after lowering. The theorem
does not guarantee coverage of all feasible solutions or verify a custom
consumer's final solve. See the [join-order and backend tests](../../planning/planners/cost/tests/support/requests.rs).

[`PlanSearch::search_orders`](../../planning/planners/cost/src/cost/formula/native.rs)
binds a policy tree to a prepared model **before** solving. In
[`Solver::solve`](../../planning/planners/cost/src/cost.rs) only the model
and recording are shared. Each invocation creates its own order search,
proposals, exclusions and admission loop. `PolicySearch.shared_exact`
factors a successful receipt into a generated policy, a solve from the
initial state and a backend path on exactly that solution.
`PolicySearch.independent` gives structural equivalence if two solvers
agree on the returned outcome from fresh state, even if they disagree on
final state or on inputs with previous charges. `Parameters.equivalent_paths`
and `equivalent_replay` then apply, including failure paths. This does not
prove that a particular price model or mutable extension is independent.

[`Preparation.v`](proofs/calculus/Preparation.v) models adaptive requests
to one lazy slot. `criterion` characterizes safe substitution for clients
that can observe the whole reply, including errors: every request served
from the slot must have the same reply as a fresh preparation of its base.
`substitution` covers arbitrary continuations, `once` bounds local misses,
and `replay` and `selection` preserve the receipt interpretation and bounded
result, including cutoff and assessment errors. This is not a theorem
about substituting the cheapest implementation of a subquery.

In Rust, [`Recording`](../../planning/planners/cost/src/cost.rs) retains
the Round only after reconstructing and comparing the full export.
[`Session`](../../planning/planners/cost/src/cost.rs) fixes that borrow,
evidence, profile, target and valuation space. Only the original question
can access its cell; `Step::Revalue` prepares a separate recording and
leaves the slot intact. Provider guards still precede proposal generation;
constraint checking precedes model demand. A new solve starts with fresh
orders, proposals and compiler feedback, even on a hit. The proof assumes
deterministic preparation, not pointer identity or an injective digest.
The [cursor tests](../../planning/planners/cost/tests/support/provider.rs)
compare complete reports and residuals against isolated solves and reject
a changed projection with the same claimed hash. This is not extraction.

[`ProductionMemo.v`](proofs/calculus/ProductionMemo.v) considers a separate
one-entry memo **inside** a validated recording. `criterion` gives the
necessary and sufficient condition for returning a cached success to any
client: equal keys must preserve every successful compiler answer, including
whether compilation fails. `factorization` discharges this condition if the
compiler reads only the key in that recording. `consecutive` describes
replacement and eviction on failure. `substitution` covers adaptive requests;
`replay` and `selection` preserve interpretation and both strict and anytime
selection. No price or winner is memoized.

In [`Production::compile`](../../planning/planners/cost/src/cost/advice.rs)
the fixed argument is the original Round, including specialization and
driver. The varying argument is the entire ordered `Vec<RulePlan>` (rule,
delta selector, read phases, intersection sites and admission placement).
The memo retains the resulting Round and, on demand, its provisioned indexes.
Report validation and directive round-trip precede a report lookup. The
solver checks each report's demands and admission against the result;
the provider's replay guard, target lowering and solution identity are not
cached. A rejected compilation clears the entry, not a rejection by a later
consumer. This assumes deterministic compilation and structural observations
of directives and programs, not object addresses or source spans. Rust tests
cover different read phases, a surviving winner after eviction and distinct
backend decisions with identical directives. The proof does not verify the
Rust compiler, `RulePlan` equality or a cost-based pruning rule.

[`Search::scoped`](../../planning/schedule/src/symbolic/search.rs) introduces
no node in the tree: `Scope::run` uses the enclosing request, path and
continuation. The lifetime prevents a borrowed model escaping through an
outcome. Rust tests exercise the global cutoff, errors, pinning and replay,
[manual revaluation](../../planning/planners/cost/tests/support/provider.rs)
and [index sharing across strata](../../planning/planners/cost/tests/providers.rs).
The proof assumes pure callbacks; it does not verify Rust lifetimes, resource
usage or the physical adequacy of a proposed order.

[`Alternatives::named`](../../planning/schedule/src/policy.rs) presents
a nonempty local family as a finite parameter, not a locally ranked winner.
[`Planning.named_valid` and `named_exact`](proofs/calculus/Planning.v)
require a domain with the same members as the offers, distinct labels and
a left inverse on that domain. The Rust adapter collapses equal offers,
rejects inconsistent or ambiguous names, and delegates to `Expression::choose`
in canonical label order. A singleton is a constant with empty receipt.
The proof does not identify equality of values with semantic equivalence of
programs. Providers must supply lawful equality and stable labels. The
[comparison](../../planning/schedule/tests/policy.rs) checks concrete paths
with duplicates, permuted offers and singleton erasure.
`Planning.prepare_exact` now characterizes acceptance of raw observations;
`prepare_ordered`, `prepared_codec` and `checked_named_exact` derive
canonical ordering, decoding and path coverage. The comparison also feeds
raw duplicate, empty and conflicting observations to `named_rows`.
Positive numbers are lexical ranks; zero models an empty identifier.
Neither callback effects nor the internal Rust map implementation are modeled.

`PlanSearch::from_records` adds a private predicate to the plan admission
test. It assumes an invariant solver projection, a lawful private decoder
and an identity covering every relevant field. `Candidate::emit_with`
transfers that recording to the encoder. Changing a snapshot version while
holding the solver projection fixed is tested in the cursor example.
`Provider::alternatives` supplies the CLI's secondary rank. The existing
selection theorem applies to the resulting total lexicographic order,
not to the accuracy of the rank as a predictor of elapsed time.

`Backend.selected_joint` composes `PolicySearch.shared_exact` with
`Backend.alternatives` for `PlanSearch::with_plans`. It factors the winning
receipt into policy, physical and packet paths. Under solver soundness and
the provider laws, successful emission implements that plan and preserves
the specification. The input to the physical generator is the
owned checked solution, and `plans` is the generated tree **after** typed
edits. `PlanSearch::physical` lends the solution's model to this tree, calls
`P::validate` on every reached success and uses that same plan for the packet
check. Its frame retains the exact solved order until emission. The
[private consumer](../../planning/planners/cost/tests/support/provider.rs)
rejects a well-typed but reordered plan before pricing. The stock default
is a singleton, not a claim that local ranking always minimizes global cost.
The [device offer tests](../../planning/planners/cost/tests/partition.rs)
check whole-rule versus expansion offers, shape restrictions and stale
quotes after an override. These are concrete admission checks; validity of
the device implementations remains an assumption in `selected_joint`.

The separate `ProviderV1.Backend` module models lowering one solved input
`x`. The provider chooses a graph goal `g : G`, a private plan stage `A`,
a packet stage `B` and a result stage `O`. The semantic specification `s`
is not the graph goal. The following checks concern the **same** `a` and `b`:

```text
accept x, select x = Some a, validate x a,
graph g a = Some b, check b a, emit x a b = Some o
```

| Compiler boundary | Rocq statement and obligation |
| --- | --- |
| [`native::Provider`, `Resolved::resolve`, `register`](../../planning/planners/cost/src/cost/formula/native.rs) | `Backend.acceptance` characterizes successful composition exactly in the model. `check_input` precedes selection, including a supplied plan. Validation precedes graph execution. The graph is specialized at `GOAL`; `check` compares its actual `Program` with the selected `Plan` before `emit` produces `Output`. `Target` selects stock defaults; neither it nor `CodegenPlan` occurs in the law. |
| [`Library::compile_backend`](../../planning/schedule-graph/src/lib.rs) | `Backend.preservation` requires `Backend.Laws`: the **caller** establishes the plan's specification. The graph's `check` must establish both the packet specification and agreement with that exact plan. `emit` must preserve the specification given this relation. `Backend.checked` packages composition as a `Contracts.Arrow`. The Datalog adapter calls this same graph interpreter after checking the provider and solution identities. |
| [`Library::search_backend`](../../planning/schedule-graph/src/graph.rs), [`CheckedProgram`](../../planning/schedule-graph/src/lib.rs) | `Backend.alternatives_exact` decomposes a successful path into the upstream receipt and its dependent graph receipt. Each `then` checks the actual packet against that plan before yielding the pair. `Backend.alternatives_sound` requires the provider laws for every projected graph result, not just the cheapest one. The Rust sole-owner check at emission is additional, not proved by the tree model. |
| [`PlanSearch::search`, `Candidate::emit`](../../planning/planners/cost/src/cost/formula/native.rs) | `Backend.selected_emission` uses `Outcomes.select` on the pin-restricted tree, then emits the selected pair without another search. The Datalog adapter validates the edited plan and retains its solved query for emission. Output predicates may reject this result. The theorem is conditional on successful emission, lawful providers and a valid input; it neither verifies Rust nor asserts optimality outside the enumerated paths. |
| [`BackendSearch::plans`, `MacroCandidate::finish`](../../planning/planners/cost/src/cost/formula/native.rs) and [`Schedule::finish_macro`](../../planning/planners/cost/src/cost/formula/schedule.rs) | `Backend.selected_output` combines successful selection with emission, the linked assembly edits, discharge of every request, the original provider's agreement check on that same edited assembly and its encoding. These arrows must be lawful. `EditContext` exposes only the recording and bound requests. A failure is not a reason to pick the next candidate. `Graph.observe_join_fusion` describes the split and fused serial graphs; their concrete expansion comparison is a regression check, not a general equivalence proof. |
| [`MacroAssembly::bind`, `macro_plan`](../../planning/planners/cost/src/cost/formula.rs) and [batch example](../../planning/planners/cost/tests/support/batched.rs) | `Backend.reported_output` takes the report from the original emission, not from an edit. The edit port excludes the report and its checker (`Contracts.confinement`). Even without a pin, the provider checks the final assembly before encoding. If this check implies equality of the selected and observed decisions, and encoding preserves that observation, decoding the published wire recovers the selected decision. Rust enforces the call and type boundary, not these two premises. The batch test changes an unpinned override on search and replay and also checks a repaired queue through Fork. An equal pipeline hash does not certify equal reports. |
| [`Statement::edit`, `Schedule::realize`](../../planning/planners/cost/src/cost/formula/schedule.rs) and [`Library::backend`](../../planning/planners/cost/src/cost/formula/schedule/chain.rs) | `Edits.ports_exact` links a heterogeneous list of edits exactly when **every** nominal port agrees with the assembly input. `Elaboration.elaborate` links the entire list before execution. An empty list is identity; a mismatched edit is not skipped. Each edit must preserve its stage. |
| [`Requests::check`](../../planning/planners/cost/src/cost/formula/schedule/domain.rs) | `Edits.realize_exact` threads the lowered value through that queue in source order and then through the typed transform. Every applicable predicate must accept the **same final output**, not an intermediate assembly. A failed output downcast is a false predicate. `Edits.preservation` also gives specification preservation for lawful lowering, edits and transform. |

`make -C doc/formal proofs` checks these results for closed assumptions.
[Cursor.v](proofs/calculus/Cursor.v) instantiates `Backend.Laws` for
[the Rust cursor consumer](../../planning/planners/cost/tests/support/provider.rs).
Its specification is the selected order. `validate` checks the occurrence
sequence and the seven-bit range; `check` compares every emitted instruction
with that order; `emit` transfers the buffer unchanged. `Cursor.exact_bytes`
proves the byte bound and decoding identity for every accepted graph result.
`make -C doc/formal provider` checks both Rust orders and rejects their
reversals in Rocq. This does not prove the solver chose the correct order.
`make -C doc/formal new-provider` builds a separate Cargo package through
[the generator](../../planning/planners/datalog/src/new_provider.rs). The
[batching proof](../../planning/planners/datalog/templates/provider/Provider.v)
uses `Backend.Laws` on ordered row ranges. The generated gate imports the
checkout corresponding to the actual Cargo dependency and checks the
selected packet, not a second precomputed copy of the Rust result.
The [private read example](../../planning/planners/cost/tests/support/requests.rs)
exercises manual, automatic and replayed edits, a wrong assembly port and a
wrong request output type. Such tests are not extraction. The model abstracts
errors as rejection and assumes pure callbacks, faithful port identities and
an unchanged selected plan. Rust additionally checks provider and solution
identity and reclaims ownership; it does not prove `Backend.Laws`. Equal
specifications alone do not imply identical generated Rust (see
`Contracts.identical_emission`).

[Neighbors.v](proofs/calculus/Neighbors.v) proves membership equivalence of
the sorted cursor merge and bit intersection on strictly increasing rows.
`make neighbors` checks the [external implementation](../../planning/schedule-graph/tests/representation.rs)
on concrete rows, including bit 63, against the two executable definitions.
The Rust admission test checks the word bound and ordered unique inputs;
the proof uses unbounded natural-number masks. It does not verify machine
instructions, memory accounting, or extraction from Rocq.

### 31. Parallel storage replay

[LayoutReplay.v](proofs/calculus/LayoutReplay.v) models an exact assignment
as a list of physical addresses paired with opaque provider labels. A
successful `replay` has unique addresses, exactly the saved domain, and a
matching label at each requested address (`replay_exact`). The
[parallel backend](../../backends/parallel/partition/src/sharded/layouts.rs)
rejects duplicate entries on insertion, consumes an entry for each keyed
derived layout and requires an empty remainder. The same address includes
the relation, lifetime, key length and ordered columns. Reordering is
harmless; inventing a provider for a new demand is not.

`make layout-replay` compares the Rust pass with Rocq after building the
calculus. Relations and provider names in the fixture are mapped injectively
to naturals. The proof covers exact lookup, not the parser, derivation of the
layout domain, the choice of a uniform shorthand, or provider semantics.
`CK-DL-ShardStorage` separately checks bulk admission, permitted substitutions
and exact erasure. The executable planner test reads the guide's relation
assignment and checks both providers after export, selection and replay.

### Typed prefix observations

[Prefix.v](proofs/calculus/Prefix.v) models a linked prefix projected onto
one requested report type. In [report.rs](../../planning/stage-schedule/src/report.rs)
`begin` skips to the designated slot (`skipn`); `Direct` accepts a report
there, otherwise `finish` enters `Pending` only for a matching output.
Linking makes the next input that same type. `report_input` marks a transfer;
`finish` moves the actual operand after validation. An intervening change
of representation without transfer ends the chain (`lost_forever`).
`report_exact` characterizes the publisher position, not the truth of the
reported facts. `failed_prefix` corresponds to returning an error before
releasing any report. Transparent wrappers can only rewrite a representation;
they have neither a separate queue position nor access to the report channel.

`make -C doc/formal prefix` compares the Rust registry and Rocq for all
three-step paths from a fixed input with two port types, three publication
actions per instruction and four owner positions (including past the end).
This is bounded agreement. The theorem assumes linked ports and one action
per step for the requested type. It does not model token parsing, the
unowned last-report mode, the macro ABI, or proof of a package's claims.

### 32. Lookup requirements across layout selection

[LookupDemand.v](proofs/calculus/LookupDemand.v) proves
`final_lookups_covered`: if every key of the final implementation has a
recorded counterpart up to permutation, and recorded keys lead their
bound layouts, all reported final lookups are covered. `leading_keys_nested`
and `incomparable_keys_impossible` justify rejecting incomparable demands
on a single read. They do not prove that the chosen layouts minimize cost.

`nested_sufficient` proves the converse for freely reorderable columns:
given nonempty, duplicate-free demands within the schema, adjacent inclusion
suffices. Stable partition of the remaining columns at each step produces a
permutation that leads with every requested set. `frozen_prefix` proves that
excluding just the last demand from the original order recovers the residual.

**What information does layout selection need?** Fix a read, its schema
and a valid chain of nonempty keys. For each permutation of the columns,
ask whether all keys lead it. [PrefixProjection.v](proofs/calculus/PrefixProjection.v)
exhibits an executable rewriting: discard the full-schema key. This preserves
both every answer and the exact stable order `refine` constructs, including
ties inside a group of columns. [PrefixSeparation.v](proofs/calculus/PrefixSeparation.v)
proves necessity for each remaining key. If a proper prefix of length `m`
is not required, swapping the columns at positions `m−1` and `m` changes
that prefix set without changing any other length.

[LayoutObservation.v](proofs/calculus/LayoutObservation.v) combines these
results. `exact_interface` identifies equality of all acceptance answers
with equality of the sets of proper keys, ignoring duplicates and column
order within each key. `demand` says **any** view determines those answers
iff it determines these sets. This is an information minimum, not a space
or time bound. Restricting the available layouts may need less information.
The argument does not erase a lookup from the replay record or a build
from the cost model.

In [Storage](../../frontends/datalog/passes/storage/src/lib.rs), `Prefixes`
borrows the proper keys in ascending length order. Source ordinals have
already been checked and deduplicated. Incomparable proper keys are an
error, not an empty view. `check_layout_spec` justifies testing membership
of each leading column on a permutation. `make -C doc/formal column-order`
compares the view, stable order and acceptance of the original order with
Rocq for 341 assignments of up to four columns to three demands or the
remaining payload. This is finite agreement, not a proof of Rust sorting,
binary search or the producer of the requirements.

The same partition puts available columns first for ordinary reads and
grouping columns first for factored deltas. Only the former are bound keys.
`direct_scan` characterizes when the partition leaves declaration order
unchanged. Storage checks the factored order even for a direct delta scan;
it cannot reorder that scan to meet a conflicting demand. The proofs take
column roles as input; they do not infer dependencies in Rust expressions.

[`datalog::requirements`](../../planning/planners/datalog/src/datalog.rs)
links the actual prefix up to physical lowering. `Context::report`
publishes an observation, not a second plan proposal. The
[Round adapter](../../frontends/datalog/languages/dl-round/src/demands.rs)
binds the reported positive occurrence to the live read and normalizes
source names to sorted, distinct column sets. The Storage contract checks
the leading sets; `check_with` checks inclusion after Fork. The two checks
are different premises. An empty lookup family is legal, but a registered
planning prefix missing its observation is an error.

The proof assumes the observation covers the implementation's accesses,
not that a Rust callback is truthful. It does not establish the connection
between a custom macro and its registered interpreter. The standalone
Plan-Prefix adapter retains its partial interpretation of opaque queues.

### 33. Selective materialization

[SelectiveViews.v](proofs/calculus/SelectiveViews.v) interprets one rule
after reflexive simplification. `materialized_iff` and `covered_iff` separate
building a view from assigning a specific conjunct to it. `coverage_iff`
says keeping every unassigned predicate is necessary and sufficient for
equivalence **for all interpretations** of the factored reads. Particular
queries may have redundancies. `selected_read`, `selective_body` and
`selective_results` cover arbitrary overlapping assignments.
`drop_without_selected_target_unsound` shows why a view enforcing another
predicate is not sufficient.

In [specialize](../../frontends/datalog/passes/specialize/src/lib.rs):

- `local_predicates` preserves original clause numbers and excludes dropped
  reflexive tests. `visit_filters` enumerates patterns and H-Local edges;
  `default_placement` supplies the stock proposal, not a legality check.
- `Derivation::of` intersects requested edges with the covering relation
  (`edge`). `predicates` computes `assigned`; `removed` drops `covered`
  tests. `slots` implements `materialized`, using an identity projection
  for predicate-only views. `verify` checks the resulting read arguments,
  renamed tests, residual clauses, sharing, component and exact erasure.
  Counting distinct assignments against the requested set rejects stale
  requests even when the same atom has another valid assignment.
- `check` verifies the stock policy. `check_selected` checks the exact
  supplied assignment. `views::select` generates a product from `eligible`;
  `views::default_bindings` makes the default proposal replayable.

`make selective-views` checks Rust's emitted reads, assigned predicates and
residual tests against Rocq for all 32 subsets of one overlap fixture. The
planner tests compile the guide. `tools/check_schedule_expansion.py` checks
default and manual expansion equality, mixed replay and CPU answer sets
including a seed pattern and a sole-delta predicate.

The proof assumes slot projection, view membership and local renaming. The
finite comparison does not establish those premises for arbitrary Rust, prove
target extraction, verify maintenance code or establish profitability.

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
