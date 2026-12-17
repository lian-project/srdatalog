From Stdlib Require Import List Bool.
From Calculus Require Export Iteration ForkJoin.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Batches at the maintenance boundary, unlike candidate bags, have one
   occurrence per fact. Neither physical order nor a key type is fixed. *)
Definition batch {A} (xs : list A) (p : Facts A) :=
  NoDup xs /\ forall x, In x xs <-> p x = true.
Definition apart {A} (p d : Facts A) := forall x, d x = true -> p x = false.

Record Layout (A S : Type) := {
  represents : Facts A -> S -> Prop;
  load : list A -> Work unit S;
  maintain : S -> list A -> Work unit S;
  loaded : forall xs p, batch xs p -> represents p (result tt (load xs));
  maintained : forall s xs p d, represents p s -> batch xs d -> apart p d ->
    represents (union p d) (result tt (maintain s xs))
}.
Arguments represents {A S} _ _ _.
Arguments load {A S} _ _.
Arguments maintain {A S} _ _ _.
Arguments loaded {A S} _ _ _ _.
Arguments maintained {A S} _ _ _ _ _ _ _ _.

(* Capabilities are separate from materialization. A consumer specifies
   its observation, including ordering or multiplicity when required. *)
Record Reader {A S Q O} (L : Layout A S) (spec : Facts A -> Q -> O -> Prop) := {
  readIndex : S -> Q -> O;
  reads : forall p s, represents L p s -> forall q, spec p q (readIndex s q)
}.
Arguments readIndex {A S Q O L spec} _ _ _.
Arguments reads {A S Q O L spec} _ _ _ _ _.
Definition membership {A} (p : Facts A) (x : A) (b : bool) := b = p x.

Section Product.
  Context {A S T} (L : Layout A S) (R : Layout A T).
  Definition together : Layout A (S * T).
  Proof.
    refine {| represents := fun p s => represents L p (fst s) /\ represents R p (snd s);
      load := fun xs => fork (load L xs) (load R xs);
      maintain := fun s xs => fork (maintain L (fst s) xs) (maintain R (snd s) xs) |}.
    - intros xs p B. split; apply loaded; exact B.
    - intros s xs p d [U V] B D. split; apply maintained; assumption.
  Defined.

  Definition throughLeft {Q O} {spec : Facts A -> Q -> O -> Prop} (r : Reader L spec) :
      Reader together spec.
  Proof.
    refine {| readIndex := fun s => readIndex r (fst s) |}.
    intros p s [H _] q. exact (reads r _ _ H q).
  Defined.
End Product.

(* A view is an incrementally maintainable map. Rather than assuming every
   projection preserves freshness, demand a separate transport proof. *)
Record View (A B : Type) := {
  view : Facts A -> Facts B;
  project : list A -> list B;
  projects : forall xs p, batch xs p -> batch (project xs) (view p);
  preserves_fresh : forall p d, apart p d -> apart (view p) (view d);
  additive : forall p d, apart p d -> forall x, view (union p d) x = union (view p) (view d) x
}.
Arguments view {A B} _ _ _.
Arguments project {A B} _ _.
Arguments projects {A B} _ _ _ _.
Arguments preserves_fresh {A B} _ _ _ _.
Arguments additive {A B} _ _ _ _ _.

Definition selection {A} (test : A -> bool) : View A A.
Proof.
  refine {| view := fun p x => p x && test x; project := filter test |}.
  - intros xs p [N H]. split; [now apply NoDup_filter|].
    intro x. now rewrite filter_In, H, andb_true_iff.
  - intros p d D x H. apply andb_true_iff in H as [H _]. now rewrite (D x H).
  - intros p d D x. unfold union. now destruct (p x), (d x), (test x).
Defined.

(* Relate the view extensionally. This keeps the interface constructive:
   neither function extensionality nor equality of physical states is needed. *)
Definition materialized {A B S} (v : View A B) (L : Layout B S) : Layout A S.
Proof.
  refine {| represents := fun p s => exists q, equiv q (view v p) /\ represents L q s;
    load := fun xs => load L (project v xs);
    maintain := fun s xs => maintain L s (project v xs) |}.
  - intros xs p H. exists (view v p). split; [intro; reflexivity|].
    apply loaded. exact (projects v _ _ H).
  - intros s xs p d [q [E H]] fresh D. exists (union q (view v d)). split.
    + intro x. rewrite (additive v p d D x). unfold union. now rewrite E.
    + apply maintained; [exact H|exact (projects v _ _ fresh)|].
      intros x X. rewrite E. exact (preserves_fresh v p d D x X).
Defined.

Definition viewMembership {A B S} (v : View A B) (L : Layout B S)
    (r : Reader L membership) : Reader (materialized v L) (fun p => membership (view v p)).
Proof.
  refine {| readIndex := readIndex r |}. intros p s [q [E H]] x.
  exact (eq_trans (reads r q s H x) (E x)).
Defined.

Print Assumptions together.
Print Assumptions throughLeft.
Print Assumptions selection.
Print Assumptions materialized.
Print Assumptions viewMembership.
