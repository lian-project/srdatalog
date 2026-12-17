(* One rule after reflexive simplification. Identifiers remain zero-based
   top-level clause positions in the original body. H-Local targets need
   not be functional in either direction. All reads and tests share one
   valuation, including witnesses for anonymous columns. *)
From Stdlib Require Import List Bool PeanoNat.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Definition conjuncts {X : Type} (ids : list nat) (test : nat -> X -> Prop) (x : X) :=
  forall i, In i ids -> test i x.
Definition body {V : Type} (atoms predicates : list nat) (read test : nat -> V -> Prop) (v : V) :=
  conjuncts atoms read v /\ conjuncts predicates test v.

Section Placement.
  Variables atoms predicates : list nat.
  Variables target choose : nat -> nat -> bool.
  Variable pattern : nat -> bool.

  (* Selection has no seed or delta restriction. The pattern (all constant
     and repeat slots together) is independent of every predicate edge. *)
  Definition edge p i := target p i && choose p i.
  Definition assigned i := filter (fun p => edge p i) predicates.
  Definition materialized i := pattern i || existsb (fun p => edge p i) predicates.
  Definition covered p := existsb (edge p) atoms.
  Definition residual := filter (fun p => negb (covered p)) predicates.

  Lemma materialized_iff i :
      materialized i = true <-> pattern i = true \/ exists p, In p (assigned i).
  Proof.
    unfold materialized, assigned. rewrite orb_true_iff, existsb_exists.
    split; intros [H | [p H]]; try (left; exact H); right; exists p;
      now rewrite filter_In in *.
  Qed.

  Lemma covered_iff p : In p predicates ->
      (covered p = true <-> exists i, In i atoms /\ In p (assigned i)).
  Proof.
    intros P. unfold covered, assigned. rewrite existsb_exists.
    split; intros [i [I H]]; exists i; split; try exact I.
    - apply filter_In. now split.
    - now apply filter_In in H as [_ H].
  Qed.

  (* For any retained subset, keeping at least the residual is both
     necessary and sufficient for equivalence for ALL interpretations of
     the factored reads. A particular rule might have redundant tests.
     Neither direction assumes disjoint assignments or unique targets. *)
  Theorem coverage_iff (kept : list nat) : incl kept predicates ->
      (incl residual kept <->
       forall (X : Type) (read test placed : nat -> X -> Prop) (v : X),
         (forall i, In i atoms ->
            (placed i v <-> read i v /\ conjuncts (assigned i) test v)) ->
         (body atoms predicates read test v <-> body atoms kept placed test v)).
  Proof.
    intros K. split.
    - intros R X read test placed v E. split; intros [A P]; split.
      + intros i I. apply (proj2 (E i I)). split; [exact (A i I)|].
        intros p J. unfold assigned in J. apply filter_In in J as [J _]. exact (P p J).
      + intros p J. exact (P p (K p J)).
      + intros i I. exact (proj1 (proj1 (E i I) (A i I))).
      + intros p J. destruct (covered p) eqn:C.
        * apply (covered_iff p J) in C as [i [I H]].
          exact (proj2 (proj1 (E i I) (A i I)) p H).
        * apply P, R. unfold residual. apply filter_In. rewrite C. now split.
    - (* A test holds precisely when it is retained or assigned somewhere. *)
      intros E p H. unfold residual in H. apply filter_In in H as [P C].
      apply negb_true_iff in C.
      pose (test := fun q (_ : unit) => In q kept \/ covered q = true).
      pose (placed := fun i v => True /\ conjuncts (assigned i) test v).
      specialize (E unit (fun _ _ => True) test placed tt (fun _ _ => iff_refl _)).
      assert (B : body atoms kept placed test tt).
      { split.
        - intros i A. split; [exact I |].
          intros q Q. right. unfold assigned in Q. apply filter_In in Q as [_ Q].
          unfold covered. apply existsb_exists. now exists i.
        - intros q Q. now left. }
      destruct (proj2 (proj2 E B) p P) as [T | T]; [exact T | congruence].
  Qed.

  Context {V Row Key : Type}.
  Variables read test : nat -> V -> Prop.
  Variables base slots : nat -> Row -> Prop.
  Variable project : nat -> Row -> Key.
  Variable args : nat -> V -> Key.
  Variable view : nat -> Key -> Prop.
  Variable renamed : nat -> nat -> Key -> Prop.

  Definition slotMember i x := exists t, base i t /\ slots i t /\ project i t = x.
  (* With no selected pattern, slots is True, project is the identity,
     and args retains the original full-width constants and repeats.
     The same exact read premise thus covers predicate-only views. *)
  Hypothesis slot_projection : forall i v, In i atoms -> materialized i = true ->
    (read i v <-> slotMember i (args i v)).
  Hypothesis view_membership : forall i x, In i atoms -> materialized i = true ->
    (view i x <-> slotMember i x /\ conjuncts (assigned i) (renamed i) x).
  Hypothesis local_renaming : forall i p v, In i atoms -> materialized i = true ->
    In p predicates -> target p i = true -> choose p i = true ->
    (renamed i p (args i v) <-> test p v).

  Definition specializedRead i v := if materialized i then view i (args i v) else read i v.
  Definition original := body atoms predicates read test.
  Definition specialized := body atoms residual specializedRead test.

  Lemma selected_read i v : In i atoms -> materialized i = true ->
      (specializedRead i v <-> read i v /\ conjuncts (assigned i) test v).
  Proof.
    intros A S. unfold specializedRead.
    rewrite S, (view_membership i _ A S), (slot_projection i v A S).
    split; intros [B H]; split; try exact B; intros p I;
      specialize (H p I); unfold assigned in I; apply filter_In in I as [P T];
      unfold edge in T; apply andb_true_iff in T as [T C].
    - exact (proj1 (local_renaming i p v A S P T C) H).
    - exact (proj2 (local_renaming i p v A S P T C) H).
  Qed.

  Theorem selective_body v : original v <-> specialized v.
  Proof.
    assert (K : incl residual predicates).
    { intros p P. unfold residual in P. now apply filter_In in P as [P _]. }
    apply (proj1 (coverage_iff residual K) (incl_refl _) V read test specializedRead v).
    intros i I. destruct (materialized i) eqn:S.
    - now apply selected_read.
    - unfold specializedRead. rewrite S. split; [intros H; split; [exact H |] | now intros []].
      intros p P. absurd (materialized i = true); [congruence|].
      apply materialized_iff. right. now exists p.
  Qed.

  Theorem selective_forward v : original v -> specialized v.
  Proof. exact (proj1 (selective_body v)). Qed.

  Theorem selective_backward v : specialized v -> original v.
  Proof. exact (proj2 (selective_body v)). Qed.

  (* The same witness must satisfy the untouched clauses and produce the
     same head fact. Equality of answer sets is pointwise, not bag equality. *)
  Theorem selective_results {Fact : Type} (emit : V -> Fact -> Prop) (f : Fact) :
      (exists v, original v /\ emit v f) <-> (exists v, specialized v /\ emit v f).
  Proof.
    split; intros [v [H E]]; exists v; split; try exact E.
    - now apply selective_forward.
    - now apply selective_backward.
  Qed.
End Placement.

(* Atom 0 matches and is materialized by predicate 1 alone. Predicate 2
   is also local to that very atom but was not assigned. Its failure is
   invisible to the full-width view, so dropping it admits a spurious row. *)
Example drop_without_selected_target_unsound :
  let atoms := [0] in
  let predicates := [1; 2] in
  let target := fun (_ : nat) i => Nat.eqb 0 i in
  let choose := fun p (_ : nat) => Nat.eqb 1 p in
  let pattern := fun _ : nat => false in
  let read := fun (_ : nat) (_ : unit) => True in
  let test := fun p (_ : unit) => p = 1 in
  let view := fun i => conjuncts (assigned predicates target choose i) test in
  let placed := specializedRead predicates target choose pattern read (fun _ v => v) view in
  materialized predicates target choose pattern 0 = true /\
  target 2 0 = true /\ assigned predicates target choose 0 = [1] /\
  residual atoms predicates target choose = [2] /\
  body atoms [] placed test tt /\ ~ body atoms predicates read test tt.
Proof.
  cbn zeta. do 4 (split; [reflexivity |]). split.
  - split.
    + intros i [<- | []] p [<- | []]. reflexivity.
    + intros p H. inversion H.
  - intros [_ H]. discriminate (H 2 (or_intror (or_introl eq_refl))).
Qed.

Print Assumptions materialized_iff.
Print Assumptions covered_iff.
Print Assumptions coverage_iff.
Print Assumptions selected_read.
Print Assumptions selective_forward.
Print Assumptions selective_backward.
Print Assumptions selective_body.
Print Assumptions selective_results.
Print Assumptions drop_without_selected_target_unsound.
