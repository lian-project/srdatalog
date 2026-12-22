From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting
  BatchRewriting RecursiveViews ConjunctiveRound RecursiveSelection.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The planner streams the arms of the left side of containment. It need
   not build a second product of arms on the right. Each probe asks for
   one distinguished tuple on the canonical database of the expansion. *)
Definition database hs p := canonical (unfold_candidate hs p).
Theorem probes hs ps : Forall named ps ->
    (check hs ps = true <-> forall p, In p ps -> rows (database hs p) ps (head p)).
Proof.
  intro N. rewrite Forall_forall in N. unfold check. rewrite coverage. split.
  - intros H p I. destruct (H _ (in_map (unfold_candidate hs) ps p I)) as [q [J A]].
    exists q. split; [exact J|]. exact (proj1 (matches (unfold_candidate hs p) q (head p) (N q J)) A).
  - intros H c C. apply in_map_iff in C as [p [<- I]]. destruct (H p I) as [q [J A]].
    exists q. split; [exact J|]. exact (proj2 (matches (unfold_candidate hs p) q (head p) (N q J)) A).
Qed.

(* For a batch, merging old and incoming facts AFTER expansion is enough.
   Merging before the views are evaluated would conflate the two ports. *)
Theorem batch hs ds v : named v ->
    (possible hs ds v = true <-> forall p, In p (target v) ->
      let r := database (inputs hs ds) p in
      answer (join_db (pull old_id r) (pull new_id r)) v (head p)).
Proof.
  intro N. unfold possible. rewrite (probes _ _ (target_named v N)).
  split; intros H p I; specialize (H p I); now rewrite target_exact in *.
Qed.

(* The right side only needs producers of predicates in this view. Their
   inputs are the entire OLD database: restricting that would be unsound. *)
Definition relevant (p : program) v : program := fun i =>
  if in_dec Nat.eq_dec i (map fst (body v)) then p i else [].
Lemma restrict_step {D} p v (r : db D) xs :
    answer (step p r) v xs <-> answer (step (relevant p v) r) v xs.
Proof.
  assert (E : forall rho a, In a (body v) ->
    (hit (step p r) rho a <-> hit (step (relevant p v) r) rho a)).
  { intros rho a I. unfold hit, step, join_db, relevant.
    destruct (in_dec Nat.eq_dec (fst a) (map fst (body v))) as [K|K]; [reflexivity|].
    exfalso. apply K. now apply in_map. }
  split; intros [rho [H A]]; exists rho; split; try exact A;
    rewrite Forall_forall in H |- *; intros a I.
  - apply (proj1 (E rho a I)), H, I.
  - apply (proj2 (E rho a I)), H, I.
Qed.

Theorem round p hs v : named_program p -> named v ->
    (readable p hs v = true <-> forall a, In a (next p v) ->
      answer (step (relevant p v) (database hs a)) v (head a)).
Proof.
  intros N V. unfold readable. rewrite (probes _ _ (next_named p v N V)).
  split; intros H a I; specialize (H a I).
  - apply (proj1 (restrict_step p v _ _)), (proj1 (next_exact p v _ _ V)), H.
  - apply (proj2 (next_exact p v _ _ V)), (proj2 (restrict_step p v _ _)), H.
Qed.

Print Assumptions probes.
Print Assumptions batch.
Print Assumptions restrict_step.
Print Assumptions round.
