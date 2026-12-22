From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Import Materialization Unfolding Provenance DerivativeViews PositiveRewriting.
From Calculus Require Catalogue.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A constructive upper bound on the catalogue required for a query.
   Every derivative is read by a monotone test on the same finite table.
   This proves positive definability, not just equality determinacy. *)
Section Synthesis.
  Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (f : formula A).
  Local Notation V := (probe dec f).
  Local Notation S0 := (basis dec f).

  Lemma derivative_order p q : incl (table V S0 p) (table V S0 q) ->
      forall w, holds p (V w) = true -> holds q (V w) = true.
  Proof.
    intros L w. rewrite <- !lookup_exact. unfold lookup. rewrite !existsb_exists.
    intros [c [I C]]. exists c. split; [now apply L|exact C].
  Qed.

  Theorem synthesized : maintainable dec V S0 = true /\ failure dec V S0 f = None.
  Proof.
    split.
    - apply (maintainable_iff dec (list_eq_dec dec)). intros w _ a.
      apply (positive_iff dec). intros p q L. unfold next.
      rewrite !future. change (holds (insert dec p a) (V w) = true ->
        holds (insert dec q a) (V w) = true).
      rewrite !future. pose proof (derivative_order p q L (a :: w)) as H.
      rewrite !future in H. exact H.
    - apply (accepted dec (list_eq_dec dec)), (positive_iff dec). intros p q L.
      pose proof (derivative_order p q L []) as H. rewrite !future in H. exact H.
  Qed.
End Synthesis.

Section Selection.
  Context {A B : Type} (dec : forall x y : A, {x = y} + {x <> y})
    (names : forall x y : B, {x = y} + {x <> y}) (views : B -> formula A).

  (* Positive truth on a smaller table can be tested on a larger one
     by ignoring the extra columns. A newly added column may itself be
     impossible to maintain, so maintainability is NOT upward closed. *)
  Lemma more s t f : incl s t -> ordered views s f -> ordered views t f.
  Proof.
    intros L H p q T. apply H. intros i I. apply filter_In in I as [I P].
    assert (K : In i (table views t p)) by (apply filter_In; split; [now apply L|exact P]).
    apply T in K. apply filter_In in K as [_ Q]. apply filter_In. now split.
  Qed.

  Definition eligible s i := forallb (fun a => ok dec views s (i,a)) (support dec views i).

  Lemma eligible_spec s i (J : In i s) : eligible s i = true <->
      forall a, ordered views s (next dec views i a).
  Proof.
    unfold eligible, ok. cbn [fst snd]. rewrite forallb_forall. split.
    - intros H a. destruct (in_dec dec a (support dec views i)) as [I|I].
      + apply (proj1 (positive_iff dec names views s _)), (proj1 (accepted dec names views s _)).
        specialize (H a I). now destruct (failure dec views s (next dec views i a)).
      + rewrite absent by exact I. apply (proj1 (positive_iff dec names views s _)).
        exists [[i]]. now apply column.
    - intros H a _. now rewrite (proj2 (accepted dec names views s _)
        (proj2 (positive_iff dec names views s _) (H a))).
  Qed.

  Lemma stable s : maintainable dec views s = true <->
      forall i, In i s -> eligible s i = true.
  Proof.
    rewrite (maintainable_iff dec names). unfold positive_steps.
    split; intros H i I; specialize (H i I).
    - apply (proj2 (eligible_spec s i I)). intro a. now apply (proj1 (positive_iff dec names views s _)).
    - intro a. apply (proj2 (positive_iff dec names views s _)). exact (proj1 (eligible_spec s i I) H a).
  Qed.

  Local Notation greatest := (Catalogue.greatest eligible).

  Theorem greatest_spec s : incl (greatest s) s /\ maintainable dec views (greatest s) = true /\
      forall u, incl u s -> maintainable dec views u = true -> incl u (greatest s).
  Proof.
    assert (M : forall u t, incl u t -> incl t s ->
        forall i, In i u -> eligible u i = true -> eligible t i = true).
    { intros u t L _ i I E. apply (proj2 (eligible_spec t i (L i I))). intro a.
      exact (more u t _ L (proj1 (eligible_spec u i I) E a)). }
    destruct (Catalogue.greatest_spec eligible s M) as [I [C K]].
    split; [exact I|]. split; [now apply stable|].
    intros u U H. exact (K u U (proj1 (stable u) H)).
  Qed.

  Theorem feasible s f : failure dec views (greatest s) f = None <->
      exists u, incl u s /\ maintainable dec views u = true /\ failure dec views u f = None.
  Proof.
    destruct (greatest_spec s) as [S0 [M L]]. split.
    - intro F. exists (greatest s). tauto.
    - intros [u [U [H F]]]. rewrite (accepted dec names), (positive_iff dec) in F |- *.
      exact (more _ _ _ (L u U H) F).
  Qed.
End Selection.

Module Cascade.
  (* abc can initially use each of bc, ac, ab, but those pairs need
     singleton information that the catalogue cannot recover. *)
  Definition views (i : nat) : formula nat :=
    match i with 0 => [[0;1;2]] | 1 => [[1;2]] | 2 => [[0;2]] | 3 => [[0;1]] | _ => [[i-4]] end.
  Definition catalogue := [0;1;2;3].
  Local Notation greatest := (Catalogue.greatest (eligible Nat.eq_dec views)).
  Example elimination :
    failure Nat.eq_dec views catalogue [[0;1;2]] = None /\
    Catalogue.prune (eligible Nat.eq_dec views) catalogue = [0] /\
    greatest catalogue = [] /\
    failure Nat.eq_dec views [] [[0;1;2]] = Some ([0;1;2],[]) /\
    greatest [0;1;2;3;4;5] = [3;4;5] /\
    greatest [0;1;2;3;4;5;6] = [0;1;2;3;4;5;6] /\
    greatest [4;4;0] = [4;4].
  Proof. vm_compute. repeat split. Qed.
End Cascade.

Print Assumptions synthesized.
Print Assumptions more.
Print Assumptions eligible_spec.
Print Assumptions greatest_spec.
Print Assumptions feasible.
Print Assumptions Cascade.elimination.
