From Stdlib Require Import List Bool PeanoNat Lia.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A view must have an update using the current catalogue. Availability
   of an update grows with the catalogue; the obligation to update every
   member does not. Inclusion is on names, not positions or multiplicity. *)
Section Elimination.
  Context {V : Type} (can : list V -> V -> bool).
  Definition prune s := filter (can s) s.
  Definition closed s := forall i, In i s -> can s i = true.

  Fixpoint descend n s := match n with
    | 0 => s
    | S k => let t := prune s in
      if Nat.eqb (length t) (length s) then s else descend k t
    end.
  Definition greatest s := descend (length s) s.

  Lemma fixed s : length (prune s) = length s -> closed s.
  Proof.
    unfold closed, prune. generalize (can s) as test.
    intros test. induction s as [|i s IH]; [intros E x X; contradiction|]. intro E.
    cbn [filter length] in E. destruct (test i) eqn:T.
    - cbn [length] in E. intros j [<-|J]; [exact T|apply IH; [lia|exact J]].
    - pose proof (filter_length_le test s). lia.
  Qed.

  (* Only subcatalogues of the supplied, well-formed input need to obey
     the law. A strict round removes at least one list occurrence. *)
  Variable input : list V.
  Hypothesis more : forall u s, incl u s -> incl s input ->
    forall i, In i u -> can u i = true -> can s i = true.

  Lemma survives u s : incl u s -> incl s input -> closed u -> incl u (prune s).
  Proof.
    intros L K C i I. apply filter_In. split; [now apply L|exact (more u s L K i I (C i I))].
  Qed.

  Lemma descend_spec n s : incl s input -> length s <= n ->
      incl (descend n s) s /\ closed (descend n s) /\
      forall u, incl u s -> closed u -> incl u (descend n s).
  Proof.
    revert s. induction n as [|n IH]; intros s S0 Bound.
    - destruct s; [|cbn in Bound; lia]. split; [apply incl_refl|].
      split; [intros i I; contradiction|auto].
    - cbn [descend]. destruct (Nat.eqb (length (prune s)) (length s)) eqn:E.
      + apply Nat.eqb_eq in E. split; [apply incl_refl|]. split; [now apply fixed|auto].
      + apply Nat.eqb_neq in E. assert (P : incl (prune s) s).
        { intros x X. now apply filter_In in X as [X _]. }
        assert (K : length (prune s) <= n).
        { pose proof (filter_length_le (can s) s). unfold prune in *. lia. }
        destruct (IH _ (incl_tran P S0) K) as [D [M L]]. split; [exact (incl_tran D P)|].
        split; [exact M|]. intros u U H. apply L; [now apply survives|exact H].
  Qed.

  Theorem greatest_spec : incl (greatest input) input /\ closed (greatest input) /\
      forall u, incl u input -> closed u -> incl u (greatest input).
  Proof. apply descend_spec; [apply incl_refl|lia]. Qed.
End Elimination.

Print Assumptions survives.
Print Assumptions greatest_spec.
