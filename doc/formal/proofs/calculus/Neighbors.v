From Stdlib Require Import List Arith NArith Lia Sorting.Sorted.
Import ListNotations.

(* A provider's law is stated at its own observation: membership in the
   intersection. No stage in the scheduler has to mention either layout. *)
Module Neighbors.
Fixpoint mask (xs : list nat) : N :=
  match xs with [] => 0%N | x :: rest => N.setbit (mask rest) (N.of_nat x) end.
Definition hit (xs ys : list nat) (i : nat) :=
  N.testbit (N.land (mask xs) (mask ys)) (N.of_nat i).

Lemma mask_spec xs i : N.testbit (mask xs) (N.of_nat i) = true <-> In i xs.
Proof.
  induction xs as [|x xs IH]; cbn [mask In].
  - rewrite N.bits_0. intuition discriminate.
  - destruct (Nat.eq_dec x i) as [->|H].
    + rewrite N.setbit_eq. tauto.
    + rewrite N.setbit_neq by (intro E; apply H; lia). rewrite IH. tauto.
Qed.

Theorem hit_spec xs ys i : hit xs ys i = true <-> In i xs /\ In i ys.
Proof. unfold hit. rewrite N.land_spec, Bool.andb_true_iff, !mask_spec. tauto. Qed.

(* The right cursor advances past entries below the next left key. On a
   hit both heads are consumed, as in Executable::run. *)
Fixpoint advance (x : nat) (ys : list nat) :=
  match ys with
  | [] => []
  | y :: tail => if y <? x then advance x tail else ys
  end.
Fixpoint merge (xs ys : list nat) :=
  match xs with
  | [] => []
  | x :: rest =>
    match advance x ys with
    | [] => []
    | y :: tail => if x =? y then x :: merge rest tail else merge rest (y :: tail)
    end
  end.

Lemma advanced x ys : StronglySorted lt ys ->
    StronglySorted lt (advance x ys) /\ Forall (le x) (advance x ys) /\
    (forall i, x <= i -> (In i (advance x ys) <-> In i ys)).
Proof.
  induction 1 as [|y ys S IH F]; cbn [advance].
  - repeat split; auto; constructor.
  - destruct (y <? x) eqn:E.
    + apply Nat.ltb_lt in E. destruct IH as [A [B C]]. split; [exact A|].
      split; [exact B|]. intros i L. rewrite C by assumption. simpl. intuition lia.
    + apply Nat.ltb_ge in E. split; [now constructor|]. split; [|tauto].
      constructor; [exact E|]. rewrite Forall_forall in *. intros i I. specialize (F i I). lia.
Qed.

Theorem merge_spec xs ys i : StronglySorted lt xs -> StronglySorted lt ys ->
    (In i (merge xs ys) <-> In i xs /\ In i ys).
Proof.
  intro X. revert ys. induction X as [|x xs S IH F]; intros ys Y; cbn [merge In]; [tauto|].
  rewrite Forall_forall in F. destruct (advanced x ys Y) as [A [B C]].
  destruct (advance x ys) as [|y tail].
  - cbn [In] in *. split; [tauto|]. intros [[E|I] J].
    + subst. now apply (proj2 (C i (Nat.le_refl _))).
    + apply (proj2 (C i (Nat.lt_le_incl _ _ (F i I)))). exact J.
  - inversion B as [|? ? L _]; subst.
    destruct (x =? y) eqn:E.
    + apply Nat.eqb_eq in E. subst y. inversion A; subst.
      cbn [In]. rewrite IH by assumption. cbn [In] in C.
      destruct (Nat.eq_dec x i) as [->|N].
      * specialize (C i (Nat.le_refl _)). tauto.
      * destruct (le_dec x i) as [L'|L'].
        -- specialize (C i L'). tauto.
        -- assert (~ In i xs) by (intro I; specialize (F i I); lia). tauto.
    + apply Nat.eqb_neq in E. rewrite IH by assumption. cbn [In] in C |- *.
      split.
      * intros [I J]. split; [tauto|]. apply (proj1 (C i (Nat.lt_le_incl _ _ (F i I)))). exact J.
      * intros [[H|I] J].
        -- subst i. apply (proj2 (C x (Nat.le_refl _))) in J. destruct J as [J|J]; [lia|].
           inversion A as [|? ? _ R]; subst. rewrite Forall_forall in R. specialize (R _ J). lia.
        -- split; [exact I|]. now apply (proj2 (C i (Nat.lt_le_incl _ _ (F i I)))).
Qed.

Theorem interchangeable xs ys i : StronglySorted lt xs -> StronglySorted lt ys ->
    (In i (merge xs ys) <-> hit xs ys i = true).
Proof. intros. rewrite hit_spec. now apply merge_spec. Qed.
End Neighbors.
Print Assumptions Neighbors.hit_spec.
Print Assumptions Neighbors.merge_spec.
Print Assumptions Neighbors.interchangeable.
