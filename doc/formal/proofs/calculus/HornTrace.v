From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation.
From Calculus Require Import HornSchedule HornAgenda.
Import ListNotations.
Unset Implicit Arguments.

(* A closed set of facts alone cannot certify execution of a predicate
   test. The occurrence certificate must account for every empty head. *)
Lemma take_out i a : NoDup a -> In i a -> Permutation (i :: drop i a) a.
Proof.
  induction a as [|x xs IH]; intros D I; [contradiction|].
  inversion D as [|? ? N T]; subst. unfold drop in *. cbn [remove].
  destruct (Nat.eq_dec i x) as [->|E].
  - now rewrite notin_remove.
  - eapply Permutation_trans; [apply perm_swap|]. apply perm_skip, IH; [exact T|].
    destruct I as [X|X]; [congruence|exact X].
Qed.
Section Trace.
Variable rules : list HornReplay.rule.
Variable driver : nat -> bool.
Definition partitioned a ds :=
  (forall i, In i a -> driver i = false) /\ (forall i, In i ds -> driver i = true).

Lemma select_drivers a ds : partitioned a ds -> filter driver (a ++ ds) = ds.
Proof.
  intros [A D]. induction a as [|i a IH].
  - cbn [app]. induction ds as [|d ds IH]; [reflexivity|].
    cbn. rewrite D by now left. f_equal. apply IH. intros j J. apply D. now right.
  - cbn. rewrite A by now left. apply IH. intros j J. apply A. now right.
Qed.

Lemma trace_spec fuel a ds k t result left : NoDup a -> partitioned a ds ->
  run rules fuel a ds k = Done t result left ->
  Permutation (t ++ left) (a ++ ds) /\ filter driver (t ++ left) = ds.
Proof.
  revert a ds k t. induction fuel as [|n IH]; intros a ds k t U [A D] T.
  - inversion T; subst. split; [reflexivity|]. exact (select_drivers a ds (conj A D)).
  - cbn [run] in T. destruct (find _ _) as [i|] eqn:F.
    + apply find_some in F as [I _]. pose proof (take_out i a U I) as P.
      destruct (run _ _ _ _ _) as [tail out rest|] eqn:R; [|discriminate].
      inversion T; subst. assert (V : NoDup (drop i a)).
      { pose proof (Permutation_NoDup (Permutation_sym P) U) as B. now inversion B. }
      assert (B : partitioned (drop i a) ds).
      { split; [|exact D]. intros j J. apply A. now apply omit in J as [J _]. }
      destruct (IH _ _ _ _ V B R) as [Q E]. split.
      * eapply Permutation_trans; [apply perm_skip; exact Q|].
        exact (Permutation_app_tail ds P).
      * cbn. now rewrite (A i I).
    + destruct ds as [|d ds].
      * inversion T; subst. rewrite app_nil_r. split; [reflexivity|].
        cbn [app]. rewrite <- (app_nil_r left). exact (select_drivers left [] (conj A D)).
      * destruct (missing _ _ _); [discriminate|].
        destruct (run _ _ _ _ _) as [tail out rest|] eqn:R; [|discriminate].
        inversion T; subst. assert (B : partitioned a ds).
        { split; [exact A|]. intros j J. apply D. now right. }
        destruct (IH _ _ _ _ U B R) as [Q E]. split.
        -- eapply Permutation_trans; [apply perm_skip; exact Q|apply Permutation_middle].
        -- cbn. rewrite D by now left. now rewrite E.
Qed.
End Trace.

Definition marked ds i := existsb (Nat.eqb i) ds.
Lemma marked_spec ds i : marked ds i = true <-> In i ds.
Proof.
  unfold marked. rewrite existsb_exists. split.
  - intros [j [J E]]. apply Nat.eqb_eq in E. now subst.
  - intro I. exists i. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma split_ids rules ds : valid rules ds -> NoDup ds ->
    Permutation (automatic_ids rules ds ++ ds) (seq 0 (length rules)).
Proof.
  intros V U. apply NoDup_Permutation.
  - apply NoDup_app; repeat split; auto.
    + apply NoDup_filter, seq_NoDup.
    + intros i A D. apply filter_In in A as [_ N]. apply negb_true_iff in N.
      change (marked ds i = false) in N. apply marked_spec in D. congruence.
  - apply seq_NoDup.
  - intro i. unfold automatic_ids. rewrite in_app_iff, filter_In. split.
    + intros [[I _]|D]; [exact I|apply in_seq; specialize (V i D); lia].
    + intro I. destruct (marked ds i) eqn:M; [right; now apply marked_spec|].
      left. split; [exact I|now apply negb_true_iff].
Qed.

Theorem order_certificate rules ds seed t result : valid rules ds -> NoDup ds ->
    solve rules ds seed = Done t result [] ->
    Permutation t (seq 0 (length rules)) /\ filter (marked ds) t = ds /\
    HornReplay.replay rules seed t = Some result.
Proof.
  intros V D E. rewrite equivalent in E. unfold schedule in E.
  assert (U : NoDup (automatic_ids rules ds)) by (apply NoDup_filter, seq_NoDup).
  assert (B : partitioned (marked ds) (automatic_ids rules ds) ds).
  { split.
    - intros i I. apply filter_In in I as [_ N]. now apply negb_true_iff in N.
    - intros i I. now apply marked_spec. }
  destruct (trace_spec rules _ _ _ _ _ _ _ _ U B E) as [P F]. rewrite app_nil_r in P, F.
  split; [exact (Permutation_trans P (split_ids _ _ V D))|]. split; [exact F|].
  apply run_sound in E as [T _]; [exact T|lia|].
  intros i I. pose proof (Permutation_in i (split_ids _ _ V D) I) as J. apply in_seq in J. lia.
Qed.
Print Assumptions trace_spec.
Print Assumptions split_ids.
Print Assumptions order_certificate.
