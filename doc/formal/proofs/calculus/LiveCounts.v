From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation.
From Calculus Require Import ProjectionRules.
From Calculus Require ViewExtension.
Import ListNotations.
Unset Implicit Arguments.

(* Count argument positions, not reads. A head position is always outside
   the selected reads; anonymous arguments contribute no positions. *)
Definition uses := count_occ Nat.eq_dec.

Lemma uses_perm xs ys : Permutation xs ys -> forall x, uses xs x = uses ys x.
Proof. apply (proj1 (Permutation_count_occ Nat.eq_dec xs ys)). Qed.

Lemma used xs x : In x xs <-> 0 < uses xs x.
Proof. apply count_occ_In. Qed.

Theorem outside_count whole xs rest x : Permutation whole (xs ++ rest) ->
    (uses xs x < uses whole x <-> In x rest).
Proof.
  intro P. rewrite (uses_perm _ _ P x), used. unfold uses. rewrite count_occ_app. lia.
Qed.

Definition active n total := (0 <? n) && (n <? total).
Definition crosses whole xs x := active (uses xs x) (uses whole x).
Definition boundary whole xs := filter (crosses whole xs) (nodup Nat.eq_dec whole).

Theorem boundary_spec whole xs rest x : Permutation whole (xs ++ rest) ->
    (In x (boundary whole xs) <-> In x xs /\ In x rest).
Proof.
  intro P. unfold boundary, crosses, active.
  rewrite filter_In, nodup_In, andb_true_iff, !Nat.ltb_lt, <- (outside_count _ _ _ x P),
    !used. lia.
Qed.

Definition bit (b : bool) := if b then 1 else 0.

(* A change at one ID contributes exactly its own change of membership. *)
Lemma one_change ids x (p q : nat -> bool) : NoDup ids -> In x ids ->
    (forall y, y <> x -> p y = q y) ->
    length (filter p ids) + bit (q x) = length (filter q ids) + bit (p x).
Proof.
  intros D I E. apply in_split in I as [l [r ->]]. apply NoDup_remove_2 in D.
  assert (F : forall ys, incl ys (l ++ r) -> filter p ys = filter q ys).
  { intros ys U. apply filter_ext_in. intros y Y. apply E. intro H. subst. now apply D, U. }
  rewrite !filter_app. cbn [filter].
  rewrite (F l (incl_appl _ (incl_refl _))), (F r (incl_appr _ (incl_refl _))).
  unfold bit. destruct (p x), (q x); rewrite !length_app; cbn [length]; lia.
Qed.

Lemma uses_here xs x : uses (x :: xs) x = S (uses xs x).
Proof. unfold uses. cbn. destruct (Nat.eq_dec x x); congruence. Qed.

Lemma uses_other xs x y : y <> x -> uses (x :: xs) y = uses xs y.
Proof. unfold uses. cbn. destruct (Nat.eq_dec x y); congruence. Qed.

(* Both events fire for an ID with just one use. Keep the balance in
   additive form so neither direction relies on truncated subtraction. *)
Lemma events n total : n < total ->
    bit (active (S n) total) + bit (S n =? total) =
    bit (active n total) + bit (n =? 0).
Proof.
  intro H. unfold active, bit. rewrite (proj2 (Nat.ltb_lt _ _) H).
  destruct (Nat.ltb_spec (S n) total), (Nat.eqb_spec (S n) total), n;
    cbn; lia.
Qed.

Lemma balance whole xs x : uses xs x < uses whole x ->
    length (boundary whole (x :: xs)) + bit (S (uses xs x) =? uses whole x) =
    length (boundary whole xs) + bit (uses xs x =? 0).
Proof.
  intro H. assert (I : In x (nodup Nat.eq_dec whole)) by (rewrite nodup_In, used; lia).
  assert (E : forall y, y <> x -> crosses whole (x :: xs) y = crosses whole xs y).
  { intros y Y. unfold crosses. now rewrite uses_other. }
  pose proof (one_change _ _ _ _ (NoDup_nodup _ _) I E) as B.
  unfold boundary, crosses in *. rewrite uses_here in B.
  pose proof (events _ _ H). lia.
Qed.

Record state := counters { inside : nat -> nat; live : nat }.
Definition empty := counters (fun _ => 0) 0.
Definition put s x n y := if Nat.eq_dec x y then n else inside s y.

Definition push whole s x :=
  let n := inside s x in
  counters (put s x (S n)) (live s + bit (n =? 0) - bit (S n =? uses whole x)).
Definition pop whole x s :=
  let n := inside s x in
  counters (put s x (pred n)) (live s + bit (n =? uses whole x) - bit (pred n =? 0)).

Definition invariant whole xs s :=
  (forall x, inside s x = uses xs x /\ inside s x <= uses whole x) /\
  live s = length (boundary whole xs).

Lemma initial whole : invariant whole [] empty.
Proof.
  split; [intro x; cbn; split; [reflexivity|apply Nat.le_0_l]|].
  unfold boundary. induction (nodup Nat.eq_dec whole); cbn; auto.
Qed.

Theorem push_invariant whole xs s x : invariant whole xs s -> inside s x < uses whole x ->
    invariant whole (x :: xs) (push whole s x).
Proof.
  intros [T L] H. destruct (T x) as [X _]. rewrite X in H. split.
  - intro y. cbn [push inside]. unfold put. destruct (Nat.eq_dec x y) as [->|N].
    + rewrite uses_here, X. lia.
    + rewrite uses_other by congruence. apply T.
  - cbn [push live]. rewrite X, L. pose proof (balance _ _ _ H). lia.
Qed.

Theorem pop_invariant whole xs s x : invariant whole (x :: xs) s ->
    invariant whole xs (pop whole x s).
Proof.
  intros [T L]. destruct (T x) as [X H]. rewrite uses_here in X.
  assert (U : uses xs x < uses whole x) by lia. split.
  - intro y. cbn [pop inside]. unfold put. destruct (Nat.eq_dec x y) as [->|N].
    + rewrite X. cbn. lia.
    + specialize (T y). now rewrite uses_other in T by congruence.
  - cbn [pop live]. rewrite X, L. cbn [Nat.pred]. pose proof (balance _ _ _ U). lia.
Qed.

Theorem nonempty_live whole xs rest s : Permutation whole (xs ++ rest) ->
    invariant whole xs s ->
    (negb (live s =? 0) = true <-> exists x, In x xs /\ In x rest).
Proof.
  intros P [_ L]. rewrite negb_true_iff, Nat.eqb_neq, L. split.
  - destruct (boundary whole xs) as [|x l] eqn:E; [contradiction|].
    intros _. exists x. apply (boundary_spec _ _ _ _ P). rewrite E. now left.
  - intros [x I]. apply (boundary_spec _ _ _ _ P) in I.
    destruct (boundary whole xs); [contradiction|discriminate].
Qed.

Lemma reorder whole xs ys s : Permutation xs ys -> invariant whole xs s -> invariant whole ys s.
Proof.
  intros P [T L]. split.
  - intro x. rewrite <- (uses_perm _ _ P x). apply T.
  - rewrite L. unfold boundary. f_equal. apply filter_ext_in.
    intros x _. unfold crosses. now rewrite (uses_perm _ _ P x).
Qed.

(* An atom pushes its named positions in order and pops them in reverse.
   The ghost list describes a multiset, not a slot order. *)
Theorem push_many whole ids rest xs s :
    invariant whole xs s -> Permutation whole (ids ++ xs ++ rest) ->
    invariant whole (ids ++ xs) (fold_left (push whole) ids s).
Proof.
  revert xs s. induction ids as [|x ids IH]; intros xs s I P; [exact I|].
  cbn [app fold_left] in *.
  assert (U : inside s x < uses whole x).
  { rewrite (proj1 (proj1 I x)), (uses_perm _ _ P x), uses_here.
    unfold uses. rewrite !count_occ_app. lia. }
  eapply reorder; [apply Permutation_sym, Permutation_middle|].
  apply IH; [now apply push_invariant|].
  eapply Permutation_trans; [exact P|apply Permutation_middle].
Qed.

Theorem pop_many whole ids xs s : invariant whole (ids ++ xs) s ->
    invariant whole xs (fold_right (pop whole) s ids).
Proof.
  revert xs. induction ids as [|x ids IH]; intros xs I; [exact I|].
  cbn [app fold_right] in *. apply pop_invariant, IH.
  eapply reorder; [apply Permutation_middle|exact I].
Qed.

Definition positions reads := ViewExtension.vars (rule reads []).
Definition all_uses q := ViewExtension.vars q ++ head q.

Theorem selected_split q selected rest : Permutation (body q) (selected ++ rest) ->
    Permutation (all_uses q) (positions selected ++ positions rest ++ head q).
Proof.
  intro P. unfold all_uses, positions, ViewExtension.vars. cbn [body].
  rewrite app_assoc. apply Permutation_app_tail. rewrite <- flat_map_app.
  induction P; cbn [flat_map].
  - constructor.
  - now apply Permutation_app_head.
  - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - eapply Permutation_trans; eauto.
Qed.

Theorem selected_outside q selected rest x : Permutation (body q) (selected ++ rest) ->
    (uses (positions selected) x < uses (all_uses q) x <->
      In x (positions rest) \/ In x (head q)).
Proof.
  intro P. rewrite (outside_count _ _ _ _ (selected_split _ _ _ P)). apply in_app_iff.
Qed.

Theorem selected_live q selected rest : Permutation (body q) (selected ++ rest) ->
    let s := fold_left (push (all_uses q)) (positions selected) empty in
    (negb (live s =? 0) = true <->
      exists x, In x (positions selected) /\ (In x (positions rest) \/ In x (head q))).
Proof.
  intro P. pose proof (selected_split _ _ _ P) as S.
  pose proof (push_many _ (positions selected) (positions rest ++ head q) [] _ (initial _) S) as I.
  rewrite app_nil_r in I. cbv zeta. rewrite (nonempty_live _ _ _ _ S I).
  setoid_rewrite in_app_iff. reflexivity.
Qed.

Print Assumptions outside_count.
Print Assumptions boundary_spec.
Print Assumptions initial.
Print Assumptions push_invariant.
Print Assumptions pop_invariant.
Print Assumptions nonempty_live.
Print Assumptions push_many.
Print Assumptions pop_many.
Print Assumptions selected_split.
Print Assumptions selected_outside.
Print Assumptions selected_live.
