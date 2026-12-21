From Stdlib Require Import List PeanoNat Bool Sorting.Permutation Sorting.Sorted.
Import ListNotations.
Unset Implicit Arguments.

(* Keys enumerate nonempty sets of source columns, not a required order. *)
Definition leads (layout key : list nat) : Prop :=
  key <> [] /\ NoDup key /\ Permutation key (firstn (length key) layout).

Section Replay.
  Context {Implementation : Type}.
  (* For one rule, index only positive (non-guard) occurrences. *)
  Variable analyze : Implementation -> nat -> list nat -> Prop.
  Variable recorded : nat -> list nat -> Prop.
  Variable bound : nat -> list nat.

  (* Fork checks the actual final implementation. Storage may retain extra
     demands and the recorded enumeration of a key may differ. *)
  Theorem final_lookups_covered (final : Implementation)
      (checked : forall i key, analyze final i key ->
        exists saved, recorded i saved /\ Permutation key saved)
      (realized : forall i saved, recorded i saved -> leads (bound i) saved) :
    forall i key, analyze final i key -> leads (bound i) key.
  Proof.
    intros i key required.
    destruct (checked i key required) as [saved [known same]].
    destruct (realized i saved known) as [nonempty [distinct prefix]].
    split.
    - intro empty. subst key. apply nonempty. now apply Permutation_nil.
    - split.
      + eapply Permutation_NoDup; [apply Permutation_sym; exact same | exact distinct].
      + rewrite (Permutation_length same). exact (Permutation_trans same prefix).
  Qed.
End Replay.

Lemma shorter_key_included (layout a b : list nat) :
  leads layout a -> leads layout b -> length a <= length b -> incl a b.
Proof.
  intros [_ [_ pa]] [_ [_ pb]] shorter x member.
  apply (Permutation_in x (Permutation_sym pb)).
  pose proof (Permutation_in x pa member) as found.
  assert (firstn (length a) (firstn (length b) layout) = firstn (length a) layout)
    as cut by now rewrite firstn_firstn, Nat.min_l.
  rewrite <- cut in found.
  rewrite <- (firstn_skipn (length a) (firstn (length b) layout)).
  apply in_or_app. now left.
Qed.

(* Necessity holds even without assuming that the layout is a permutation. *)
Theorem leading_keys_nested (layout a b : list nat) :
  leads layout a -> leads layout b -> incl a b \/ incl b a.
Proof.
  intros pa pb. destruct (Nat.le_ge_cases (length a) (length b)).
  - left. now apply (shorter_key_included layout).
  - right. now apply (shorter_key_included layout).
Qed.

Corollary incomparable_keys_impossible (columns a b : list nat) :
  ~ incl a b -> ~ incl b a ->
  ~ exists layout, Permutation columns layout /\ leads layout a /\ leads layout b.
Proof.
  intros ab ba [layout [_ [pa pb]]].
  destruct (leading_keys_nested layout a b pa pb); contradiction.
Qed.

(* Both a bound probe and a factored scan choose a set of leading columns.
   Only the probe uses its cardinality as the physical lookup length. *)
Definition member (key : list nat) (i : nat) := existsb (Nat.eqb i) key.
Lemma member_spec key i : member key i = true <-> In i key.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros [j [M E]]. now apply Nat.eqb_eq in E as ->.
  - intro M. exists i. split; [exact M|apply Nat.eqb_refl].
Qed.

Definition rest key := filter (fun i => negb (member key i)).
Definition split_columns key cols := filter (member key) cols ++ rest key cols.

Theorem split_permutation key cols : Permutation cols (split_columns key cols).
Proof.
  unfold split_columns, rest. induction cols as [|x xs IH]; cbn; [constructor|].
  destruct (member key x); cbn; [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem direct_scan key cols : split_columns key cols = cols <->
    exists front back, cols = front ++ back /\
      Forall (fun i => In i key) front /\ Forall (fun i => ~ In i key) back.
Proof.
  unfold split_columns, rest. split.
  - intro E. eexists _, _. split; [symmetry; exact E|].
    split; rewrite Forall_forall; intros i H; apply filter_In in H as [_ M].
    + now apply member_spec.
    + rewrite <- member_spec. now apply negb_true_iff in M; rewrite M.
  - intros [front [back [-> [F B]]]].
    assert (E : filter (member key) back = [] /\
                filter (fun i => negb (member key i)) back = back).
    { induction B as [|x xs H _ [P Q]]; cbn; [auto|].
      assert (M : member key x = false) by (apply not_true_is_false; now rewrite member_spec).
      now rewrite M, P, Q. }
    clear B. induction F as [|x xs H _ IH]; cbn.
    + now rewrite (proj1 E), (proj2 E).
    + apply member_spec in H. rewrite H. cbn. now rewrite IH.
Qed.

(* Refine only the still-unassigned columns; never permute an earlier band.
   Rust reads the residual from the original order minus the previous key. *)
Fixpoint refine (keys : list (list nat)) (cols : list nat) : list nat :=
  match keys with
  | [] => cols
  | key :: more => filter (member key) cols ++ refine more (rest key cols)
  end.

Lemma rest_nested a b cols : incl a b -> rest b (rest a cols) = rest b cols.
Proof.
  intro I. unfold rest. induction cols as [|x xs IH]; cbn; [reflexivity|].
  destruct (member a x) eqn:A; cbn.
  - assert (B : member b x = true) by (apply member_spec, I; now apply member_spec).
    now rewrite B.
  - now rewrite IH.
Qed.

Fixpoint refine_from (frozen : list nat) (keys : list (list nat)) (cols : list nat) :=
  match keys with
  | [] => rest frozen cols
  | k :: more => filter (member k) (rest frozen cols) ++ refine_from k more cols
  end.

Theorem frozen_prefix keys cols :
    Sorted (@incl nat) keys -> refine_from [] keys cols = refine keys cols.
Proof.
  intro S.
  assert (E : forall frozen, HdRel (@incl nat) frozen keys ->
    refine_from frozen keys cols = refine keys (rest frozen cols)).
  { induction S as [|k ks S IH Next]; intros frozen H; cbn; [reflexivity|].
    inversion H; subst. rewrite (IH k Next), rest_nested by assumption. reflexivity. }
  assert (N : HdRel (@incl nat) [] keys) by (destruct keys; constructor; apply incl_nil_l).
  rewrite (E [] N). f_equal. clear. induction cols; cbn; congruence.
Qed.

Theorem refine_permutation keys cols : Permutation cols (refine keys cols).
Proof.
  revert cols. induction keys as [|k ks IH]; intro cols; cbn; [reflexivity|].
  eapply Permutation_trans; [apply (split_permutation k)|].
  unfold split_columns. apply Permutation_app_head, IH.
Qed.

Lemma filter_permutation (p : nat -> bool) xs ys :
    Permutation xs ys -> Permutation (filter p xs) (filter p ys).
Proof.
  intro P. induction P; cbn.
  - constructor.
  - destruct (p x); auto.
  - destruct (p x), (p y); auto using perm_swap.
  - now transitivity (filter p l').
Qed.

Lemma refine_prefix keys cols key :
    StronglySorted (@incl nat) keys -> In key keys ->
    exists prefix suffix, refine keys cols = prefix ++ suffix /\
      Permutation (filter (member key) cols) prefix.
Proof.
  intros S. revert cols. induction S as [|k ks S IH Larger]; intros cols M; [contradiction|].
  cbn. destruct M as [<-|M].
  - eexists _, _. split; reflexivity.
  - destruct (IH (rest k cols) M) as [p [s [E P]]].
    rewrite E, app_assoc. eexists _, _. split; [reflexivity|].
    pose proof (filter_permutation (member key) _ _ (split_permutation k cols)) as F.
    unfold split_columns in F. rewrite filter_app in F.
    assert (K : filter (member key) (filter (member k) cols) = filter (member k) cols).
    { clear -Larger M. rewrite Forall_forall in Larger. induction cols as [|x xs I]; cbn; [reflexivity|].
      destruct (member k x) eqn:X; [|exact I].
      assert (Y : member key x = true) by (apply member_spec, (Larger key M); now apply member_spec).
      cbn. now rewrite Y, I. }
    rewrite K in F. eapply Permutation_trans; [exact F|now apply Permutation_app_head].
Qed.

(* Sufficiency, complementing leading_keys_nested. Each demand is a
   nonempty subset of genuine column positions, without repetitions. *)
Theorem nested_sufficient keys cols :
    NoDup cols -> Sorted (@incl nat) keys ->
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys ->
    Permutation cols (refine keys cols) /\ Forall (leads (refine keys cols)) keys.
Proof.
  intros D S Valid. split; [apply refine_permutation|].
  apply Sorted_StronglySorted in S; [|intros a b c A B x H; apply B, A, H].
  rewrite Forall_forall in Valid |- *. intros k M. destruct (Valid k M) as [N [U I]].
  destruct (refine_prefix keys cols k S M) as [p [s [E P]]].
  assert (K : Permutation k (filter (member k) cols)).
  { apply NoDup_Permutation; [exact U|now apply NoDup_filter|].
    intro x. rewrite filter_In, member_spec. split; [intro H; split; [apply I|]; exact H|tauto]. }
  pose proof (Permutation_trans K P) as Q.
  split; [exact N|]. split; [exact U|].
  rewrite E, (Permutation_length Q), firstn_app, firstn_all, Nat.sub_diag.
  cbn. now rewrite app_nil_r.
Qed.

Print Assumptions split_permutation.
Print Assumptions direct_scan.
Print Assumptions rest_nested.
Print Assumptions frozen_prefix.
Print Assumptions refine_permutation.
Print Assumptions nested_sufficient.
Print Assumptions final_lookups_covered.
Print Assumptions leading_keys_nested.
Print Assumptions incomparable_keys_impossible.
