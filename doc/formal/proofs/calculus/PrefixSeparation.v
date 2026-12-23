From Stdlib Require Import List PeanoNat Lia Sorting.Permutation Sorting.Sorted.
From Calculus Require Import LookupDemand.
Import ListNotations.
Unset Implicit Arguments.

(* Swapping the columns on either side of a proper cut changes precisely
   that prefix set. All shorter and longer cuts survive. *)
Local Lemma swap_at_cut (layout : list nat) (n : nat) :
    NoDup layout -> 0 < n -> n < length layout ->
    exists other, Permutation layout other /\
      ~ Permutation (firstn n layout) (firstn n other) /\
      forall m, m <> n -> Permutation (firstn m layout) (firstn m other).
Proof.
  revert layout. induction n as [|n IH]; intros layout D Pos Lt; [lia|].
  destruct layout as [|x xs]; [cbn in Lt; lia|].
  inversion D as [|? ? Fresh Tail]; subst.
  destruct n as [|n].
  - destruct xs as [|y ys]; [cbn in Lt; lia|].
    exists (y :: x :: ys). split; [apply perm_swap|]. split.
    + intro P. apply Fresh. left. apply Permutation_length_1_inv in P. now inversion P.
    + intros [|[|m]] Ne; [reflexivity|contradiction|cbn; apply perm_swap].
  - cbn in Lt. destruct (IH xs Tail ltac:(lia) ltac:(lia)) as [ys [P [Changed Same]]].
    exists (x :: ys). split; [now apply perm_skip|]. split.
    + intro Q. apply Changed. exact (Permutation_cons_inv Q).
    + intros [|m] Ne; [reflexivity|]. cbn. apply perm_skip, Same. lia.
Qed.

Theorem proper_cut_forced_iff (cols : list nat) (keys : list (list nat)) (k : list nat) :
    NoDup cols -> Sorted (@incl nat) keys ->
    Forall (fun key => key <> [] /\ NoDup key /\ incl key cols) keys ->
    k <> [] -> NoDup k -> incl k cols -> length k < length cols ->
    (forall layout, Permutation cols layout -> Forall (leads layout) keys -> leads layout k) <->
    exists key, In key keys /\ Permutation key k.
Proof.
  intros D S Valid Nonempty Unique Sub Proper. split.
  - intro Forced. destruct (nested_sufficient keys cols D S Valid) as [P Accepted].
    destruct (Forced _ P Accepted) as [_ [_ Prefix]].
    destruct (in_dec Nat.eq_dec (length k) (map (@length nat) keys)) as [Hit|Miss].
    + apply in_map_iff in Hit as [key [E M]]. exists key. split; [exact M|].
      rewrite Forall_forall in Accepted. destruct (Accepted key M) as [_ [_ Q]].
      rewrite E in Q. now transitivity (firstn (length k) (refine keys cols)).
    + exfalso. rewrite (Permutation_length P) in Proper.
      assert (Pos : 0 < length k) by (destruct k; [contradiction|cbn; lia]).
      destruct (swap_at_cut _ _ (Permutation_NoDup P D) Pos Proper)
        as [other [Swap [Changed Same]]].
      assert (Other : Forall (leads other) keys).
      { rewrite Forall_forall in Accepted |- *. intros key M.
        destruct (Accepted key M) as [N [U Q]]. split; [exact N|]. split; [exact U|].
        eapply Permutation_trans; [exact Q|]. apply Same. intro E. apply Miss.
        rewrite <- E. now apply in_map. }
      destruct (Forced other (Permutation_trans P Swap) Other) as [_ [_ Q]].
      apply Changed. now transitivity k.
  - intros [key [M Q]] layout P Accepted. rewrite Forall_forall in Accepted.
    destruct (Accepted key M) as [_ [_ Prefix]]. split; [exact Nonempty|].
    split; [exact Unique|]. rewrite (Permutation_length Q) in Prefix. now transitivity key.
Qed.

Print Assumptions proper_cut_forced_iff.
