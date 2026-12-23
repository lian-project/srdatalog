From Stdlib Require Import List PeanoNat Sorting.Permutation Sorting.Sorted.
From Calculus Require Import LookupDemand Determinacy.
Import ListNotations.
Unset Implicit Arguments.

(* The width is that of the original schema, not the residual at a cut. *)
Definition proper (n : nat) (keys : list (list nat)) :=
  filter (fun k => length k <? n) keys.

Theorem proper_chain keys (cols : list nat) :
    Sorted (@incl nat) keys ->
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys ->
    Sorted (@incl nat) (proper (length cols) keys) /\
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) (proper (length cols) keys) /\
    Forall (fun k => length k < length cols) (proper (length cols) keys).
Proof.
  intros S V. unfold proper. split.
  - apply Sorted_StronglySorted in S; [|intros a b c A B x H; apply B, A, H].
    apply StronglySorted_Sorted. clear V. induction S as [|k ks S IH Larger]; cbn [filter].
    + constructor.
    + destruct (length k <? length cols); [constructor|exact IH]; [exact IH|].
      rewrite Forall_forall in Larger |- *. intros x H. apply Larger. now apply filter_In in H as [H _].
  - rewrite Forall_forall in V. split; rewrite Forall_forall; intros k H;
      apply filter_In in H as [M L]; [now apply V|now apply Nat.ltb_lt].
Qed.

(* A valid key too wide to keep is a permutation of every legal layout.
   This observation does not require the demands to be nested. *)
Theorem proper_acceptance keys cols layout :
    NoDup cols -> Permutation cols layout ->
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys ->
    (Forall (leads layout) keys <-> Forall (leads layout) (proper (length cols) keys)).
Proof.
  intros D P V. unfold proper. rewrite !Forall_forall in *. split.
  - intros A k H. apply A. now apply filter_In in H as [H _].
  - intros A k M. destruct (length k <? length cols) eqn:L.
    + apply A, filter_In. now split.
    + apply Nat.ltb_ge in L. destruct (V k M) as [N [U I]].
      assert (K : Permutation k cols).
      { apply NoDup_Permutation; [exact U|exact D|]. intro x. split; [apply I|].
        apply (NoDup_length_incl U L I). }
      pose proof (Permutation_trans K P) as Q. split; [exact N|]. split; [exact U|].
      now rewrite (Permutation_length Q), firstn_all.
Qed.

Lemma covering_refine key keys cols :
    incl cols key -> refine (key :: keys) cols = cols.
Proof.
  intro I.
  assert (E : filter (member key) cols = cols /\ rest key cols = []).
  { unfold rest. induction cols as [|x xs IH]; cbn; [auto|].
    assert (M : member key x = true) by (apply member_spec, I; now left).
    destruct IH as [F R]; [intros y H; apply I; now right|]. now rewrite M, F, R. }
  cbn. now rewrite (proj1 E), (proj2 E), (Permutation_nil (refine_permutation keys [])), app_nil_r.
Qed.

(* At a discarded key, the next key, if present, also covers the entire
   residual. Thus removing even a run of repeated full keys is exact. *)
Theorem proper_refine keys cols :
    Sorted (@incl nat) keys ->
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys ->
    refine keys cols = refine (proper (length cols) keys) cols.
Proof.
  intros S V. unfold proper.
  enough (E : forall xs, incl xs cols ->
      refine keys xs = refine (filter (fun k => length k <? length cols) keys) xs)
    by (apply E, incl_refl).
  induction S as [|k ks S IH Next]; intros xs J; [reflexivity|].
  apply Forall_cons_iff in V as [[_ [U I]] V]. cbn [filter].
  destruct (length k <? length cols) eqn:L.
  - cbn [refine]. f_equal. apply IH; [exact V|].
    intros x H. apply J. now apply filter_In in H as [H _].
  - apply Nat.ltb_ge in L.
    assert (K : incl xs k) by (intros x H; apply (NoDup_length_incl U L I), J, H).
    rewrite (covering_refine k ks xs K), <- (IH V xs J).
    destruct Next as [|b bs B]; [reflexivity|]. symmetry. apply covering_refine.
    intros x H. apply B, K, H.
Qed.

(* The readout uses only the retained keys. Compare acceptance pointwise
   on legal layouts, without assuming extensionality for predicates. *)
Definition observe (cols : list nat) (keys : list (list nat)) :=
  (refine keys cols, fun layout => Forall (leads layout) keys).

Definition same_observation (cols : list nat) (a b : list nat * (list nat -> Prop)) :=
  fst a = fst b /\ forall layout, Permutation cols layout -> (snd a layout <-> snd b layout).

Theorem proper_implements cols : NoDup cols ->
    implements (fun keys => Sorted (@incl nat) keys /\
      Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys)
      (proper (length cols)) eq (observe cols) (same_observation cols) (observe cols).
Proof.
  intros D keys view [S V] <-. split.
  - now apply proper_refine.
  - intros layout P. now apply proper_acceptance.
Qed.

Print Assumptions proper_chain.
Print Assumptions proper_acceptance.
Print Assumptions proper_refine.
Print Assumptions proper_implements.
