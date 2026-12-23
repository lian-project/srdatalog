From Stdlib Require Import List PeanoNat Bool Sorting.Permutation Sorting.Sorted.
From Calculus Require Import LookupDemand Determinacy PrefixProjection PrefixSeparation.
Import ListNotations.
Unset Implicit Arguments.

(* Fix a read and its schema. The consumer may try any permutation, not
   just the order ultimately selected. No assertion about other consumers
   (a printer, cost interpreter or the final coverage check). *)
Section Consumer.
  Variable cols : list nat.
  Hypothesis D : NoDup cols.
  Definition chain keys := Sorted (@incl nat) keys /\
    Forall (fun k => k <> [] /\ NoDup k /\ incl k cols) keys.
  Definition accepts keys layout := Forall (leads layout) keys.
  Definition agrees (f g : list nat -> Prop) :=
    forall layout, Permutation cols layout -> (f layout <-> g layout).
  Definition covers (ks ls : list (list nat)) := forall k, In k ks ->
    exists l, In l ls /\ Permutation l k.
  Definition same_cuts ks ls := covers ks ls /\ covers ls ks.
  Local Notation cuts := (proper (length cols)).

  Lemma forced ks ls : chain ks -> chain ls ->
    (forall layout, Permutation cols layout -> accepts ls layout -> accepts ks layout) <->
    covers (cuts ks) (cuts ls).
  Proof.
    intros [S V] [T W].
    destruct (proper_chain ks cols S V) as [_ [K H]].
    destruct (proper_chain ls cols T W) as [L [J _]].
    rewrite Forall_forall in K, H. split.
    - intros sub k I. destruct (K k I) as [N [U B]].
      apply (proj1 (proper_cut_forced_iff cols (cuts ls) k D L J N U B (H k I))).
      intros layout P A. apply (proj2 (proper_acceptance ls cols layout D P W)) in A.
      pose proof (proj1 (proper_acceptance ks cols layout D P V) (sub layout P A)) as F.
      now rewrite Forall_forall in F; apply F.
    - intros C layout P A. apply (proj2 (proper_acceptance ks cols layout D P V)).
      apply Forall_forall. intros k I. destruct (K k I) as [N [U B]].
      apply (proj2 (proper_cut_forced_iff cols (cuts ls) k D L J N U B (H k I)) (C k I) layout P).
      now apply (proj1 (proper_acceptance ls cols layout D P W)).
  Qed.

  Theorem exact_interface ks ls : chain ks -> chain ls ->
    (agrees (accepts ks) (accepts ls) <-> same_cuts (cuts ks) (cuts ls)).
  Proof.
    intros K L. unfold agrees, same_cuts. rewrite <- (forced ks ls K L), <- (forced ls ks L K).
    split.
    - intro E. split; intros l P; [exact (proj2 (E l P))|exact (proj1 (E l P))].
    - intros [A B] l P. split; [apply B|apply A]; exact P.
  Qed.

  (* Equivalence of information requirements for ANY proposed view.
     The relation on cuts ignores ordering within a key and duplication. *)
  Theorem demand {V : Type} (view : list (list nat) -> V) same :
    determines chain view same accepts agrees <-> determines chain view same cuts same_cuts.
  Proof.
    split; intros Q ks ls K L E; apply (exact_interface ks ls K L); now apply Q.
  Qed.
End Consumer.

(* Rust checks membership in a sorted key by binary search. Just checking
   every leading column is sufficient because both lists are duplicate-free. *)
Definition check_key layout k :=
  (length k <=? length layout) && forallb (member k) (firstn (length k) layout).
Definition check_layout layout := forallb (check_key layout).

Theorem check_key_spec layout k : NoDup layout -> k <> [] -> NoDup k ->
  (check_key layout k = true <-> leads layout k).
Proof.
  intros D N U. unfold check_key, leads. rewrite andb_true_iff, Nat.leb_le, forallb_forall.
  split.
  - intros [L M]. split; [exact N|]. split; [exact U|].
    assert (I : incl (firstn (length k) layout) k) by (intros x X; apply member_spec; now apply M).
    assert (F : NoDup (firstn (length k) layout)).
    { clear -D. generalize (length k). induction D as [|x xs X D IH]; intros [|n]; cbn; try constructor.
      - intro H. apply X. rewrite <- (firstn_skipn n xs). now apply in_or_app; left.
      - apply IH. }
    assert (J : incl k (firstn (length k) layout)).
    { apply (NoDup_length_incl F); [rewrite length_firstn, Nat.min_l by exact L; reflexivity|exact I]. }
    apply NoDup_Permutation; [exact U|exact F|]. intro x. split; [apply J|apply I].
  - intros [_ [_ P]]. split.
    + pose proof (Permutation_length P) as E. rewrite length_firstn in E.
      rewrite E at 1. apply Nat.le_min_r.
    + intros x X. apply member_spec. exact (Permutation_in x (Permutation_sym P) X).
Qed.

Theorem check_layout_spec layout keys : NoDup layout ->
    Forall (fun k => k <> [] /\ NoDup k) keys ->
    (check_layout layout keys = true <-> accepts keys layout).
Proof.
  intros D V. unfold check_layout, accepts. rewrite forallb_forall, Forall_forall.
  rewrite Forall_forall in V. split; intros H k I; destruct (V k I) as [N U];
    apply (check_key_spec layout k D N U); now apply H.
Qed.

Print Assumptions exact_interface.
Print Assumptions demand.
Print Assumptions check_key_spec.
Print Assumptions check_layout_spec.
