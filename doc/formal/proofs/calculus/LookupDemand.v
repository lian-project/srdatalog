From Stdlib Require Import List PeanoNat Sorting.Permutation.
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

Print Assumptions final_lookups_covered.
Print Assumptions leading_keys_nested.
Print Assumptions incomparable_keys_impossible.
