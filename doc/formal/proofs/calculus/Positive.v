From Stdlib Require Import List Bool.
From Calculus Require Import Iteration.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Each possible conclusion has a finite family of witnesses. A witness is
   the nonempty list of recursive premises of one valuation, after checking
   all fixed inputs. Repeated occurrences, nonlinear rules and overlapping
   witnesses are allowed. Nullary derivations belong to seed, not here. *)
Section Positive.
  Context {A : Type}.
  Definition Witness := (A * list A)%type.
  Definition reads (w : Witness) := fst w :: snd w.
  Variable rules : A -> list Witness.
  Definition derive (p : Facts A) : Facts A :=
    fun x => existsb (fun w => forallb p (reads w)) (rules x).
  Definition delta : @Driver A := fun p d x =>
    existsb (fun w => forallb p (reads w) && existsb d (reads w)) (rules x).

  Theorem positive : monotone derive.
  Proof.
    intros p q U x. unfold derive. rewrite !existsb_exists.
    intros [w [W H]]. exists w. split; [exact W|]. apply forallb_forall.
    intros y Y. apply U. now apply (proj1 (forallb_forall _ _) H).
  Qed.

  Theorem no_ground : strict derive.
  Proof.
    intro x. unfold derive. induction (rules x) as [|w ws IH]; [reflexivity|].
    exact IH.
  Qed.

  Lemma witness_split (old now d : Facts A) (J : equiv now (union old d)) xs :
    forallb now xs = true -> forallb old xs = true \/ existsb d xs = true.
  Proof.
    induction xs as [|x xs IH]; [auto|]. cbn. rewrite andb_true_iff.
    intros [N K]. rewrite J in N. apply orb_true_iff in N.
    rewrite andb_true_iff, orb_true_iff. specialize (IH K). tauto.
  Qed.

  Theorem cover_delta : covers derive delta.
  Proof.
    intros old now d J x. unfold union, derive, delta. apply Bool.eq_true_iff_eq.
    rewrite orb_true_iff, !existsb_exists. split.
    - intros [w [W H]]. destruct (witness_split old now d J _ H) as [P|P].
      + left. now exists w.
      + right. exists w. split; [exact W|]. now apply andb_true_iff.
    - intros [[w [W H]]|[w [W H]]]; exists w; split; try assumption.
      + apply forallb_forall. intros y Y. rewrite J. unfold union.
        rewrite (proj1 (forallb_forall _ _) H y Y). reflexivity.
      + now apply andb_true_iff in H as [H _].
  Qed.
End Positive.

(* Full recomputation is a different valid driver. It is not in general
   equal to delta as a bag, or even as a set of candidates before admission. *)
Definition recompute {A} (F : Facts A -> Facts A) : @Driver A := fun p _ => F p.
Theorem cover_full {A} (F : Facts A -> Facts A) : monotone F -> covers F (recompute F).
Proof.
  intros M old now d J x. assert (U : sub old now).
  { intros y Y. rewrite J. unfold union. now rewrite Y. }
  specialize (M _ _ U x). unfold union, recompute.
  destruct (F old x), (F now x); intuition congruence.
Qed.

Print Assumptions positive.
Print Assumptions no_ground.
Print Assumptions cover_delta.
Print Assumptions cover_full.
