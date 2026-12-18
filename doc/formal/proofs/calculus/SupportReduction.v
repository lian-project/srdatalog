From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import FiniteClosure Positive.
From Calculus Require AtomOrder.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Definition complement {A} (p : Facts A) : Facts A := fun x => negb (p x).

(* One group per required semijoin. Losing ANY group deletes the row;
   losing a group requires losing ALL its alternatives. No groups is
   different from one empty group. *)
Section Reduction.
  Context {A : Type} (groups : A -> list (list A)).
  Definition seed : Facts A := fun x =>
    existsb (fun g => match g with [] => true | _ => false end) (groups x).
  Definition rules (x : A) : list (@Witness A) :=
    flat_map (fun g => match g with [] => [] | y :: ys => [(y,ys)] end) (groups x).
  Definition supported (keep : Facts A) : Facts A := fun x =>
    forallb (existsb keep) (groups x).
  Definition stable keep := sub keep (supported keep).

  Lemma dual lost keep (E : equiv lost (complement keep)) x :
      union seed (derive rules lost) x = negb (supported keep x).
  Proof.
    assert (all : forall g, forallb lost g = negb (existsb keep g)).
    { induction g as [|y ys IH]; [reflexivity|]. cbn. rewrite E, IH, negb_orb. reflexivity. }
    unfold union, seed, derive, rules, supported.
    induction (groups x) as [|[|y ys] gs IH]; [reflexivity|reflexivity|].
    cbn [flat_map app existsb forallb reads fst snd].
    rewrite E, all, negb_andb, negb_orb. unfold complement.
    rewrite <- IH, !orb_assoc, orb_false_l. now rewrite (orb_comm _ (_ && _)).
  Qed.

  Lemma closed_stable lost keep (E : equiv lost (complement keep)) :
      closed seed (derive rules) lost <-> stable keep.
  Proof.
    split.
    - intros [S D] x K. specialize (S x). specialize (D x).
      pose proof (dual lost keep E x) as H. rewrite E in S,D. unfold complement in S,D.
      rewrite K in S,D. unfold union in H.
      destruct (seed x), (derive rules lost x), (supported keep x); intuition discriminate.
    - intro T. split; intros x X; rewrite E; unfold complement; specialize (T x);
        pose proof (dual lost keep E x) as H; unfold union in H; rewrite X in H;
        rewrite ?orb_true_r in H; destruct (keep x), (supported keep x); intuition discriminate.
  Qed.

  Theorem greatest lost : least seed (derive rules) lost ->
      stable (complement lost) /\ forall keep, stable keep -> sub keep (complement lost).
  Proof.
    intros [C L]. split.
    - apply (proj1 (closed_stable lost (complement lost) (fun x => eq_sym (negb_involutive (lost x))))).
      exact C.
    - intros keep T x X. specialize (L (complement keep)
        (proj2 (closed_stable _ keep (fun _ => eq_refl)) T) x).
      unfold complement in *. rewrite X in L. destruct (lost x); intuition discriminate.
  Qed.

  Corollary delta_stopped n s :
      invariant seed (derive rules) n s -> equiv (snd (advance (delta rules) s)) empty ->
      let keep := complement (fst (advance (delta rules) s)) in
      stable keep /\ forall p, stable p -> sub p keep.
  Proof.
    intros I Q. apply greatest. exact (quiescent seed (derive rules) (positive rules)
      (delta rules) (cover_delta rules) n s I Q).
  Qed.
End Reduction.

(* Occurrence tags keep even two uses of the same relation independent.
   Only input rows have obligations. Each other occurrence supplies one
   group, matching on all shared variables (empty key included). *)
Module A := AtomOrder.
Definition Row := (nat * list nat)%type.
Definition row_eq (r s : Row) : {r = s} + {r <> s}.
Proof. decide equality; [apply list_eq_dec|]; apply Nat.eq_dec. Defined.

Section Join.
  Context (q : A.query) (db : nat -> list (list nat)).
  Local Notation keys := (seq 0 (length q)).
  Definition input := flat_map (fun i => map (pair i) (db i)) keys.
  Definition cells (r : Row) := combine (A.vars q (fst r)) (snd r).
  Definition compatible (r s : Row) := forallb (fun a => forallb (fun b =>
    negb (Nat.eqb (fst a) (fst b)) || Nat.eqb (snd a) (snd b)) (cells s)) (cells r).
  Definition semijoins (r : Row) :=
    if in_dec row_eq r input then
      map (fun j => filter (compatible r) (map (pair j) (db j)))
          (filter (fun j => negb (Nat.eqb (fst r) j)) keys)
    else [].
  Definition reduced (lost : Facts Row) i := filter (fun t => complement lost (i,t)) (db i).

  (* Row has infinite type, but no deletion can escape the occurrence-tagged input. *)
  Definition losses := close input (derive (rules semijoins)) (seed semijoins).
  Theorem losses_least : least (seed semijoins) (derive (rules semijoins)) losses.
  Proof.
    apply finite_least; [apply positive|].
    induction n as [|n IH]; [intros x H; discriminate|].
    intros x H. destruct (in_dec row_eq x input) as [I|N]; [exact I|].
    assert (E : semijoins x = []).
    { unfold semijoins. now destruct (in_dec row_eq x input). }
    cbn [reference G union] in H. unfold G, union, seed, derive, rules in H.
    rewrite E in H. apply IH. now rewrite orb_false_r in H.
  Qed.

  Variable env : nat -> nat.
  Definition pick i := (i, A.tuple q env i).
  Lemma value i x v : In (x,v) (cells (pick i)) -> v = env x.
  Proof.
    unfold cells, pick, A.tuple. cbn [fst snd].
    induction (A.vars q i) as [|y ys IH]; [contradiction|].
    intros [E|H]; [now injection E as <- <-|exact (IH H)].
  Qed.
  Lemma matches i j : compatible (pick i) (pick j) = true.
  Proof.
    apply forallb_forall. intros [x u] X. apply forallb_forall. intros [y v] Y.
    cbn [fst snd]. rewrite (value i x u X), (value j y v Y).
    destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; subst; apply Nat.eqb_refl|reflexivity].
  Qed.

  Definition chosen : Facts Row := fun r => if in_dec row_eq r (map pick keys) then true else false.
  Lemma chosen_iff r : chosen r = true <-> In r (map pick keys).
  Proof. unfold chosen. destruct (in_dec _ _ _); intuition discriminate. Qed.

  Lemma witness_stable : Forall (A.holds q db env) keys -> stable semijoins chosen.
  Proof.
    intros W r R. apply chosen_iff, in_map_iff in R as [i [<- I]].
    unfold supported, semijoins. destruct (in_dec _ _ _); [|reflexivity].
    apply forallb_forall. intros g G. apply in_map_iff in G as [j [<- J]].
    apply filter_In in J as [J _]. apply existsb_exists. exists (pick j). split.
    - apply filter_In. split; [|apply matches]. unfold pick.
      apply in_map. exact (proj1 (Forall_forall _ _) W j J).
    - now apply chosen_iff, in_map.
  Qed.

  Theorem preserves_witnesses lost : least (seed semijoins) (derive (rules semijoins)) lost ->
      (Forall (A.holds q db env) keys <-> Forall (A.holds q (reduced lost) env) keys).
  Proof.
    intros L. split; intro W; apply Forall_forall; intros i I.
    - apply filter_In. split; [exact (proj1 (Forall_forall _ _) W i I)|].
      apply (proj2 (greatest semijoins lost L) chosen (witness_stable W) (pick i)).
      now apply chosen_iff, in_map.
    - pose proof (proj1 (Forall_forall _ _) W i I) as H. now apply filter_In in H.
  Qed.
End Join.

Module Triangle.
  (* x = y, y = z, z <> x over two values. *)
  Definition q : A.query := [[0;1]; [1;2]; [2;0]].
  Definition db i := if Nat.eqb i 2 then [[0;1]; [1;0]] else [[0;0]; [1;1]].
  Local Notation groups := (semijoins q db).

  Example no_deletions : least (seed groups) (derive (rules groups)) empty.
  Proof.
    split; [split|intros p _ x H; discriminate].
    - assert (H : forallb (complement (seed groups)) (input q db) = true) by reflexivity.
      intros x X. destruct (in_dec row_eq x (input q db)) as [I|N].
      + specialize (proj1 (forallb_forall _ _) H x I) as K.
        unfold complement in K. rewrite X in K. discriminate.
      + unfold seed, semijoins in X. destruct (in_dec _ _ _); [contradiction|discriminate].
    - intros x H. now rewrite (no_ground (rules groups)) in H.
  Qed.

  Example no_witness env : ~ Forall (A.holds q db env) (seq 0 (length q)).
  Proof.
    intro W. rewrite Forall_forall in W.
    pose proof (W 0 (or_introl eq_refl)) as X.
    pose proof (W 1 (or_intror (or_introl eq_refl))) as Y.
    pose proof (W 2 (or_intror (or_intror (or_introl eq_refl)))) as Z.
    cbn in X,Y,Z. intuition congruence.
  Qed.
End Triangle.

Print Assumptions greatest.
Print Assumptions delta_stopped.
Print Assumptions losses_least.
Print Assumptions preserves_witnesses.
Print Assumptions Triangle.no_deletions.
Print Assumptions Triangle.no_witness.
