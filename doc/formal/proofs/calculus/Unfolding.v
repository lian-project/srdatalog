From Stdlib Require Import List Bool.
From Calculus Require Import FiniteClosure Elimination.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Ground a positive component after deciding frozen literals. A list of
   clauses denotes disjunction; a clause is a conjunction. [] as a clause
   is a seed, while [] as an equation is false. Each occurrence independently
   chooses one definition, including repeated calls to the same fact. *)
Definition holds {T} (p : Facts T) (rules : list (list T)) :=
  existsb (forallb p) rules.

Lemma holds_mono {T} (p q : Facts T) rules : sub p q ->
    holds p rules = true -> holds q rules = true.
Proof.
  intros U. unfold holds. rewrite !existsb_exists. intros [c [I H]].
  exists c. split; [exact I|]. rewrite forallb_forall in *.
  intros x J. apply U, H, J.
Qed.

Definition product {T : Type} (a b : list (list T)) :=
  flat_map (fun l => map (app l) b) a.

Lemma holds_product {T} (p : Facts T) a b :
    holds p (product a b) = (holds p a && holds p b).
Proof.
  apply Bool.eq_true_iff_eq. unfold holds, product.
  rewrite andb_true_iff, !existsb_exists. split.
  - intros [c [I H]]. apply in_flat_map in I as [l [L R]].
    apply in_map_iff in R as [r [<- R]]. rewrite forallb_app, andb_true_iff in H.
    split; [exists l|exists r]; tauto.
  - intros [[l [L P]] [r [R Q]]]. exists (l ++ r). split.
    + apply in_flat_map. exists l. split; [exact L|now apply in_map].
    + now rewrite forallb_app, P, Q.
Qed.

Section Unfold.
  Context {X Y : Type}.
  Variable definitions : Y -> list (list X).
  Variable consumers : X -> list (list (X + Y)).
  Definition read (p : Facts X) (q : Facts Y) : Facts (X + Y) :=
    fun a => match a with inl x => p x | inr y => q y end.
  Definition auxiliary (p : Facts X) : Facts Y := fun y => holds p (definitions y).
  Definition body p q : Facts X := fun x => holds (read p q) (consumers x).
  Definition choices (a : X + Y) :=
    match a with inl x => [[x]] | inr y => definitions y end.
  Definition expand (c : list (X + Y)) :=
    fold_right (fun a rest => product (choices a) rest) [[]] c.
  Definition unfolded x := flat_map expand (consumers x).
  Definition result (p : Facts X) : Facts X := fun x => holds p (unfolded x).

  Lemma clause p c : holds p (expand c) = forallb (read p (auxiliary p)) c.
  Proof.
    induction c as [|a c IH]; [reflexivity|].
    change (holds p (product (choices a) (expand c)) =
            (read p (auxiliary p) a && forallb (read p (auxiliary p)) c)).
    rewrite holds_product, IH. destruct a as [x|y]; [|reflexivity].
    unfold choices, holds. cbn. now destruct (p x).
  Qed.

  Theorem substitute p : equiv (result p) (body p (auxiliary p)).
  Proof.
    intro x. unfold result, unfolded, body. induction (consumers x) as [|c cs IH].
    - reflexivity.
    - cbn [flat_map]. unfold holds in *. rewrite existsb_app, IH.
      cbn [existsb]. now rewrite <- (clause p c).
  Qed.

  (* Constants and seed clauses are already included in the equations. *)
  Theorem unfolding_iff p q : simultaneous_least empty empty auxiliary body p q <->
      least empty result p /\ equiv q (auxiliary p).
  Proof.
    assert (MA : forall u v, sub u v -> sub (auxiliary u) (auxiliary v)).
    { intros u v U y. apply holds_mono, U. }
    assert (MB : forall u v a b, sub u v -> sub a b -> sub (body u a) (body v b)).
    { intros u v a b U V x. apply holds_mono. intros [i|j]; [apply U|apply V]. }
    rewrite (elimination_iff empty empty auxiliary body MA MB).
    assert (C : forall s, closed empty (reduced empty auxiliary body) s <-> closed empty result s).
    { intro s. assert (E : equiv (result s) (reduced empty auxiliary body s)).
      { exact (substitute s). }
      split; intros [S H]; split; try exact S; intros x T; apply H;
        [now rewrite <- (E x)|now rewrite (E x)]. }
    unfold least. now setoid_rewrite C.
  Qed.
End Unfold.

Print Assumptions holds_mono.
Print Assumptions holds_product.
Print Assumptions clause.
Print Assumptions substitute.
Print Assumptions unfolding_iff.
