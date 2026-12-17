(* Branch and bound with a fixed physical cost function. The candidate
   type can distinguish two implementations of the same logical order. *)
From Stdlib Require Import List PeanoNat Lia Bool.
From Calculus Require VariableOrder.
Import ListNotations.
Unset Implicit Arguments.

Section Search.
  Context {A : Type} (price : A -> nat) (tie : A -> A -> bool).
  Definition choose (held : option A) (x : A) := match held with
    | None => Some x
    | Some y => if (price x <? price y) || ((price x =? price y) && tie x y)
                then Some x else held end.
  Definition scan (held : option A) xs := fold_left choose xs held.
  Definition branch := (option nat * list A)%type.
  Definition valid (b : branch) := match fst b with
    | None => True
    | Some low => forall x, In x (snd b) -> low <= price x end.
  Definition visit (held : option A) (b : branch) := match held, fst b with
    | Some y, Some low => if price y <? low then held else scan held (snd b)
    | _, _ => scan held (snd b) end.
  Lemma skip y low xs : price y < low -> (forall x, In x xs -> low <= price x) ->
      scan (Some y) xs = Some y.
  Proof.
    intro H. induction xs as [|x rest IH]; intro L; [reflexivity|].
    assert (P := L x (or_introl eq_refl)). unfold scan. cbn [fold_left choose].
    assert (N : (price x <? price y) = false) by (apply Nat.ltb_ge; lia).
    assert (E : (price x =? price y) = false) by (apply Nat.eqb_neq; lia).
    rewrite N, E. apply IH. intros; apply L; now right.
  Qed.
  Lemma visit_scan held b : valid b -> visit held b = scan held (snd b).
  Proof.
    destruct b as [[low|] xs], held as [y|]; try reflexivity.
    cbn [valid visit fst snd]. intro V. destruct (price y <? low) eqn:E; [|reflexivity].
    apply Nat.ltb_lt in E. symmetry. exact (skip y low xs E V).
  Qed.
  (* Replacing any prefix subtree by its bound preserves the actual
     winner, including tie breaking, not just the minimum number. *)
  Theorem equivalent bs held : Forall valid bs ->
      fold_left visit bs held = scan held (flat_map (@snd _ _) bs).
  Proof.
    intro V. revert held. induction V as [|b bs B T IH]; intro held; [reflexivity|].
    cbn [fold_left flat_map]. rewrite (visit_scan held b B), IH. unfold scan. now rewrite fold_left_app.
  Qed.
  Lemma choose_spec held x : exists z, choose held x = Some z /\
      (z = x \/ held = Some z) /\ price z <= price x /\
      (forall y, held = Some y -> price z <= price y).
  Proof.
    destruct held as [y|]; cbn [choose].
    - destruct (price x <? price y) eqn:L; [apply Nat.ltb_lt in L|apply Nat.ltb_ge in L].
      + exists x. repeat split; auto; try lia. intros t E. injection E as <-. lia.
      + destruct (price x =? price y) eqn:E; cbn [andb orb].
        * apply Nat.eqb_eq in E. destruct (tie x y); [exists x|exists y];
            repeat split; auto; try lia; intros t F; injection F as <-; lia.
        * exists y. repeat split; auto. intros t F. injection F as <-. lia.
    - exists x. repeat split; auto. discriminate.
  Qed.
  Definition wins (xs : list A) ans := match ans with
    | None => xs = []
    | Some z => In z xs /\ forall x, In x xs -> price z <= price x end.
  Lemma scan_spec xs : wins xs (scan None xs).
  Proof.
    induction xs using rev_ind; [reflexivity|].
    unfold scan in *. rewrite fold_left_app. cbn [fold_left].
    destruct (choose_spec (fold_left choose xs None) x) as [z [E [M [L R]]]].
    rewrite E. cbn [wins]. split.
    - apply in_or_app. destruct M as [->|F]; [right; now left|].
      rewrite F in IHxs. now left; apply IHxs.
    - intros a I. apply in_app_or in I as [I|[<-|[]]]; [|assumption].
      destruct (fold_left choose xs None) as [y|].
      + destruct IHxs as [_ B]. specialize (R y eq_refl). specialize (B a I). lia.
      + cbn [wins] in IHxs. rewrite IHxs in I. contradiction.
  Qed.
  Theorem minimum bs z : Forall valid bs -> fold_left visit bs None = Some z ->
      In z (flat_map (@snd _ _) bs) /\ forall x, In x (flat_map (@snd _ _) bs) -> price z <= price x.
  Proof.
    intro V. rewrite (equivalent _ _ V). intro H.
    pose proof (scan_spec (flat_map (@snd _ _) bs)) as W. now rewrite H in W.
  Qed.
End Search.

(* The serial branch bound in the fixed built-index context. *)
Theorem serial_bound {D : Type} (expand : nat -> D -> nat) ds bindings prefix weight added :
    weight * prefix <= weight * VariableOrder.cost expand bindings prefix ds + added.
Proof. pose proof (VariableOrder.lower_bound expand ds bindings prefix). nia. Qed.

Theorem serial_branch {A D : Type} (price : A -> nat) (expand : nat -> D -> nat)
    bindings prefix weight (xs : list A) :
    (forall x, In x xs -> exists ds added,
        price x = weight * VariableOrder.cost expand bindings prefix ds + added) ->
    valid price (Some (weight * prefix), xs).
Proof.
  intros H x I. destruct (H x I) as [ds [added E]]. rewrite E. apply serial_bound.
Qed.

(* A bound on ordinary work is not a bound on an alternative that shares
   work across rows. With incumbent 5, wrongly bounding 2 by 10 loses. *)
Example invalid_bound :
  visit (fun x : nat => x) (fun _ _ => false) (Some 5) (Some 10, [2]) = Some 5 /\
  visit (fun x : nat => x) (fun _ _ => false) (Some 5) (None, [2]) = Some 2.
Proof. split; reflexivity. Qed.

Print Assumptions serial_branch.
Print Assumptions invalid_bound.
Print Assumptions equivalent.
Print Assumptions minimum.
Print Assumptions serial_bound.
