From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import Materialization.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Section Projection.
  Context {A B : Type} (test : A -> bool) (key : A -> B).

  Definition selected_injective := forall x y,
    test x = true -> test y = true -> key x = key y -> x = y.

  (* Existential image need not be decidable for arbitrary fibers. Supply
     its characteristic function, not a choice of preimage. *)
  Definition projection_spec (image : Facts A -> Facts B) := forall p k,
    image p k = true <-> exists x, p x = true /\ test x = true /\ key x = k.

  Lemma projected_distinct (I : selected_injective) xs :
      NoDup xs -> NoDup (map key (filter test xs)).
  Proof.
    intro N. induction N as [|x xs H N IH]; cbn; [constructor|].
    destruct (test x) eqn:T; [|exact IH]. cbn. constructor; [|exact IH].
    intro K. apply in_map_iff in K as [y [E Y]]. apply filter_In in Y as [Y U].
    apply H. now rewrite (I x y T U (eq_sym E)).
  Qed.

  Context (image : Facts A -> Facts B) (spec : projection_spec image).

  Lemma projected_members xs p : batch xs p -> forall k,
      In k (map key (filter test xs)) <-> image p k = true.
  Proof.
    intros [_ M] k. rewrite in_map_iff, (spec p k). split.
    - intros [x [E H]]. rewrite filter_In, M in H. now exists x; tauto.
    - intros [x [H [T E]]]. exists x. now rewrite filter_In, M.
  Qed.

  (* Collisions do not matter for set union, even across overlapping inputs. *)
  Theorem projection_union p d : equiv (image (union p d)) (union (image p) (image d)).
  Proof.
    intro k. apply Bool.eq_true_iff_eq. unfold projection_spec in spec.
    unfold union. rewrite orb_true_iff, !spec.
    split.
    - intros [x [H T]]. apply orb_true_iff in H as [H|H]; [left|right]; now exists x.
    - intros [[x [H T]]|[x [H T]]]; exists x; rewrite orb_true_iff; tauto.
  Qed.

  Theorem projected_apart_iff p d : apart (image p) (image d) <->
      forall x y, p x = true -> test x = true -> d y = true -> test y = true -> key x <> key y.
  Proof.
    split.
    - intros D x y P T F U E.
      assert (X : image p (key y) = true) by (apply (spec p _); now exists x).
      assert (Y : image d (key y) = true) by (apply (spec d _); now exists y).
      rewrite (D _ Y) in X. discriminate.
    - intros H k Y. destruct (image p k) eqn:X; [|reflexivity].
      apply (spec p k) in X as [x [P [T E]]]. apply (spec d k) in Y as [y [F [U G]]].
      exact (False_rect _ (H x y P T F U (eq_trans E (eq_sym G)))).
  Qed.

  Lemma projection_fresh (I : selected_injective) p d :
      apart p d -> apart (image p) (image d).
  Proof.
    intro D. apply projected_apart_iff. intros x y P T F U E.
    rewrite (I x y T U E), (D y F) in P. discriminate.
  Qed.

  (* Only necessity uses decidable row equality, to separate two singletons. *)
  Theorem projection_fresh_iff (dec : forall x y : A, {x = y} + {x <> y}) :
      (forall p d, apart p d -> apart (image p) (image d)) <-> selected_injective.
  Proof.
    split; [|exact projection_fresh]. intros H x y T U E.
    destruct (dec x y) as [L|N]; [exact L|].
    pose (one := fun a z => if dec a z then true else false).
    assert (D : apart (one x) (one y)).
    { unfold one. intros z. destruct (dec y z), (dec x z); congruence. }
    assert (R : forall z, one z z = true) by (intro z; unfold one; destruct (dec z z); congruence).
    exfalso. exact (proj1 (projected_apart_iff _ _) (H _ _ D) x y (R x) T (R y) U E).
  Qed.

  Definition projection (I : selected_injective) : View A B.
  Proof.
    refine {| view := image; project := fun xs => map key (filter test xs) |}.
    - intros xs p H. split; [exact (projected_distinct I xs (proj1 H))|exact (projected_members xs p H)].
    - exact (projection_fresh I).
    - intros p d _. exact (projection_union p d).
  Defined.
End Projection.

(* A constant slot can be restored from the pattern alone. *)
Definition constantSlot {K : Type} (c : nat) : View (K * nat) K.
Proof.
  refine (projection (fun x => Nat.eqb (snd x) c) fst (fun p k => p (k,c)) _ _).
  - intros p k. split; [intro H; exists (k,c); cbn; now rewrite Nat.eqb_refl|].
    intros [[x n] [P [T E]]]. cbn in T, E. apply Nat.eqb_eq in T. now subst.
  - intros [x n] [y m] T U E. cbn in T, U, E. apply Nat.eqb_eq in T, U. now subst.
Defined.

(* Dropping an unrestricted bit merges two fresh rows at the same key. *)
Definition dropBit (p : Facts (nat * bool)) : Facts nat := fun k => p (k,false) || p (k,true).

Lemma dropBit_spec : projection_spec (fun _ => true) fst dropBit.
Proof.
  intros p k. unfold dropBit. rewrite orb_true_iff. split.
  - intros [H|H]; [now exists (k,false)|now exists (k,true)].
  - intros [[x b] [H [_ E]]]. cbn in E. subst x. destruct b; auto.
Qed.

Example dropBit_collision :
    let p := fun x : nat * bool => negb (snd x) in
    let d := @snd nat bool in
    apart p d /\ ~ apart (dropBit p) (dropBit d) /\
    ~ NoDup (map fst [(0,false); (0,true)]).
Proof.
  cbn zeta. split; [intros [k []]; cbn; congruence|]. split.
  - intro D. discriminate (D 0 eq_refl).
  - cbn. rewrite NoDup_cons_iff. intros [N _]. apply N. now left.
Qed.

Print Assumptions projected_members.
Print Assumptions projection_union.
Print Assumptions projected_apart_iff.
Print Assumptions projection_fresh_iff.
Print Assumptions projection.
Print Assumptions constantSlot.
Print Assumptions dropBit_spec.
Print Assumptions dropBit_collision.
