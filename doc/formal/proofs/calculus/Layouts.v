From Stdlib Require Import List PeanoNat Bool.
From Calculus Require Import Materialization.
From Calculus Require Indexed.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Section Rows.
  Context {A : Type}.
  Lemma append_distinct (xs ys : list A) : NoDup xs -> NoDup ys ->
      (forall x, In x xs -> ~ In x ys) -> NoDup (xs ++ ys).
  Proof.
    intros X Y. induction X as [|x xs N D IH]; intro H; cbn; [exact Y|].
    constructor.
    - rewrite in_app_iff. intros [E|E]; [contradiction|]. exact (H x (or_introl eq_refl) E).
    - apply IH. intros y E. exact (H y (or_intror E)).
  Qed.

  Definition rows : Layout A (list A).
  Proof.
    refine {| represents := fun p xs => batch xs p;
              load := fun xs => task (fun _ => xs);
              maintain := fun xs ys => task (fun _ => xs ++ ys) |}.
    - intros xs p H. exact H.
    - intros xs ys p d [X E] [Y F] D. cbn. split.
      + apply append_distinct; [exact X|exact Y|]. intros x U V.
        apply E in U. apply F in V. rewrite (D x V) in U. discriminate.
      + intro x. unfold union. now rewrite in_app_iff, E, F, orb_true_iff.
  Defined.
End Rows.

Lemma test_keys xs p : batch xs p -> forall k, existsb (Nat.eqb k) xs = p k.
Proof.
  intros [_ E] k. apply Bool.eq_true_iff_eq. rewrite existsb_exists, <- E.
  split.
  - intros [x [H K]]. now apply Nat.eqb_eq in K as ->.
  - intro H. exists k. split; [exact H|apply Nat.eqb_refl].
Qed.

Definition linear : Reader (@rows nat) membership.
Proof.
  refine {| readIndex := fun xs k => existsb (Nat.eqb k) xs |}.
  intros p xs H k. exact (test_keys xs p H k).
Defined.

Lemma lookup_insert xs bits k :
  Indexed.lookup k (fold_right Indexed.mark bits xs) =
    (existsb (Nat.eqb k) xs || Indexed.lookup k bits).
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [fold_right existsb].
  now rewrite Indexed.lookup_mark, IH, orb_assoc.
Qed.

Definition bitmap : Layout nat (list bool).
Proof.
  refine {| represents := fun p bs => forall k, Indexed.lookup k bs = p k;
            load := fun xs => task (fun _ => Indexed.build xs);
            maintain := fun bs xs => task (fun _ => fold_right Indexed.mark bs xs) |}.
  - intros xs p B k. cbn [result]. rewrite Indexed.lookup_build. exact (test_keys xs p B k).
  - intros bs xs p d E B _ k. cbn [result]. unfold union.
    rewrite lookup_insert, E, (test_keys xs d B k). apply orb_comm.
Defined.

Definition bitTest : Reader bitmap membership.
Proof.
  refine {| readIndex := fun bs k => Indexed.lookup k bs |}.
  intros p bs H k. exact (H k).
Defined.

Print Assumptions rows.
Print Assumptions linear.
Print Assumptions bitmap.
Print Assumptions bitTest.
