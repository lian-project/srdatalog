From Stdlib Require Import List Arith Lia Bool.
From Calculus Require Import Pipeline ProviderV1.
Import ListNotations.

(* The cursor consumer's specification is a solved occurrence order, not
   relational semantics. Every successful instruction fits in a byte; the
   graph is arbitrary, including a pass that reverses its input. *)
Module Cursor.
Definition Order := list nat.
Definition valid (xs : Order) := Forall (fun i => i < 128) xs.
Definition code (op : nat) (xs : Order) := map (Nat.add op) xs.
Definition source : Stage Order := {| artifact := Order; realizes := eq |}.
Definition plan : Stage Order :=
  {| artifact := Order; realizes := fun s a => s = a /\ valid a |}.
Definition packet : Stage Order :=
  {| artifact := Order; realizes := fun s b => b = code 128 s /\ Forall (fun i => i < 256) b |}.
Definition implements (_ : Order) (a b : Order) := b = code 128 a.
Definition same (xs ys : Order) := if list_eq_dec Nat.eq_dec xs ys then true else false.
Definition validate (x a : Order) := same x a && forallb (fun i => i <? 128) a.
Definition check (b a : Order) := same b (code 128 a).
Definition emit (_ _ b : Order) := Some b.
Definition accept (_ : Order) := true.

Lemma same_true x y : same x y = true -> x = y.
Proof. unfold same. destruct (list_eq_dec Nat.eq_dec x y); congruence. Qed.

Section Consumer.
Variable graph : nat -> Order -> option Order.
Lemma laws : @Backend.Laws Order nat source plan packet packet
    128 accept validate graph check emit implements.
Proof.
  constructor; cbn [source plan packet realizes accept emit implements].
  - intros s x a E _ V. unfold validate in V. apply Bool.andb_true_iff in V as [H V].
    apply same_true in H. subst. split; [reflexivity|].
    rewrite forallb_forall in V. apply Forall_forall. intros i I. apply Nat.ltb_lt. now apply V.
  - intros s a b [H A] _ C. unfold check in C. apply same_true in C. subst.
    repeat split. unfold code. induction A; simpl; constructor; auto; lia.
  - intros s x a b o _ _ _ B _ E. now inversion E; subst.
Qed.

Definition run := @Backend.compose Order nat source plan packet packet
    128 accept (@Some Order) validate graph check emit.
Theorem exact_bytes x b : run x = Some b ->
    b = code 128 x /\ Forall (fun i => i < 256) b /\ map (fun i => i - 128) b = x.
Proof.
  intro R.
  pose proof (@Backend.preservation Order nat source plan packet packet
    128 accept (@Some Order) validate graph check emit implements laws x x b eq_refl R) as H.
  destruct H as [E B]. split; [exact E|]. split; [exact B|].
  rewrite E. unfold code. rewrite map_map.
  transitivity (map (fun i : nat => i) x); [apply map_ext; intro; lia | apply map_id].
Qed.
End Consumer.
End Cursor.
Print Assumptions Cursor.laws.
Print Assumptions Cursor.exact_bytes.
