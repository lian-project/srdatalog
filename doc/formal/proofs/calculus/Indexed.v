From Stdlib Require Import List PeanoNat.
From Calculus Require Import Language.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A dense bitmap with implicit trailing zeroes. Keys are unbounded naturals;
   space depends on the maximum inserted key, not just cardinality. *)
Fixpoint mark (k : nat) (bits : list bool) : list bool :=
  match k with
  | 0 => true :: tl bits
  | S n => hd false bits :: mark n (tl bits)
  end.
Definition build (ks : list nat) := fold_right mark [] ks.
Definition lookup (k : nat) (bits : list bool) := nth k bits false.

Lemma lookup_mark k n bits :
    lookup k (mark n bits) = (Nat.eqb k n || lookup k bits)%bool.
Proof.
  assert (tail : forall i bs, lookup (S i) bs = lookup i (tl bs)).
  { intros [|i] [|b bs]; reflexivity. }
  revert k bits. induction n; intros [|k] bits.
  - reflexivity.
  - rewrite (tail k bits). reflexivity.
  - destruct bits; reflexivity.
  - rewrite (tail k bits). exact (IHn k (tl bits)).
Qed.

Theorem lookup_build k ks : lookup k (build ks) = existsb (Nat.eqb k) ks.
Proof.
  induction ks as [|n ks IH]; [now destruct k|].
  change (lookup k (mark n (build ks)) = (Nat.eqb k n || existsb (Nat.eqb k) ks)%bool).
  now rewrite lookup_mark, IH.
Qed.

Inductive Sort := block | keys | bitmap.
Definition batch := atom block.
Definition array := atom keys.
Definition bits := atom bitmap.

Section Physical.
  Context {A : Type}.
  Inductive Op : Ty Sort -> Ty Sort -> Type :=
  | keep (p : A -> bool) : Op batch batch
  | scan (key : A -> nat) : Op (batch ** array) batch
  | probe (key : A -> nat) : Op (batch ** bits) batch.

  Definition data (s : Sort) : Type :=
    match s with block => list A | keys => list nat | bitmap => list bool end.
  Definition semantics {a b} (o : Op a b) : Val data a -> Val data b :=
    match o with
    | keep p => filter p
    | scan key => fun v => filter (fun x => existsb (Nat.eqb (key x)) (snd v)) (fst v)
    | probe key => fun v => filter (fun x => lookup (key x) (snd v)) (fst v)
    end.
  Definition model : Model Op := {| carrier := data; denote := @semantics |}.
End Physical.

Print Assumptions lookup_build.
