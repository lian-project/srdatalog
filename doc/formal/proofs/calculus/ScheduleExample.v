From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import Symbolic Parameters Outcomes.
Import ListNotations.

(* The mutual-recursion fixture has one seed and three synchronous steps.
   The observable of a Round here is its maximum wave width. The first key
   is mode (broken, strict, wide in canonical name order); the second is
   width. Declaration order intentionally differs from tie-break order. *)
Definition Receipt := list (nat * nat).
Definition Plan := @Tree nat nat (nat + unit).
Definition mode : Plan := parameter 0 [3;2;1] (fun m =>
  if Nat.eqb m 1 then result (inr tt) else result (inl m)).
Definition batch (m : nat) : Plan := parameter 1 [1;2;3] (fun w =>
  if Nat.leb w m then result (inl w) else result (inr tt)).
Definition program := Outcomes.bind mode batch.

(* Receipt keys and the consumed trace are both in increasing key order in
   this example. Exactness for arbitrary orders is Outcomes.checked_replay. *)
Definition replay (b : Receipt) :=
  match resolve _ (interpret Nat.eq_dec Nat.eq_dec program) b with
  | Some (out,ks) => if list_eq_dec Nat.eq_dec ks (map fst b) then Some out else None
  | None => None end.

Definition eligible (w : nat) : bool + unit := inl (Nat.leb 2 w).
Definition price (w : nat) : nat + unit := inl (3 - w).
Fixpoint earlier (a b : Receipt) :=
  match a,b with
  | [],_ => true | _,[] => false
  | (_,x)::xs,(_,y)::ys => if Nat.eqb x y then earlier xs ys else Nat.ltb x y
  end.
Definition before (a b : nat * Receipt) :=
  if Nat.eqb (fst a) (fst b) then earlier (snd a) (snd b) else Nat.ltb (fst a) (fst b).
Definition winner (pins : Receipt) :=
  Outcomes.select eligible price before (restrict Nat.eq_dec Nat.eq_dec pins program).

Example late_failure_invalidates_winner : winner [] = inr tt.
Proof. reflexivity. Qed.
Example nonprefix_pin : winner [(1,2)] = inl (Some (1,[(0,2);(1,2)],2)).
Proof. reflexivity. Qed.
Example ineligible : winner [(1,1)] = inl None.
Proof. reflexivity. Qed.
Example rejected_prefix_has_no_width : replay [(0,1);(1,2)] = None.
Proof. reflexivity. Qed.
