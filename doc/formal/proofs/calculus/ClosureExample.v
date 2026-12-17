From Stdlib Require Import List PeanoNat.
From Calculus Require Import Owned Positive Strategy RecursivePlan.
Import ListNotations.
Set Universe Polymorphism.

(* 0 -> 1, 0 -> 2, (1 AND 2) -> 3, 3 -> 0. The second valuation for 3
   overlaps the first. 4 is a cycle without a seed and must stay absent. *)
Definition rules (x : nat) : list (@Witness nat) :=
  match x with
  | 0 => [(3, [])]
  | 1 | 2 => [(0, [])]
  | 3 => [(1, [2]); (2, [1; 1])]
  | 4 => [(4, [])]
  | _ => []
  end.
Definition seed := Nat.eqb 0.
Definition domain := [0; 1; 2; 3; 4].
Lemma finite n : Iteration.inside domain (reference seed (derive rules) n).
Proof.
  induction n as [|n IH]; intros x H; [discriminate|].
  destruct x as [|[|[|[|[|x]]]]]; cbn; auto 6.
  apply IH. change (reference seed (derive rules) n (5 + x) || false = true)%bool in H.
  now rewrite Bool.orb_false_r in H.
Qed.

Definition Store := @Heap nat (@State nat).
Definition beforeRun : Store := fun k => match k with
  | 0 => Some (start seed)
  | 1 => Some (start (Nat.eqb 11))
  | _ => None
  end.
Definition producer := driver (meaning rules).
Definition execute p := exec (saturate Nat.eq_dec 0 domain (producer p)) tt beforeRun.
Definition observe (result : option (unit * Store)) :=
  match result with
  | Some (_, h) => match h 0, h 1 with
    | Some (p, d), Some (r, _) => Some (filter p domain, filter d domain, r 11)
    | _, _ => None end
  | None => None
  end.

Theorem all_prices price (R : Store -> Prop) :
  correct (meaning rules) (derive rules) Nat.eq_dec 0 domain seed R (best price drivers).
Proof.
  exact (automatic (meaning rules) (derive rules) Nat.eq_dec 0 domain seed
    (positive rules) (no_ground rules) finite R drivers (certified rules) price).
Qed.

(* Nonuniform prices switch from a full scan to the delta driver once
   fact 1 has been published. Neither identity nor cost enters the proof. *)
Definition prices (s : @State nat) (p : Tm Source (port ** port) port) : nat :=
  match p with
  | prim fromAll => if fst s 1 then 1 else 0
  | _ => if fst s 1 then 0 else 1
  end.
Definition switching := adaptive (meaning rules) drivers prices.

Theorem framed_switching (R : Store -> Prop) :
    solves (derive rules) Nat.eq_dec 0 domain seed R switching.
Proof.
  exact (adaptive_correct (meaning rules) (derive rules) Nat.eq_dec 0 domain seed
    (positive rules) (no_ground rules) finite R drivers (certified rules) prices).
Qed.

Example switch_at_publication :
    best (prices (start seed)) drivers = prim fromAll /\
    best (prices (advance switching (start seed))) drivers = prim fromDelta /\
    observe (exec (saturate Nat.eq_dec 0 domain switching) tt beforeRun) =
       Some ([0; 1; 2; 3], [], true).
Proof. repeat split; reflexivity. Qed.

Example both_drivers :
    observe (execute (prim fromDelta)) = Some ([0; 1; 2; 3], [], true) /\
    observe (execute (prim fromAll)) = Some ([0; 1; 2; 3], [], true).
Proof. split; reflexivity. Qed.

(* A known consequence can be rederived by a full scan but not a delta
   driver. Treating these as interchangeable pure expressions is unsound. *)
Example not_equal_before_admission :
    let s := advance (delta rules) (start seed) in
    producer (prim fromAll) (fst s) (snd s) 1 = true /\
    producer (prim fromDelta) (fst s) (snd s) 1 = false.
Proof. split; reflexivity. Qed.

Example no_ownership :
  exec (saturate Nat.eq_dec 2 domain (delta rules)) tt beforeRun = None.
Proof. reflexivity. Qed.
Example no_partial_answer :
  exec (loop (publish Nat.eq_dec 0 domain (delta rules)) 2) tt beforeRun = None.
Proof. reflexivity. Qed.
Example empty_domain :
  let h : Store := fun _ => Some (start empty) in
  match exec (saturate Nat.eq_dec 0 [] (delta rules)) tt h with
  | Some (_, h') => match h' 0 with Some (p, _) => p 0 = false | None => False end
  | None => False end.
Proof. reflexivity. Qed.

Print Assumptions all_prices.
Print Assumptions framed_switching.
Print Assumptions switch_at_publication.
Print Assumptions both_drivers.
Print Assumptions not_equal_before_admission.
