(* Resource identity is separate from occurrence identity. An unkeyed
   plain CQ read requests no index. [source] names the actual provider:
   different relations must not alias just because their keys agree. *)
From Stdlib Require Import List PeanoNat Sorting.Permutation.
From Calculus Require Residual Shared AtomOrder OrderExample.
Import ListNotations.
Unset Implicit Arguments.
Module A := AtomOrder.
Module S := Shared.
Definition index := (nat * list nat)%type.
Definition equal (x y : index) : {x=y}+{x<>y}.
Proof. decide equality; [apply list_eq_dec|]; apply Nat.eq_dec. Defined.

Section Query.
  Context (q : A.query) (source : nat -> nat) (pin : A.policy) (local : A.estimate).
  Context (build : index -> nat) (permitted prepaid : list index).
  Local Notation base := (A.problem q pin local).
  Local Notation root := (A.full (length q)).
  Definition request (s : A.mask (length q)) i : option index :=
    match A.columns q (A.pending (length q) s) i with
    | [] => None | ks => Some (source i,ks) end.
  Definition demands := S.requests base request root.
  Definition cost xs := S.price equal build base request permitted root xs prepaid.
  Definition solve := S.solve equal build base request permitted prepaid root.
  Theorem optimum d xs w : solve = Some (d,(xs,w)) -> cost xs = Some w /\
      forall ys v, cost ys = Some v -> w <= v.
  Proof.
    intro W. split.
    - exact (S.sound equal build base request permitted prepaid root d xs w W).
    - exact (S.minimum equal build base request permitted prepaid (A.complete _) root d xs w W).
  Qed.
  Theorem impossible : solve = None <-> forall xs w, cost xs <> Some w.
  Proof. exact (S.infeasible equal build base request permitted prepaid (A.complete _) root). Qed.
  Theorem answers d xs w db env : solve = Some (d,(xs,w)) ->
      (A.execute q db env root xs <-> Forall (A.holds q db env) (seq 0 (length q))).
  Proof.
    intro W. pose proof (proj1 (optimum d xs w W)) as E.
    unfold cost,S.price in E. destruct (forallb _ _) eqn:F; [|discriminate].
    destruct (Residual.run base root xs) as [v|] eqn:V; [|discriminate].
    pose proof (A.permutation q pin local xs v V) as P. rewrite A.access.
    split; intro H; [apply (Permutation_Forall (Permutation_sym P))|apply (Permutation_Forall P)]; exact H.
  Qed.
End Query.

(* R(a,b), R(b,c), R(c,d). Front and back scans expose different keys.
   The two end-to-end walks each probe the same index twice. *)
Module ExampleChain.
  Definition q := OrderExample.chain.
  Definition relation (_ : nat) := 0.
  Definition left : index := (0,[0]).
  Definition right : index := (0,[1]).
  Definition fee (k : index) := if equal k left then 5 else 7.
  Definition both := [left;right].
  Definition ask := demands q relation A.free OrderExample.price.
  Definition price := cost q relation A.free OrderExample.price fee both.
  Definition plan allow ks paid := option_map (@snd _ _)
    (solve q relation allow OrderExample.price fee ks paid).
  Example cold : plan A.free both [] = Some ([0;1;2],8).
  Proof. vm_compute. reflexivity. Qed.
  Example warm : plan A.free both [right] = Some ([2;1;0],5).
  Proof. vm_compute. reflexivity. Qed.
  Example forced : plan (A.pin q [1;0;2]) both [] = Some ([1;0;2],16).
  Proof. vm_compute. reflexivity. Qed.
  Example excluded : plan (A.pin q [2;1;0]) [left] [right] = None.
  Proof. vm_compute. reflexivity. Qed.
  Example different_sources : demands q (fun i => i) A.free OrderExample.price [0;1;2]
      = [(1,[0]);(2,[0])].
  Proof. reflexivity. Qed.
  (* Same pending occurrence 2 and same bound variables after prefixes
     [0;1] and [1;0]. Removing the paid set would merge different prices. *)
  Definition suffix := A.clear_at 3 (A.clear_at 3 (A.full 3) 0) 1.
  Definition continuation := S.price equal fee (A.problem q A.free OrderExample.price)
    (request q relation) both suffix [2].
  Example distinguish : ask [0;1] = [left] /\ ask [1;0] = [right] /\
    continuation (ask [0;1]) = Some 1 /\ continuation (ask [1;0]) = Some 6.
  Proof. vm_compute. repeat split. Qed.

  (* The Rust comparison serializes distinct source keys, not a per-step
     log. Compare as sets in both directions, independent of traversal. *)
  Definition subset (xs ys : list (list nat)) :=
    forallb (fun x => if in_dec (list_eq_dec Nat.eq_dec) x ys then true else false) xs.
  Definition agrees xs ks := let actual := map (@snd _ _) (ask xs) in
    (subset ks actual && subset actual ks)%bool.
End ExampleChain.

Print Assumptions optimum.
Print Assumptions impossible.
Print Assumptions answers.
Print Assumptions ExampleChain.cold.
Print Assumptions ExampleChain.warm.
Print Assumptions ExampleChain.forced.
Print Assumptions ExampleChain.excluded.
Print Assumptions ExampleChain.different_sources.
Print Assumptions ExampleChain.distinguish.
