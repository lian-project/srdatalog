From Stdlib Require Import List PeanoNat Bool Sorting.Permutation.
From Calculus Require AtomOrder PartialReads Descending OrderExample.
Import ListNotations.
Unset Implicit Arguments.
Module P := PartialReads.
Module D := Descending.
Module A := AtomOrder.

(* A structural trace: each read emits [occurrence; kind; retained...]
   and its source key. Kinds are full, lookup and bind, respectively.
   Empty keys occupy their own position. No variable names are serialized. *)
Definition tag m := match m with P.expand => 0 | P.lookup => 1 | P.bind _ => 2 end.
Fixpoint observe q (s : P.state q) (xs : list P.action) : OrderExample.trace :=
  match xs with
  | [] => []
  | (i,m) :: rest => (i :: tag m :: P.retained q s i m) :: P.key q s i ::
      observe q (P.advance q s (i,m)) rest
  end.
Definition observations q distinct cap := map (observe q (P.root q)) (P.traces q distinct cap).
Definition agrees q distinct cap expected := let actual := observations q distinct cap in
  OrderExample.includes actual expected && OrderExample.includes expected actual.
Theorem correspondence q distinct cap expected : agrees q distinct cap expected = true ->
    forall obs, In obs expected <-> exists xs,
      D.path (P.space q distinct cap) (P.root q) xs /\ obs = observe q (P.root q) xs.
Proof.
  unfold agrees. rewrite andb_true_iff, !OrderExample.inclusion. intros [F B] obs. split.
  - intro I. apply B in I. apply in_map_iff in I as [xs [E H]].
    apply D.exact_paths in H. exists xs. auto.
  - intros [xs [H ->]]. apply F, in_map, D.exact_paths. exact H.
Qed.

(* Synthetic objective: a full unkeyed scan costs nine units, all other
   reads one. It is evaluated on every trace, not a claim about hardware. *)
Fixpoint work q (s : P.state q) (xs : list P.action) : nat := match xs with
  | [] => 0
  | (i,m) :: rest => (match m, P.key q s i with P.expand,[] => 9 | _,_ => 1 end) +
      work q (P.advance q s (i,m)) rest end.
Definition best q distinct cap := let price := work q (P.root q) in
  option_map price (D.solve (P.space q distinct cap) (fun _ => true) price (P.root q)).
Definition chain : A.query := [[0;1];[0;2];[2;3]].
Example no_bind : best chain false 3 = Some 11.
Proof. vm_compute. reflexivity. Qed.
Example bind_first : best chain true 1 = Some 4.
Proof. vm_compute. reflexivity. Qed.
Example zero_phases : best chain true 0 = Some 11.
Proof. vm_compute. reflexivity. Qed.
Example empty : best [] true 0 = Some 0.
Proof. reflexivity. Qed.

(* Projection cannot discharge the obligation to check the full row.
   The two projections are individually supported by DIFFERENT rows. *)
Definition unary_body : A.query := [[0;1]].
Definition rows (_ : nat) := [[0;1];[1;0]].
Definition zero (_ : nat) := 0.
Definition test := P.matches unary_body rows zero (P.root unary_body) 0.
Example spurious : test (P.bind 0) /\ test (P.bind 1) /\ ~ test P.expand.
Proof. vm_compute. intuition discriminate. Qed.
Example incomplete : ~ D.path (P.space chain true 1) (P.root chain) [(0,P.bind 0)].
Proof.
  intro I. apply P.coverage in I. apply Permutation_length in I. discriminate.
Qed.

Print Assumptions correspondence.
Print Assumptions no_bind.
Print Assumptions bind_first.
Print Assumptions zero_phases.
Print Assumptions empty.
Print Assumptions spurious.
Print Assumptions incomplete.
