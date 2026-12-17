From Stdlib Require Import List PeanoNat Bool.
From Calculus Require Import AtomOrder.
Import ListNotations.
Unset Implicit Arguments.

(* A test objective in integer units, not a calibration of Rust's Work.
   Unkeyed reads cost i+1 for occurrence i; keyed reads cost one. *)
Definition price : estimate := fun _ i ks => match ks with [] => S i | _ => 1 end.
Definition selected q allow := option_map (@snd _ _) (solve q allow price).
Definition triangle : query := [[0;1];[1;2];[0;2]].
Example triangle_min : option_map (@snd _ _) (selected triangle free) = Some 3.
Proof. vm_compute. reflexivity. Qed.
Example reversed : selected triangle (pin triangle [2;1;0]) = Some ([2;1;0],5).
Proof. vm_compute. reflexivity. Qed.
Definition chain : query := [[0;1];[1;2];[2;3]].
Example disconnected : selected chain (pin chain [0;2;1]) = None.
Proof. vm_compute. reflexivity. Qed.
Example skipped_filter : selected [[0;1];[0];[2]] (pin [[0;1];[0];[2]] [0;2;1]) = None.
Proof. vm_compute. reflexivity. Qed.
Example repeated : selected triangle (pin triangle [0;0;1]) = None.
Proof. vm_compute. reflexivity. Qed.
Example empty : selected [] free = Some ([],0).
Proof. vm_compute. reflexivity. Qed.

(* Order, followed by each read's source key in execution order. Because
   every read removes one occurrence, a remaining suffix names exactly
   the pending set. The order of that set is irrelevant to [bound]. *)
Definition trace := list (list nat).
Fixpoint keys (q : query) (s : mask (length q)) xs :=
  match xs with
  | [] => []
  | i :: rest => columns q (pending (length q) s) i :: keys q (clear_at (length q) s i) rest
  end.
Definition observation (q : query) xs : trace := xs :: keys q (full (length q)) xs.
Definition traces q := map (observation q) (orders q free price).
Definition eq_trace := list_eq_dec (list_eq_dec Nat.eq_dec).
Definition includes (a b : list trace) :=
  forallb (fun x => if in_dec eq_trace x b then true else false) a.
Definition agrees q expected := includes (traces q) expected && includes expected (traces q).
Lemma inclusion a b : includes a b = true <-> incl a b.
Proof.
  unfold includes, incl. rewrite forallb_forall. split; intros H x X; specialize (H x X);
    destruct (in_dec eq_trace x b); auto; discriminate.
Qed.
Theorem correspondence q expected : agrees q expected = true -> forall t,
    In t expected <-> exists xs w, run q free price xs = Some w /\ t = observation q xs.
Proof.
  unfold agrees. rewrite andb_true_iff, !inclusion. intros [F B] t. split.
  - intro I. apply B in I. apply in_map_iff in I as [xs [E X]].
    apply all_orders in X as [w W]. exists xs,w. auto.
  - intros [xs [w [W ->]]]. apply F, in_map, all_orders. now exists w.
Qed.

Print Assumptions triangle_min.
Print Assumptions reversed.
Print Assumptions disconnected.
Print Assumptions skipped_filter.
Print Assumptions repeated.
Print Assumptions empty.
Print Assumptions correspondence.
