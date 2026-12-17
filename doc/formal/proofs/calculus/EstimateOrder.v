(* Represent an admitted nonnegative machine price by its ordinal in the
   numerical order. This contract does not assume associative addition or
   identify a rounded estimate with the true execution cost. *)
From Stdlib Require Import List PeanoNat NArith Lia.
From Calculus Require Planning.
Import ListNotations.
Unset Implicit Arguments.

(* Exact decimal counterexample to relative closeness at 1e-9. *)
Definition close (x y : N) := ((N.max x y - N.min x y) * 1000000000 <=? N.max x y)%N.
Example not_transitive : close 4000000000 4000000003 = true /\
    close 4000000003 4000000006 = true /\ close 4000000000 4000000006 = false.
Proof. vm_compute. repeat split. Qed.

(* Smaller suffixes must not overflow where larger ones succeed. *)
Definition monotone (plus : nat -> nat -> option nat) :=
  forall c x y v, x <= y -> plus c y = Some v -> exists u, plus c x = Some u /\ u <= v.
Lemma checked_add bound : monotone (fun c x => Planning.bounded bound (c + x)).
Proof.
  intros c x y v L E. unfold Planning.bounded in *. destruct (c + y <=? bound) eqn:B; [|discriminate].
  apply Nat.leb_le in B. injection E as <-. exists (c+x). split; [|lia].
  assert (H : (c+x <=? bound) = true) by (apply Nat.leb_le; lia). now rewrite H.
Qed.

Section Prefix.
  Variable plus : nat -> nat -> option nat.
  Hypothesis ordered : monotone plus.
  Fixpoint prepend (cs : list nat) (suffix : nat) : option nat :=
    match cs with
    | [] => Some suffix
    | c :: more => match prepend more suffix with Some rest => plus c rest | None => None end
    end.
  Theorem substitute cs x y v : x <= y -> prepend cs y = Some v ->
      exists u, prepend cs x = Some u /\ u <= v.
  Proof.
    intro L. revert v. induction cs as [|c cs IH]; intros v E; cbn [prepend] in *.
    - injection E as <-. now exists x.
    - destruct (prepend cs y) as [b|]; [|discriminate].
      destruct (IH b eq_refl) as [a [H V]]. rewrite H. exact (ordered c a b v V E).
  Qed.
  (* Minimize before prefixing, or prefix every candidate then minimize:
     the retained suffix is enough even if some alternatives overflow. *)
  Theorem minimum cs costs x : In x costs -> (forall y, In y costs -> x <= y) ->
      match prepend cs x with
      | Some u => forall y v, In y costs -> prepend cs y = Some v -> u <= v
      | None => forall y, In y costs -> prepend cs y = None
      end.
  Proof.
    intros _ L. destruct (prepend cs x) as [u|] eqn:X.
    - intros y v I E. destruct (substitute cs x y v (L y I) E) as [z [Z U]]. congruence.
    - intros y I. destruct (prepend cs y) as [v|] eqn:E; [|reflexivity].
      destruct (substitute cs x y v (L y I) E) as [z [Z _]]. congruence.
  Qed.
End Prefix.

Print Assumptions not_transitive.
Print Assumptions checked_add.
Print Assumptions substitute.
Print Assumptions minimum.
