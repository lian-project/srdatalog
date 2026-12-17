From Stdlib Require Import List Bool PeanoNat Sorting.Permutation.
From Calculus Require Import Elaboration Outcomes Parameters.
Import ListNotations.
Set Universe Polymorphism.

(* D packages a solved, typed coordinate. R is a finite product of
   compiler-owned requests. The adapter may reject; successful extension
   must preserve every previous conjunct, not merely the new one. *)
Section Interpretation.
  Context {D R X : Type} (allows : D -> X -> Prop) (holds : R -> X -> Prop)
          (extend : R -> D -> option R).
  Hypothesis step : forall r d r', extend r d = Some r' ->
    forall x, holds r' x <-> holds r x /\ allows d x.

  Fixpoint lower (r : R) (ds : list D) : option R :=
    match ds with
    | [] => Some r
    | d :: rest => match extend r d with
      | None => None | Some next => lower next rest end
    end.

  Theorem lower_exact ds r r' : lower r ds = Some r' -> forall x,
    holds r' x <-> holds r x /\ Forall (fun d => allows d x) ds.
  Proof.
    revert r. induction ds as [|d ds IH]; intros r H x; cbn [lower] in H.
    - injection H as <-. split; [intro; split; [assumption|constructor]|tauto].
    - destruct (extend r d) as [u|] eqn:E; [|discriminate].
      rewrite (IH u H x), (step r d u E x), Forall_cons_iff. tauto.
  Qed.

  (* Partial correctness: validators must separately agree on definedness. *)
  Theorem lower_permutation ds es r u v : Permutation ds es ->
    lower r ds = Some u -> lower r es = Some v -> forall x, holds u x <-> holds v x.
  Proof.
    intros P U V x. rewrite (lower_exact ds r u U x), (lower_exact es r v V x).
    rewrite !Forall_forall. split; intros [H F]; split; auto.
    - intros d I. apply F. exact (Permutation_in d (Permutation_sym P) I).
    - intros d I. apply F. exact (Permutation_in d P I).
  Qed.
End Interpretation.

(* The same checks, not the same order of diagnostic strings. *)
Definition discharge {X : Type} (checks : list (X -> bool)) (x : X) :=
  forallb (fun check => check x) checks.
Theorem discharge_exact {X : Type} checks (x : X) : discharge checks x = true <->
  forall check, In check checks -> check x = true.
Proof. unfold discharge. apply forallb_forall. Qed.

(* Independent executable model of a linked batch-size domain. The sample
   compiler implements positive sizes. Price is the number of batches for
   twenty rows, not a claim about time. The two labels are in lexical order. *)
Definition same (a b : nat) := if Nat.eqb a b then Some a else None.
Definition batch (ns : list nat) (actual : nat) :=
  match ns with
  | [] => false
  | n :: rest => match Elaboration.solve same n rest with
    | None => false
    | Some k => discharge [fun v => Nat.ltb 0 v; fun v => Nat.eqb k v] actual
    end
  end.
Definition choices : @Tree nat nat (nat + unit) :=
  parameter 0 [8;32] (fun n => result (inl n)).
Definition best (pins : list (nat * nat)) :=
  Outcomes.select (fun _ => @inl bool unit true) (fun n => inl ((19 / n) + 1))
    (fun a b => Nat.leb (fst a) (fst b))
    (restrict Nat.eq_dec Nat.eq_dec pins choices).

Print Assumptions lower_exact.
Print Assumptions lower_permutation.
Print Assumptions discharge_exact.
