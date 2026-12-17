From Stdlib Require Import List PeanoNat.
Import ListNotations.

(* Project an already linked, linear prefix onto one requested type T.
   The flags test its input and output ports against T. The action records
   an attempt for T, not whether the request accepted it. Instruction
   positions, not pass names, identify the owner and the publisher. *)
Inductive Action := Silent | Direct | ReportInput.
Record Observation := observe {
  input_T : bool; output_T : bool; action : Action
}.

(* The operand at i still descends from the owner's result. Returning
   immediately makes both publication and loss irreversible. *)
Fixpoint pending (i : nat) (trace : list Observation) : option nat :=
  match trace with
  | [] => None
  | op :: rest =>
      if input_T op then
        match action op with
        | ReportInput => Some i
        | _ => if output_T op then pending (S i) rest else None
        end
      else None
  end.

Definition report (success : bool) (owner : nat) (trace : list Observation) : option nat :=
  if success then
    match skipn owner trace with
    | [] => None
    | op :: rest =>
        match action op with
        | Direct => Some owner
        | _ => if output_T op then pending (S owner) rest else None
        end
    end
  else None.

(* A contiguous interval between producer and consumer. An ignored direct
   attempt does not interrupt a rewrite, but an earlier input report does. *)
Definition Rewrite (op : Observation) :=
  input_T op = true /\ output_T op = true /\ action op <> ReportInput.
Definition Consumes (op : Observation) := input_T op = true /\ action op = ReportInput.
Definition Chain (i : nat) (trace : list Observation) (j : nat) :=
  exists rewrites consumer rest,
    trace = rewrites ++ consumer :: rest /\ Forall Rewrite rewrites /\
    Consumes consumer /\ j = i + length rewrites.

Lemma chain_cons i op tail j : Chain i (op :: tail) j <->
  (Consumes op /\ j = i) \/ (Rewrite op /\ Chain (S i) tail j).
Proof.
  split.
  - intros [[|x xs] [c [rest [E [R [C J]]]]]].
    + injection E as <- <-. left. now rewrite Nat.add_0_r in J.
    + injection E as <- ->. apply Forall_cons_iff in R as [H R]. right. split; [exact H|].
      exists xs,c,rest. cbn in J. rewrite Nat.add_succ_r in J. auto.
  - intros [[C ->]|[H [xs [c [rest [-> [R [C J]]]]]]]].
    + exists [],op,tail. rewrite Nat.add_0_r. auto.
    + exists (op :: xs),c,rest. cbn. rewrite Nat.add_succ_r. auto.
Qed.

Lemma pending_exact i trace j : pending i trace = Some j <-> Chain i trace j.
Proof.
  revert i. induction trace as [|op tail IH]; intro i.
  - split; [discriminate|]. intros [[|x xs] [c [rest [E _]]]]; discriminate.
  - rewrite chain_cons, <- IH. unfold Consumes, Rewrite.
    destruct op as [[] [] []]; cbn; intuition congruence.
Qed.

Definition Provenance (owner : nat) (trace : list Observation) (j : nat) :=
  exists op rest, skipn owner trace = op :: rest /\
    ((action op = Direct /\ j = owner) \/
     (action op <> Direct /\ output_T op = true /\ Chain (S owner) rest j)).

Theorem report_exact success owner trace j : report success owner trace = Some j <->
  success = true /\ Provenance owner trace j.
Proof.
  unfold report, Provenance. destruct success; [|intuition discriminate].
  destruct (skipn owner trace) as [|op rest].
  - split; [discriminate|]. intros [_ [x [xs [E _]]]]. discriminate.
  - split.
    + intro H. split; [reflexivity|]. exists op,rest. split; [reflexivity|].
      rewrite <- pending_exact. destruct (action op), (output_T op); intuition congruence.
    + intros [_ [x [xs [E H]]]]. injection E as <- <-.
      rewrite <- pending_exact in H. destruct (action op), (output_T op); intuition congruence.
Qed.

Theorem failed_prefix owner trace : report false owner trace = None.
Proof. reflexivity. Qed.

(* No producer in the suffix can restore a broken chain. *)
Theorem lost_forever i before op after :
  input_T op = false \/ (output_T op = false /\ action op <> ReportInput) ->
  pending i (before ++ op :: after) = pending i before.
Proof.
  revert i. induction before as [|x xs IH]; intros i H.
  - destruct op as [[] [] []]; cbn in *; intuition congruence.
  - cbn [app pending]. now rewrite (IH (S i) H).
Qed.

Theorem only_owner_direct success owner trace j op :
  report success owner trace = Some j -> nth_error trace j = Some op ->
  action op = Direct -> j = owner.
Proof.
  rewrite report_exact. intros [_ [producer [rest [E [[_ J]|[_ [_ C]]]]]]] N D; [exact J|].
  destruct C as [xs [c [ys [-> [_ [[_ A] ->]]]]]].
  rewrite Nat.add_succ_l, <- Nat.add_succ_r in N.
  rewrite <- nth_error_skipn, E in N. cbn in N.
  rewrite nth_error_app2, Nat.sub_diag in N; [|apply Nat.le_refl].
  injection N as <-. congruence.
Qed.

Print Assumptions report_exact.
Print Assumptions failed_prefix.
Print Assumptions lost_forever.
Print Assumptions only_owner_direct.
