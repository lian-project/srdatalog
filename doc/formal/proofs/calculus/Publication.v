From Stdlib Require Import List Bool Lia.
From Calculus Require Export Partition.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* One publication domain: full state, current delta rows, delta index.
   The physical state does not carry an extra copy of logical membership. *)
Definition Image (A S T : Type) := (S * (list A * T))%type.

(* Every edge is a complete worker trace followed by publication. A new
   round may start only from the value joined by the preceding round. *)
Inductive execution {A S T} (p : Image A S T -> Work unit (Image A S T)) :
    Image A S T -> nat -> Image A S T -> Prop :=
| stop : forall v n w, trace tt (p v) n (ready w) -> fst (snd w) = nil -> execution p v 1 w
| more : forall v n w k u, trace tt (p v) n (ready w) -> fst (snd w) <> nil ->
    execution p w k u -> execution p v (Datatypes.S k) u.

Section Domain.
  Context {A S T : Type} (full : Layout A S) (delta : Layout A T).
  Local Notation Physical := (Image A S T).
  Definition refines (s : @State A) (v : Physical) :=
    represents full (fst s) (fst v) /\ batch (fst (snd v)) (snd s) /\
    represents delta (snd s) (snd (snd v)).

  Definition initialize (xs : list A) : Work unit Physical :=
    await (fork (load full xs) (load delta xs)) (fun z => ready (fst z, (xs, snd z))).

  Theorem initialized xs seed : batch xs seed -> refines (start seed) (result tt (initialize xs)).
  Proof. intro B. split; [apply loaded|split; [|apply loaded]]; exact B. Qed.

  (* Only the full layouts are extended. Once they join, rebind the delta
     host and build its indexes from that batch, including the empty case. *)
  Definition replace (v : Physical) (xs : list A) : Work unit Physical :=
    await (maintain full (fst v) xs) (fun f =>
      await (load delta xs) (fun t => ready (f, (xs, t)))).

  Theorem publication s v xs d : refines s v -> batch xs d -> apart (fst s) d ->
      refines (union (fst s) d, d) (result tt (replace v xs)).
  Proof.
    intros [H _] B D. split; [apply maintained; assumption|].
    split; [exact B|apply loaded; exact B].
  Qed.

  Lemma cleared s w : refines s w -> fst (snd w) = nil -> equiv (snd s) empty.
  Proof.
    intros [_ [[_ B] _]] E x. specialize (B x). rewrite E in B.
    unfold empty. destruct (snd s x); [exfalso; exact (proj2 B eq_refl)|reflexivity].
  Qed.

  Context {Input : Type} (d : @Driver A) (scan : list Input) (emit : Physical -> Input -> list A).
  Definition realizes := forall s v, refines s v -> support (flat_map (emit v) scan) (d (fst s) (snd s)).
  Variable member : Reader full membership.
  Variable dec : forall x y : A, {x = y} + {x <> y}.
  Variable chunks : list (list Input).
  Variable collect : list A -> list A.

  Definition prepare (v : Physical) : Work unit Physical :=
    await (gather (emit v) collect chunks) (fun candidates =>
      replace v (admit dec (readIndex member (fst v)) candidates)).

  Hypothesis kernel : realizes.
  Hypothesis cover : partitions scan chunks.
  Hypothesis local_ok : preserves_support collect.

  Theorem simulation s v : refines s v -> refines (advance d s) (result tt (prepare v)).
  Proof.
    intro H. pose proof (collected (emit v) scan chunks collect local_ok cover _ (kernel s v H)) as E.
    destruct (admission dec _ _ _ _ (reads member _ _ (proj1 H)) E) as [B D].
    exact (publication s v _ _ H B D).
  Qed.

  Theorem joined s v n w : refines s v -> trace tt (prepare v) n (ready w) ->
      refines (advance d s) w.
  Proof. intros H P. destruct (completed _ _ _ _ P) as [-> _]. now apply simulation. Qed.

  Context (seed : Facts A) (F : Facts A -> Facts A) (M : monotone F) (C : covers F d).
  Theorem recursive_step i s v n w : invariant seed F i s -> refines s v ->
      trace tt (prepare v) n (ready w) ->
      invariant seed F (Datatypes.S i) (advance d s) /\ refines (advance d s) w /\
      (fst (snd w) = nil -> least seed F (fst (advance d s))).
  Proof.
    intros Inv H P. pose proof (joined s v n w H P) as J.
    split; [exact (round seed F M d C i s Inv)|]. split; [exact J|].
    intro E. exact (quiescent seed F M d C i s Inv (cleared _ _ J E)).
  Qed.

  Definition stable (w : Physical) :=
    exists t, refines t w /\ least seed F (fst t) /\ equiv (snd t) empty.

  (* No finite-domain assumption is needed for partial correctness. *)
  Theorem all_runs v k w : execution prepare v k w ->
      forall i s, invariant seed F i s -> refines s v -> stable w.
  Proof.
    intro E. induction E as [v n w J Z|v n w k u J N E IH]; intros i s I H.
    - destruct (recursive_step i s v n w I H J) as [_ [R L]].
      exists (advance d s). split; [exact R|]. split; [exact (L Z)|].
      exact (cleared _ _ R Z).
    - destruct (recursive_step i s v n w I H J) as [K [R _]]. exact (IH _ _ K R).
  Qed.

  Context (domain : list A) (finite : forall i, inside domain (reference seed F i)).

  Lemma nonempty_progress i s w : invariant seed F i (advance d s) ->
      refines (advance d s) w -> fst (snd w) <> nil ->
      remaining domain (fst (advance d s)) < remaining domain (fst s).
  Proof.
    intros I [_ [[_ B] _]] N. apply Iteration.progress. unfold done. apply negb_false_iff, existsb_exists.
    destruct (fst (snd w)) as [|x xs]; [contradiction|].
    assert (X : snd (advance d s) x = true) by (apply B; now left).
    exists x. split; [|exact X]. apply (finite (Datatypes.S i)).
    rewrite <- (agrees _ _ _ _ I x).
    change (union (fst s) (snd (advance d s)) x = true). unfold union. now rewrite X, orb_true_r.
  Qed.

  Theorem terminates fuel : forall i s v, invariant seed F i s -> refines s v ->
      remaining domain (fst s) < fuel ->
      exists k w, execution prepare v k w /\ k <= fuel.
  Proof.
    induction fuel as [|fuel IH]; intros i s v I H B; [lia|].
    pose proof (finishes tt (prepare v)) as J.
    remember (result tt (prepare v)) as w eqn:E in J.
    destruct (list_eq_dec dec (fst (snd w)) nil) as [Z|N].
    - exists 1, w. split; [eapply stop; eauto|lia].
    - destruct (recursive_step i s v _ w I H J) as [K [R _]].
      pose proof (nonempty_progress _ _ _ K R N).
      destruct (IH _ _ _ K R ltac:(lia)) as [k [u [U L]]].
      exists (Datatypes.S k), u. split; [eapply more; eauto|lia].
  Qed.

  Theorem from_load (Z : strict F) xs (B : batch xs seed) :
      let v := result tt (initialize xs) in
      (exists k w, execution prepare v k w /\ k <= Datatypes.S (length domain)) /\
      (forall k w, execution prepare v k w -> stable w).
  Proof.
    intro v. pose proof (initial seed F Z) as I. pose proof (initialized xs seed B) as H.
    split.
    - apply (terminates _ _ _ v I H). unfold remaining. apply le_n_S, filter_length_le.
    - intros k w E. exact (all_runs _ _ _ E _ _ I H).
  Qed.
End Domain.

Print Assumptions initialized.
Print Assumptions publication.
Print Assumptions simulation.
Print Assumptions joined.
Print Assumptions recursive_step.
Print Assumptions all_runs.
Print Assumptions terminates.
Print Assumptions from_load.
