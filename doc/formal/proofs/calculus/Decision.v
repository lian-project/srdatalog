From Stdlib Require Import List PeanoNat.
From Calculus Require Export Pipeline.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A prefix commits just those branches. A leaf is a complete manual
   schedule. Prefixes never default past a leaf or silently drop a suffix. *)
Fixpoint restrict {X} (t : Choices X) (path : list Direction) {struct path} : option (Choices X) :=
  match path with
  | [] => Some t
  | d :: rest => match t with
    | offer _ => None
    | either l r => match d with takeLeft => restrict l rest | takeRight => restrict r rest end
    end
  end.

Lemma restricted {X} (t : Choices X) (P : X -> Prop) : every P t -> forall path u,
    restrict t path = Some u -> every P u.
Proof.
  induction t as [x|l L r R]; intros H [|d rest] u E; cbn in E; try discriminate;
    try (injection E as <-; exact H).
  destruct H. destruct d; eauto.
Qed.

Lemma extend_path {X} (t : Choices X) prefix u : restrict t prefix = Some u ->
    forall suffix, follow t (prefix ++ suffix) = follow u suffix.
Proof.
  revert t. induction prefix as [|d rest IH]; intros t E suffix; cbn in *.
  - now injection E as <-.
  - destruct t; [discriminate|]. destruct d; now apply IH.
Qed.

Section Optimization.
  Context {X : Type} (price : X -> nat).
  (* Carry the winning price up the tree instead of rescoring the same
     residual at every ancestor. Only the path and artifact escape. *)
  Fixpoint rank (t : Choices X) : nat * (list Direction * X) :=
    match t with
    | offer v => (price v, ([], v))
    | either l r =>
        let '(a,(p,x)) := rank l in let '(b,(q,y)) := rank r in
        if Nat.leb a b then (a,(takeLeft :: p,x)) else (b,(takeRight :: q,y))
    end.

  Definition recommend t := snd (rank t).

  Lemma ranked t : fst (rank t) = price (snd (recommend t)).
  Proof.
    unfold recommend. induction t as [v|l L r R]; [reflexivity|]. cbn [rank].
    destruct (rank l) as [a [p x]], (rank r) as [b [q y]]. destruct (a <=? b); assumption.
  Qed.

  Theorem exact_replay t : follow t (fst (recommend t)) = Some (snd (recommend t)) /\
      snd (recommend t) = best price t.
  Proof.
    induction t as [v|l L r R]; [now split|].
    pose proof (ranked l) as A. pose proof (ranked r) as B.
    unfold recommend in *. cbn [rank best].
    destruct (rank l) as [a [p x]], (rank r) as [b [q y]].
    cbn in L, R, A, B. destruct L as [L E], R as [R F]. rewrite <- E, <- F, A, B.
    destruct (price x <=? price y); cbn; now split.
  Qed.

  Definition complete (t : Choices X) (prefix : list Direction) : option (list Direction * X) :=
    match restrict t prefix with
    | Some u => let '(suffix,x) := recommend u in Some (prefix ++ suffix,x)
    | None => None
    end.

  Theorem optimal t prefix path x : complete t prefix = Some (path,x) ->
      follow t path = Some x /\ exists u, restrict t prefix = Some u /\
        every (fun v => price x <= price v) u.
  Proof.
    unfold complete. destruct (restrict t prefix) as [u|] eqn:U; [|discriminate].
    destruct (exact_replay u) as [H E]. destruct (recommend u) as [suffix y]. cbn in H,E.
    intro J. inversion J; subst. split.
    - rewrite (extend_path t prefix u U). exact H.
    - exists u. split; [reflexivity|apply minimum].
  Qed.
End Optimization.

Section Selection.
  Context {S} {A B : Stage S} (p : Pipeline A B) (spec : S) (x : artifact A).
  Hypothesis valid : realizes A spec x.

  Theorem manual path y : follow (enumerate p x) path = Some y -> realizes B spec y.
  Proof. exact (follow_preserves _ _ (sound p spec x valid) path y). Qed.

  Theorem planned price prefix path y : complete price (enumerate p x) prefix = Some (path,y) ->
      realizes B spec y.
  Proof. intro E. exact (manual path y (proj1 (optimal _ _ _ _ _ E))). Qed.
End Selection.

Print Assumptions exact_replay.
Print Assumptions optimal.
Print Assumptions manual.
Print Assumptions planned.
