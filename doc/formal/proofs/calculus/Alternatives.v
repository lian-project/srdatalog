From Stdlib Require Import PeanoNat List.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Nonempty finite alternatives. Sequencing distributes over choices;
   no branch is committed before the whole residual program can be scored. *)
Inductive Choices (A : Type) :=
| offer (v : A)
| either (l r : Choices A).
Arguments offer {A} _.
Arguments either {A} _ _.

Fixpoint every {A} (P : A -> Prop) (s : Choices A) : Prop :=
  match s with offer v => P v | either l r => every P l /\ every P r end.

Fixpoint flatMap {A B} (s : Choices A) (k : A -> Choices B) : Choices B :=
  match s with offer v => k v | either l r => either (flatMap l k) (flatMap r k) end.

Lemma distribute {A B} (s : Choices A) (k : A -> Choices B) (P : B -> Prop) :
    every P (flatMap s k) <-> every (fun v => every P (k v)) s.
Proof. induction s; cbn; [reflexivity|now rewrite IHs1, IHs2]. Qed.

Lemma consequence {A} (s : Choices A) (P Q : A -> Prop) :
    every P s -> (forall x, P x -> Q x) -> every Q s.
Proof. induction s; cbn; firstorder. Qed.

(* A manual derivation follows the very same finite space. Its address
   must end exactly at a leaf: no defaults, ignored suffixes or partial plans. *)
Inductive Direction := takeLeft | takeRight.
Fixpoint follow {A} (s : Choices A) (path : list Direction) : option A :=
  match s, path with
  | offer v, nil => Some v
  | either l _, takeLeft :: rest => follow l rest
  | either _ r, takeRight :: rest => follow r rest
  | _, _ => None
  end.

Theorem follow_preserves {A} (s : Choices A) (P : A -> Prop) :
    every P s -> forall path v, follow s path = Some v -> P v.
Proof.
  induction s as [x|l L r R]; intros H [|d rest] v E; cbn in E; try discriminate.
  - now injection E as <-.
  - destruct H as [H K]. destruct d; eauto.
Qed.

Section Rank.
  Context {A : Type} (price : A -> nat).

  Fixpoint best (s : Choices A) : A :=
    match s with
    | offer v => v
    | either l r =>
        let x := best l in let y := best r in
        if Nat.leb (price x) (price y) then x else y
    end.

  Theorem best_preserves (s : Choices A) (P : A -> Prop) :
      every P s -> P (best s).
  Proof.
    induction s as [x|l L r R]; cbn; [auto|]. intros [H K].
    destruct (price (best l) <=? price (best r)); auto.
  Qed.

  Theorem minimum (s : Choices A) : every (fun v => price (best s) <= price v) s.
  Proof.
    induction s as [x|l L r R]; [apply Nat.le_refl|]. cbn.
    destruct (price (best l) <=? price (best r)) eqn:E.
    - apply Nat.leb_le in E. split; [exact L|].
      eapply consequence; [exact R|]. intros. eapply Nat.le_trans; eauto.
    - apply Nat.leb_gt in E. split; [|exact R].
      eapply consequence; [exact L|]. intros. eapply Nat.le_trans; [apply Nat.lt_le_incl; exact E|assumption].
  Qed.
End Rank.

Print Assumptions distribute.
Print Assumptions follow_preserves.
Print Assumptions best_preserves.
Print Assumptions minimum.
