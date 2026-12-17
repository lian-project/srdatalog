From Calculus Require Export Realization.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A policy can turn either fork child into an intermediate await value.
   Use one universe for branch, intermediate and final value types. *)
Definition Region@{u} (X : Type@{u}) := Work@{Set u u u} unit X.

(* Work equivalence is deliberately weaker than equality of traces. It
   permits a target to introduce or eliminate joins, not to change values.
   This observation is sufficient at a publication boundary, where the
   consumer sees only the completed image. *)
Section Transport.
  Context {A S T : Type}.
  Local Notation V := (Image A S T).
  Variables p q : V -> Region V.
  Hypothesis E : forall v, result tt (p v) = result tt (q v).

  Lemma retime v n w : trace tt (p v) n (ready w) -> trace tt (q v) (ticks tt (q v)) (ready w).
  Proof. intro J. rewrite (proj1 (completed _ _ _ _ J)), E. apply finishes. Qed.

  Theorem transport v k w : execution p v k w -> execution q v k w.
  Proof.
    intro H. induction H as [v n w J Z|v n w k u J N U IH].
    - exact (stop q v _ w (retime _ _ _ J) Z).
    - exact (more q v _ w k u (retime _ _ _ J) N IH).
  Qed.
End Transport.

(* One reusable family of work transformations. An implementation gives
   a typed realization of binary pairing. It can inspect the nesting depth
   and the actual child computations. No list of policies lives in Work. *)
Record JoinPolicy := {
  pairWork : forall {X Y}, nat -> Region X -> Region Y -> Region (X * Y);
  pairResult : forall X Y depth (l : Region X) (r : Region Y),
    result tt (pairWork depth l r) = (result tt l, result tt r)
}.
Arguments pairWork _ {X Y} _ _ _.

Definition sequential : JoinPolicy.
Proof.
  refine {| pairWork := fun X Y _ l r => await l (fun x => await r (fun y => ready (x,y))) |}.
  intros. reflexivity.
Defined.

Section Scheduling.
  Variable j : JoinPolicy.
  Fixpoint scheduleWork {X} (depth : nat) (t : Region X) : Region X :=
    match t with
    | ready x => ready x
    | task f => task f
    | fork l r => pairWork j depth (scheduleWork (S depth) l) (scheduleWork (S depth) r)
    | await a k => await (scheduleWork depth a) (fun x => scheduleWork depth (k x))
    end.

  Theorem same_result {X} (t : Region X) : forall depth,
      result tt (scheduleWork depth t) = result tt t.
  Proof.
    induction t as [X x|X f|X Y l L r R|X Y t IH k K]; intro depth; cbn [scheduleWork result];
      try reflexivity.
    - now rewrite pairResult, L, R.
    - now rewrite IH, K.
  Qed.
End Scheduling.

Section CodeMotion.
  Context {A : Type}.
  (* Initialization and recursion can use different synchronization laws. *)
  Definition rescheduled (loadPolicy stepPolicy : JoinPolicy) (c : Code A) : Code A :=
    {| base := base c; frontier := frontier c;
       init := fun xs => scheduleWork loadPolicy 0 (init c xs);
       body := fun v => scheduleWork stepPolicy 0 (body c v);
       observe := observe c |}.

  Definition reschedule (loadPolicy stepPolicy : JoinPolicy) : Pass (@target A) target.
  Proof.
    refine (@Build_Pass _ target target (fun c => offer (rescheduled loadPolicy stepPolicy c)) _).
    intros d c H seed F domain xs M Z C D B.
    destruct (H seed F domain xs M Z C D B) as [T R].
    cbn [init rescheduled].
    assert (E : forall v, result tt (body (rescheduled loadPolicy stepPolicy c) v) = result tt (body c v))
      by (intro; apply same_result).
    rewrite same_result. split.
    - destruct T as [k [w [U L]]]. exists k, w. split; [|exact L].
      exact (transport _ _ (fun v => eq_sym (E v)) _ _ _ U).
    - intros k w J. exact (R k w (transport _ _ E _ _ _ J)).
  Defined.
End CodeMotion.

Print Assumptions transport.
Print Assumptions same_result.
Print Assumptions reschedule.
