From Stdlib Require Import Lia.
From Calculus Require Import Resources.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A read-only region with a fixed environment X. Branches have private
   results, never a shared writable accumulator. await binds the result
   of a completed computation, not a future that can be read early. *)
Inductive Work (X : Type) : Type -> Type :=
| ready : forall {A}, A -> Work X A
| task : forall {A}, (X -> A) -> Work X A
| fork : forall {A B}, Work X A -> Work X B -> Work X (A * B)
| await : forall {A B}, Work X A -> (A -> Work X B) -> Work X B.
Arguments ready {X A} _.
Arguments task {X A} _.
Arguments fork {X A B} _ _.
Arguments await {X A B} _ _.

Section Execution.
  Context {X : Type} (x : X).
  Fixpoint result {A} (p : Work X A) : A :=
    match p with
    | ready v => v
    | task f => f x
    | fork l r => (result l, result r)
    | await t k => result (k (result t))
    end.

  (* Logical steps, NOT work estimates for the operations inside tasks. *)
  Fixpoint ticks {A} (p : Work X A) : nat :=
    match p with
    | ready _ => 0
    | task _ => 1
    | fork l r => S (ticks l + ticks r)
    | await t k => S (ticks t + ticks (k (result t)))
    end.

  Inductive step : forall {A}, Work X A -> Work X A -> Prop :=
  | perform : forall A (f : X -> A), step (task f) (ready (f x))
  | onLeft : forall A B (l l' : Work X A) (r : Work X B),
      step l l' -> step (fork l r) (fork l' r)
  | onRight : forall A B (l : Work X A) (r r' : Work X B),
      step r r' -> step (fork l r) (fork l r')
  | join : forall A B (a : A) (b : B), step (fork (ready a) (ready b)) (ready (a,b))
  | waiting : forall A B (t t' : Work X A) (k : A -> Work X B),
      step t t' -> step (await t k) (await t' k)
  | resume : forall A B (a : A) (k : A -> Work X B), step (await (ready a) k) (k a).

  Theorem progress {A} (p : Work X A) : (exists a, p = ready a) \/ exists q, step p q.
  Proof.
    induction p as [A a|A f|A B l L r R|A B t T k K].
    - left. now exists a.
    - right. eexists. apply perform.
    - right. destruct L as [[a ->]|[l' E]].
      + destruct R as [[b ->]|[r' E]]; eexists; [apply join|apply onRight; exact E].
      + eexists. apply onLeft. exact E.
    - right. destruct T as [[a ->]|[t' E]]; eexists; [apply resume|apply waiting; exact E].
  Qed.

  Theorem preserves {A} (p q : Work X A) : step p q ->
      result p = result q /\ ticks p = S (ticks q).
  Proof.
    intro E. induction E; cbn; try (split; reflexivity).
    all: destruct IHE as [H N]; rewrite H; split; [reflexivity|lia].
  Qed.

  Inductive trace {A} : Work X A -> nat -> Work X A -> Prop :=
  | idle : forall p, trace p 0 p
  | next : forall p q n r, step p q -> trace q n r -> trace p (S n) r.

  Theorem prefix {A} (p q : Work X A) n : trace p n q ->
      result p = result q /\ ticks p = n + ticks q.
  Proof.
    intro E. induction E; [now split|]. destruct (preserves _ _ H) as [D N].
    destruct IHE. split; [congruence|lia].
  Qed.

  Theorem finishes {A} (p : Work X A) : trace p (ticks p) (ready (result p)).
  Proof.
    remember (ticks p) as n eqn:E. revert p E. induction n as [|n IH]; intros p E;
      destruct (progress p) as [[a ->]|[q Q]].
    - apply idle.
    - destruct (preserves _ _ Q). lia.
    - discriminate.
    - destruct (preserves _ _ Q) as [D N]. rewrite D. eapply next; [exact Q|]. apply IH. lia.
  Qed.

  Theorem completed {A} (p : Work X A) n v : trace p n (ready v) ->
      v = result p /\ n = ticks p.
  Proof. intro T. destruct (prefix _ _ _ T) as [E N]. cbn in *. split; [symmetry; exact E|lia]. Qed.
End Execution.

(* Publication is the sole effect. A private computation has the same
   externally visible store throughout every prefix. Only a joined value
   can be installed. No intermediate representation escapes to readers. *)
Section Publication.
  Context {K X : Type} (dec : forall i j : K, {i = j} + {i <> j}) (key : K).
  Definition install (prepare : X -> Work unit X) : Command disjointUnion unit unit :=
    update dec key (fun _ x => (tt, result tt (prepare x))).

  Theorem commit (prepare : X -> Work unit X) (h : @Heap K X) x n y : owns key x h ->
      trace tt (prepare x) n (ready y) -> exec (install prepare) tt h = Some (tt, put dec h key y).
  Proof.
    intros O T. destruct (completed tt (prepare x) n y T) as [-> _].
    unfold owns in O. cbn [install update exec]. now rewrite O.
  Qed.
End Publication.

Print Assumptions progress.
Print Assumptions preserves.
Print Assumptions prefix.
Print Assumptions finishes.
Print Assumptions completed.
Print Assumptions commit.
