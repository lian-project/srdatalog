From Calculus Require Export Alternatives.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* S is the client's space of specifications. A stage says exactly which
   specifications its artifacts realize. Artifacts need NOT have a common
   representation, or themselves contain proofs. *)
Record Stage (S : Type) := {
  artifact : Type;
  realizes : S -> artifact -> Prop
}.
Arguments artifact {S} _.
Arguments realizes {S} _ _ _.

(* Generators are open: admission is a proof about this transformation,
   not registration in an enum. It must work uniformly for every spec. *)
Record Pass {S} (A B : Stage S) := {
  transform : artifact A -> Choices (artifact B);
  preserves : forall spec x, realizes A spec x -> every (realizes B spec) (transform x)
}.
Arguments transform {S A B} _ _.
Arguments preserves {S A B} _ _ _ _.

Definition product {S} (A B : Stage S) : Stage S :=
  {| artifact := (artifact A * artifact B)%type;
     realizes := fun s v => realizes A s (fst v) /\ realizes B s (snd v) |}.

(* fanout combines independent compiler decisions about the SAME source.
   It is not a command for copying a mutable resource. Correlated decisions
   use composition: the second pass sees the first pass's actual output. *)
Inductive Pipeline {S} : Stage S -> Stage S -> Type :=
| identity : forall {A}, Pipeline A A
| invoke : forall {A B}, Pass A B -> Pipeline A B
| compose : forall {A B C}, Pipeline A B -> Pipeline B C -> Pipeline A C
| alternative : forall {A B}, Pipeline A B -> Pipeline A B -> Pipeline A B
| fanout : forall {A B C}, Pipeline A B -> Pipeline A C -> Pipeline A (product B C).
Arguments identity {S A}.
Arguments invoke {S A B} _.
Arguments compose {S A B C} _ _.
Arguments alternative {S A B} _ _.
Arguments fanout {S A B C} _ _.
Infix ">>>" := compose (at level 60, right associativity).

Section Semantics.
  Context {S : Type}.
  Fixpoint enumerate {A B : Stage S} (p : Pipeline A B) : artifact A -> Choices (artifact B) :=
    match p with
    | identity => offer
    | invoke f => transform f
    | a >>> b => fun x => flatMap (enumerate a x) (enumerate b)
    | alternative a b => fun x => either (enumerate a x) (enumerate b x)
    | fanout a b => fun x => flatMap (enumerate a x) (fun y =>
        flatMap (enumerate b x) (fun z => offer (y,z)))
    end.

  Theorem sound {A B : Stage S} (p : Pipeline A B) s : forall x,
      realizes A s x -> every (realizes B s) (enumerate p x).
  Proof.
    induction p as [A|A B f|A B C a L b R|A B a L b R|A B C a L b R]; intros x H; cbn [enumerate].
    - exact H.
    - exact (preserves f s x H).
    - apply distribute. eapply consequence; [exact (L x H)|exact R].
    - split; auto.
    - apply distribute. eapply consequence; [exact (L x H)|]. intros y Y.
      apply distribute. eapply consequence; [exact (R x H)|]. intros z Z. now split.
  Qed.

  (* These equalities preserve the ENTIRE ordered alternative tree. Thus
     reassociation preserves prices, tie order and manual addresses too. *)
  Lemma unit_right {A B : Stage S} (p : Pipeline A B) x :
      enumerate (p >>> identity) x = enumerate p x.
  Proof. cbn. induction (enumerate p x); cbn; congruence. Qed.

  Theorem associative {A B C D : Stage S} (p : Pipeline A B) (q : Pipeline B C) (r : Pipeline C D) x :
      enumerate ((p >>> q) >>> r) x = enumerate (p >>> q >>> r) x.
  Proof. cbn. induction (enumerate p x); cbn; congruence. Qed.

  Theorem distribute_after {A B C : Stage S} (p q : Pipeline A B) (r : Pipeline B C) x :
      enumerate (alternative p q >>> r) x = enumerate (alternative (p >>> r) (q >>> r)) x.
  Proof. reflexivity. Qed.
End Semantics.

Print Assumptions sound.
Print Assumptions unit_right.
Print Assumptions associative.
Print Assumptions distribute_after.
