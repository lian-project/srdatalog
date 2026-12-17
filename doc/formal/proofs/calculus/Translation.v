From Routes Require Import Schedule.
From Calculus Require Export Strategy.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* An atomic sort may become an entire interface, not just a renamed atom. *)
Fixpoint image {B C} (F : B -> Ty C) (a : Ty B) : Ty C :=
  match a with
  | atom b => F b
  | one => one
  | x ** y => image F x ** image F y
  end.

Section Compilation.
  Context {B C} {S : Ty B -> Ty B -> Type} {T : Ty C -> Ty C -> Type}.
  Variable F : B -> Ty C.
  Definition Clauses := forall a b, S a b -> Choices (Tm T (image F a) (image F b)).

  (* Fold over source syntax. Alternatives at distinct occurrences are
     independent, even for two uses of precisely the same generator. *)
  Fixpoint lower (rules : Clauses) {a b} (p : Tm S a b) :
      Choices (Tm T (image F a) (image F b)) :=
    match p with
    | prim op => rules _ _ op
    | ident => offer ident
    | discard => offer discard
    | first => offer first
    | second => offer second
    | p ;; q => flatMap (lower rules p) (fun u => flatMap (lower rules q) (fun v => offer (u ;; v)))
    | fan p q => flatMap (lower rules p) (fun u => flatMap (lower rules q) (fun v => offer (fan u v)))
    end.

  Context (M : Model S) (N : Model T).
  Variable R : forall b, carrier M b -> Val (carrier N) (F b) -> Prop.

  Fixpoint related (a : Ty B) : Val (carrier M) a -> Val (carrier N) (image F a) -> Prop :=
    match a with
    | atom b => R b
    | one => fun _ _ => True
    | x ** y => fun p q => related x (fst p) (fst q) /\ related y (snd p) (snd q)
    end.

  Definition implements {a b} (p : Tm S a b) (q : Tm T (image F a) (image F b)) :=
    square (related a) (related b) (eval M p) (eval N q).

  Definition lawful (rules : Clauses) := forall a b (op : S a b),
    every (implements (prim op)) (rules a b op).

  Theorem fundamental (rules : Clauses) (H : lawful rules) {a b} (p : Tm S a b) :
      every (implements p) (lower rules p).
  Proof.
    induction p; cbn [lower].
    - apply H.
    - intros x y E; exact E.
    - intros x y E; exact I.
    - intros x y E; exact (proj1 E).
    - intros x y E; exact (proj2 E).
    - apply distribute. eapply consequence; [exact IHp1|]. intros u U.
      apply distribute. eapply consequence; [exact IHp2|]. intros v V.
      intros x y E. apply V, U, E.
    - apply distribute. eapply consequence; [exact IHp1|]. intros u U.
      apply distribute. eapply consequence; [exact IHp2|]. intros v V.
      intros x y E. split; [apply U|apply V]; exact E.
  Qed.

  (* Both manual replay and minimization consume this same space. The
     frontier can mix any number of proved rewrites including identity. *)
  Definition compile (rules : Clauses) {a b p L} (s : Script L a b p) :=
    flatMap (run s) (lower rules).

  Theorem plans (rules : Clauses) (H : lawful rules) {a b} (p : Tm S a b)
      (L : Laws S) (model : satisfies L M) (s : Script L a b p) :
      every (implements p) (compile rules s).
  Proof.
    apply distribute. eapply consequence; [exact (derives_all s)|]. intros q proof.
    eapply consequence; [exact (fundamental rules H q)|]. intros target cert x y E.
    rewrite (sound L M model _ _ _ _ proof x). exact (cert x y E).
  Qed.
End Compilation.

(* Across multiple stages the intermediate interface must coincide, not
   the sort names or the representations. No invertibility is required. *)
Section Stages.
  Context {B C D} {S : Ty B -> Ty B -> Type} {T : Ty C -> Ty C -> Type}
    {U : Ty D -> Ty D -> Type} (M : Model S) (N : Model T) (O : Model U).
  Context (F : B -> Ty C) (G : C -> Ty D)
    (R : forall b, carrier M b -> Val (carrier N) (F b) -> Prop)
    (P : forall c, carrier N c -> Val (carrier O) (G c) -> Prop).

  Theorem stages {a b} (p : Tm S a b) (q : Tm T (image F a) (image F b))
      (r : Tm U (image G (image F a)) (image G (image F b))) :
      implements F M N R p q -> implements G N O P q r ->
      square (compose (related F M N R a) (related G N O P (image F a)))
             (compose (related F M N R b) (related G N O P (image F b)))
             (eval M p) (eval O r).
  Proof. intros H K. eapply vertical; [exact H|exact K]. Qed.
End Stages.

Print Assumptions fundamental.
Print Assumptions plans.
Print Assumptions stages.
