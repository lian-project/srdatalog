From Calculus Require Export Equations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Same-sort interpretations replace a generator by an arbitrary typed
   term. Unlike a representation change, they need no transport of values.
   This is substitution for operation symbols, not for free variables. *)
Section Interpretations.
  Context {B : Type} {S T : Ty B -> Ty B -> Type}.
  Definition Interpretation (P Q : Ty B -> Ty B -> Type) :=
    forall a b, P a b -> Tm Q a b.

  Fixpoint expand (f : Interpretation S T) {a b} (p : Tm S a b) : Tm T a b :=
    match p with
    | prim op => f _ _ op
    | ident => ident
    | discard => discard
    | first => first
    | second => second
    | p ;; q => expand f p ;; expand f q
    | fan p q => fan (expand f p) (expand f q)
    end.

  Definition reduct (f : Interpretation S T) (N : Model T) : Model S :=
    {| carrier := carrier N; denote := fun a b op => eval N (f a b op) |}.

  Theorem evaluation (f : Interpretation S T) (N : Model T) {a b} (p : Tm S a b) :
    forall x, eval N (expand f p) x = eval (reduct f N) p x.
  Proof. induction p; intro x; cbn; try reflexivity; now rewrite IHp1, IHp2. Qed.

  (* A presentation morphism must take models to models. This also
     transports equations proved under binders and in larger contexts. *)
  Theorem transport (f : Interpretation S T) (L : Laws S) (K : Laws T)
      (respects : forall N, satisfies K N -> satisfies L (reduct f N))
      {a b} (p q : Tm S a b) (D : Derives L a b p q) (N : Model T) :
      satisfies K N -> same N (expand f p) (expand f q).
  Proof.
    intros H x. rewrite !evaluation. exact (sound L _ (respects N H) a b p q D x).
  Qed.
End Interpretations.

Section Composition.
  Context {B : Type} {S T U : Ty B -> Ty B -> Type}.
  Theorem unchanged {a b} (p : Tm S a b) : expand (fun _ _ op => prim op) p = p.
  Proof. induction p; cbn; congruence. Qed.

  Theorem fuse (f : Interpretation S T) (g : Interpretation T U) {a b} (p : Tm S a b) :
    expand g (expand f p) = expand (fun a b op => expand g (f a b op)) p.
  Proof. induction p; cbn; congruence. Qed.

End Composition.

Section Extensions.
  Context {B : Type} {S T U : Ty B -> Ty B -> Type}.
  (* Coproduct over shared sorts. Two unrelated packages can use the
     same names; the injections are disjoint by construction. *)
  Definition Sum (P Q : Ty B -> Ty B -> Type) (a b : Ty B) := (P a b + Q a b)%type.
  Definition includeLeft : Interpretation S (Sum S T) :=
    fun a b op => @prim B (Sum S T) a b (inl op).
  Definition includeRight : Interpretation T (Sum S T) :=
    fun a b op => @prim B (Sum S T) a b (inr op).

  Definition combine (f : Interpretation S U) (g : Interpretation T U) : Interpretation (Sum S T) U :=
    fun a b op => match op with inl x => f a b x | inr y => g a b y end.

  Theorem conserveLeft (f : Interpretation S U) (g : Interpretation T U) {a b} (p : Tm S a b) :
    expand (combine f g) (expand includeLeft p) = expand f p.
  Proof. rewrite fuse. reflexivity. Qed.

  Theorem conserveRight (f : Interpretation S U) (g : Interpretation T U) {a b} (p : Tm T a b) :
    expand (combine f g) (expand includeRight p) = expand g p.
  Proof. rewrite fuse. reflexivity. Qed.
End Extensions.

Print Assumptions evaluation.
Print Assumptions transport.
Print Assumptions unchanged.
Print Assumptions fuse.
Print Assumptions conserveLeft.
Print Assumptions conserveRight.
