(* A free cartesian syntax, before quotienting by equations. A morphism
   A -> B is an open term of type B in context A. The context is a product,
   not a list of global identifiers. Structural operations are lawful only for
   unrestricted values. An operation is supplied by the object language. *)
Set Implicit Arguments.
Set Universe Polymorphism.

Inductive Ty (B : Type) : Type :=
| atom (b : B)
| one
| prodT (a b : Ty B).
Arguments atom {B} _.
Arguments one {B}.
Arguments prodT {B} _ _.
Infix "**" := prodT (at level 40, left associativity).

Inductive Tm {B} (Op : Ty B -> Ty B -> Type) : Ty B -> Ty B -> Type :=
| prim : forall a b, Op a b -> Tm Op a b
| ident : forall a, Tm Op a a
| discard : forall a, Tm Op a one
| first : forall a b, Tm Op (a ** b) a
| second : forall a b, Tm Op (a ** b) b
| seqT : forall a b c, Tm Op a b -> Tm Op b c -> Tm Op a c
| fan : forall a b c, Tm Op a b -> Tm Op a c -> Tm Op a (b ** c).
Arguments prim {B Op a b} _.
Arguments ident {B Op a}.
Arguments discard {B Op a}.
Arguments first {B Op a b}.
Arguments second {B Op a b}.
Arguments seqT {B Op a b c} _ _.
Arguments fan {B Op a b c} _ _.
Infix ";;" := seqT (at level 60, right associativity).

Fixpoint Val {B} (D : B -> Type) (t : Ty B) : Type :=
  match t with
  | atom b => D b
  | one => unit
  | a ** b => (Val D a * Val D b)%type
  end.

Record Model {B} (Op : Ty B -> Ty B -> Type) := {
  carrier : B -> Type;
  denote : forall a b, Op a b -> Val carrier a -> Val carrier b
}.
Arguments carrier {B Op} _ _.
Arguments denote {B Op} _ {a b} _ _.

Section Meaning.
  Context {B} {Op : Ty B -> Ty B -> Type} (M : Model Op).
  Fixpoint eval {a b} (t : Tm Op a b) : Val (carrier M) a -> Val (carrier M) b :=
    match t with
    | prim op => denote M op
    | ident => fun x => x
    | discard => fun _ => tt
    | first => fst
    | second => snd
    | p ;; q => fun x => eval q (eval p x)
    | fan p q => fun x => (eval p x, eval q x)
    end.

  Definition same {a b} (p q : Tm Op a b) := forall x, eval p x = eval q x.

  (* Substitution is precomposition. A let extends the old environment by
     one new value; lifting a substitution cannot capture the new variable. *)
  Definition bind {a b c} (rhs : Tm Op a b) (body : Tm Op (a ** b) c) :=
    fan ident rhs ;; body.
  Definition lift {a b c} (s : Tm Op a b) : Tm Op (a ** c) (b ** c) :=
    fan (first ;; s) second.

  Theorem subst_id {a b} (p : Tm Op a b) : same (ident ;; p) p /\ same (p ;; ident) p.
  Proof. split; intro; reflexivity. Qed.

  Theorem subst_assoc {a b c d} (s : Tm Op a b) (t : Tm Op b c) (p : Tm Op c d) :
    same ((s ;; t) ;; p) (s ;; t ;; p).
  Proof. intro; reflexivity. Qed.

  Theorem terminal {a} (t : Tm Op a one) : same t discard.
  Proof. intro z. destruct (eval t z). reflexivity. Qed.

  Theorem pairing {a b c} (t : Tm Op a (b ** c)) (p : Tm Op a b) (q : Tm Op a c) :
    same t (fan p q) <-> same (t ;; first) p /\ same (t ;; second) q.
  Proof.
    unfold same. cbn. split.
    - intros H. split; intro x; now rewrite H.
    - intros [P Q] x. rewrite <- P, <- Q. now destruct (eval t x).
  Qed.

  Theorem subst_bind {a b c d} (s : Tm Op a b) (rhs : Tm Op b c) (body : Tm Op (b ** c) d) :
    same (s ;; bind rhs body) (bind (s ;; rhs) (lift s ;; body)).
  Proof. intro; reflexivity. Qed.
End Meaning.

(* Contexts are typed zippers. Every path to a subterm is built from
   one of the four child positions of the two compound constructors. *)
Inductive ContextOf {B} {Op : Ty B -> Ty B -> Type} (x y : Ty B) : Ty B -> Ty B -> Type :=
| hole : ContextOf x y x y
| before : forall a b c, Tm Op a b -> ContextOf x y b c -> ContextOf x y a c
| after : forall a b c, ContextOf x y a b -> Tm Op b c -> ContextOf x y a c
| leftOf : forall a b c, ContextOf x y a b -> Tm Op a c -> ContextOf x y a (b ** c)
| rightOf : forall a b c, Tm Op a b -> ContextOf x y a c -> ContextOf x y a (b ** c).
Arguments hole {B Op x y}.
Arguments before {B Op x y a b c} _ _.
Arguments after {B Op x y a b c} _ _.
Arguments leftOf {B Op x y a b c} _ _.
Arguments rightOf {B Op x y a b c} _ _.

Section Contexts.
  Context {B} {Op : Ty B -> Ty B -> Type} {x y : Ty B}.
  Fixpoint plug {a b} (k : @ContextOf B Op x y a b) (p : Tm Op x y) : Tm Op a b :=
    match k with
    | hole => p
    | before t inner => t ;; plug inner p
    | after inner t => plug inner p ;; t
    | leftOf inner t => fan (plug inner p) t
    | rightOf t inner => fan t (plug inner p)
    end.

  Theorem contextual (M : Model Op) {a b} (k : @ContextOf B Op x y a b) (p q : Tm Op x y) :
    same M p q -> same M (plug k p) (plug k q).
  Proof.
    intros H. unfold same in *. induction k; intro z; cbn; [apply H| | | | ];
      now rewrite IHk.
  Qed.
End Contexts.

Print Assumptions subst_id.
Print Assumptions subst_assoc.
Print Assumptions terminal.
Print Assumptions pairing.
Print Assumptions subst_bind.
Print Assumptions contextual.
