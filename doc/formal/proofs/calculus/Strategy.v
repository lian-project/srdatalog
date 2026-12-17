From Calculus Require Export Equations Alternatives.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A script is indexed by its input, not merely its port types. It cannot
   apply a theorem about a different redex. Composition is Kleisli extension
   for finite nonempty choice. Continuations are total Rocq functions returning
   smaller scripts, not functions that can return an arbitrary replacement. *)
Section Strategies.
  Context {B} {Op : Ty B -> Ty B -> Type} (L : Laws Op).
  Inductive Script : forall a b, Tm Op a b -> Type :=
  | stay : forall {a b} (p : Tm Op a b), Script a b p
  | rewriteBy : forall {a b} {p q : Tm Op a b}, Derives L a b p q -> Script a b p
  | branch : forall {a b} {p : Tm Op a b}, Script a b p -> Script a b p -> Script a b p
  | within : forall {x y a b} (k : @ContextOf B Op x y a b) {p},
      Script x y p -> Script a b (plug k p)
  | andThen : forall {a b} {p : Tm Op a b},
      Script a b p -> (forall q, Script a b q) -> Script a b p.

  Fixpoint run {a b p} (s : Script a b p) : Choices (Tm Op a b) :=
    match s with
    | stay t => offer t
    | @rewriteBy _ _ _ q _ => offer q
    | branch l r => either (run l) (run r)
    | within k sub => flatMap (run sub) (fun t => offer (plug k t))
    | andThen sub k => flatMap (run sub) (fun t => run (k t))
    end.

  Theorem derives_all {a b p} (s : Script a b p) :
      every (Derives L a b p) (run s).
  Proof.
    induction s as [a b p|a b p q D|a b p l Ls r Rs|x y a b k p sub H|a b p sub H k K];
      cbn [run].
    - apply reflD.
    - exact D.
    - now split.
    - apply distribute. eapply consequence; [exact H|]. intros q D. now apply inside.
    - apply distribute. eapply consequence; [exact H|]. intros q D.
      eapply consequence; [exact (K q)|]. intros r E. exact (transD L a b p q r D E).
  Qed.
End Strategies.
Arguments stay {B Op L a b} _.
Arguments rewriteBy {B Op L a b p q} _.
Arguments branch {B Op L a b p} _ _.
Arguments within {B Op L x y a b} _ {p} _.
Arguments andThen {B Op L a b p} _ _.
Arguments run {B Op L a b p} _.
Arguments derives_all {B Op L a b p} _.

Print Assumptions derives_all.
