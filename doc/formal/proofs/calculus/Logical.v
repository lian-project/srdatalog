From Stdlib Require Import List.
From Calculus Require Import Equations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Ordered, duplicate-preserving observations. No physical access path is
   observable here. The two inputs need not even have the same row type. *)
Inductive Sort := stream | relation.
Definition rows := atom stream.
Definition table := atom relation.

Section Logical.
  Context {A B : Type}.
  Inductive Op : Ty Sort -> Ty Sort -> Type :=
  | restrict (p : A -> bool) : Op rows rows
  | semi (key : A -> B) : Op (rows ** table) rows.

  Variable matches : B -> B -> bool.

  Definition data (s : Sort) : Type := match s with stream => list A | relation => list B end.
  Definition semantics {a b} (o : Op a b) : Val data a -> Val data b :=
    match o with
    | restrict p => filter p
    | semi key => fun v => filter (fun x => existsb (matches (key x)) (snd v)) (fst v)
    end.
  Definition model : Model Op := {| carrier := data; denote := @semantics |}.

  (* The type of the predicate is the side condition: it may inspect a
     left row, not the right input, position, mutable state or future rows. *)
  Definition above (p : A -> bool) (key : A -> B) :=
    prim (semi key) ;; prim (restrict p).
  Definition below (p : A -> bool) (key : A -> B) :=
    fan (first ;; prim (restrict p)) second ;; prim (semi key).

  Inductive equations : Laws Op :=
  | push : forall p test, equations (rows ** table) rows (above p test) (below p test).

  Lemma commute (p q : A -> bool) (xs : list A) :
      filter p (filter q xs) = filter q (filter p xs).
  Proof.
    induction xs as [|x xs IH]; [reflexivity|]. cbn.
    destruct (q x) eqn:Q, (p x) eqn:P; cbn; now rewrite ?P, ?Q, IH.
  Qed.

  Theorem valid : satisfies equations model.
  Proof. intros a b t u H. destruct H. intros [xs ys]. apply commute. Qed.
End Logical.

Print Assumptions valid.
