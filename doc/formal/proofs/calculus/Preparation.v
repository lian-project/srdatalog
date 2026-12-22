From Stdlib Require Import List PeanoNat.
From Calculus Require Import Symbolic Parameters Outcomes BoundedSelection.
Set Universe Polymorphism.

(* Q includes every input of preparation, not the later policy or charges.
   A includes preparation errors. Programs can decide which question to ask
   next, or stop asking, from any previous answer. A returned X can itself
   be a decision tree, an error or the result of a bounded traversal. *)
Section Session.
  Context {Q A : Type} (prepare : Q -> A) (base : Q) (local : Q -> bool).
  Inductive program (X : Type) : Type :=
  | done (x : X)
  | ask (q : Q) (next : A -> program X).
  Arguments done {X} _.
  Arguments ask {X} _ _.

  Fixpoint fresh {X} (p : program X) : X :=
    match p with
    | done x => x
    | ask q k => fresh (k (prepare q))
    end.

  (* Count only local misses. A revaluation uses its own preparation and
     never replaces the initial model, even if the following solve fails. *)
  Fixpoint run {X} (p : program X) (slot : option A) : X * nat :=
    match p with
    | done x => (x,0)
    | ask q k =>
        if local q then
          match slot with
          | Some a => run (k a) slot
          | None => let a := prepare q in
                    let '(x,n) := run (k a) (Some a) in (x,S n)
          end
        else run (k (prepare q)) slot
    end.

  Definition sound := forall q, local q = true -> prepare q = prepare base.
  Definition valid_slot (s : option A) := s = None \/ s = Some (prepare base).

  Theorem substitution {X} (p : program X) s : sound -> valid_slot s ->
      fst (run p s) = fresh p.
  Proof.
    intros H. revert s. induction p as [x|q k IH]; intros s V; [reflexivity|].
    cbn [run fresh]. destruct (local q) eqn:L; [|now apply IH].
    specialize (H q L). destruct V as [-> | ->].
    - rewrite H. specialize (IH (prepare base) (Some (prepare base)) (or_intror eq_refl)).
      destruct (run (k (prepare base)) (Some (prepare base))). exact IH.
    - rewrite H. apply IH. now right.
  Qed.

  (* If clients can observe the entire answer, no weaker equivalence on
     warm entries suffices. A coarser key needs a restricted observation. *)
  Theorem criterion : sound <-> forall (p : program A),
      fst (run p (Some (prepare base))) = fresh p.
  Proof.
    split.
    - intros H p. apply substitution; [exact H|now right].
    - intros H q L. specialize (H (ask q done)). cbn [run fresh] in H.
      rewrite L in H. now symmetry.
  Qed.

  Theorem once {X} (p : program X) s :
      snd (run p s) <= match s with None => 1 | Some _ => 0 end.
  Proof.
    revert s. induction p as [x|q k IH]; intro s; [apply Nat.le_0_l|].
    cbn [run]. destruct (local q); [|apply IH]. destruct s; [apply IH|].
    specialize (IH (prepare q) (Some (prepare q))).
    destruct (run (k (prepare q)) (Some (prepare q))). now apply le_n_S.
  Qed.

  Section Selection.
    Context {K V E X C : Type} (ke : forall a b : K, {a=b}+{a<>b})
      (ve : forall a b : V, {a=b}+{a<>b})
      (eligible : X -> bool + E) (price : X -> C + E)
      (before : C * list (K * V) -> C * list (K * V) -> bool).
    Variable p : program (@Tree K V (X + E)).

    Theorem replay : sound -> Symbolic.same
        (interpret ke ve (fst (run p None))) (interpret ke ve (fresh p)).
    Proof.
      intro H. rewrite (substitution p None H (or_introl eq_refl)). intro b. reflexivity.
    Qed.

    Theorem selection pins limit : sound ->
        bounded eligible price before limit (restrict ke ve pins (fst (run p None))) =
        bounded eligible price before limit (restrict ke ve pins (fresh p)).
    Proof. intro H. now rewrite (substitution p None H (or_introl eq_refl)). Qed.
  End Selection.
End Session.

Print Assumptions substitution.
Print Assumptions criterion.
Print Assumptions once.
Print Assumptions replay.
Print Assumptions selection.
