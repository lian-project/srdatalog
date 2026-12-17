(* A schedule proposes only rules and their ordered subtrees. In particular,
   it supplies neither the goals of the children nor the resulting artifacts.
   None forgets the diagnostic of a failed check. *)
From Stdlib Require Import List.
Import ListNotations.

Record theory (G R A : Type) := {
  premises : G -> R -> option (list G);
  conclude : G -> R -> list A -> option A
}.
Arguments premises {G R A} _ _ _.
Arguments conclude {G R A} _ _ _ _.

Inductive derivation (R : Type) :=
| node : R -> list (derivation R) -> derivation R.
Arguments node {R} _ _.

Lemma tree_induction {R} (P : derivation R -> Prop)
    (step : forall r ds, Forall P ds -> P (node r ds)) : forall d, P d.
Proof.
  fix IH 1. intros [r ds]. apply step.
  induction ds; constructor; auto.
Qed.

(* Traverse in lockstep: neither a missing nor a surplus child is ignored. *)
Fixpoint children {D G A} (check : D -> G -> option A) (ds : list D) (gs : list G)
    {struct ds} : option (list A) :=
  match ds, gs with
  | [], [] => Some []
  | d :: rest, g :: more =>
      match check d g with
      | Some a => option_map (cons a) (children check rest more)
      | None => None
      end
  | _, _ => None
  end.

Section Kernel.
  Context {G R A : Type} (T : theory G R A).

  Fixpoint replay (d : derivation R) (g : G) : option A :=
    match d with
    | node r ds =>
        match premises T g r with
        | Some gs =>
            match children replay ds gs with
            | Some args => conclude T g r args
            | None => None
            end
        | None => None
        end
    end.

  Theorem reject_arity g r ds gs : premises T g r = Some gs ->
      length ds <> length gs -> replay (node r ds) g = None.
  Proof.
    intros H N. cbn. rewrite H.
    assert (E : children replay ds gs = None).
    { clear H. revert gs N. induction ds as [|d ds IH]; intros [|x xs] N;
        cbn in *; try reflexivity; try contradiction.
      rewrite IH by congruence. now destruct (replay d x). }
    now rewrite E.
  Qed.

  (* The sole semantic obligation, local to each rule. Forall2 couples the
     arguments to the freshly computed goals in order, including at leaves. *)
  Variable valid : G -> A -> Prop.
  Definition rule_sound (r : R) := forall g gs args a,
    premises T g r = Some gs -> Forall2 valid gs args ->
    conclude T g r args = Some a -> valid g a.

  Lemma children_sound ds
      (IH : Forall (fun d => forall g a, replay d g = Some a -> valid g a) ds) :
      forall gs args, children replay ds gs = Some args -> Forall2 valid gs args.
  Proof.
    induction IH as [|d ds H _ IH]; intros [|g gs] args E; cbn in E; try discriminate.
    - inversion E. constructor.
    - destruct (replay d g) as [a|] eqn:D; [|discriminate].
      destruct (children replay ds gs) as [rest|] eqn:C; inversion E.
      constructor; auto.
  Qed.

  Theorem replay_sound (local : forall r, rule_sound r) :
      forall d g a, replay d g = Some a -> valid g a.
  Proof.
    intro d. induction d as [r ds IH] using tree_induction. intros g a. cbn.
    destruct (premises T g r) as [gs|] eqn:P; [|discriminate].
    destruct (children replay ds gs) as [args|] eqn:C; [|discriminate].
    exact (local r g gs args a P (children_sound ds IH gs args C)).
  Qed.
End Kernel.

Print Assumptions reject_arity.
Print Assumptions replay_sound.

(* Disjoint injection avoids shadowing, even if two extensions use the same
   rule type. Semantic admission and preservation of old runs are separate:
   even old failures are preserved, independently of the new rules' validity. *)
Section Extension.
  Context {G R S A : Type} (T : theory G R A) (U : theory G S A).

  Definition extend : theory G (R + S) A :=
    {| premises := fun g r => match r with
         | inl x => premises T g x | inr y => premises U g y end;
       conclude := fun g r => match r with
         | inl x => conclude T g x | inr y => conclude U g y end |}.

  Theorem extension_sound (valid : G -> A -> Prop)
      (old : forall r, rule_sound T valid r) (new : forall s, rule_sound U valid s) :
      forall r, rule_sound extend valid r.
  Proof. intros [r|s]; [exact (old r)|exact (new s)]. Qed.

  Fixpoint inject (d : derivation R) : derivation (R + S) :=
    match d with node r ds => node (inl r) (map inject ds) end.

  Theorem replay_extension : forall d g, replay extend (inject d) g = replay T d g.
  Proof.
    intro d. induction d as [r ds IH] using tree_induction. intro g. cbn.
    destruct (premises T g r) as [gs|]; [|reflexivity].
    assert (E : children (replay extend) (map inject ds) gs = children (replay T) ds gs).
    { revert gs. induction IH as [|d ds H _ IH]; intros [|x xs]; cbn; try reflexivity.
      now rewrite H, IH. }
    now rewrite E.
  Qed.
End Extension.

Print Assumptions extension_sound.
Print Assumptions replay_extension.

(* Manual selection and search can return arbitrary trees. Only checked
   artifacts reach the implementation projection. The residualizer is one
   fixed function of that projection alone (including all codegen inputs).
   Equal observations of two different implementations do NOT suffice. *)
Definition select {G R A} (T : theory G R A) (search : G -> option (derivation R)) g :=
  match search g with Some d => replay T d g | None => None end.

Theorem select_sound {G R A} (T : theory G R A) (valid : G -> A -> Prop)
    (local : forall r, rule_sound T valid r) search g a :
    select T search g = Some a -> valid g a.
Proof.
  unfold select. destruct (search g) as [d|]; [apply (replay_sound T valid local d)|discriminate].
Qed.

Definition residual {G R A I Code} (T : theory G R A) search
    (implementation : A -> I) (emit : I -> Code) g :=
  option_map (fun a => emit (implementation a)) (select T search g).

Theorem residual_erasure {G R S A I Code} (T : theory G R A) (U : theory G S A)
    left right (implementation : A -> I) (emit : I -> Code) g a b :
    select T left g = Some a -> select U right g = Some b ->
    implementation a = implementation b ->
    residual T left implementation emit g = residual U right implementation emit g.
Proof. intros L R' E. unfold residual. rewrite L, R'. cbn. now rewrite E. Qed.

Print Assumptions select_sound.
Print Assumptions residual_erasure.

(* One concrete semantics for valid: total, deterministic open components.
   The source and target ports can have different representations. Relations
   need not be total, functional or invertible. *)
Definition square {X X' Y Y'} (R : X -> X' -> Prop) (S : Y -> Y' -> Prop)
    (f : X -> Y) (f' : X' -> Y') := forall x x', R x x' -> S (f x) (f' x').

Definition compose {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) x z :=
  exists y, R x y /\ S y z.

Theorem identity {X Y} (f : X -> Y) : square eq eq f f.
Proof. now intros x x' ->. Qed.

Theorem vertical {X X' X'' Y Y' Y''}
    (R : X -> X' -> Prop) (R' : X' -> X'' -> Prop)
    (S : Y -> Y' -> Prop) (S' : Y' -> Y'' -> Prop) f f' f'' :
    square R S f f' -> square R' S' f' f'' ->
    square (compose R R') (compose S S') f f''.
Proof.
  intros F F' x x'' [x' [H H']]. exists (f' x'). split; auto.
Qed.

Theorem horizontal {X X' Y Y' Z Z'}
    (R : X -> X' -> Prop) (S : Y -> Y' -> Prop) (T : Z -> Z' -> Prop) f f' g g' :
    square R S f f' -> square S T g g' ->
    square R T (fun x => g (f x)) (fun x => g' (f' x)).
Proof. intros F G x x' H. now apply G, F. Qed.

(* Related prefixes and suffixes give a one-hole context. This is a proof
   of transport, not an assumption that all consumers respect refinement. *)
Theorem focus {W W' X X' Y Y' Z Z'}
    (P : W -> W' -> Prop) (R : X -> X' -> Prop)
    (S : Y -> Y' -> Prop) (Q : Z -> Z' -> Prop) pre pre' post post' :
    square P R pre pre' -> square S Q post post' ->
    square (square R S) (square P Q)
      (fun f w => post (f (pre w))) (fun f' w => post' (f' (pre' w))).
Proof.
  intros Before After f f' F.
  exact (horizontal P S Q _ _ _ _ (horizontal P R S _ _ _ _ Before F) After).
Qed.

(* More general contexts (e.g. consumers of a shared result) owe the same
   transport property. Syntax and artifact types need not be functions. *)
Theorem focused_replay {G K A W W' X X' Y Y' Z Z'} (T : theory G K A)
    (source : G -> X -> Y) (denote : A -> X' -> Y')
    (R : X -> X' -> Prop) (S : Y -> Y' -> Prop)
    (P : W -> W' -> Prop) (Q : Z -> Z' -> Prop)
    (local : forall r, rule_sound T (fun g a => square R S (source g) (denote a)) r)
    C C' (transport : square (square R S) (square P Q) C C') d g a :
    replay T d g = Some a -> square P Q (C (source g)) (C' (denote a)).
Proof. intro E. apply transport. exact (replay_sound T _ local d g a E). Qed.

Print Assumptions identity.
Print Assumptions vertical.
Print Assumptions horizontal.
Print Assumptions focus.
Print Assumptions focused_replay.
