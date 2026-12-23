From Stdlib Require Import Classes.RelationClasses.
From Calculus Require Import Determinacy.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* An observation is deterministic, but need not succeed. Failures are
   observable values; neither a missing answer nor a generic bottom. *)
Definition resume {Y Z E : Type} (g : Y -> Z + E) (p : Y + E) : Z + E :=
  match p with inl y => g y | inr e => inr e end.

Definition obs_then {X Y Z E : Type} (f : X -> Y + E) (g : Y -> Z + E) x :=
  resume g (f x).

Definition obs_pair {X Y Z E : Type} (f : X -> Y + E) (g : X -> Z + E) x
    : (Y * Z) + E :=
  match f x with
  | inl y => match g x with inl z => inl (y,z) | inr e => inr e end
  | inr e => inr e
  end.

(* Pull a downstream requirement back to the checked interface, including
   results for which the consumer never runs. *)
Definition transfer {Y Z E : Type} (g : Y -> Z + E) (D : Z + E -> Z + E -> Prop)
    (p q : Y + E) := D (resume g p) (resume g q).

Section Backwards.
  Context {X Y Z W E : Type} (f : X -> Y + E) (g : Y -> Z + E).

  Theorem transfer_then (h : Z -> W + E) D p q :
    transfer (obs_then g h) D p q <-> transfer g (transfer h D) p q.
  Proof. destruct p, q; reflexivity. Qed.

  (* Different errors remain different. But an early error and a later
     occurrence of that same error have identical terminal behavior. *)
  Theorem transfer_exact p q : transfer g eq p q <->
    match p, q with
    | inl a, inl b => g a = g b
    | inl a, inr e => g a = inr e
    | inr e, inl b => g b = inr e
    | inr e, inr d => e = d
    end.
  Proof. destruct p, q; unfold transfer; cbn; split; congruence. Qed.

  (* The right observation shares the input. Even two successful left
     values need not agree when both right observations fail. *)
  Theorem pair_exact (k : X -> Z + E) x y : obs_pair f k x = obs_pair f k y <->
    match f x, f y with
    | inl a, inl b => k x = k y /\ (forall z, k x = inl z -> a = b)
    | inl _, inr e => k x = inr e
    | inr e, inl _ => k y = inr e
    | inr e, inr d => e = d
    end.
  Proof.
    unfold obs_pair. destruct (f x), (f y); [|destruct (k x)|destruct (k y)|];
      try (split; congruence).
    destruct (k x) as [z|e], (k y); split.
    all: try (intro H; split; [congruence|intros; congruence]).
    all: intros [H K]; try congruence. specialize (K z eq_refl). congruence.
  Qed.

  Context {V : Type} (R : X -> Prop) (G : X -> V) (same : V -> V -> Prop).

  Theorem then_demand D :
    determines R G same (obs_then f g) D <-> determines R G same f (transfer g D).
  Proof. reflexivity. Qed.

  (* Rewriting is relational, only on reachable views. This does not
     extract an executable representative from a proof in Prop. *)
  Theorem then_rewriting_iff (S : Equivalence same) :
    (exists r, rewrites R G same (obs_then f g) eq r) <->
    determines R G same f (transfer g eq).
  Proof. rewrite <- then_demand. apply rewriting_iff_determines; [exact S|apply eq_equivalence]. Qed.
End Backwards.

Section PairViews.
  Context {X Y Z E V : Type} (R : X -> Prop) (G : X -> V) (same : V -> V -> Prop)
          (f : X -> Y + E) (g : X -> Z + E).

  (* No obligation to evaluate the right branch on a rejected input. *)
  Definition right_domain x := R x /\ exists y, f x = inl y.

  Theorem pair_sufficient :
    determines R G same f eq -> determines right_domain G same g eq ->
    determines R G same (obs_pair f g) eq.
  Proof.
    intros F H x y A B S. specialize (F x y A B S). unfold obs_pair. rewrite <- F.
    destruct (f x) as [a|e] eqn:L; [|reflexivity].
    rewrite (H x y); [reflexivity|split; [exact A|now exists a]|
      split; [exact B|now exists a]|exact S].
  Qed.

  Theorem pair_implements left right :
    implements R G same f eq left -> implements right_domain G same g eq right ->
    implements R G same (obs_pair f g) eq (obs_pair left right).
  Proof.
    intros F H x v A S. unfold obs_pair. rewrite <- (F x v A S).
    destruct (f x) as [a|e] eqn:L; [|reflexivity].
    now rewrite (H x v (conj A (ex_intro _ a L)) S).
  Qed.
End PairViews.

Section SequentialViews.
  Context {X Y Z E V W : Type} (R : X -> Prop) (G : X -> V) (same : V -> V -> Prop)
          (f : X -> Y + E) (H : Y -> W) (g : Y -> Z + E).

  Definition passed y := exists x, R x /\ f x = inl y.

  (* The first evaluator need only supply the next view, not reconstruct
     the intermediate value. Taking H to be identity recovers full values. *)
  Definition project_success := obs_then f (fun y => inl (H y)).

  Theorem then_sufficient :
    determines R G same project_success eq -> determines passed H eq g eq ->
    determines R G same (obs_then f g) eq.
  Proof.
    intros F K x y A B S. specialize (F x y A B S).
    unfold project_success, obs_then in F. unfold obs_then.
    destruct (f x) as [a|e] eqn:L, (f y) as [b|d] eqn:M; cbn in *; try congruence.
    apply K; [now exists x|now exists y|congruence].
  Qed.

  Theorem then_implements first second :
    implements R G same project_success eq first -> implements passed H eq g eq second ->
    implements R G same (obs_then f g) eq (obs_then first second).
  Proof.
    intros F K x v A S. unfold obs_then. rewrite <- (F x v A S).
    unfold project_success, obs_then. destruct (f x) as [a|e] eqn:L; [|reflexivity].
    apply K; [now exists x|reflexivity].
  Qed.
End SequentialViews.

(* Independent consumers may each be called, unlike the two branches of
   obs_pair. Reuse must refine both demands, even when the first fails. *)
Section Sharing.
  Context {Y Z W E : Type} (g : Y -> Z + E) (h : Y -> W + E).
  Definition joint_demand (p q : Y + E) := transfer g eq p q /\ transfer h eq p q.

  Theorem joint_equivalence : Equivalence joint_demand.
  Proof.
    unfold joint_demand, transfer. constructor.
    - intro p. now split.
    - intros p q [A B]. split; symmetry; assumption.
    - intros p q r [A B] [C D]. split; congruence.
  Qed.

  Theorem shared_rewriting_iff {X V : Type} (R : X -> Prop) (G : X -> V)
      (same : V -> V -> Prop) (S : Equivalence same) (f : X -> Y + E) :
    ((exists r, rewrites R G same (obs_then f g) eq r) /\
     (exists s, rewrites R G same (obs_then f h) eq s)) <->
    determines R G same f joint_demand.
  Proof.
    rewrite (then_rewriting_iff f g R G same S), (then_rewriting_iff f h R G same S).
    split.
    - intros [A B] x y L M T. split; [apply A|apply B]; assumption.
    - intro D. split; intros x y L M T; apply (D x y L M T).
  Qed.
End Sharing.

(* A checked projection forgets a wrapper. On every successfully exported
   view the actual replayer must produce another admitted representative
   of that same view. It need not reproduce the wrapper byte for byte. *)
Section Reconstruction.
  Context {X V Y E : Type} (project : X -> V + E) (rebuild : V -> X)
          (read : X -> Y + E).
  Definition admitted x := exists v, project x = inl v.
  Hypothesis section : forall x v, project x = inl v -> project (rebuild v) = inl v.

  Theorem reconstruction :
    determines admitted project eq read eq <->
    forall x v, project x = inl v -> read x = read (rebuild v).
  Proof.
    split.
    - intros D x v P. pose proof (section x v P) as B.
      apply D; [now exists v|now exists v|congruence].
    - intros H x y [v P] _ S. rewrite (H x v P). symmetry.
      apply H. congruence.
  Qed.

  (* An invalid wrapper is an error, not a missing or more expensive
     alternative. Only a successful projection permits the consumer to run. *)
  Theorem projection_replay {A : Type} (produce : A -> X + E) a :
    determines admitted project eq read eq ->
    obs_then (obs_then produce project) (fun v => read (rebuild v)) a =
    obs_then produce (fun x => match project x with
      | inl _ => read x | inr e => inr e end) a.
  Proof.
    intro D. unfold obs_then. destruct (produce a) as [x|e]; [|reflexivity].
    cbn. destruct (project x) as [v|e] eqn:P; [|reflexivity].
    symmetry. exact (proj1 reconstruction D x v P).
  Qed.
End Reconstruction.

(* Two independently legal threshold choices for the very same Round.
   A reader observing the threshold cannot replay both from Round alone. *)
Example validity_insufficient :
  let project := fun p : unit * bool => @inl unit unit (fst p) in
  let read := fun p : unit * bool => @inl bool unit (snd p) in
  ~ determines (admitted project) project eq read eq.
Proof.
  cbv zeta. intro D.
  specialize (D (tt,true) (tt,false) (ex_intro _ tt eq_refl) (ex_intro _ tt eq_refl) eq_refl).
  discriminate.
Qed.

(* A constant view suffices when either stage can report the same error.
   A second consumer exposing success makes that reuse unsound. *)
Example strict_refinement :
  let f := fun b : bool => if b then inl tt else inr false in
  let g := fun _ : unit => @inr unit bool false in
  let h := fun y : unit => @inl unit bool y in
  let key := fun _ : bool => tt in
  determines (fun _ => True) key eq f (transfer g eq) /\
  ~ determines (fun _ => True) key eq f (joint_demand g h).
Proof.
  cbv zeta. split.
  - intros [] [] _ _ _; reflexivity.
  - intro D. destruct (D true false I I eq_refl) as [_ K]. discriminate.
Qed.

Print Assumptions transfer_then.
Print Assumptions transfer_exact.
Print Assumptions pair_exact.
Print Assumptions then_demand.
Print Assumptions then_rewriting_iff.
Print Assumptions pair_sufficient.
Print Assumptions pair_implements.
Print Assumptions then_sufficient.
Print Assumptions then_implements.
Print Assumptions joint_equivalence.
Print Assumptions shared_rewriting_iff.
Print Assumptions reconstruction.
Print Assumptions projection_replay.
Print Assumptions validity_insufficient.
Print Assumptions strict_refinement.
