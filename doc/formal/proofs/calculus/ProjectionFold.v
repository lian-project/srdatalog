From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import FiniteClosure.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A class identifies a body together with its projected head, not just
   its body. Only arms actually removed belong in [matched]. Classifying
   the source syntax is separate from checking this finite certificate. *)
Definition same_classes (producers matched : list nat) :=
  forall i, In i producers <-> In i matched.
Definition classes_in (xs ys : list nat) :=
  forallb (fun i => existsb (Nat.eqb i) ys) xs.
Definition projection_coverage producers matched :=
  classes_in producers matched && classes_in matched producers.

Lemma classes_in_spec xs ys : classes_in xs ys = true <-> incl xs ys.
Proof.
  unfold classes_in, incl. rewrite forallb_forall. split.
  - intros H i I. specialize (H i I). apply existsb_exists in H as [j [J E]].
    now apply Nat.eqb_eq in E; subst.
  - intros H i I. apply existsb_exists. exists i. split; [auto|apply Nat.eqb_refl].
Qed.

Theorem projection_coverage_spec producers matched :
    projection_coverage producers matched = true <-> same_classes producers matched.
Proof.
  unfold projection_coverage, same_classes. rewrite andb_true_iff, !classes_in_spec.
  unfold incl. firstorder.
Qed.

(* The witnesses of different clauses need not have the same type. They
   can include the choice of producer within a class if full heads differ
   on discarded columns. There is no finiteness or injectivity premise. *)
Definition arms {A : Type} {W : nat -> Type} (ids : list nat)
    (body : forall i, W i -> Prop) (head : forall i, W i -> A) (a : A) :=
  exists i, In i ids /\ exists w, body i w /\ head i w = a.
Definition image {A B : Type} (key : A -> B) (rows : A -> Prop) (b : B) :=
  exists a, rows a /\ key a = b.

Theorem projection_of_union {A B : Type} {W : nat -> Type} ids
    (body : forall i, W i -> Prop) (head : forall i, W i -> A) (key : A -> B) b :
    image key (arms ids body head) b <-> arms ids body (fun i w => key (head i w)) b.
Proof.
  split.
  - intros [a [[i [I [w [H <-]]]] K]]. exists i. split; [exact I|now exists w].
  - intros [i [I [w [H K]]]]. exists (head i w). split; [|exact K].
    exists i. split; [exact I|now exists w].
Qed.

(* Predicate semantics avoids assuming that arbitrary witness fibers are
   decidable. Intersection of all closed sets gives the least fixed point
   for a positive operator; in particular it need not be reached at omega. *)
Definition below {A : Type} (p q : A -> Prop) := forall a, p a -> q a.
Definition positive {A B : Type} (F : (A -> Prop) -> B -> Prop) :=
  forall p q, below p q -> below (F p) (F q).
Definition fixed {A : Type} (F : (A -> Prop) -> A -> Prop) p :=
  forall a, F p a <-> p a.
Definition lfp {A : Type} (F : (A -> Prop) -> A -> Prop) (a : A) :=
  forall p, below (F p) p -> p a.

Lemma lfp_fixed {A} (F : (A -> Prop) -> A -> Prop) : positive F -> fixed F (lfp F).
Proof.
  intro M. assert (C : below (F (lfp F)) (lfp F)).
  { intros a H p P. apply P. apply (M (lfp F) p); [intros x X; apply X, P|exact H]. }
  intro a. split; [apply C|intro H; apply H, M, C].
Qed.

(* Connection to Iteration.least and FiniteClosure.close when there is an
   executable step. Seed rules are included in F. Only the reachable
   reference rounds need a finite envelope, not all valuations or rows. *)
Theorem finite_lfp {A} (F : (A -> Prop) -> A -> Prop) (M : positive F)
    (step : Facts A -> Facts A)
    (spec : forall s a, step s a = true <-> F (fun x => s x = true) a)
    (domain : list A) (bound : forall n, inside domain (reference empty step n)) a :
    close domain step empty a = true <-> lfp F a.
Proof.
  assert (P : monotone step).
  { intros p q U x. rewrite !spec. apply M, U. }
  split.
  - unfold close. generalize (S (length domain)). intro n. revert a.
    induction n as [|n IH]; intros a H; [discriminate|].
    change (union (reference empty step n) (union empty (step (reference empty step n))) a = true) in H.
    unfold union, empty in H. rewrite !orb_true_iff in H.
    destruct H as [H|[H|H]]; [now apply IH|discriminate|].
    apply (proj1 (lfp_fixed F M a)). apply (M (fun x => reference empty step n x = true));
      [exact IH|now apply spec].
  - intro H. apply (H (fun x => close domain step empty x = true)).
    intros x X. apply (proj2 (proj1 (finite_least domain step P empty bound))). now apply spec.
Qed.

(* The fixed-point argument depends only on the equation for the producer,
   not on how a checker establishes equivalence of the projected rules. *)
Section Projection.
  Context {A B : Type}.
  Local Notation DB := ((A + B)%type -> Prop).
  Variables (produce : DB -> A -> Prop) (keep : DB -> B -> Prop) (project : A -> B).
  Definition system (extra : DB -> B -> Prop) (s : DB) : DB :=
    fun fact => match fact with
    | inl a => produce s a
    | inr b => keep s b \/ extra s b
    end.
  Definition reuse (s : DB) := image project (fun a => s (inl a)).
  Lemma system_fixed (before after : DB -> B -> Prop)
      (E : forall s, (forall a, produce s a <-> s (inl a)) ->
           forall b, after s b <-> before s b) s :
      fixed (system before) s <-> fixed (system after) s.
  Proof.
    split; intros H [a|b]; try exact (H (inl a)).
    - change (keep s b \/ after s b <-> s (inr b)).
      rewrite (E s (fun a => H (inl a)) b). exact (H (inr b)).
    - change (keep s b \/ before s b <-> s (inr b)).
      rewrite <- (E s (fun a => H (inl a)) b). exact (H (inr b)).
  Qed.

  Variable removed : DB -> B -> Prop.
  Hypothesis exact_projection : forall s b, image project (produce s) b <-> removed s b.

  Theorem reuse_fixed s : fixed (system removed) s <-> fixed (system reuse) s.
  Proof.
    apply system_fixed. intros t R b. rewrite <- exact_projection.
    unfold reuse, image. now setoid_rewrite R.
  Qed.
End Projection.

Lemma same_fixed_lfp {A} (F G : (A -> Prop) -> A -> Prop)
    (MF : positive F) (MG : positive G)
    (E : forall s, fixed F s <-> fixed G s) fact :
    lfp F fact <-> lfp G fact.
Proof.
  split; intro H; apply H; intros x X.
  - exact (proj1 (proj2 (E _) (lfp_fixed _ MG) x) X).
  - exact (proj1 (proj1 (E _) (lfp_fixed _ MF) x) X).
Qed.

(* [Other] tags all remaining relations, including the consumer. The key
   tags its result as a consumer fact. Both the producer bodies and the
   retained equations (including seeds and unmatched consumer rules) see
   the WHOLE component, including their own previous facts. *)
Record component := {
  Row : Type;
  Other : Type;
  Witness : nat -> Type;
  emit : forall i, Witness i -> Row;
  key : Row -> Other;
  enabled : ((Row + Other)%type -> Prop) -> forall i, Witness i -> Prop;
  retained : ((Row + Other)%type -> Prop) -> Other -> Prop;
  enabled_positive : forall p q, below p q -> forall i w, enabled p i w -> enabled q i w;
  retained_positive : positive retained
}.

Section Recursive.
  Variable c : component.
  Local Notation DB := ((Row c + Other c)%type -> Prop).
  Definition direct ids (s : DB) :=
    arms ids (enabled c s) (fun i w => key c (emit c i w)).
  Definition via_rows : DB -> Other c -> Prop := reuse (key c).
  Definition equations producers :=
    system (fun s => arms producers (enabled c s) (emit c)) (retained c).
  Definition expanded producers matched := equations producers (direct matched).
  Definition folded producers := equations producers via_rows.

  Lemma arms_positive {A} ids (head : forall i, Witness c i -> A) :
      positive (fun s => arms ids (enabled c s) head).
  Proof.
    intros p q U x [i [I [w [H E]]]]. exists i. split; [exact I|].
    exists w. split; [exact (enabled_positive c _ _ U i w H)|exact E].
  Qed.

  Lemma equations_positive ids extra : positive extra -> positive (equations ids extra).
  Proof.
    intros M p q U [a|b].
    - apply (arms_positive ids (emit c) p q U a).
    - intros [H|H]; [left; exact (retained_positive c p q U b H)|right; exact (M p q U b H)].
  Qed.

  Lemma expanded_positive ps ms : positive (expanded ps ms).
  Proof. apply equations_positive, arms_positive. Qed.

  Lemma folded_positive ps : positive (folded ps).
  Proof.
    apply equations_positive. intros p q U b [a [H K]]. exists a. split; [now apply U|exact K].
  Qed.

  (* Equality need not hold after one round or at an arbitrary closed
     state with surplus producer rows. At a fixed point the producer is
     exactly its defining union, even if this equation reads itself. *)
  Theorem projection_fixed_iff ps ms (cover : same_classes ps ms) s :
      fixed (expanded ps ms) s <-> fixed (folded ps) s.
  Proof.
    apply reuse_fixed. intros state b. rewrite projection_of_union.
    unfold direct, arms. unfold same_classes in cover. now setoid_rewrite cover.
  Qed.
End Recursive.

Definition projection_fold_law ps ms := forall c fact,
  lfp (expanded c ps ms) fact <-> lfp (folded c ps) fact.

Theorem projection_fold_sound ps ms : projection_coverage ps ms = true -> projection_fold_law ps ms.
Proof.
  intro C. apply projection_coverage_spec in C. intros c fact.
  exact (same_fixed_lfp _ _ (expanded_positive c ps ms) (folded_positive c ps)
           (projection_fixed_iff c ps ms C) fact).
Qed.

(* Necessity for a law uniform in the interpretations. Give each class
   its own distinguishable row and no retained contribution. *)
Definition separating : component.
Proof.
  refine {| Row := nat; Other := nat; Witness := fun _ => unit;
            emit := fun i _ => i; key := fun i => i;
            enabled := fun _ _ _ => True; retained := fun _ _ => False |}; firstorder.
Defined.

Lemma separating_arms ps ms i :
    (lfp (expanded separating ps ms) (inr i) <-> In i ms) /\
    (lfp (folded separating ps) (inr i) <-> In i ps).
Proof.
  assert (A : forall (ids : list nat) j,
      (exists k, In k ids /\ exists _ : unit, True /\ k = j) <-> In j ids).
  { intros ids j. split; [intros [k [I [_ [_ ->]]]]; exact I|].
    intro I. exists j. split; [exact I|now exists tt]. }
  split.
  - rewrite <- (lfp_fixed _ (expanded_positive separating ps ms) (inr i)).
    change (False \/ (exists k, In k ms /\ exists _ : unit, True /\ k = i) <-> In i ms).
    rewrite A. tauto.
  - pose proof (lfp_fixed _ (folded_positive separating ps)) as F.
    rewrite <- (F (inr i)).
    change (False \/ (exists j, lfp (folded separating ps) (inl j) /\ j = i) <-> In i ps).
    assert (R : forall j, lfp (folded separating ps) (inl j) <-> In j ps).
    { intro j. rewrite <- (F (inl j)). apply A. }
    split; [intros [L|[j [H ->]]]; [contradiction|now apply R]|].
    intro I. right. exists i. split; [now apply R|reflexivity].
Qed.

Theorem projection_coverage_iff ps ms : projection_coverage ps ms = true <-> projection_fold_law ps ms.
Proof.
  split; [apply projection_fold_sound|]. intro H. apply projection_coverage_spec. intro i.
  destruct (separating_arms ps ms i) as [D F]. rewrite <- F, <- D. symmetry. apply H.
Qed.

Example uncovered_producer :
    ~ lfp (expanded separating [0; 1] [0]) (inr 1) /\ lfp (folded separating [0; 1]) (inr 1).
Proof.
  destruct (separating_arms [0; 1] [0] 1) as [D F]. rewrite D, F. cbn. intuition discriminate.
Qed.

Print Assumptions projection_coverage_spec.
Print Assumptions projection_of_union.
Print Assumptions lfp_fixed.
Print Assumptions finite_lfp.
Print Assumptions system_fixed.
Print Assumptions reuse_fixed.
Print Assumptions same_fixed_lfp.
Print Assumptions projection_fixed_iff.
Print Assumptions projection_fold_sound.
Print Assumptions projection_coverage_iff.
Print Assumptions uncovered_producer.
