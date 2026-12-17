(* The planner's fixed point ranges over implementations, NOT over rows
   of the input query. Reuse the actual ordered, partial replay judgment.
   A table is a family of sets, ordered by pointwise implication. *)
From Stdlib Require Import List PeanoNat.
From Routes Require Import Schedule.
Import ListNotations.
Unset Implicit Arguments.

Definition subset {G A : Type} (X Y : G -> A -> Prop) :=
  forall g a, X g a -> Y g a.

Section Collecting.
  Context {G R A : Type} (T : theory G R A).
  Definition collect g a := exists d, replay T d g = Some a.
  Definition step (X : G -> A -> Prop) g a :=
    exists r gs args, premises T g r = Some gs /\ Forall2 X gs args /\
                      conclude T g r args = Some a.

  Lemma monotone X Y : subset X Y -> subset (step X) (step Y).
  Proof.
    intros S g a [r [gs [args [P [H C]]]]]. exists r,gs,args. split; [exact P|].
    split; [|exact C]. clear P C. induction H; constructor; auto.
  Qed.

  Lemma witnesses gs args : Forall2 collect gs args ->
      exists ds, children (replay T) ds gs = Some args.
  Proof.
    intro H. induction H as [|g a gs args [d E] _ [ds F]].
    - now exists [].
    - exists (d :: ds). cbn. now rewrite E, F.
  Qed.

  Theorem unfolding g a : collect g a <-> step collect g a.
  Proof.
    split.
    - intros [[r ds] E]. cbn in E. destruct (premises T g r) as [gs|] eqn:P; [|discriminate].
      destruct (children (replay T) ds gs) as [args|] eqn:H; [|discriminate].
      exists r,gs,args. split; [exact P|]. split; [|exact E].
      apply (children_sound T collect ds); [|exact H]. apply Forall_forall.
      intros d _ h b F. now exists d.
    - intros [r [gs [args [P [H C]]]]]. destruct (witnesses gs args H) as [ds D].
      exists (node r ds). cbn. now rewrite P, D.
  Qed.

  (* Park induction. A cycle with no finite proof cannot supply a plan. *)
  Theorem least X : subset (step X) X -> subset collect X.
  Proof.
    intros H g a [d E]. assert (S : forall r, rule_sound T X r).
    { intros r h gs args b P L C. apply H. exists r,gs,args. auto. }
    exact (replay_sound T X S d g a E).
  Qed.

  Fixpoint iterate (n : nat) : G -> A -> Prop :=
    match n with 0 => fun _ _ => False | S m => step (iterate m) end.

  Lemma increasing n : subset (iterate n) (iterate (S n)).
  Proof. induction n; [intros g a E; contradiction|now apply monotone]. Qed.

  Lemma later n m : n <= m -> subset (iterate n) (iterate m).
  Proof.
    intro H. induction H as [|m _ IH]; [intros g a E; exact E|].
    intros g a E. apply (increasing m), IH, E.
  Qed.

  (* No finite branching assumption on rules. Each application has a
     finite list of premises, so all its children fit in one finite stage. *)
  Theorem finite_proof g a : collect g a <-> exists n, iterate n g a.
  Proof.
    split.
    - apply (least (fun h x => exists n, iterate n h x)).
      intros h x [r [gs [args [P [L C]]]]].
      assert (M : exists n, Forall2 (iterate n) gs args).
      { clear P C. induction L as [|k b ks bs [i I] _ [j J]].
        - exists 0. constructor.
        - exists (Nat.max i j). constructor.
          + exact (later i _ (Nat.le_max_l i j) k b I).
          + clear I. induction J; constructor; auto. eapply later; [apply Nat.le_max_r|eassumption]. }
      destruct M as [n N]. exists (S n). exists r,gs,args. auto.
    - intros [n H]. revert g a H. induction n as [|n IH]; intros g a H; [contradiction|].
      apply unfolding. exact (monotone _ _ IH g a H).
  Qed.
End Collecting.

(* D g x y: at g, x may replace y. It is not necessarily a total order.
   Upward closure describes what a set covers, NOT what can be emitted. *)
Section Dominance.
  Context {G A : Type} (D : G -> A -> A -> Prop).
  Definition up (X : G -> A -> Prop) g y := exists x, X g x /\ D g x y.
  Definition reflexive := forall g x, D g x x.
  Definition transitive := forall g x y z, D g x y -> D g y z -> D g x z.

  Lemma up_monotone X Y : subset X Y -> subset (up X) (up Y).
  Proof. intros H g y [x [E L]]. exists x. split; auto. Qed.
  Lemma extensive : reflexive -> forall X, subset X (up X).
  Proof. intros H X g x E. exists x. auto. Qed.
  Lemma flatten : transitive -> forall X, subset (up (up X)) (up X).
  Proof. intros H X g z [y [[x [E L]] M]]. exists x. split; [exact E|eapply H; eauto]. Qed.

  Inductive replaces : list G -> list A -> list A -> Prop :=
  | empty : replaces [] [] []
  | more : forall g x y gs xs ys, D g x y -> replaces gs xs ys ->
                                  replaces (g::gs) (x::xs) (y::ys).

  Lemma represent X gs ys : Forall2 (up X) gs ys ->
      exists xs, Forall2 X gs xs /\ replaces gs xs ys.
  Proof.
    intro H. induction H as [|g y gs ys [x [E L]] _ [xs [U V]]].
    - exists []. split; constructor.
    - exists (x::xs). split; constructor; assumption.
  Qed.
End Dominance.

Section Simulation.
  Context {G R A : Type} (T : theory G R A) (D : G -> A -> A -> Prop).
  (* Require definedness in only one direction: a legal old use must not
     break. This is a local, sufficient, not necessary, condition. *)
  Definition compatible := forall g r gs xs ys b,
    premises T g r = Some gs -> replaces D gs xs ys -> conclude T g r ys = Some b ->
    exists a, conclude T g r xs = Some a /\ D g a b.

  (* Continuations are finite stacks of rule applications with fixed
     siblings. Forall2 records arity, and permits even unreachable siblings. *)
  Inductive context : G -> G -> (A -> option A) -> Prop :=
  | hole : forall g, context g g (@Some A)
  | frame : forall g h k r left right xs ys f,
      premises T h r = Some (left ++ g :: right) ->
      Forall2 (fun _ _ => True) left xs -> Forall2 (fun _ _ => True) right ys ->
      context h k f -> context g k (fun x =>
        match conclude T h r (xs ++ x :: ys) with Some a => f a | None => None end).

  Theorem contextual (I : reflexive D) (L : compatible) g k f : context g k f ->
      forall x y b, D g x y -> f y = Some b -> exists a, f x = Some a /\ D k a b.
  Proof.
    assert (siblings : forall gs xs, Forall2 (fun _ _ => True) gs xs -> replaces D gs xs xs).
    { intros gs xs H. induction H; constructor; auto. }
    intro H. induction H as [g|g h k r l t xs ys f P X Y _ IH]; intros x y b B E.
    - injection E as <-. exists x. auto.
    - destruct (conclude T h r (xs ++ y :: ys)) as [q|] eqn:C; [|discriminate].
      assert (A0 : replaces D (l ++ g :: t) (xs ++ x :: ys) (xs ++ y :: ys)).
      { clear P C. induction X; cbn; constructor; auto. }
      destruct (L h r _ _ _ q P A0 C) as [p [F Z]]. rewrite F. exact (IH p q b Z E).
  Qed.

  Lemma simulate (L : compatible) X : subset (step T (up D X)) (up D (step T X)).
  Proof.
    intros g b [r [gs [ys [P [H C]]]]]. destruct (represent D X gs ys H) as [xs [F B]].
    destruct (L g r gs xs ys b P B C) as [a [E Z]]. exists a. split; [|exact Z].
    exists r,gs,xs. auto.
  Qed.

  Definition abstract_step X := up D (step T X).

  (* Backward completeness for the closure operator. Forgetting dominated
     plans before a rule does not change the abstract result after it. *)
  Theorem complete (I : reflexive D) (B : transitive D) (L : compatible) X g a :
      abstract_step (up D X) g a <-> abstract_step X g a.
  Proof.
    split; intro H.
    - apply (flatten D B). exact (up_monotone D _ _ (simulate L X) g a H).
    - exact (up_monotone D _ _ (monotone T _ _ (extensive D I X)) g a H).
  Qed.

  Theorem abstract_fixed (I : reflexive D) (B : transitive D) (L : compatible) g a :
      abstract_step (up D (collect T)) g a <-> up D (collect T) g a.
  Proof.
    rewrite (complete I B L). unfold abstract_step, up. split; intros [b [E F]];
      exists b; split; [now apply unfolding|exact F|now apply unfolding|exact F].
  Qed.

  (* Least among closed abstract invariants, pointwise, without extensionality. *)
  Theorem abstract_least (I : reflexive D) X : subset (up D X) X ->
      subset (abstract_step X) X -> subset (up D (collect T)) X.
  Proof.
    intros U V. assert (E : subset (collect T) X).
    { apply least. intros g a H. apply V. exact (extensive D I (step T X) g a H). }
    intros g a H. exact (U g a (up_monotone D _ _ E g a H)).
  Qed.

  (* The certificate is a pre-fixed point MODULO dominance. No assumption
     about discovery order, termination of enumeration, or acyclicity. *)
  Theorem coverage (B : transitive D) (L : compatible) M :
      subset (step T M) (up D M) -> subset (collect T) (up D M).
  Proof.
    intro H. apply least. intros g b E. apply (flatten D B).
    exact (up_monotone D _ _ H g b (simulate L M g b E)).
  Qed.
End Simulation.

Print Assumptions monotone.
Print Assumptions unfolding.
Print Assumptions least.
Print Assumptions finite_proof.
Print Assumptions up_monotone.
Print Assumptions extensive.
Print Assumptions flatten.
Print Assumptions contextual.
Print Assumptions complete.
Print Assumptions abstract_fixed.
Print Assumptions abstract_least.
Print Assumptions coverage.
