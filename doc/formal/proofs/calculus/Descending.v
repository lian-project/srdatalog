(* An acyclic search space can be exhausted without enumerating its state
   type. A ranking function supplies the bound. Prices and constraints may
   observe complete paths; this oracle does NOT merge prefixes. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Policy.
Import ListNotations.
Unset Implicit Arguments.

Record system (G A : Type) := {
  done : G -> bool;
  moves : G -> list A;
  after : G -> A -> G;
  height : G -> nat;
  decreases : forall g a, In a (moves g) -> height (after g a) < height g
}.
Arguments done {G A} _ _.
Arguments moves {G A} _ _.
Arguments after {G A} _ _ _.
Arguments height {G A} _ _.
Arguments decreases {G A} _ _ _ _.

Section Paths.
  Context {G A : Type} (P : system G A).
  Inductive path : G -> list A -> Prop :=
  | stop g : done P g = true -> path g []
  | step g a xs : In a (moves P g) -> path (after P g a) xs -> path g (a :: xs).

  Lemma bounded g xs : path g xs -> length xs <= height P g.
  Proof.
    intro T. induction T as [g E|g a xs I T IH]; [apply Nat.le_0_l|].
    pose proof (decreases P g a I). cbn. lia.
  Qed.
  Fixpoint enumerate n g : list (list A) :=
    (if done P g then [[]] else []) ++
    match n with
    | 0 => []
    | S k => flat_map (fun a => map (cons a) (enumerate k (after P g a))) (moves P g)
    end.
  Lemma terminal g (xs : list A) : In xs (if done P g then [[]] else []) <-> done P g = true /\ xs = [].
  Proof. destruct (done P g); cbn; intuition congruence. Qed.
  Lemma generated n g xs : In xs (enumerate n g) -> path g xs.
  Proof.
    revert g xs. induction n as [|n IH]; intros g xs I; cbn [enumerate] in I;
      apply in_app_iff in I as [Z|E]; try (apply terminal in Z as [D ->]; now constructor).
    - contradiction.
    - apply in_flat_map in E as [a [F B]]. apply in_map_iff in B as [ys [<- L]].
      constructor; [exact F|now apply IH].
  Qed.
  Lemma complete g xs : path g xs -> forall n, height P g <= n -> In xs (enumerate n g).
  Proof.
    intro T. induction T as [g E|g a xs I T IH]; intros n B.
    - destruct n; cbn [enumerate]; apply in_or_app; left; apply terminal; auto.
    - pose proof (decreases P g a I). destruct n as [|n]; [lia|].
      cbn [enumerate]. apply in_or_app. right. apply in_flat_map. exists a.
      split; [exact I|]. apply in_map, IH. lia.
  Qed.
  Definition paths g := enumerate (height P g) g.
  Theorem exact_paths g xs : In xs (paths g) <-> path g xs.
  Proof. split; [apply generated|intro T; apply complete; [exact T|reflexivity]]. Qed.

  Context (accept : list A -> bool) (price : list A -> nat).
  Definition before xs ys := price xs <=? price ys.
  Definition solve g := Policy.best before (filter accept (paths g)).
  Theorem sound g xs : solve g = Some xs -> path g xs /\ accept xs = true.
  Proof. intro E. apply Policy.best_member in E. now rewrite filter_In, exact_paths in E. Qed.
  Theorem optimal g xs : solve g = Some xs ->
      forall ys, path g ys -> accept ys = true -> price xs <= price ys.
  Proof.
    intros E ys T V. apply Nat.leb_le. change (before xs ys = true).
    eapply Policy.best_minimum; [| |exact E|rewrite filter_In, exact_paths; auto].
    - intros x y. unfold before. rewrite !Nat.leb_le. lia.
    - intros x y z. unfold before. rewrite !Nat.leb_le. lia.
  Qed.
  Theorem impossible g : solve g = None <-> forall xs, path g xs -> accept xs <> true.
  Proof.
    unfold solve. rewrite Policy.best_none. split.
    - intros E xs T V. assert (I : In xs (filter accept (paths g))) by
        (rewrite filter_In, exact_paths; auto). rewrite E in I. contradiction.
    - intro H. destruct (filter accept (paths g)) as [|xs rest] eqn:E; [reflexivity|].
      assert (I : In xs (filter accept (paths g))) by (rewrite E; now left).
      rewrite filter_In, exact_paths in I. exfalso. exact (H xs (proj1 I) (proj2 I)).
  Qed.
End Paths.

Print Assumptions bounded.
Print Assumptions exact_paths.
Print Assumptions sound.
Print Assumptions optimal.
Print Assumptions impossible.
