(* Count memo entries and calls to the partial rule conclusion, not RAM
   operations. Neither user code, key equality, materialized proof trees,
   nor final replay is assumed constant time. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Import Schedule.
From Routes Require Policy.
From Calculus Require Import FiniteMemo DynamicProgramming.
Import ListNotations.
Unset Implicit Arguments.

Lemma flat_bound {X Y : Type} (f : X -> list Y) xs n :
    (forall x, In x xs -> length (f x) <= n) -> length (flat_map f xs) <= length xs * n.
Proof.
  intro H. induction xs as [|x xs IH]; [reflexivity|]. cbn. rewrite length_app.
  apply Nat.add_le_mono; [apply H; now left|apply IH; intros y E; apply H; now right].
Qed.
Lemma sum_bound {X : Type} (f : X -> nat) xs n :
    (forall x, In x xs -> f x <= n) -> list_sum (map f xs) <= length xs * n.
Proof.
  intro H. induction xs as [|x xs IH]; [reflexivity|]. cbn.
  apply Nat.add_le_mono; [apply H; now left|apply IH; intros y E; apply H; now right].
Qed.

Section Bounds.
  Context {G R A K : Type} (s : signature G R A K) (T : theory G R A) (H : laws s T).
  Local Notation width := (length (keys s)).
  Local Notation size := (length (goals s)).

  Lemma layer_width n g : length (table s T n g) <= width.
  Proof.
    destruct n as [|n]; [apply Nat.le_0_l|]. rewrite (layer s T H).
    unfold prune. rewrite <- (Nat.mul_1_r width). apply flat_bound.
    intros k _. unfold keep. destruct (Policy.best _ _); cbn; lia.
  Qed.
  Theorem memo_bound n :
      list_sum (map (fun g => length (table s T n g)) (goals s)) <= size * width.
  Proof. apply sum_bound. intros. apply layer_width. Qed.

  Lemma product_bound n gs : length (products (table s T n) gs) <= width ^ length gs.
  Proof.
    induction gs as [|g gs IH]; [reflexivity|]. cbn [products length Nat.pow].
    eapply Nat.le_trans; [apply (flat_bound _ _ (width ^ length gs))|].
    - intros p _. rewrite length_map. exact IH.
    - apply Nat.mul_le_mono_r, layer_width.
  Qed.

  Definition attempts n := list_sum (map (fun g =>
    list_sum (map (fun r => length (jobs T (table s T n) g r)) (rules s g))) (goals s)).
  Definition total_attempts := list_sum (map attempts (seq 0 (rounds s))).
  Context (max_rules arity : nat).
  Hypothesis rule_bound : forall g, length (rules s g) <= max_rules.
  Hypothesis arity_bound : forall g r gs, premises T g r = Some gs -> length gs <= arity.

  Lemma per_layer n : attempts n <= size * (max_rules * Nat.max 1 width ^ arity).
  Proof.
    apply sum_bound. intros g _. eapply Nat.le_trans; [|apply Nat.mul_le_mono_r, rule_bound].
    apply sum_bound. intros r _. unfold jobs. destruct (premises T g r) as [gs|] eqn:P.
    - eapply Nat.le_trans; [apply product_bound|].
      eapply Nat.le_trans; [apply Nat.pow_le_mono_l, Nat.le_max_r|].
      apply Nat.pow_le_mono_r; [lia|exact (arity_bound g r gs P)].
    - apply Nat.le_0_l.
  Qed.
  Theorem evaluation_bound : total_attempts <=
      rounds s * (size * (max_rules * Nat.max 1 width ^ arity)).
  Proof.
    unfold total_attempts. pose proof (sum_bound attempts (seq 0 (rounds s)) _
      (fun n _ => per_layer n)) as L. now rewrite length_seq in L.
  Qed.
End Bounds.

Print Assumptions layer_width.
Print Assumptions memo_bound.
Print Assumptions product_bound.
Print Assumptions evaluation_bound.
