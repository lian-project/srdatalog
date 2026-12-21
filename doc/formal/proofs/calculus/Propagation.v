From Stdlib Require Import List Bool.
From Calculus Require Import FiniteClosure.
From Routes Require Import Diagonal.
Unset Implicit Arguments.

(* Fix the unchanged columns of a recursive row. The seed and guard can
   depend on that key; the frozen edge is oriented from old to new point. *)
Section Propagation.
  Context {V : Type} (domain : list V).
  Hypothesis complete : forall v, In v domain.
  Variable edge : V -> V -> bool.
  Variable allow : Facts V.
  Definition enabled y x := edge y x = true /\ allow x = true.
  Definition step (p : Facts V) : Facts V := fun x =>
    allow x && existsb (fun y => p y && edge y x) domain.
  Definition propagate := close domain step.

  Lemma step_iff p x : step p x = true <-> exists y, p y = true /\ enabled y x.
  Proof.
    unfold step, enabled. rewrite andb_true_iff, existsb_exists. split.
    - intros [A [y [_ H]]]. apply andb_true_iff in H. exists y. tauto.
    - intros [y [P [E A]]]. split; [exact A|]. exists y. rewrite P, E. auto.
  Qed.

  Lemma step_monotone : monotone step.
  Proof.
    intros p q U x H. apply step_iff in H as [y [P E]].
    apply step_iff. exists y. auto.
  Qed.

  (* The empty path keeps every seed, even a seed outside the allow mask. *)
  Theorem guarded_paths seed x : propagate seed x = true <->
      exists y, seed y = true /\ reaches enabled y x.
  Proof.
    split.
    - unfold propagate, close. generalize (S (length domain)). intro n.
      revert x. induction n as [|n IH]; intros x H; [discriminate|].
      change (G seed step (reference seed step n) x = true) in H.
      unfold G, union in H. rewrite !orb_true_iff in H.
      destruct H as [H|[H|H]]; [now apply IH|exists x; split; [exact H|now left]|].
      apply step_iff in H as [z [Z E]]. destruct (IH z Z) as [y [Y R]].
      exists y. split; [exact Y|]. right. destruct R as [->|R]; eauto using single, extend.
    - intros [y [Y R]]. destruct (close_least domain complete step step_monotone seed)
        as [[Seed Step] _]. unfold propagate. apply Seed in Y.
      destruct R as [->|R]; [exact Y|]. induction R as [a b E|a b c P IH E].
      + apply Step, step_iff. exists a. auto.
      + apply Step, step_iff. exists b. auto.
  Qed.

  Theorem switch_after_prefix seed prefix : sub seed prefix -> sub prefix (propagate seed) ->
      equiv (propagate prefix) (propagate seed).
  Proof. apply (restart domain complete step step_monotone). Qed.
End Propagation.

Section Paths.
  Context {V : Type} (domain : list V).
  Hypothesis complete : forall v, In v domain.
  Variable edge : V -> V -> bool.
  Definition arc x y := edge x y = true.

  (* Seed with one edge. Unlike guarded_paths, there is no empty path. *)
  Lemma seeded_paths x y :
      propagate domain edge (fun _ => true) (edge x) y = true <-> path arc x y.
  Proof.
    split.
    - rewrite (guarded_paths domain complete). intros [z [E R]].
      assert (P : path arc x z) by (apply single; exact E).
      destruct R as [->|R]; [exact P|].
      induction R as [a b [A _]|a b c Q IH [A _]]; eauto using extend.
    - intro P. induction P as [a b A|a b c P IH A].
      + exact (extensive domain complete _ (step_monotone domain complete edge (fun _ => true))
                 (edge a) b A).
      + apply (saturated domain complete _ (step_monotone domain complete edge (fun _ => true))).
        apply (step_iff domain complete). exists b. unfold enabled. auto.
  Qed.
End Paths.

Lemma reverse_path {V : Type} (e : V -> V -> Prop) x y :
    path e x y -> path (fun u v => e v u) y x.
Proof.
  intro P. induction P as [a b A|a b c P IH A]; [now apply single|].
  eapply concatenate; [apply single; exact A|exact IH].
Qed.

(* Changing the first column fixes y and traverses the transpose from y.
   Changing the second fixes x and traverses the original graph from x. *)
Definition paths {V : Type} (domain : list V) (edge : V -> V -> bool) (left : bool) x y :=
  if left then propagate domain (fun u v => edge v u) (fun _ => true) (fun u => edge u y) x
  else propagate domain edge (fun _ => true) (edge x) y.

Theorem positive_paths {V : Type} (domain : list V) (complete : forall v, In v domain)
    (edge : V -> V -> bool) left x y : paths domain edge left x y = true <-> path (arc edge) x y.
Proof.
  destruct left; unfold paths; [|apply seeded_paths, complete].
  rewrite (seeded_paths domain complete (fun u v => edge v u) y x).
  split; intro P; exact (reverse_path _ _ _ P).
Qed.

Theorem cycle_members {V : Type} (domain : list V) (complete : forall v, In v domain)
    (dec : forall x y : V, {x = y} + {x <> y}) (edge : V -> V -> bool) left x :
    paths domain edge left x x = true <-> nontrivial (arc edge) x \/ arc edge x x.
Proof. rewrite (positive_paths domain complete). apply diagonal_iff, dec. Qed.

Print Assumptions step_iff.
Print Assumptions step_monotone.
Print Assumptions guarded_paths.
Print Assumptions switch_after_prefix.
Print Assumptions seeded_paths.
Print Assumptions reverse_path.
Print Assumptions positive_paths.
Print Assumptions cycle_members.
