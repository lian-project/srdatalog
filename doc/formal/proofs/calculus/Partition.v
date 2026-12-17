From Stdlib Require Import List Bool Sorting.Permutation.
From Calculus Require Export Materialization.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Definition support {A} (xs : list A) (p : Facts A) := forall x, In x xs <-> p x = true.
Definition partitions {I} (scan : list I) (chunks : list (list I)) :=
  Permutation (concat chunks) scan.
Definition preserves_support {A} (f : list A -> list A) := forall xs x, In x (f xs) <-> In x xs.

Section Scan.
  Context {I A : Type} (emit : I -> list A).
  (* Chunks are logical occurrences, not worker IDs. A worker can handle
     several chunks. Adjacent forks can complete in either order. *)
  Fixpoint gather (collect : list A -> list A) (chunks : list (list I)) : Work unit (list A) :=
    match chunks with
    | [] => ready []
    | chunk :: rest => await (fork (task (fun _ => collect (flat_map emit chunk)))
                                  (gather collect rest))
                             (fun pair => ready (fst pair ++ snd pair))
    end.

  Lemma distribute scan chunks : partitions scan chunks ->
      Permutation (flat_map emit (concat chunks)) (flat_map emit scan).
  Proof.
    unfold partitions. intro P. induction P; cbn.
    - constructor.
    - now apply Permutation_app_head.
    - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
    - eapply Permutation_trans; eauto.
  Qed.

  Theorem bag scan chunks : partitions scan chunks ->
      Permutation (result tt (gather (fun xs => xs) chunks)) (flat_map emit scan).
  Proof.
    intro P. eapply Permutation_trans; [|exact (distribute scan chunks P)]. clear P.
    induction chunks as [|chunk rest IH]; cbn; [constructor|].
    rewrite flat_map_app. now apply Permutation_app_head.
  Qed.

  Theorem collected scan chunks collect (C : preserves_support collect) (P : partitions scan chunks) p :
      support (flat_map emit scan) p -> support (result tt (gather collect chunks)) p.
  Proof.
    intros H x. rewrite <- (H x). pose proof (bag scan chunks P) as E.
    assert (K : In x (result tt (gather collect chunks)) <->
                In x (result tt (gather (fun xs => xs) chunks))).
    { clear P E. induction chunks; cbn; [reflexivity|]. now rewrite !in_app_iff, (C _ x), IHchunks. }
    rewrite K. split; apply Permutation_in; [exact E|now symmetry].
  Qed.
End Scan.

Section Admission.
  Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
  Theorem local_distinct : preserves_support (nodup dec).
  Proof. intros xs x. apply nodup_In. Qed.

  Definition admit (known : Facts A) (xs : list A) :=
    filter (fun x => negb (known x)) (nodup dec xs).

  Theorem admission known old xs candidates : equiv known old -> support xs candidates ->
      batch (admit known xs) (minus candidates old) /\ apart old (minus candidates old).
  Proof.
    intros E H. split.
    - split; [apply NoDup_filter, NoDup_nodup|]. intro x. unfold admit, minus.
      now rewrite filter_In, nodup_In, (H x), E, andb_true_iff.
    - intros x K. apply andb_true_iff in K as [_ K]. now apply negb_true_iff.
  Qed.
End Admission.

Print Assumptions bag.
Print Assumptions collected.
Print Assumptions local_distinct.
Print Assumptions admission.
