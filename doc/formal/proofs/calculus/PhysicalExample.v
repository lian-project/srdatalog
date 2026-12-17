From Stdlib Require Import List Bool PeanoNat Sorting.Permutation.
From Calculus Require Import Publication Layouts Positive.
From Calculus Require ClosureExample.
Import ListNotations.
Module C := ClosureExample.
Set Universe Polymorphism.

(* A full bitmap paired with an incrementally maintained even-row view,
   and a separate, rebuilt, linear delta index. *)
Definition evens := materialized (selection Nat.even) (@rows nat).
Definition full := together bitmap evens.
Definition recent := @rows nat.
Definition probe := throughLeft bitmap evens bitTest.
Definition Snapshot := Image nat (list bool * list nat) (list nat).
Definition chunks := [[3;4]; []; [0;1;2]].
Lemma partitioned : partitions C.domain chunks.
Proof. exact (Permutation_app_comm [3;4] [0;1;2]). Qed.

Definition enabled (p d : Facts nat) (w : @Witness nat) :=
  forallb p (reads w) && existsb d (reads w).
Definition emit (v : Snapshot) (i : nat) :=
  map (fun _ => i) (filter (enabled (readIndex probe (fst v))
    (readIndex linear (snd (snd v)))) (C.rules i)).

Lemma extensional p d p' d' : equiv p p' -> equiv d d' -> forall w,
    enabled p d w = enabled p' d' w.
Proof.
  intros P D w. unfold enabled.
  assert (H : forall xs, forallb p xs = forallb p' xs /\ existsb d xs = existsb d' xs).
  { intro xs. induction xs as [|x xs [L R]]; [now split|]. cbn. now rewrite P, D, L, R. }
  destruct (H (reads w)) as [L R]. now rewrite L, R.
Qed.

Theorem implements : realizes full recent (delta C.rules) C.domain emit.
Proof.
  intros s v [F [_ D]] x. unfold emit, delta. rewrite in_flat_map, existsb_exists.
  pose proof (extensional _ _ _ _ (Materialization.reads probe _ _ F)
    (Materialization.reads linear _ _ D)) as E.
  split.
  - intros [i [_ H]]. apply in_map_iff in H as [w [-> H]].
    apply filter_In in H as [W K]. exists w. split; [exact W|]. now rewrite E in K.
  - intros [w [W H]]. exists x. split.
    + destruct x as [|[|[|[|[|x]]]]]; cbn in W |- *; tauto.
    + apply in_map_iff. exists w. split; [reflexivity|]. apply filter_In. now rewrite E.
Qed.

Definition plan := prepare full recent emit probe Nat.eq_dec chunks (nodup Nat.eq_dec).
Theorem all_interleavings i s v n w : invariant C.seed (derive C.rules) i s ->
    refines full recent s v -> trace tt (plan v) n (ready w) ->
    invariant C.seed (derive C.rules) (S i) (advance (delta C.rules) s) /\
    refines full recent (advance (delta C.rules) s) w /\
    (fst (snd w) = [] -> least C.seed (derive C.rules) (fst (advance (delta C.rules) s))).
Proof.
  exact (recursive_step full recent (delta C.rules) C.domain emit probe Nat.eq_dec chunks
    (nodup Nat.eq_dec) implements partitioned (local_distinct Nat.eq_dec) C.seed (derive C.rules)
    (positive C.rules) (cover_delta C.rules) i s v n w).
Qed.

Definition initialImage := result tt (initialize full recent [0]).
Theorem complete :
    (exists k w, execution plan initialImage k w /\ k <= 6) /\
    (forall k w, execution plan initialImage k w -> stable full recent C.seed (derive C.rules) w).
Proof.
  assert (B : batch [0] C.seed).
  { split; [constructor; [intro H; inversion H|constructor]|]. intros [|x]; cbn; intuition congruence. }
  exact (from_load full recent (delta C.rules) C.domain emit probe Nat.eq_dec chunks
    (nodup Nat.eq_dec) implements partitioned (local_distinct Nat.eq_dec) C.seed (derive C.rules)
    (positive C.rules) (cover_delta C.rules) C.domain C.finite (no_ground C.rules) [0] B).
Qed.

Definition stepImage v := result tt (plan v).
Definition firstRound := stepImage initialImage.
Definition secondRound := stepImage firstRound.
Definition finalImage := stepImage secondRound.

Example publication_sequence :
  snd firstRound = ([1;2], [1;2]) /\ snd secondRound = ([3], [3]) /\
  snd finalImage = ([], []) /\ snd (fst finalImage) = [0;2] /\
  filter (readIndex probe (fst finalImage)) C.domain = [0;1;2;3].
Proof. repeat split; reflexivity. Qed.

Example overlapping_witnesses : emit firstRound 3 = [3;3] /\ fst (snd secondRound) = [3].
Proof. split; reflexivity. Qed.

Example incomplete_scan : ~ partitions C.domain [[0;1;2];[4]].
Proof. intro P. apply Permutation_length in P. discriminate. Qed.
Example repeated_scan : ~ partitions C.domain [[0;1;2];[2;3;4]].
Proof. intro P. apply Permutation_length in P. discriminate. Qed.

(* The right branch may finish first, but cannot release the consumer. *)
Definition waitBoth : Work unit nat := await (fork (task (fun _ => 7)) (task (fun _ => 2)))
  (fun t => ready (fst t - snd t)).
Example right_first : trace tt waitBoth 4 (ready 5).
Proof.
  eapply next; [apply waiting, onRight, perform|].
  eapply next; [apply waiting, onLeft, perform|].
  eapply next; [apply waiting, join|]. eapply next; [apply resume|]. apply idle.
Qed.
Example no_early_join n v : trace tt waitBoth n (ready v) -> n = 4 /\ v = 5.
Proof. intro T. destruct (completed _ _ _ _ T). now split. Qed.

Print Assumptions implements.
Print Assumptions all_interleavings.
Print Assumptions complete.
Print Assumptions publication_sequence.
Print Assumptions overlapping_witnesses.
Print Assumptions right_first.
Print Assumptions no_early_join.
