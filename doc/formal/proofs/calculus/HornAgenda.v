From Stdlib Require Import List Bool PeanoNat Lia Sorting.Sorted.
From Calculus Require Import HornCounters HornSchedule.
Import ListNotations.
Unset Implicit Arguments.

(* A heap is observed through its multiplicities and delete-min. The
   subscriber traversal is projected onto each automatic rule; the driver
   slots are not observed and require no subscriptions. *)
Record cell := slot { count : nat; queued : nat; fired : nat }.
Definition state := nat -> cell.
Definition active (s : state) i := fired (s i) =? 0.
Definition waiting (s : state) i := queued (s i) =? 1.
Definition pop (s : state) i : state := fun j =>
  if Nat.eq_dec j i then slot (count (s j)) 0 1 else s j.
Section Indexed.
Variable rules : list HornReplay.rule.
Variable auto_ids : list nat.
Hypothesis bounded : valid rules auto_ids.
Definition initial : state := fun i =>
  let n := length (inputs rules i) in slot n (at_zero n) 0.
Definition consistent (k : list nat) (s : state) := forall i, In i auto_ids ->
  agenda_ok k (inputs rules i) (count (s i)) (queued (s i)) (fired (s i)).

Definition notify k x (s : state) : state := fun i =>
  let c := s i in
  match HornCounters.notify rules i k x (count c) with
  | Some (n, add) => slot n (queued c + add) (fired c)
  | None => c (* impossible for a tracked position by [paid] *)
  end.
Fixpoint feed xs k s := match xs with
  | [] => s
  | x :: tail => feed tail (x :: k) (notify k x s)
  end.

Lemma paid k s x i : consistent k s -> In i auto_ids ->
  exists n add, HornCounters.notify rules i k x (count (s i)) = Some (n, add) /\
    agenda_ok (learn k x) (inputs rules i) n (queued (s i) + add) (fired (s i)).
Proof.
  intros H I. specialize (H i I).
  pose proof (nth_error_nth' rules ([],[]) (bounded i I)) as E.
  destruct (nth i rules ([],[])) as [ps cs] eqn:P.
  unfold inputs in *. rewrite P in H |- *. cbn in H |- *.
  destruct (agenda_refinement _ _ _ _ _ x _ _ _ E H) as [n [a [N [A _]]]].
  exists n, a. auto.
Qed.
Lemma extensional k l ps : (forall x, In x k <-> In x l) ->
    HornCounters.missing k ps = HornCounters.missing l ps.
Proof.
  intro H. induction ps as [|x ps IH]; [reflexivity|]. cbn. rewrite IH.
  specialize (H x). destruct (in_dec Nat.eq_dec x k), (in_dec Nat.eq_dec x l); tauto.
Qed.
Lemma move k l s : (forall x, In x k <-> In x l) -> consistent k s -> consistent l s.
Proof.
  intros E H i I. specialize (H i I). unfold agenda_ok. rewrite <- (extensional k l _ E). exact H.
Qed.
Lemma insert k s x : consistent k s -> consistent (x :: k) (notify k x s).
Proof.
  intro H. apply move with (learn k x).
  - intro y. unfold learn. destruct (in_dec Nat.eq_dec x k); cbn; intuition congruence.
  - intros i I. destruct (paid k s x i H I) as [n [add [N A]]]. unfold notify. rewrite N. exact A.
Qed.
Lemma batch xs k s : consistent k s -> consistent (xs ++ k) (feed xs k s).
Proof.
  revert k s. induction xs as [|x xs IH]; intros k s H; [exact H|].
  apply move with (xs ++ x :: k); [|apply IH, insert, H].
  intro y. rewrite !in_app_iff. cbn. tauto.
Qed.
Lemma active_feed xs k s ids : filter (active (feed xs k s)) ids = filter (active s) ids.
Proof.
  revert k s. induction xs as [|x xs IH]; intros k s; [reflexivity|].
  cbn [feed]. rewrite IH. apply filter_ext. intro i. unfold active, notify.
  destruct (HornCounters.notify _ _ _ _ _); [destruct p|]; reflexivity.
Qed.

Lemma delete k s i : consistent k s -> In i auto_ids -> waiting s i = true ->
    consistent k (pop s i).
Proof.
  intros H I W j J. specialize (H j J). unfold pop. destruct (Nat.eq_dec j i) as [->|N]; [|exact H].
  apply Nat.eqb_eq in W. rewrite W in H. exact (proj2 (pop_ready _ _ _ _ H)).
Qed.
Lemma active_pop s i ids : filter (active (pop s i)) ids = drop i (filter (active s) ids).
Proof.
  induction ids as [|j ids IH]; [reflexivity|]. cbn [filter]. rewrite IH.
  unfold active, pop, drop. destruct (Nat.eq_dec j i) as [->|N];
    destruct (fired (s _) =? 0); cbn [remove fired];
    repeat match goal with |- context [Nat.eq_dec ?a ?b] => destruct (Nat.eq_dec a b) end;
    intuition congruence.
Qed.
Lemma pick k s : consistent k s ->
    find (waiting s) auto_ids = find (ready rules k) (filter (active s) auto_ids).
Proof.
  intro H. unfold consistent in H. clear bounded. induction auto_ids as [|i ids IH]; [reflexivity|].
  cbn [find filter]. assert (W : waiting s i = true <-> active s i = true /\ ready rules k i = true).
  { unfold waiting, active. rewrite !Nat.eqb_eq, ready_spec.
    exact (ready_iff _ _ _ _ _ (H i (or_introl eq_refl))). }
  rewrite IH by (intros j J; apply H; now right).
  destruct (waiting s i), (active s i); cbn [find]; destruct (ready rules k i); intuition congruence.
Qed.

Lemma minimum k s i : consistent k s -> StronglySorted le auto_ids ->
    (find (ready rules k) (filter (active s) auto_ids) = Some i <->
     In i auto_ids /\ waiting s i = true /\
       forall j, In j auto_ids -> waiting s j = true -> i <= j).
Proof.
  intros H O. rewrite <- (pick k s H). now apply find_least_ready.
Qed.

Fixpoint indexed fuel ds k s :=
  match fuel with
  | 0 => Done [] k (filter (active s) auto_ids ++ ds)
  | S n => match find (waiting s) auto_ids with
    | Some i => emit i (indexed n ds (advance rules k i)
                          (feed (outputs rules i) k (pop s i)))
    | None => match ds with
      | [] => Done [] k (filter (active s) auto_ids)
      | d :: tail => match HornSchedule.missing rules k d with
        | Some x => Blocked d x
        | None => emit d (indexed n tail (advance rules k d) (feed (outputs rules d) k s))
        end
      end
    end
  end.
Theorem simulation fuel ds k s : consistent k s ->
  indexed fuel ds k s = run rules fuel (filter (active s) auto_ids) ds k.
Proof.
  revert ds k s. induction fuel as [|n IH]; intros ds k s H; [reflexivity|].
  cbn [indexed run]. rewrite <- (pick k s H). destruct (find _ _) eqn:F.
  - apply find_some in F as [I W]. rewrite IH by (apply batch; now apply delete).
    now rewrite active_feed, active_pop.
  - destruct ds as [|d ds]; [reflexivity|]. destruct (HornSchedule.missing rules k d); [reflexivity|].
    rewrite IH by (now apply batch). now rewrite active_feed.
Qed.
Theorem initialized fuel ds seed :
  indexed fuel ds seed (feed seed [] initial) = run rules fuel auto_ids ds seed.
Proof.
  assert (H : consistent seed (feed seed [] initial)).
  { rewrite <- (app_nil_r seed) at 1. apply batch. intros i _. exact (proj1 (agenda_initial _)). }
  rewrite simulation by exact H. rewrite active_feed. f_equal.
  clear H bounded. induction auto_ids as [|i ids IH]; [reflexivity|]. cbn. now rewrite IH.
Qed.
End Indexed.

Definition solve rules ds seed :=
  let ids := automatic_ids rules ds in
  indexed rules ids (length ids + length ds) ds seed (feed rules seed [] (initial rules)).
Theorem equivalent rules ds seed : solve rules ds seed = schedule rules ds seed.
Proof.
  unfold solve, schedule. apply initialized. intros i I.
  apply filter_In in I as [I _]. apply in_seq in I. lia.
Qed.
Print Assumptions paid.
Print Assumptions batch.
Print Assumptions pick.
Print Assumptions minimum.
Print Assumptions simulation.
Print Assumptions equivalent.
