From Stdlib Require Import List PeanoNat Sorting.Permutation.
From Calculus Require HornTrace HornSchedule HornAgenda.
Import ListNotations.
Unset Implicit Arguments.

(* Parallel lists of surviving identities, in read order. An identity is a
   clause position, never a relation name. A gap can contain any number of
   other clauses. A request can repeat an identity, e.g. a lookup and its
   later expansion. No request may silently name a removed occurrence. *)
Fixpoint lookup (keys values : list nat) (i : nat) : option nat :=
  match keys, values with
  | k :: ks, v :: vs => if Nat.eq_dec i k then Some v else lookup ks vs i
  | _, _ => None
  end.
Definition translate keys values requests := map (lookup keys values) requests.
Definition follow hs ns j :=
  match j with Some i => lookup hs ns i | None => None end.

Lemma absent ks vs i : ~ In i ks -> lookup ks vs i = None.
Proof.
  revert vs. induction ks as [|k ks IH]; intros [|v vs] N; try reflexivity.
  cbn. destruct (Nat.eq_dec i k) as [->|_]; [now contradict N; left|].
  apply IH. intro I. apply N. now right.
Qed.

Lemma outside k ks v vs requests : ~ In k ks -> incl requests ks ->
  translate (k :: ks) (v :: vs) requests = translate ks vs requests.
Proof.
  intros N I. apply map_ext_in. intros i H. cbn. destruct (Nat.eq_dec i k);
    [subst; contradiction N; now apply I|reflexivity].
Qed.

(* Whole reads do not require a dictionary at all: the hole is already
   permuted. This also gives totality for requests in the retained list. *)
Theorem whole ks vs : NoDup ks -> length ks = length vs ->
  translate ks vs ks = map (@Some nat) vs.
Proof.
  revert vs. induction ks as [|k ks IH]; intros [|v vs] D L; try discriminate; [reflexivity|].
  inversion D as [|? ? N T]; subst.
  change (lookup (k :: ks) (v :: vs) k :: translate (k :: ks) (v :: vs) ks =
          Some v :: map (@Some nat) vs).
  rewrite outside by (assumption || apply incl_refl).
  cbn [lookup]. destruct (Nat.eq_dec k k); [|contradiction].
  f_equal. apply IH; [exact T|now injection L].
Qed.

(* The intermediate positions must be distinct. Relation names need not
   be distinct. Transport each selector once at each boundary, or directly
   to the final table; unknown selectors fail on both paths. *)
Theorem compose ks hs ns i : NoDup hs -> length ks = length hs -> length hs = length ns ->
  follow hs ns (lookup ks hs i) = lookup ks ns i.
Proof.
  revert hs ns. induction ks as [|k ks IH]; intros [|h hs] [|n ns] D L M;
    try discriminate; try reflexivity.
  inversion D as [|? ? N T]; subst. cbn [lookup].
  destruct (Nat.eq_dec i k) as [->|_].
  - cbn. now destruct (Nat.eq_dec h h).
  - injection L as L. injection M as M. rewrite <- (IH hs ns T L M).
    destruct (lookup ks hs i) as [j|] eqn:E; [|reflexivity].
    cbn. destruct (Nat.eq_dec j h) as [->|_]; [|reflexivity].
    exfalso. apply N. clear -E. revert hs E. induction ks as [|k ks IH]; intros [|v vs] E; try discriminate.
    cbn in E. destruct (Nat.eq_dec i k); [injection E as E; now left|right; now apply IH].
Qed.

Corollary steps ks hs ns requests : NoDup hs -> length ks = length hs -> length hs = length ns ->
  map (follow hs ns) (translate ks hs requests) = translate ks ns requests.
Proof.
  intros D L M. unfold translate. rewrite map_map. apply map_ext. intro i. now apply compose.
Qed.

(* Whole-atom crossing supplies the ordered source keys. Separating guards
   after scheduling is just a further filter, never a renumbering of keys. *)
Theorem crossing rules ds seed t result keep hs : HornSchedule.valid rules ds -> NoDup ds ->
  HornAgenda.solve rules ds seed = HornSchedule.Done t result [] ->
  length (filter keep ds) = length hs ->
  let ids := filter keep (filter (HornTrace.marked ds) t) in
  translate ids hs ids = map (@Some nat) hs.
Proof.
  intros V D S L. cbn zeta. rewrite (proj1 (proj2 (HornTrace.order_certificate _ _ _ _ _ V D S))).
  apply whole; [now apply NoDup_filter|exact L].
Qed.

(* The target can refine one occurrence into two physical reads. Owner
   maps in the opposite direction from a step selector. It need not be
   injective: consulting it must not coalesce the physical read paths. *)
Definition owner (fresh delta i : nat) := if Nat.eq_dec i fresh then delta else i.
Fixpoint first (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => x :: remove Nat.eq_dec x (first rest)
  end.

Lemma first_distinct xs : NoDup xs -> first xs = xs.
Proof.
  induction xs as [|x xs IH]; intro D; [reflexivity|].
  inversion D as [|? ? N T]; subst. cbn [first]. now rewrite IH, notin_remove.
Qed.

Lemma unchanged fresh delta xs : ~ In fresh xs -> map (owner fresh delta) xs = xs.
Proof.
  intro N. rewrite <- (map_id xs) at 2. apply map_ext_in.
  intros x X. unfold owner. destruct (Nat.eq_dec x fresh); congruence.
Qed.

(* The first read is the key scan. The second read may be at any
   boundary of the remaining ordered reads. Its ID is private. *)
Theorem split fresh delta before after :
  NoDup (delta :: before ++ after) -> ~ In fresh (delta :: before ++ after) ->
  let paths := delta :: before ++ fresh :: after in
  let sources := map (owner fresh delta) paths in
  sources = delta :: before ++ delta :: after /\
  first sources = delta :: before ++ after.
Proof.
  intros D N. cbn zeta. inversion D as [|? ? M T]; subst.
  cbn in N. rewrite in_app_iff in N. rewrite in_app_iff in M.
  assert (E : map (owner fresh delta) (delta :: before ++ fresh :: after) =
              delta :: before ++ delta :: after).
  { cbn [map]. rewrite map_app. cbn [map]. rewrite !unchanged by tauto.
    unfold owner. destruct (Nat.eq_dec delta fresh); [exfalso; tauto|].
    destruct (Nat.eq_dec fresh fresh); congruence. }
  split; [exact E|]. rewrite E. cbn [first].
  assert (U : NoDup (before ++ delta :: after)).
  { apply (Permutation_NoDup (Permutation_middle before after delta)). exact D. }
  rewrite first_distinct by exact U. rewrite remove_app, notin_remove by tauto.
  cbn [remove]. destruct (Nat.eq_dec delta delta); [now rewrite notin_remove by tauto|contradiction].
Qed.

(* The online implementation borrows two slices of the required order.
   A later lookup or a payload re-read consumes no additional selector. *)
Definition unseen seen x := if in_dec Nat.eq_dec x seen then false else true.
Fixpoint accepts (seen todo reads : list nat) : bool :=
  match reads with
  | [] => match todo with [] => true | _ => false end
  | x :: tail =>
      if unseen seen x then
        match todo with
        | [] => false
        | y :: ys => if Nat.eq_dec x y then accepts (seen ++ [x]) ys tail else false
        end
      else accepts seen todo tail
  end.

Lemma skip_seen seen x xs :
  filter (unseen seen) (remove Nat.eq_dec x xs) =
  filter (unseen (seen ++ [x])) xs.
Proof.
  induction xs as [|y ys IH]; [reflexivity|].
  cbn [remove]. destruct (Nat.eq_dec x y) as [->|N].
  - assert (H : unseen (seen ++ [y]) y = false).
    { unfold unseen. destruct (in_dec _ _ _); [reflexivity|].
      exfalso. apply n. apply in_or_app. now right; left. }
    cbn [filter]. now rewrite H.
  - assert (H : unseen (seen ++ [x]) y = unseen seen y).
    { unfold unseen. destruct (in_dec _ _ _) as [A|A], (in_dec _ _ _) as [B|B];
        try reflexivity; rewrite in_app_iff in A; cbn in A; tauto. }
    cbn [filter]. now rewrite H, IH.
Qed.

Theorem replay_order reads seen todo :
  accepts seen todo reads = true <-> filter (unseen seen) (first reads) = todo.
Proof.
  revert seen todo. induction reads as [|x xs IH]; intros seen todo.
  - destruct todo; cbn; intuition discriminate.
  - cbn [accepts first filter]. rewrite skip_seen.
    destruct (unseen seen x) eqn:U.
    + destruct todo as [|y ys]; [intuition discriminate|].
      destruct (Nat.eq_dec x y) as [->|N]; [rewrite IH|]; intuition congruence.
    + unfold unseen in U. destruct (in_dec Nat.eq_dec x seen) as [X|X]; [|discriminate].
      rewrite IH. assert (E : forall ys, filter (unseen (seen ++ [x])) ys = filter (unseen seen) ys).
      { intro ys. apply filter_ext. intro y. unfold unseen.
        destruct (in_dec _ _ _) as [A|A], (in_dec _ _ _) as [B|B]; try reflexivity;
          rewrite in_app_iff in A; cbn in A; intuition congruence. }
      now rewrite E.
Qed.

Corollary replay_first reads order : accepts [] order reads = true <-> first reads = order.
Proof.
  rewrite replay_order.
  assert (E : forall ys, filter (unseen []) ys = ys) by
    (intro ys; induction ys; cbn; congruence).
  now rewrite E.
Qed.

(* A price can be reused for every accepted replay exactly when it
   factors through first reads on the reachable valuations. In general
   the planner must ask for the price of the valuation it will emit. *)
From Calculus Require Import Determinacy.

Theorem reuse_iff {V C : Type} (legal : V -> Prop)
    (reads : V -> list nat) (price : V -> C) :
  (forall v w, legal v -> legal w ->
     accepts [] (first (reads v)) (reads w) = true -> price v = price w) <->
  determines legal (fun v => first (reads v)) eq price eq.
Proof.
  unfold determines. split; intros H v w L M E.
  - apply (H v w L M), replay_first. now symmetry.
  - apply (H v w L M). symmetry. now apply replay_first.
Qed.

Example read_count_not_determined :
  ~ determines (fun _ => True) first eq (@length nat) eq.
Proof.
  intro H. specialize (H [0;1] [0;1;1] I I eq_refl). discriminate.
Qed.

Print Assumptions reuse_iff.
Print Assumptions read_count_not_determined.
Print Assumptions replay_order.
Print Assumptions replay_first.
Print Assumptions split.
Print Assumptions whole.
Print Assumptions compose.
Print Assumptions steps.
Print Assumptions crossing.
