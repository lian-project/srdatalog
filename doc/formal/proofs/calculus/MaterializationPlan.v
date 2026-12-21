From Stdlib Require Import List Sorting.Permutation Arith.PeanoNat.
From Calculus Require Import Partition Factorization.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A hole is a scheduled occurrence, not a rule name. O includes the
   admission owner. The denotations below refer to one fixed snapshot. *)
Section Sharing.
  Context {H W L O : Type} (ordinary : H -> list O) (holes : list H)
          (prefix : list W) (live : W -> L) (suffix : H -> L -> list O).

  (* The live columns must suffice for every branch in this group.
     They need not distinguish witnesses. The buffer keeps duplicates. *)
  Hypothesis cut : forall h, In h holes ->
    Permutation (flat_map (fun w => suffix h (live w)) prefix) (ordinary h).

  Theorem shared buffer : Permutation buffer (map live prefix) ->
      Permutation (flat_map (fun h => flat_map (suffix h) buffer) holes)
                  (flat_map ordinary holes).
  Proof.
    intro B. apply per_input. intros h Hh.
    eapply Permutation_trans; [|exact (cut h Hh)].
    pose proof (distribute (suffix h) (map live prefix) [buffer]) as D.
    unfold partitions in D. cbn in D. rewrite app_nil_r in D.
    eapply Permutation_trans; [exact (D B)|].
    clear D B cut. induction prefix; cbn; [constructor|now apply Permutation_app_head].
  Qed.

  Theorem fused buffer : Permutation buffer (map live prefix) ->
      Permutation (flat_map (fun l => flat_map (fun h => suffix h l) holes) buffer)
                  (flat_map ordinary holes).
  Proof.
    intro B. eapply Permutation_trans; [|exact (shared buffer B)].
    apply (exchange (fun l h => suffix h l)).
  Qed.
End Sharing.

(* The same substitution under a set observation. A projected union may
   coalesce equal witnesses; a shared traversal may instead keep the bag.
   The suffix is allowed to emit several outputs or none. *)
Section Support.
  Context {A B : Type} (f g : A -> list B).

  Lemma substitute xs ys :
      (forall a, In a xs <-> In a ys) ->
      (forall a, In a xs -> forall b, In b (f a) <-> In b (g a)) ->
      forall b, In b (flat_map f xs) <-> In b (flat_map g ys).
  Proof.
    intros S E b. transitivity (In b (flat_map g xs)).
    - rewrite !in_flat_map. split; intros [a [I V]]; exists a; split;
        [exact I|now apply (E a I)|exact I|now apply (E a I)].
    - now apply union_support.
  Qed.

  Theorem projected_union (dec : forall x y : A, {x = y} + {x <> y}) witnesses :
      (forall a, In a witnesses -> forall b, In b (f a) <-> In b (g a)) ->
      forall b, In b (flat_map f (nodup dec witnesses)) <-> In b (flat_map g witnesses).
  Proof.
    intros E b. rewrite distinct_keys. apply substitute; [intro; reflexivity|exact E].
  Qed.
End Support.

Section Epoch.
  Context {H O : Type} (ordinary : H -> list O) (holes : list H)
          (groups : list (list H)) (execute : list H -> list O).
  Hypothesis cover : partitions holes groups.

  Lemma flatten gs :
      flat_map ordinary (concat gs) = flat_map (flat_map ordinary) gs.
  Proof.
    induction gs as [|g gs IH]; cbn; [reflexivity|]. now rewrite flat_map_app, IH.
  Qed.

  (* A disjoint cover and local bag equivalences suffice even if a
     consumer counts candidates. Group order and cut depths are free. *)
  Theorem epoch_bag :
      (forall g, In g groups -> Permutation (execute g) (flat_map ordinary g)) ->
      Permutation (flat_map execute groups) (flat_map ordinary holes).
  Proof.
    intro E. eapply Permutation_trans; [|exact (distribute ordinary holes groups cover)].
    rewrite flatten. now apply per_input.
  Qed.

  (* At admission only fresh membership is observable. A persistent
     projector may have no candidate at all for an already known key. *)
  Variable known : Facts O.
  Hypothesis local_support : forall g, In g groups -> forall o, known o = false ->
    In o (execute g) <-> In o (flat_map ordinary g).

  Theorem epoch_support o : known o = false ->
    In o (flat_map execute groups) <-> In o (flat_map ordinary holes).
  Proof.
    intro N. pose proof (distribute ordinary holes groups cover) as D.
    transitivity (In o (flat_map ordinary (concat groups))).
    - rewrite flatten, !in_flat_map. split; intros [g [I V]]; exists g;
        split; [exact I|now apply (local_support g I o N)|exact I|now apply (local_support g I o N)].
    - split; apply Permutation_in; [exact D|now symmetry].
  Qed.

  Theorem epoch_admission (dec : forall x y : O, {x = y} + {x <> y}) old candidates :
      equiv known old -> support (flat_map ordinary holes) candidates ->
      batch (admit dec known (flat_map execute groups)) (minus candidates old) /\
      apart old (minus candidates old).
  Proof.
    intros E S. destruct (admission dec known old _ candidates E S) as [[_ M] D].
    split; [split; [apply NoDup_filter, NoDup_nodup|]|exact D].
    intro o. rewrite <- M. unfold admit. rewrite !filter_In, !nodup_In.
    destruct (known o) eqn:N; cbn; [intuition discriminate|now rewrite (epoch_support o N)].
  Qed.
End Epoch.

(* A final set projection may remember positive answers across insert-only
   epochs. History is ghost state, NOT an injective or lossless hash table.
   A full-key hit cites an earlier emission for this owner. A collision,
   eviction or uncacheable key can always emit again. Order by the atomic
   exchanges; a successful attempt has space for every miss. *)
Section CachedProjection.
  Context {A : Type}.
  Inductive project : list A -> list A -> list A -> Prop :=
  | finished history : project history [] []
  | hit history x xs ys : In x history ->
      project history xs ys -> project history (x :: xs) ys
  | emit history x xs ys : project (x :: history) xs ys ->
      project history (x :: xs) (x :: ys).

  Lemma projection_history history xs ys : project history xs ys ->
      forall x, In x history \/ In x ys <-> In x history \/ In x xs.
  Proof.
    intros P. induction P as [h|h k xs ys K P IH|h k xs ys P IH]; intro x; cbn.
    - tauto.
    - specialize (IH x). assert (k = x -> In x h) by (intros <-; exact K). tauto.
    - specialize (IH x). cbn in IH. tauto.
  Qed.

  (* Admission sees the union with siblings, modulo the old set. The cache
     need not preserve candidate membership for already committed rows. *)
  Theorem cached_admission (dec : forall x y : A, {x = y} + {x <> y})
      (known : Facts A) history xs ys siblings :
      (forall x, In x history -> known x = true) -> project history xs ys ->
      forall x, In x (admit dec known (ys ++ siblings)) <->
                In x (admit dec known (xs ++ siblings)).
  Proof.
    intros K P x. pose proof (projection_history _ _ _ P x) as H.
    unfold admit. rewrite !filter_In, !nodup_In, !in_app_iff.
    specialize (K x). destruct (known x); cbn; intuition discriminate.
  Qed.
End CachedProjection.

(* One deciding atomic event per input: a successful load, or the
   exchange after a load miss. Exchanging an equal key leaves the cell
   unchanged. The events are ordered per slot; reservation order may be
   different. No injectivity, collision bound or replacement fairness. *)
Section DirectMapped.
  Context {A Slot : Type}
          (eq_key : forall a b : A, {a = b} + {a <> b})
          (eq_slot : forall a b : Slot, {a = b} + {a <> b})
          (index : A -> Slot) (cacheable : A -> bool).
  Definition table := Slot -> option A.
  Definition resident (t : table) (x : A) := exists i, t i = Some x.
  Definition matches_key (t : table) (x : A) :=
    if cacheable x then
      match t (index x) with Some y => if eq_key x y then true else false | None => false end
    else false.
  Definition install (t : table) (x : A) : table :=
    if cacheable x then fun i => if eq_slot i (index x) then Some x else t i
    else t.

  Lemma exact_hit t x : matches_key t x = true -> resident t x.
  Proof.
    unfold matches_key. destruct (cacheable x); [|discriminate].
    destruct (t (index x)) as [y|] eqn:E; [|discriminate].
    destruct (eq_key x y) as [->|]; [now exists (index y)|discriminate].
  Qed.

  Lemma replace_slot t x y : resident (install t x) y -> x = y \/ resident t y.
  Proof.
    intros [i H]. unfold install in H. destruct (cacheable x).
    - destruct (eq_slot i (index x)); [left; now injection H|right; now exists i].
    - right; now exists i.
  Qed.

  Fixpoint compact (t : table) (xs : list A) : table * list A :=
    match xs with
    | [] => (t, [])
    | x :: rest =>
        if matches_key t x then compact t rest
        else let '(u, ys) := compact (install t x) rest in (u, x :: ys)
    end.

  Theorem compact_refines xs t history u ys :
      (forall x, resident t x -> In x history) ->
      compact t xs = (u, ys) ->
      project history xs ys /\ length ys <= length xs /\
      (forall x, resident u x -> In x history \/ In x ys).
  Proof.
    revert t history u ys. induction xs as [|x xs IH]; intros t h u ys H C.
    - cbn in C. inversion C; subst. split; [constructor|]. cbn. auto.
    - cbn in C. destruct (matches_key t x) eqn:E.
      + destruct (IH t h u ys H C) as [P [L S]].
        split; [apply hit; [apply H; now apply exact_hit|exact P]|].
        split; [now apply le_S|exact S].
      + destruct (compact (install t x) xs) as [v zs] eqn:F. inversion C; subst.
        assert (K : forall y, resident (install t x) y -> In y (x :: h)).
        { intros y R. apply replace_slot in R. cbn. intuition. }
        destruct (IH _ _ _ _ K F) as [P [L S]].
        split; [now apply emit|]. split; [now apply le_n_S|].
        intros y R. specialize (S y R). cbn in *. tauto.
  Qed.

  (* Short attempts reject before any exchange. On success the table
     is safe for any next snapshot containing the old and emitted keys. *)
  Definition attempt (capacity : nat) (t : table) (xs : list A) :=
    if Nat.leb (length xs) capacity then
      let '(u, ys) := compact t xs in (u, Some ys)
    else (t, None).

  Theorem short_attempt capacity t xs :
      capacity < length xs -> attempt capacity t xs = (t, None).
  Proof.
    intro H. unfold attempt. now rewrite (proj2 (Nat.leb_gt _ _) H).
  Qed.

  Theorem committed_attempt (known : Facts A) capacity t history input events u ys output :
      (forall x, resident t x -> In x history) ->
      (forall x, In x history -> known x = true) ->
      Permutation input events -> attempt capacity t events = (u, Some ys) ->
      Permutation ys output ->
      length output <= capacity /\
      (forall x, known x = false -> (In x output <-> In x input)) /\
      (forall x, resident u x -> known x = true \/ In x output).
  Proof.
    intros H K I C O. unfold attempt in C.
    destruct (Nat.leb (length events) capacity) eqn:B; [|discriminate].
    apply Nat.leb_le in B. destruct (compact t events) as [v zs] eqn:F.
    inversion C; subst. destruct (compact_refines _ _ _ _ _ H F) as [P [L S]].
    split; [rewrite <- (Permutation_length O); exact (Nat.le_trans _ _ _ L B)|].
    split.
    - intros x N. pose proof (projection_history _ _ _ P x) as Q.
      assert (~ In x history) by (intro M; rewrite (K x M) in N; discriminate).
      split; intro M.
      + apply (Permutation_in x (Permutation_sym I)). apply (Permutation_in x (Permutation_sym O)) in M. tauto.
      + apply (Permutation_in x O). apply (Permutation_in x I) in M. tauto.
    - intros x R. destruct (S x R) as [M|M]; [left; now apply K|right; exact (Permutation_in x O M)].
  Qed.
End DirectMapped.

(* Reusing a prefix from before a publication can lose even membership.
   Keeping the value but changing its owner is also observable. *)
Example stale_prefix : ~ In true (flat_map (fun x : bool => [x]) []) /\
    In true (flat_map (fun x : bool => [x]) [true]).
Proof. cbn. tauto. Qed.
Example wrong_owner : map snd [(false, true)] = map snd [(true, true)] /\
    ~ In (true, true) [(false, true)].
Proof. cbn. intuition discriminate. Qed.

Print Assumptions shared.
Print Assumptions fused.
Print Assumptions substitute.
Print Assumptions projected_union.
Print Assumptions epoch_bag.
Print Assumptions epoch_support.
Print Assumptions epoch_admission.
Print Assumptions projection_history.
Print Assumptions cached_admission.
Print Assumptions compact_refines.
Print Assumptions short_attempt.
Print Assumptions committed_attempt.
Print Assumptions stale_prefix.
Print Assumptions wrong_owner.
