From Stdlib Require Import List Bool Sorting.Permutation.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Definition observed {A : Type} (bag : bool) (xs ys : list A) : Prop :=
  if bag then Permutation xs ys else forall x, In x xs <-> In x ys.

Lemma observe_flat_map {A B : Type} (bag : bool) (k : A -> list B) xs ys :
    observed bag xs ys -> observed bag (flat_map k xs) (flat_map k ys).
Proof.
  destruct bag; cbn.
  - intro P. induction P; cbn.
    + constructor.
    + now apply Permutation_app_head.
    + rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
    + eapply Permutation_trans; eauto.
  - intros E b. rewrite !in_flat_map. split; intros [a [I K]];
      exists a; split; [now apply E|exact K|now apply E|exact K].
Qed.

Section Sinks.
  Context {H W L : Type} (sinks : list H) (read : H -> W -> L) (bag : H -> bool).

  (* A continuation sees only its sink's columns, never two sinks' reads
     of the same witness. It may drop a row or emit several outputs. *)
  Definition independent (xs ys : list W) :=
    forall h, In h sinks -> forall (O : Type) (k : L -> list O),
      observed (bag h) (flat_map (fun w => k (read h w)) xs)
                       (flat_map (fun w => k (read h w)) ys).

  Definition marginals (xs ys : list W) :=
    forall h, In h sinks -> observed (bag h) (map (read h) xs) (map (read h) ys).

  Theorem independent_iff_marginals xs ys : independent xs ys <-> marginals xs ys.
  Proof.
    split; intros E h I.
    - specialize (E h I L (fun x => [x])).
      assert (single : forall ws, flat_map (fun w => [read h w]) ws = map (read h) ws).
      { intro ws. induction ws; cbn; congruence. }
      now rewrite !single in E.
    - intros O k. specialize (E h I). apply (observe_flat_map _ k) in E.
      assert (compose : forall ws, flat_map k (map (read h) ws) =
                                    flat_map (fun w => k (read h w)) ws).
      { intro ws. induction ws; cbn; congruence. }
      now rewrite !compose in E.
  Qed.

  (* W can itself be the shared projected row type. Even a further
     non-injective read cannot hide a lost occurrence from a bag sink. *)
  Theorem dedup_iff (dec : forall x y : W, {x = y} + {x <> y}) rows :
      independent (nodup dec rows) rows <-> existsb bag sinks = false \/ NoDup rows.
  Proof.
    rewrite independent_iff_marginals. split.
    - intro E. destruct (existsb bag sinks) eqn:B; [right|now left].
      apply existsb_exists in B as [h [I B]]. specialize (E h I).
      rewrite B in E. apply Permutation_length in E. rewrite !length_map in E.
      eapply NoDup_incl_NoDup; [apply (NoDup_nodup dec rows)|now rewrite E|].
      intros x M. now apply nodup_In in M.
    - intros [B|D] h I.
      + destruct (bag h) eqn:F.
        * assert (existsb bag sinks = true) by (apply existsb_exists; now exists h).
          congruence.
        * cbn. intro l. rewrite !in_map_iff. now setoid_rewrite nodup_In.
      + rewrite (nodup_fixed_point dec D). destruct (bag h); cbn; [reflexivity|intro; reflexivity].
  Qed.
End Sinks.

Definition axis (h : bool) (p : bool * bool) := if h then fst p else snd p.

Example lost_correlation :
    let xs := [(false, false); (true, true)] in
    let ys := [(false, true); (true, false)] in
    independent [true; false] axis (fun _ => true) xs ys /\ ~ Permutation xs ys.
Proof.
  cbn. split.
  - apply independent_iff_marginals. intros [|] _; cbn; [reflexivity|apply perm_swap].
  - intro P. pose proof (Permutation_in (false, false) P (or_introl eq_refl)) as I.
    cbn in I. intuition discriminate.
Qed.

Example set_only_dedup :
    let rows := [true; true] in
    let safe sinks := independent sinks (fun _ x : bool => x) (fun h => h)
                                  (nodup bool_dec rows) rows in
    safe [false] /\ ~ safe [false; true].
Proof.
  cbv zeta. rewrite !dedup_iff. split; [now left|].
  intros [B|N]; [discriminate|]. inversion N. cbn in *. tauto.
Qed.

Print Assumptions independent_iff_marginals.
Print Assumptions dedup_iff.
Print Assumptions lost_correlation.
Print Assumptions set_only_dedup.
