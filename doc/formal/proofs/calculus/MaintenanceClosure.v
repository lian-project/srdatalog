From Stdlib Require Import List Bool.
From Calculus Require Import ProjectionFold ProjectionRules CanonicalViews RelationalRewriting
  BatchRewriting RelationalSelection RecursiveViews ConjunctiveRound RecursiveSelection FactoredRound.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Three disjoint IDB namespaces. The old and incoming catalogues are
   fixed EDBs: their only use is to compute [seed] by [execute_views]. *)
Inductive fact (D : Type) :=
  | State (i : nat) (xs : list D)
  | Temp (i : nat) (xs : list D)
  | Answer (xs : list D).
Arguments State {D} _ _.
Arguments Temp {D} _ _.
Arguments Answer {D} _.
Definition stored {D} (x : fact D -> Prop) : db D := fun i xs => x (State i xs).
Definition private {D} (x : fact D -> Prop) : db D := fun i xs => x (Temp i xs).
Definition produce {D} b (s : db D) : db D := match b with
  | direct _ => fun _ _ => False
  | stages first _ => run first s end.
Definition derive {D} b (s t : db D) : db D := match b with
  | direct q => fun i => rows s (q i)
  | stages _ last => run last t end.
Definition equations {D} b (seed : db D) qs (x : fact D -> Prop) a := match a with
  | State i xs => seed i xs \/ derive b (stored x) (private x) i xs
  | Temp i xs => produce b (stored x) i xs
  | Answer xs => rows (stored x) qs xs end.
Definition solve {D} b (seed : db D) qs := lfp (equations b seed qs).

Lemma rows_le {D} (r s : db D) qs : le r s -> below (rows r qs) (rows s qs).
Proof.
  intros L xs [q [I A]]. exists q. split; [exact I|]. rewrite <- (map_id xs).
  eapply transport; [|exact A]. intros i ys Y. rewrite map_id. now apply L.
Qed.
Lemma run_le {D} plans (r s : db D) : le r s -> le (run plans r) (run plans s).
Proof.
  intros L i xs [qs [I X]]. exists qs. split; [exact I|now apply (rows_le _ _ _ L)].
Qed.
Lemma evaluate_le {D} b (r s : db D) : le r s -> le (evaluate b r) (evaluate b s).
Proof.
  intro L. destruct b as [q|first last].
  - intros i xs [X|X]; [left; now apply L|right; now apply (rows_le _ _ _ L)].
  - now apply run_le, run_le.
Qed.
Theorem equations_positive {D} b (seed : db D) qs : positive (equations b seed qs).
Proof.
  intros x y L. assert (S0 : le (stored x) (stored y)) by (intros i xs; apply L).
  assert (T : le (private x) (private y)) by (intros i xs; apply L).
  intros [i xs|i xs|xs].
  - intros [X|X]; [now left|right]. destruct b.
    + exact (rows_le _ _ _ S0 _ X).
    + exact (run_le _ _ _ T _ _ X).
  - destruct b; [trivial|apply (run_le _ _ _ S0)].
  - apply (rows_le _ _ _ S0).
Qed.

(* A closed stored table can be extended with precisely the definitions
   it supplies. Conversely, at the simultaneous fixed point, Temp really
   is the first block on State. Neither assertion is true of every round. *)
Definition extend {D} b qs (s : db D) (a : fact D) := match a with
  | State i xs => s i xs
  | Temp i xs => produce b s i xs
  | Answer xs => rows s qs xs end.
Definition settled {D} b qs (x : fact D -> Prop) :=
  forall a, x a <-> extend b qs (stored x) a.
Lemma solution_settled {D} b (seed : db D) qs : settled b qs (solve b seed qs).
Proof.
  pose proof (lfp_fixed _ (equations_positive b seed qs)) as F.
  intros [i xs|i xs|xs]; [reflexivity|symmetry; exact (F (Temp i xs))|symmetry; exact (F (Answer xs))].
Qed.
Theorem least_state {D} b (seed : db D) qs : let s := stored (solve b seed qs) in
    le seed s /\ le (evaluate b s) s /\
    forall t, le seed t -> le (evaluate b t) t -> le s t.
Proof.
  intro s. pose proof (lfp_fixed _ (equations_positive b seed qs)) as F.
  split; [intros i xs X; apply (proj1 (F (State i xs))); now left|]. split.
  - intros i xs X. destruct b as [q|first last].
    + destruct X as [X|X]; [exact X|apply (proj1 (F (State i xs))); now right].
    + apply (proj1 (F (State i xs))). right.
      apply (run_le last (run first s) _); [|exact X].
      intros j ys. apply (proj1 (F (Temp j ys))).
  - intros t I K i xs X. apply (X (extend b qs t)).
    intros [j ys|j ys|ys] Y; [|exact Y|exact Y]. destruct Y as [Y|Y]; [now apply I|].
    apply K. destruct b; [now right|exact Y].
Qed.

(* It suffices to simulate one immediate round on exact catalogues.
   For the lower bound, each finite source derivation fits in every
   closed stored table. For the upper bound, use the full source closure
   itself as a model, extended by its private tables and reader. *)
Theorem closure {D} p hs b (r seed : db D) qs :
    (forall t : db D, agrees (catalogue hs (step p t)) (evaluate b (catalogue hs t))) ->
    agrees (catalogue hs r) seed ->
    agrees (catalogue hs (close p r)) (stored (solve b seed qs)).
Proof.
  intros E A. destruct (least_state b seed qs) as [I [K L]].
  assert (U : forall n, le (catalogue hs (stage p r n)) (stored (solve b seed qs))).
  { induction n as [|n IH]; intros i xs X.
    - apply I. now apply A.
    - apply K, (evaluate_le b _ _ IH). now apply E. }
  intros i xs. split.
  - rewrite entry. intros [v [J X]]. apply observe_limit in X as [n X].
    apply (U n), entry. now exists v.
  - apply L.
    + intros j ys Y. apply A in Y. apply entry in Y as [v [J X]].
      apply entry. exists v. split; [exact J|apply observe_limit; now exists 0].
    + intros j ys Y. apply E in Y. rewrite <- (map_id ys).
      eapply catalogue_hom; [|exact Y]. intros k zs Z. rewrite map_id. now apply closed.
Qed.

(* An empty proposal requests direct compilation, even if every stored
   relation happens to be reconstructible without any reads. *)
Definition generate p hs cut := match cut with
  | [] => direct (compile p hs)
  | _ :: _ => build p hs cut end.
Lemma generated p hs cut : generate p hs cut = direct (compile p hs) \/
    accepts p hs cut = true /\ generate p hs cut =
      stages (readers hs (next p) cut) (readers cut (fun v => [v]) hs).
Proof.
  destruct cut; [now left|]. cbn [generate]. unfold build. destruct (accepts _ _ _); auto.
Qed.

(* Only State crosses a batch boundary. Each invocation starts a fresh
   simultaneous least solution, not a continuation with stale helpers. *)
Definition insert {D} hs ds b qs (x : fact D -> Prop) (incoming : db D) :=
  solve b (execute_views hs ds (stored x) incoming) qs.
Theorem history {D} p hs ds b qs batches (r : db D) x :
    Forall well_formed hs -> Forall well_formed ds -> self_maintaining hs ds = true ->
    (forall t : db D, agrees (catalogue hs (step p t)) (evaluate b (catalogue hs t))) ->
    agrees (catalogue hs (close p r)) (stored x) -> settled b qs x ->
    let y := fold_left (insert hs ds b qs) (map (catalogue ds) batches) x in
    agrees (catalogue hs (close p (fold_left join_db batches r))) (stored y) /\ settled b qs y.
Proof.
  intros H J B E. revert r x. induction batches as [|d batches IH]; intros r x A F; [now split|].
  cbn [map fold_left]. apply IH; [|apply solution_settled].
  pose proof (transition hs ds H J B d _ _ I A) as U.
  intros i xs. rewrite <- (closure p hs b _ _ qs E U i xs).
  rewrite !entry. now setoid_rewrite (answer_ext _ _ (restart p r d)).
Qed.

Theorem selected {D} p ds cut hs ps batches (r s : db D) :
    named_program p -> Forall well_formed ds -> Forall well_formed cut ->
    Forall well_formed hs -> Forall named ps -> let u := FactoredRound.select p ds cut hs in
    check u ps = true -> agrees (catalogue u (close p r)) s ->
    let b := generate p u cut in let qs := map (candidate u) ps in
    let y := fold_left (insert u ds b qs) (map (catalogue ds) batches) (extend b qs s) in
    let full := close p (fold_left join_db batches r) in
    agrees (catalogue u full) (stored y) /\
    agrees (match b with direct _ => fun _ _ => False | stages _ _ => catalogue cut full end)
      (private y) /\
    forall xs, y (Answer xs) <-> rows full ps xs.
Proof.
  intros N J T H P. rewrite (same_catalogue p ds cut hs N T H). intros u C A b qs y full.
  destruct (choice p ds hs N J H) as [L [K _]]. apply obligations in K as [R B].
  pose proof (subset_valid _ _ L H) as U.
  assert (E : forall t : db D, agrees (catalogue u (step p t)) (evaluate b (catalogue u t))).
  { intros t. unfold b. destruct (generated p u cut) as [->|[G ->]].
    - exact (compile_correct p u N U R D t _ (fun _ _ => iff_refl _)).
    - exact (factored_exact p u cut N U T G D t _ (fun _ _ => iff_refl _)). }
  destruct (history p u ds b qs batches r (extend b qs s) U J B E A
    (fun _ => iff_refl _)) as [S0 F].
  change (agrees (catalogue u full) (stored y)) in S0. change (settled b qs y) in F.
  split; [exact S0|]. split.
  - intros i xs. unfold private. rewrite (F (Temp i xs)). cbn [extend].
    unfold b at 1 2. destruct (generated p u cut) as [->|[G ->]]; [reflexivity|].
    apply (run_exact _ _ _ full _ _ (valid_list _ U) S0).
    intros v I. pose proof (proj1 (proj1 (Forall_forall _ _) T v I)) as V.
    unfold accepts in G. apply andb_true_iff in G as [G _]. rewrite forallb_forall in G.
    split; [now apply next_named|]. split; [now apply G|]. intro ys.
    rewrite (next_exact _ _ _ _ V). apply answer_ext. intros j zs. split; [apply closed|now left].
  - intro xs. rewrite (F (Answer xs)). cbn [extend]. rewrite <- (rows_ext _ _ S0).
    exact (proj1 (check_exact _ _ (valid_list _ U) P) C D full xs).
Qed.

Print Assumptions equations_positive.
Print Assumptions solution_settled.
Print Assumptions least_state.
Print Assumptions closure.
Print Assumptions history.
Print Assumptions selected.
