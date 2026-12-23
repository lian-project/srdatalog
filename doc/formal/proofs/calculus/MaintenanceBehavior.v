From Stdlib Require Import List.
From Calculus Require Determinacy RepresentationSearch.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RecursiveViews ConjunctiveRound.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The action is insertion into the original seed. The stored observations
   and the query are both taken after recursive closure. *)
Definition observed {D} p u (r : db D) := catalogue u (close p r).
Definition result {D} p ps (r : db D) := rows (close p r) ps.
Definition same_rows {D} (a b : list D -> Prop) := forall xs, a xs <-> b xs.
Definition same_input {D} ds (d e : db D) := agrees (catalogue ds d) (catalogue ds e).

(* The maintenance witnesses need not be the compiler's canonical updates.
   The old and incoming sources may both differ behind their views. *)
Lemma update_congruence {D} u ds updates (r s d e : db D) :
    Forall2 (maintains u ds) u updates ->
    agrees (catalogue u r) (catalogue u s) -> same_input ds d e ->
    agrees (catalogue u (join_db r d)) (catalogue u (join_db s e)).
Proof.
  intros M A B i xs. rewrite !entry.
  assert (F : forall vs us, Forall2 (maintains u ds) vs us ->
      forall v, In v vs -> exists qs, maintains u ds v qs).
  { intros vs us L. induction L as [|v qs vs rest V _ IH]; intros w I; [contradiction|].
    destruct I as [<-|I]; [now exists qs|now apply IH]. }
  assert (S : agrees (supply u ds r d) (supply u ds s e)).
  { intros j ys. unfold supply. destruct (Nat.ltb j (length u)); [apply A|apply B]. }
  assert (E : forall v, nth_error u i = Some v ->
      (answer (join_db r d) v xs <-> answer (join_db s e) v xs)).
  { intros v K. destruct (F _ _ M v (nth_error_In _ _ K)) as [qs H].
    rewrite <- (H D r d xs), <- (H D s e xs). now apply rows_ext. }
  split; intros [v [K X]]; exists v; split; [exact K|now apply (E v K)|exact K|now apply (E v K)].
Qed.

Section Behavior.
  Context {D : Type} (p : program) (ds ps u : list clause).
  Hypothesis M : RepresentationSearch.represents p ds ps u.

  Lemma closure_congruence (r s : db D) : agrees (catalogue u r) (catalogue u s) ->
      agrees (observed p u r) (observed p u s).
  Proof.
    intros A i xs. destruct M as [q [_ [_ [Q _]]]]. unfold observed.
    rewrite (recursive u p q Q r _ A i xs). symmetry.
    exact (recursive u p q Q s _ (fun _ _ => iff_refl _) i xs).
  Qed.

  Theorem matching_step (r s d e : db D) :
      agrees (observed p u r) (observed p u s) -> same_input ds d e ->
      agrees (observed p u (join_db r d)) (observed p u (join_db s e)).
  Proof.
    intros A B. assert (H : agrees (observed p u (join_db (close p r) d))
                                  (observed p u (join_db (close p s) e))).
    { apply closure_congruence. destruct M as [_ [updates [_ [_ [U _]]]]].
      exact (update_congruence _ _ _ _ _ _ _ U A B). }
    intros i xs. specialize (H i xs). unfold observed in *. rewrite !entry in *.
    setoid_rewrite (answer_ext _ _ (restart p r d)) in H.
    now setoid_rewrite (answer_ext _ _ (restart p s e)) in H.
  Qed.

  Theorem compatible : Determinacy.compatible (@join_db D) (fun _ => True)
      (observed p u) agrees.
  Proof. intros d r s _ _ A. apply matching_step; [exact A|intros i xs; reflexivity]. Qed.

  Theorem determines : Determinacy.determines (fun _ : db D => True)
      (observed p u) agrees (result p ps) same_rows.
  Proof.
    intros r s _ _ A xs. destruct M as [_ [_ [reader [_ [_ R]]]]]. unfold result.
    rewrite <- (R D (close p r) xs), <- (R D (close p s) xs). now apply rows_ext.
  Qed.

  Theorem interchangeable (r s : db D) : agrees (observed p u r) (observed p u s) ->
      Determinacy.behavioral join_db (result p ps) same_rows r s.
  Proof.
    exact (Determinacy.compatible_refines_behavior join_db (fun _ => True) (fun _ _ H => H)
      (observed p u) agrees (result p ps) same_rows compatible determines r s I I).
  Qed.

  (* For each pair of matching prefixes we retain the invariant as well as
     agreement for every common continuation, including the empty one. *)
  Theorem matching_histories (r s : db D) left right :
      agrees (observed p u r) (observed p u s) -> Forall2 (same_input ds) left right ->
      let x := fold_left join_db left r in let y := fold_left join_db right s in
      agrees (observed p u x) (observed p u y) /\
      Determinacy.behavioral join_db (result p ps) same_rows x y.
  Proof.
    intros A B. revert r s A. induction B as [|d e left right E _ IH]; intros r s A.
    - split; [exact A|now apply interchangeable].
    - apply IH. now apply matching_step.
  Qed.
End Behavior.

Corollary emitted_answers {D} p ds hs ps k (r s : db D) left right :
    named_program p -> Forall well_formed ds -> Forall well_formed hs -> Forall named ps ->
    RepresentationSearch.emitted p ds hs ps k ->
    let u := RepresentationSearch.views hs k in
    agrees (observed p u r) (observed p u s) -> Forall2 (same_input ds) left right ->
    forall xs, rows (close p (fold_left join_db left r)) ps xs <->
               rows (close p (fold_left join_db right s)) ps xs.
Proof.
  intros N J H P K u A B xs.
  apply (RepresentationSearch.search_exact _ _ _ _ N J H P) in K as [_ M].
  exact (proj2 (matching_histories p ds ps u M r s left right A B) [] xs).
Qed.

Module Counterexample.
  (* Materializing the query itself determines today's answer, but loses
     which half of the conjunction could be completed by tomorrow's batch. *)
  Definition idle : program := fun _ => [].
  Definition both := rule [atom 0 []; atom 1 []] [].
  Definition only (i : nat) : db unit := fun j xs => i = j /\ xs = [].
  Definition empty : db unit := fun _ _ => False.

  Lemma answer_spec (r : db unit) xs : result idle [both] r xs <->
      r 0 [] /\ r 1 [] /\ xs = [].
  Proof.
    assert (A : agrees (close idle r) r).
    { intros i ys. split; [|intro Y; now exists 0].
      apply least; [intros j zs H; exact H|]. intros j zs [H|[v [[] _]]]. exact H. }
    unfold result. rewrite (rows_ext _ _ A). split.
    - intros [v [[<-|[]] [rho [F E]]]]. cbn [both body head map] in *.
      rewrite !Forall_cons_iff, !hit_atom in F. cbn in F. intuition.
    - intros [X [Y ->]]. exists both. split; [now left|]. exists (fun _ => tt).
      split; [|reflexivity]. constructor; [now apply hit_atom|]. constructor; [now apply hit_atom|constructor].
  Qed.

  Lemma view_spec (r : db unit) i xs : observed idle [both] r i xs <->
      i = 0 /\ result idle [both] r xs.
  Proof.
    unfold observed, result, rows. rewrite entry. split.
    - intros [v [K A]]. destruct i as [|[|i]]; try discriminate.
      injection K as <-. split; [reflexivity|exists both; now split; [left|]].
    - intros [-> [v [[<-|[]] A]]]. now exists both.
  Qed.

  Theorem current_not_future :
      Determinacy.determines (fun _ : db unit => True) (observed idle [both]) agrees
        (result idle [both]) same_rows /\
      agrees (observed idle [both] (only 0)) (observed idle [both] empty) /\
      ~ Determinacy.behavioral join_db (result idle [both]) same_rows (only 0) empty /\
      ~ Determinacy.compatible (@join_db unit) (fun _ => True) (observed idle [both]) agrees.
  Proof.
    assert (R : Determinacy.determines (fun _ : db unit => True) (observed idle [both]) agrees
        (result idle [both]) same_rows).
    { intros r s _ _ A xs. specialize (A 0 xs). rewrite !view_spec in A. split.
      - intro H. exact (proj2 (proj1 A (conj eq_refl H))).
      - intro H. exact (proj2 (proj2 A (conj eq_refl H))). }
    assert (A : agrees (observed idle [both] (only 0)) (observed idle [both] empty)).
    { intros i xs. rewrite !view_spec, !answer_spec. split.
      - intros [_ [_ [[E _] _]]]. discriminate E.
      - intros [_ [F _]]. destruct F. }
    assert (B : ~ Determinacy.behavioral join_db (result idle [both]) same_rows (only 0) empty).
    { intro H. specialize (H [only 1] []). cbn [fold_left] in H. rewrite !answer_spec in H.
      assert (L : join_db (only 0) (only 1) 0 [] /\
                  join_db (only 0) (only 1) 1 [] /\ ([] : list unit) = []).
      { split; [left; now split|]. split; [right; now split|reflexivity]. }
      destruct (proj1 H L) as [[F|[E _]] _]; [destruct F|discriminate E]. }
    split; [exact R|]. split; [exact A|]. split; [exact B|]. intro C. apply B.
    exact (Determinacy.compatible_refines_behavior join_db (fun _ => True) (fun _ _ H => H)
      _ _ _ _ C R _ _ I I A).
  Qed.
End Counterexample.

Print Assumptions matching_step.
Print Assumptions compatible.
Print Assumptions determines.
Print Assumptions interchangeable.
Print Assumptions matching_histories.
Print Assumptions emitted_answers.
Print Assumptions Counterexample.current_not_future.
