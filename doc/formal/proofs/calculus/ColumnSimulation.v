From Stdlib Require Import List PeanoNat Lia.
From Calculus Require Import ProjectionRules CanonicalViews BatchRewriting RecursiveViews ColumnDemand.
From Calculus Require LiveCounts ViewExtension DependencyClosure StagedDemand.
Import ListNotations.
Unset Implicit Arguments.

(* Projection inclusion, not a simulation on individual derivations. Each
   matched row must agree on ALL requested positions simultaneously. The
   length check rules out changing arity, even for a presence-only test. *)
Section Simulation.
Context {A : Type}.
Definition covers (D : coordinate -> Prop) (s t : db A) :=
  forall i, D (i,None) -> forall xs, s i xs -> exists ys,
    t i ys /\ length xs = length ys /\
    forall j, D (i,Some j) -> nth_error xs j = nth_error ys j.

(* Replace private variables by the values of one chosen row. All repeated
   or exported variables are protected by P; no choice principle is needed. *)
Lemma patch (rho : nat -> A) (P : nat -> Prop) xs (ys : list A) :
    length xs = length ys ->
    (forall x, 1 < LiveCounts.uses xs x -> P x) ->
    (forall j x, nth_error xs j = Some x -> P x -> nth_error ys j = Some (rho x)) ->
    exists tau, map tau xs = ys /\ forall x, P x -> tau x = rho x.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] L R H; try discriminate.
  - exists rho. auto.
  - injection L as L. destruct (IH ys L) as [tau [E B]].
    + intros z Z. apply R. destruct (Nat.eq_dec z x) as [->|N].
      * rewrite LiveCounts.uses_here. lia.
      * now rewrite LiveCounts.uses_other.
    + intros j z. exact (H (S j) z).
    + assert (Y : P x -> y = rho x) by (intro X; now injection (H 0 x eq_refl X)).
      exists (fun z => if Nat.eq_dec z x then y else tau z). split.
      * cbn [map]. destruct (Nat.eq_dec x x); [|contradiction]. f_equal. rewrite <- E.
        apply map_ext_in. intros z I. destruct (Nat.eq_dec z x) as [->|]; [|reflexivity].
        assert (X : P x) by (apply R; rewrite LiveCounts.uses_here; apply LiveCounts.used in I; lia).
        now rewrite Y, B.
      * intros z Z. destruct (Nat.eq_dec z x) as [->|]; auto.
Qed.

Definition names (bs : list read) := ViewExtension.vars (rule bs []).
Lemma names_cons i xs bs : names (atom i xs :: bs) = xs ++ names bs.
Proof.
  unfold names, ViewExtension.vars. cbn [flat_map body atom snd]. f_equal.
  induction xs; cbn; congruence.
Qed.

Lemma recover (D : coordinate -> Prop) (s t : db A) (C : covers D s t)
    (P : nat -> Prop) rho bs :
    (forall a, In a bs -> exists i xs, a = atom i xs) ->
    (forall x, 1 < LiveCounts.uses (names bs) x -> P x) ->
    (forall i xs, In (atom i xs) bs -> D (i,None) /\
      forall j x, nth_error xs j = Some x -> P x -> D (i,Some j)) ->
    Forall (hit s rho) bs -> exists tau, Forall (hit t tau) bs /\ forall x, P x -> tau x = rho x.
Proof.
  induction bs as [|a bs IH]; intros N R B F; [exists rho; auto|].
  destruct (N a (or_introl eq_refl)) as [i [xs ->]]. inversion F as [|? ? H T]; subst.
  rewrite names_cons in R. unfold LiveCounts.uses in R. setoid_rewrite count_occ_app in R.
  destruct (B i xs (or_introl eq_refl)) as [I K]. apply hit_atom in H.
  destruct (C i I _ H) as [ys [Y [L M]]]. rewrite length_map in L.
  destruct (patch rho P xs ys L) as [u [U U0]].
  - intros x X. apply R. unfold LiveCounts.uses in X. lia.
  - intros j x J X. rewrite <- (M j (K j x J X)), nth_error_map, J. reflexivity.
  - destruct IH as [v [V V0]].
    + intros b J. apply N. now right.
    + intros x X. apply R. unfold LiveCounts.uses in X. lia.
    + intros k zs Z. apply B. now right.
    + exact T.
    + exists (fun x => if in_dec Nat.eq_dec x xs then u x else v x). split.
      * constructor.
        -- apply hit_atom. rewrite <- U in Y. erewrite map_ext_in; [exact Y|].
           intros x X. destruct (in_dec Nat.eq_dec x xs); tauto.
        -- rewrite Forall_forall in V |- *. intros b J. destruct (N b (or_intror J)) as [k [zs ->]].
           specialize (V _ J). apply hit_atom in V. apply hit_atom. erewrite map_ext_in; [exact V|].
           intros x X. destruct (in_dec Nat.eq_dec x xs) as [InX|]; [|reflexivity].
           assert (InB : In x (names bs)).
           { unfold names, ViewExtension.vars. apply in_flat_map. exists (atom k zs). split; [exact J|].
             apply in_flat_map. exists (Some x). split; [apply in_map, X|now left]. }
           apply LiveCounts.used in InB, InX. unfold LiveCounts.uses in InB, InX.
           assert (Z : P x) by (apply R; lia). now rewrite U0, V0.
      * intros x X. destruct (in_dec Nat.eq_dec x xs); auto.
Qed.

Variable widths : list nat.
Definition typed q := named q /\ forall i xs, In (atom i xs) (body q) ->
    i < length widths /\ length xs = nth i widths 0.
(* A family of requests shares one witness, not one witness per column. *)
Lemma transfer (D : coordinate -> Prop) (s t : db A) q (asks : list nat -> Prop) rho :
    covers D s t -> typed q -> (exists os, asks os) ->
    (forall os, asks os -> forall a, ColumnDemand.valid widths a -> needs q os a -> D a) ->
    Forall (hit s rho) (body q) -> exists tau, Forall (hit t tau) (body q) /\
      forall os, asks os -> forall x, In x os -> tau x = rho x.
Proof.
  intros C [N W] [base U] B F.
  set (P := fun x => 1 < LiveCounts.uses (ViewExtension.vars q) x \/
                     exists os, asks os /\ In x os).
  destruct (recover D s t C P rho (body q) N) as [tau [T E]].
  - intros x X. now left.
  - intros i xs I. destruct (W i xs I) as [L K]. split.
    + apply (B base U); [now split|exists (map (@Some nat) xs); now split].
    + intros j x J X.
      assert (V : ColumnDemand.valid widths (i,Some j)).
      { split; [exact L|]. cbn. rewrite <- K. apply nth_error_Some. congruence. }
      destruct X as [R|[os [O R]]]; [apply (B base U _ V)|apply (B os O _ V)];
        exists (map (@Some nat) xs); split; [exact I| |exact I|];
        exists x; rewrite nth_error_map, J; auto.
  - exact F.
  - exists tau. split; [exact T|]. intros os O x X. apply E. right. now exists os.
Qed.

Variable p : program.
Variable qs : list clause.
Hypothesis W : forall i, Forall typed (p i).

(* Pull back an arbitrary joint observation through a single round. Old
   rows survive; only the producers of requested rows add obligations. *)
Definition back (D : coordinate -> Prop) k :=
  D k \/ (ColumnDemand.valid widths k /\ triggered p [] D k).
Lemma weaken (D E : coordinate -> Prop) : (forall k, D k -> E k) ->
    forall s t, covers E s t -> covers D s t.
Proof.
  intros L s t C i I xs X. destruct (C i (L _ I) xs X) as [ys [Y [B N]]].
  exists ys. split; [exact Y|]. split; [exact B|]. intros j J. now apply N, L.
Qed.
Theorem step_transfer (D : coordinate -> Prop) (s t : db A) :
    covers (back D) s t -> covers D (step p s) (step p t).
Proof.
  intros C i I xs [X|[q [Q [rho [F <-]]]]].
  - destruct (weaken D (back D) (fun _ H => or_introl H) s t C i I xs X) as [ys [Y E]].
    exists ys. split; [now left|exact E].
  - set (asks := fun os => exists c, D (i,c) /\ os = requested q c).
    assert (U : exists os, asks os) by (exists []; now exists None).
    destruct (transfer (back D) s t q asks rho C (proj1 (Forall_forall _ _) (W i) _ Q) U) as [tau [T E]].
    + intros os [c [L ->]] a V H. right. split; [exact V|]. right. exists i,c,q. auto.
    + exact F.
    + exists (map tau (head q)). split; [right; exists q; split; [exact Q|now exists tau]|].
      split; [now rewrite !length_map|]. intros j J. rewrite !nth_error_map.
      destruct (nth_error (head q) j) as [x|] eqn:X; [|reflexivity]. cbn. f_equal. symmetry.
      apply (E (requested q (Some j))); [now exists (Some j)|].
      unfold requested, select. cbn [flat_map]. rewrite X. now left.
Qed.

Lemma rounds (s : db A) n :
    stage p s n = fold_left (fun r _ => step p r) (repeat tt n) s.
Proof.
  induction n; [reflexivity|].
  assert (E : repeat tt (S n) = repeat tt n ++ [tt]).
  { change [tt] with (repeat tt 1). now rewrite <- repeat_app, Nat.add_1_r. }
  rewrite E, fold_left_app. cbn [stage fold_left]. now rewrite IHn.
Qed.
Theorem close_covers (D : coordinate -> Prop) (stable : forall k, back D k -> D k)
    (s t : db A) : covers D s t -> covers D (close p s) (close p t).
Proof.
  intros C i I xs [n X].
  assert (K : covers D (stage p s n) (stage p t n)).
  { rewrite !rounds. apply (DependencyClosure.joint_simulation covers back
      (fun r _ => step p r) (fun r _ => step p r) eq weaken
      (fun E a b _ _ _ => step_transfer E a b) D stable); [|exact C].
    clear X. induction n; cbn; auto. }
  destruct (K _ I _ X) as [ys [Y E]]. exists ys. split; [now exists n|exact E].
Qed.

Local Notation D := (StagedDemand.staged widths p qs).
Lemma closed_demands : demand_closed widths p qs D.
Proof.
  intros k V T. apply StagedDemand.staged_exact, required_closed; [exact V|].
  eapply trigger_mono; [|exact T]. intros x J. now apply StagedDemand.staged_exact.
Qed.
Lemma stable_demands k : back D k -> D k.
Proof.
  intros [H|[V [[q [[] _]]|H]]]; [exact H|]. apply closed_demands; [exact V|now right].
Qed.
Theorem query_covers (s t : db A) : Forall typed qs -> covers D s t ->
    forall xs, rows s qs xs -> rows t qs xs.
Proof.
  intros Q C xs [q [I [rho [F <-]]]]. exists q. split; [exact I|].
  destruct (transfer D s t q (eq (head q)) rho C (proj1 (Forall_forall _ _) Q _ I)) as [tau [T E]].
  - now exists (head q).
  - intros os <- a V N. apply closed_demands; [exact V|left; now exists q].
  - exact F.
  - exists tau. split; [exact T|apply map_ext_in; exact (E _ eq_refl)].
Qed.

(* Only joint agreement on the inferred projection of each batch is
   required, not equality of batches or of their hidden columns. *)
Theorem history (s t : db A) left right :
    covers D (close p s) (close p t) -> Forall2 (covers D) left right ->
    covers D (close p (fold_left join_db left s)) (close p (fold_left join_db right t)).
Proof.
  intros C H. revert s t C. induction H as [|d e ds es B _ IH]; intros s t C; [exact C|].
  apply IH. assert (J : covers D (join_db (close p s) d) (join_db (close p t) e)).
  { intros i I xs [X|X].
    - destruct (C i I xs X) as [ys [Y E]]. exists ys. split; [now left|exact E].
    - destruct (B i I xs X) as [ys [Y E]]. exists ys. split; [now right|exact E]. }
  intros i I xs X. apply (proj2 (restart p s d i xs)) in X.
  destruct (close_covers D stable_demands _ _ J i I xs X) as [ys [Y E]].
  exists ys. split; [now apply (proj1 (restart p t e i ys))|exact E].
Qed.
Theorem future_answers (s t : db A) left right :
    Forall typed qs -> covers D (close p s) (close p t) -> Forall2 (covers D) left right ->
    forall xs, rows (close p (fold_left join_db left s)) qs xs ->
               rows (close p (fold_left join_db right t)) qs xs.
Proof. intros Q C B. exact (query_covers _ _ Q (history _ _ _ _ C B)). Qed.
End Simulation.
Print Assumptions transfer.
Print Assumptions step_transfer.
Print Assumptions close_covers.
Print Assumptions query_covers.
Print Assumptions history.
Print Assumptions future_answers.
