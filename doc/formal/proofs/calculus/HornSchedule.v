From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require HornReplay DependencyClosure.
Import ListNotations.
Unset Implicit Arguments.

(* The auto rules may be taken in any order; the drivers form a fixed
   subsequence. Both consume facts monotonically: no rebinding or deletion.
   Positions, not conclusions, distinguish even two identical checks. *)
Local Notation rule := HornReplay.rule.
Inductive outcome :=
| Done (trace known remaining : list nat)
| Blocked (driver premise : nat).
Definition emit i result :=
  match result with
  | Done t k a => Done (i :: t) k a
  | Blocked d x => Blocked d x
  end.
Definition drop := remove Nat.eq_dec.
Section Schedule.
Variable rules : list rule.
Definition inputs i := fst (nth i rules ([], [])).
Definition outputs i := snd (nth i rules ([], [])).
Definition missing (k : list nat) i :=
  find (fun x => negb (existsb (Nat.eqb x) k)) (inputs i).
Definition ready k i := match missing k i with None => true | Some _ => false end.
Definition enabled k i := incl (inputs i) k.
Definition advance k i := outputs i ++ k.

Lemma missing_spec k i : missing k i = None <-> enabled k i.
Proof.
  unfold missing, enabled, incl. split.
  - intros H x X. apply (find_none _ _ H) in X. apply negb_false_iff in X.
    apply existsb_exists in X as [y [Y E]]. now apply Nat.eqb_eq in E; subst.
  - intros H. destruct (find _ _) as [x|] eqn:F; [|reflexivity].
    apply find_some in F as [X N]. apply negb_true_iff in N.
    assert (existsb (Nat.eqb x) k = true) by
      (apply existsb_exists; exists x; split; [now apply H|apply Nat.eqb_refl]).
    congruence.
Qed.
Lemma ready_spec k i : ready k i = true <-> enabled k i.
Proof. unfold ready. rewrite <- missing_spec. destruct (missing k i); intuition congruence. Qed.

(* Declarative feasibility deliberately does NOT require eager firing. *)
Inductive feasible : list nat -> list nat -> list nat -> Prop :=
| empty k : feasible [] [] k
| automatic a ds k i : In i a -> enabled k i ->
    feasible (drop i a) ds (advance k i) -> feasible a ds k
| driven a ds k d : enabled k d ->
    feasible a ds (advance k d) -> feasible a (d :: ds) k.

Lemma keep k l i : incl k l -> incl (advance k i) (advance l i).
Proof. intro H. apply incl_app_app; [apply incl_refl|exact H]. Qed.
Lemma more k i : incl k (advance k i).
Proof. intros x X. now apply in_or_app; right. Qed.
Lemma omit i j a : In j (drop i a) <-> In j a /\ j <> i.
Proof.
  split; [apply in_remove|]. intros [H N]. now apply in_in_remove.
Qed.

(* Exchange law. Move any enabled automatic rule to the front. Replay
   every other step with more facts, skipping that rule at its old site. *)
Lemma exchange a ds k : feasible a ds k -> forall b l,
    incl b a -> incl k l -> (forall i, In i a -> ~ In i b -> incl (outputs i) l) ->
    feasible b ds l.
Proof.
  induction 1 as [k|a ds k i I E _ IH|a ds k d E _ IH]; intros b l B L O.
  - destruct b as [|x b]; [constructor|]. exfalso. exact (B x (or_introl eq_refl)).
  - destruct (in_dec Nat.eq_dec i b) as [P|N].
    + eapply automatic with (i := i); [exact P|exact (incl_tran E L)|].
      apply IH.
      * intros j J. apply omit in J as [J D]. apply omit. now split; [apply B|].
      * now apply keep.
      * intros j J M. apply omit in J as [J D]. apply incl_tran with l; [apply O; [exact J|]|apply more].
        intro C. apply M, omit. auto.
    + apply IH.
      * intros j J. apply omit. split; [now apply B|]. intro F; subst; contradiction.
      * apply incl_app; [now apply O|exact L].
      * intros j J. apply omit in J as [J _]. now apply O.
  - apply driven; [exact (incl_tran E L)|]. apply IH; [exact B|now apply keep|].
    intros i I N. eapply incl_tran; [exact (O i I N)|apply more].
Qed.
Lemma eager a ds k i : feasible a ds k -> In i a -> enabled k i ->
    feasible (drop i a) ds (advance k i).
Proof.
  intros H I E. eapply exchange; [exact H| |apply more|].
  - intros j J. now apply omit in J as [J _].
  - intros j J N. destruct (Nat.eq_dec j i) as [->|D].
    + intros x X. now apply in_or_app; left.
    + exfalso. apply N, omit. auto.
Qed.

(* Source order is the order of [a]. Filtering out a fired position keeps
   that order, unlike a FIFO queue of newly enabled rules. *)
Fixpoint run fuel a ds k :=
  match fuel with
  | 0 => Done [] k (a ++ ds)
  | S n => match find (ready k) a with
    | Some i => emit i (run n (drop i a) ds (advance k i))
    | None => match ds with
      | [] => Done [] k a
      | d :: tail => match missing k d with
        | Some x => Blocked d x
        | None => emit d (run n a tail (advance k d))
        end
      end
    end
  end.
Definition complete result := match result with Done _ _ [] => True | _ => False end.
Lemma emit_complete i r : complete (emit i r) <-> complete r.
Proof. destruct r; reflexivity. Qed.
Lemma idle a ds k : find (ready k) a = None -> feasible a ds k ->
    match ds with
    | [] => a = []
    | d :: tail => enabled k d /\ feasible a tail (advance k d)
    end.
Proof.
  intros N H. inversion H; subst; auto.
  match goal with I : In ?i a, E : enabled k ?i |- _ =>
    apply (find_none _ _ N) in I; apply ready_spec in E; congruence end.
Qed.
Theorem run_exact fuel a ds k : length a + length ds <= fuel ->
    (complete (run fuel a ds k) <-> feasible a ds k).
Proof.
  revert a ds k. induction fuel as [|n IH]; intros a ds k L.
  - destruct a, ds; cbn in L; try lia. split; intro; constructor.
  - cbn [run]. destruct (find (ready k) a) as [i|] eqn:F.
    + apply find_some in F as [I E]. apply ready_spec in E.
      rewrite emit_complete, IH.
      * split; [now apply automatic with (i := i)|intro H; now apply eager].
      * pose proof (remove_length_lt Nat.eq_dec a i I). unfold drop. lia.
    + destruct ds as [|d ds].
      * split.
        -- destruct a; [intro; apply empty|contradiction].
        -- intro H. assert (A : a = []) by exact (idle a [] k F H). now rewrite A.
      * destruct (missing k d) as [x|] eqn:M.
        -- split; [contradiction|]. intro H. destruct (idle a (d :: ds) k F H) as [E _].
           apply missing_spec in E. congruence.
        -- rewrite emit_complete, IH by (cbn in L; lia). split.
           ++ apply driven. now apply missing_spec.
           ++ intro H. exact (proj2 (idle a (d :: ds) k F H)).
Qed.

(* No default entry from [nth] is observable. A successful return, even
   one with dormant cycles, gives a genuine replay closed at all input IDs. *)
Definition valid ids := forall i, In i ids -> i < length rules.
Definition saturated ids k := forall i, In i ids -> enabled k i -> incl (outputs i) k.

Lemma fire ids rest k i t result :
    valid ids -> In i ids -> enabled k i ->
    (forall j, In j ids -> j <> i -> In j rest) ->
    HornReplay.replay rules (advance k i) t = Some result ->
    saturated rest result ->
    HornReplay.replay rules k (i :: t) = Some result /\ saturated ids result.
Proof.
  intros V I E R T C. split.
  - cbn [HornReplay.replay]. rewrite (nth_error_nth' rules ([],[]) (V i I)).
    unfold enabled, inputs in E. rewrite (proj2 (HornReplay.covers_spec _ _) E). exact T.
  - intros j J H. destruct (Nat.eq_dec j i) as [->|N].
    + apply incl_tran with (advance k i); [apply incl_appl, incl_refl|].
      exact (proj1 (HornReplay.replay_bounds _ _ _ _ T)).
    + apply C; auto.
Qed.

Lemma run_sound fuel a ds k t result rest : length a + length ds <= fuel ->
    valid (a ++ ds) -> run fuel a ds k = Done t result rest ->
    HornReplay.replay rules k t = Some result /\ saturated (a ++ ds) result.
Proof.
  revert a ds k t. induction fuel as [|n IH]; intros a ds k t L V R.
  - destruct a, ds; cbn in L; try lia. inversion R; subst.
    split; [reflexivity|intros i I; contradiction].
  - cbn [run] in R. destruct (find (ready k) a) as [i|] eqn:F.
    + apply find_some in F as [I E]. apply ready_spec in E.
      destruct (run n (drop i a) ds (advance k i)) as [tail out left|] eqn:T; [|discriminate].
      inversion R; subst. apply IH in T.
      * eapply fire with (rest := drop i a ++ ds); [exact V| |exact E| |exact (proj1 T)|exact (proj2 T)].
        -- now apply in_or_app; left.
        -- intros j J N. apply in_app_iff in J. apply in_app_iff. rewrite omit. tauto.
      * pose proof (remove_length_lt Nat.eq_dec a i I). unfold drop. lia.
      * intros j J. apply V. apply in_app_iff in J. rewrite omit in J. apply in_app_iff. tauto.
    + destruct ds as [|d ds].
      * inversion R; subst. split; [reflexivity|]. rewrite app_nil_r.
        intros i I E. apply (find_none _ _ F) in I. apply ready_spec in E. congruence.
      * destruct (missing k d) eqn:M; [discriminate|]. apply missing_spec in M.
        destruct (run n a ds (advance k d)) as [tail out left|] eqn:T; [|discriminate].
        inversion R; subst. apply IH in T.
        -- eapply fire with (rest := a ++ ds); [exact V| |exact M| |exact (proj1 T)|exact (proj2 T)].
           ++ apply in_or_app. now right; left.
           ++ intros j J N. apply in_app_iff in J. apply in_app_iff. cbn in J. intuition congruence.
        -- cbn in L. lia.
        -- intros j J. apply V. apply in_app_iff in J. apply in_app_iff. cbn. tauto.
Qed.
End Schedule.

Definition automatic_ids (rules : list rule) (ds : list nat) :=
  filter (fun i => negb (existsb (Nat.eqb i) ds)) (seq 0 (length rules)).
Definition schedule rules ds k :=
  let a := automatic_ids rules ds in run rules (length a + length ds) a ds k.
Theorem schedule_exact rules ds k : complete (schedule rules ds k) <->
    feasible rules (automatic_ids rules ds) ds k.
Proof. unfold schedule. apply run_exact. lia. Qed.

Theorem schedule_check rules ds seed trace result left :
    valid rules ds -> schedule rules ds seed = Done trace result left ->
    HornReplay.check rules seed trace result = true.
Proof.
  intros V T. unfold schedule in T. apply run_sound in T as [R C]; [|lia|].
  - apply HornReplay.check_spec. exists result. split; [exact R|].
    split; [apply incl_refl|]. split; [apply incl_refl|].
    intros r I. apply In_nth with (d := ([],[])) in I as [i [L E]].
    subst r. apply C. apply in_app_iff. destruct (in_dec Nat.eq_dec i ds) as [P|N]; [now right|].
    left. apply filter_In. split; [apply in_seq; lia|].
    apply negb_true_iff. destruct (existsb _ _) eqn:F; [|reflexivity].
    apply existsb_exists in F as [j [J H]]. apply Nat.eqb_eq in H. subst. contradiction.
  - intros i I. apply in_app_iff in I as [A|D]; [|now apply V].
    apply filter_In in A as [A _]. apply in_seq in A. lia.
Qed.

(* A consumer's local simulation premise is about the whole demand.
   Closure only discharges the stability hypothesis, not the premise. *)
Section Updates.
  Context {A B X Y : Type} (rules : list rule)
    (R : (nat -> Prop) -> A -> B -> Prop)
    (left : A -> X -> A) (right : B -> Y -> B) (matches : X -> Y -> Prop).
  Definition back (D : nat -> Prop) x :=
    D x \/ exists r, In r rules /\ (forall i, In i (fst r) -> D i) /\ In x (snd r).
  Hypothesis weaken : forall D E : nat -> Prop, (forall k, D k -> E k) ->
    forall s t, R E s t -> R D s t.
  Hypothesis step : forall D s t x y, matches x y -> R (back D) s t ->
    R D (left s x) (right t y).
  Theorem checked_updates seed trace result xs ys s t :
    HornReplay.check rules seed trace result = true -> Forall2 matches xs ys ->
    R (fun i => In i result) s t ->
    R (fun i => In i seed) (fold_left left xs s) (fold_left right ys t).
  Proof.
    intros H M E. destruct (HornReplay.check_sound _ _ _ _ H) as [[S C] _].
    eapply weaken; [exact S|].
    eapply (DependencyClosure.joint_simulation R back left right matches weaken step);
      [|exact M|exact E].
    intros i [I|[r [I [P Q]]]]; [exact I|exact (C r I P i Q)].
  Qed.
End Updates.
Print Assumptions schedule_check.
Print Assumptions checked_updates.
Print Assumptions missing_spec.
Print Assumptions exchange.
Print Assumptions run_exact.
Print Assumptions schedule_exact.
