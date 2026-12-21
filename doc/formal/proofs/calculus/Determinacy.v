From Stdlib Require Import List Bool PeanoNat Lia Classes.RelationClasses.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Equality of views and answers may be pointwise, e.g. for relations.
   Reachability is a predicate, not a proof-carrying component of a view. *)
Section Information.
  Context {X V Y : Type}.
  Variables (R : X -> Prop) (G : X -> V) (same : V -> V -> Prop).
  Variables (Q : X -> Y) (agrees : Y -> Y -> Prop).

  Definition image (v : V) := exists x, R x /\ same (G x) v.
  Definition determines := forall x y, R x -> R y -> same (G x) (G y) -> agrees (Q x) (Q y).

  (* A rewriting must give exactly the right answer class on the image.
     Its behavior elsewhere is not specified. The canonical graph uses only
     existential quantification in Prop; no representative is selected. *)
  Definition rewrites (r : V -> Y -> Prop) := forall x v y,
    R x -> same (G x) v -> (r v y <-> agrees (Q x) y).
  Definition graph (v : V) (y : Y) := exists x, R x /\ same (G x) v /\ agrees (Q x) y.

  Hypotheses (VE : Equivalence same) (YE : Equivalence agrees).

  Theorem canonical_rewriting : determines -> rewrites graph.
  Proof.
    destruct VE as [_ vs vt], YE as [_ _ yt].
    intros D x v y Xr E. split.
    - intros [z [Zr [F A]]]. eapply yt; [apply (D x z Xr Zr)|exact A].
      exact (vt _ _ _ E (vs _ _ F)).
    - intro A. now exists x.
  Qed.

  Theorem rewriting_iff_determines : (exists r, rewrites r) <-> determines.
  Proof.
    split; [|intro D; exists graph; now apply canonical_rewriting].
    destruct VE as [vr _ _], YE as [yr _ _].
    intros [r H] x y Xr Yr E. apply (H x _ _ Xr E), (H y _ _ Yr (vr _)), yr.
  Qed.

  Theorem rewriting_functional r : rewrites r -> forall v, image v ->
    (exists y, r v y) /\ (forall y z, r v y -> r v z -> agrees y z).
  Proof.
    destruct YE as [yr ys yt]. intros H v [x [Xr E]]. split.
    - exists (Q x). now apply (H x _ _ Xr E), yr.
    - intros y z A B. apply (yt _ (Q x)); [apply ys|]; now apply (H x _ _ Xr E).
  Qed.

  Theorem rewriting_unique r s : rewrites r -> rewrites s ->
    forall v, image v -> forall y, r v y <-> s v y.
  Proof.
    intros H K v [x [Xr E]] y. now rewrite (H x _ _ Xr E), (K x _ _ Xr E).
  Qed.

  (* The language supplies syntax and a denotation. A program is required
     to work on every equivalent encoding, not just canonical G x values. *)
  Definition implements (p : V -> Y) := forall x v, R x -> same (G x) v -> agrees (Q x) (p v).
  Definition definable {Code : Type} (denote : Code -> V -> Y) := exists c, implements (denote c).

  Theorem program_graph p : implements p <-> rewrites (fun v y => agrees (p v) y).
  Proof.
    destruct YE as [yr ys yt]. split.
    - intros H x v y Xr E. specialize (H x v Xr E). split.
      + exact (yt _ _ _ H).
      + exact (yt _ _ _ (ys _ _ H)).
    - intros H x v Xr E. now apply (H x _ _ Xr E), yr.
  Qed.

  Theorem definable_determines {Code : Type} (denote : Code -> V -> Y) :
    definable denote -> determines.
  Proof.
    intros [c H]. apply rewriting_iff_determines. exists (fun v y => agrees (denote c v) y).
    now apply program_graph.
  Qed.
End Information.

(* Even an identity view does not make negation expressible by a language
   all of whose programs are monotone. *)
Theorem monotone_language_limit {Code : Type} (denote : Code -> bool -> bool)
    (M : forall c, denote c false = true -> denote c true = true) :
  determines (fun _ => True) (fun x => x) eq negb eq /\
  ~ definable (fun _ => True) (fun x => x) eq negb eq denote.
Proof.
  split; [intros x y _ _ ->; reflexivity|]. intros [c H].
  pose proof (H true true I eq_refl) as T.
  pose proof (M c (eq_sym (H false false I eq_refl))) as F. cbn in T. congruence.
Qed.

(* A common alphabet with total deterministic actions. R may be the exact
   reachable set or any forward invariant containing the starts of interest. *)
Section Actions.
  Context {X A : Type} (F : X -> A -> X).
  Definition reachable (start x : X) := exists w, fold_left F w start = x.
  Definition step_closed (R : X -> Prop) := forall x a, R x -> R (F x a).
  Lemma reachable_closed start : step_closed (reachable start).
  Proof.
    intros x a [w <-]. exists (w ++ [a]). now rewrite fold_left_app.
  Qed.

  Variables (R : X -> Prop) (C : step_closed R).
  Lemma run_closed w x : R x -> R (fold_left F w x).
  Proof.
    revert x. induction w as [|a w IH]; intros x Xr; [exact Xr|]. apply IH, C, Xr.
  Qed.

  Context {V : Type} (G : X -> V) (same : V -> V -> Prop).
  Definition compatible := forall a, determines R G same (fun x => G (F x a)) same.
  Definition rewrites_step (h : V -> A -> V -> Prop) := forall a,
    rewrites R G same (fun x => G (F x a)) same (fun v u => h v a u).
  Definition fgh (H : V -> A -> V) := forall a,
    implements R G same (fun x => G (F x a)) same (fun v => H v a).

  Theorem compatible_iff_step_rewriting (E : Equivalence same) :
    compatible <-> exists h, rewrites_step h.
  Proof.
    split.
    - intro D. exists (fun v a => graph R G same (fun x => G (F x a)) same v).
      intro a. exact (canonical_rewriting _ _ _ _ _ E E (D a)).
    - intros [h H] a. apply (rewriting_iff_determines _ _ _ _ _ E E).
      exists (fun v => h v a). apply H.
  Qed.

  Theorem step_preserves_image h : rewrites_step h -> forall v a u,
    image R G same v -> h v a u -> image R G same u.
  Proof.
    intros H v a u [x [Xr E]] U. exists (F x a). split; [now apply C|].
    now apply (H a x v u Xr E).
  Qed.

  Theorem fgh_compatible (E : Equivalence same) H : fgh H -> compatible.
  Proof.
    intro K. apply (compatible_iff_step_rewriting E).
    exists (fun v a u => same (H v a) u). intro a.
    apply (program_graph _ _ _ _ _ E (fun v => H v a)). apply K.
  Qed.

  Theorem fgh_run H : fgh H -> forall w x v, R x -> same (G x) v ->
    same (G (fold_left F w x)) (fold_left H w v).
  Proof.
    intros K w. induction w as [|a w IH]; intros x v Xr E; [exact E|].
    apply IH; [now apply C|exact (K a x v Xr E)].
  Qed.

  Context {Y : Type} (Q : X -> Y) (agrees : Y -> Y -> Prop).
  Theorem fgh_observe H readout : fgh H -> implements R G same Q agrees readout ->
    forall w x v, R x -> same (G x) v ->
    agrees (Q (fold_left F w x)) (readout (fold_left H w v)).
  Proof.
    intros K D w x v Xr E. apply D; [now apply run_closed|now apply fgh_run].
  Qed.

  (* Use an equivalence relation rather than postulating a quotient type.
     The empty word observes the current state; cons tests a successor. *)
  Definition behavioral (x y : X) := forall w,
    agrees (Q (fold_left F w x)) (Q (fold_left F w y)).
  Definition preserves (B : X -> X -> Prop) := forall x y,
    R x -> R y -> B x y -> agrees (Q x) (Q y).
  Definition stable (B : X -> X -> Prop) := forall x y,
    R x -> R y -> B x y -> forall a, B (F x a) (F y a).

  Theorem behavioral_equivalence : Equivalence agrees -> Equivalence behavioral.
  Proof.
    intros [yr ys yt]. constructor.
    - intros x w. apply yr.
    - intros x y H w. now apply ys, H.
    - intros x y z H K w. exact (yt _ _ _ (H w) (K w)).
  Qed.

  Theorem behavioral_coarsest : preserves behavioral /\ stable behavioral /\
    forall B, preserves B -> stable B -> forall x y, R x -> R y -> B x y -> behavioral x y.
  Proof.
    split; [intros x y _ _ H; exact (H [])|].
    split; [intros x y _ _ H a w; exact (H (a :: w))|].
    intros B P S x y Xr Yr E w. revert x y Xr Yr E.
    induction w as [|a w IH]; intros x y Xr Yr E.
    - exact (P x y Xr Yr E).
    - apply IH; [apply C|apply C|apply S]; assumption.
  Qed.

  Corollary compatible_refines_behavior : compatible -> determines R G same Q agrees ->
    forall x y, R x -> R y -> same (G x) (G y) -> behavioral x y.
  Proof.
    intros K D. apply (proj2 (proj2 behavioral_coarsest) (fun x y => same (G x) (G y)) D).
    intros x y Xr Yr E a. exact (K a x y Xr Yr E).
  Qed.
End Actions.

Module Stage1.
  (* One BrGe3 group, modeled by distinct values in first-insertion order.
     The observation is a threshold, not the exact cardinality. *)
  Section Distinct.
    Context {K : Type} (dec : forall x y : K, {x = y} + {x <> y}).
    Definition insert (xs : list K) (a : K) := if in_dec dec a xs then xs else xs ++ [a].
    Definition cap (k : nat) (xs : list K) := Nat.min k (length xs).
    Definition threshold (k : nat) (xs : list K) := k <=? length xs.

    Lemma insert_closed : step_closed insert (@NoDup K).
    Proof.
      intros xs a D. unfold insert. destruct (in_dec dec a xs) as [|N]; [exact D|].
      rewrite <- (rev_involutive (xs ++ [a])). apply NoDup_rev. rewrite rev_app_distr.
      constructor; [now rewrite <- in_rev|now apply NoDup_rev].
    Qed.

    Lemma inserted_values w xs a :
      In a (fold_left insert w xs) <-> In a xs \/ In a w.
    Proof.
      revert xs. induction w as [|b w IH]; intro xs; [cbn; tauto|].
      cbn [fold_left]. rewrite IH. unfold insert. destruct (in_dec dec b xs) as [I|N].
      - cbn. intuition congruence.
      - rewrite in_app_iff. cbn. tauto.
    Qed.

    Variable k : nat.
    Lemma cap_readout : implements (@NoDup K) (cap k) eq (threshold k) eq (fun n => k <=? n).
    Proof.
      intros xs n _ <-. unfold threshold, cap. apply Bool.eq_true_iff_eq.
      rewrite !Nat.leb_le. lia.
    Qed.

    (* Freshness is a protocol obligation, not a property of arbitrary
       candidate insertions. No membership test is needed by the counter. *)
    Definition bump (n : nat) (_ : K) := Nat.min k (S n).
    Theorem fresh_cap_step xs a : ~ In a xs -> cap k (insert xs a) = bump (cap k xs) a.
    Proof.
      intro N. unfold insert. destruct (in_dec dec a xs); [contradiction|].
      unfold cap, bump. rewrite length_app. cbn. lia.
    Qed.

    Theorem fresh_cap_run w xs : NoDup (xs ++ w) ->
      cap k (fold_left insert w xs) = fold_left bump w (cap k xs).
    Proof.
      revert xs. induction w as [|a w IH]; intros xs D; [reflexivity|].
      assert (N : ~ In a xs).
      { intro I. apply (NoDup_remove_2 _ _ _ D). now apply in_or_app; left. }
      cbn [fold_left]. rewrite <- (fresh_cap_step xs a N). apply IH.
      unfold insert. destruct (in_dec dec a xs); [contradiction|]. now rewrite <- app_assoc.
    Qed.

    (* Saturation discards later arrivals. Below capacity every prior value
       is present, so the bounded state alone suffices to detect duplicates. *)
    Definition representatives (xs : list K) := firstn k xs.
    Definition keep (xs : list K) (a : K) := if k <=? length xs then xs else insert xs a.

    Theorem representatives_fgh : fgh insert (@NoDup K) representatives eq keep.
    Proof.
      intros a xs v _ <-. unfold keep, representatives. rewrite length_firstn.
      destruct (k <=? Nat.min k (length xs)) eqn:E.
      - apply Nat.leb_le in E. unfold insert. destruct (in_dec dec a xs); [reflexivity|].
        rewrite firstn_app. replace (k - length xs) with 0 by lia. now rewrite app_nil_r.
      - apply Nat.leb_gt in E. rewrite (firstn_all2 (n:=k) xs) by lia. apply firstn_all2.
        unfold insert. destruct (in_dec dec a xs); [lia|]. rewrite length_app. cbn. lia.
    Qed.

    Lemma representatives_readout : implements (@NoDup K) representatives eq (threshold k) eq (threshold k).
    Proof.
      intros xs v _ <-. unfold representatives, threshold. rewrite length_firstn.
      apply Bool.eq_true_iff_eq. rewrite !Nat.leb_le. lia.
    Qed.

    Lemma prefix_distinct n (xs : list K) : NoDup xs -> NoDup (firstn n xs).
    Proof.
      intro D. revert n. induction D as [|a xs N D IH]; intros [|n]; cbn; constructor.
      - intro I. apply N. rewrite <- (firstn_skipn n xs). now apply in_or_app; left.
      - apply IH.
    Qed.

    Theorem bounded_distinct_run w xs : NoDup xs ->
      let all := fold_left insert w xs in
      let kept := fold_left keep w (representatives xs) in
      NoDup kept /\ incl kept all /\ length kept = cap k all /\ length kept <= k /\
      threshold k all = threshold k kept.
    Proof.
      intro D. cbv zeta. pose proof (fgh_run insert (@NoDup K) insert_closed representatives eq
        keep representatives_fgh w xs _ D eq_refl) as E.
      rewrite <- E. split.
      - apply prefix_distinct. now apply (run_closed insert (@NoDup K) insert_closed).
      - split.
        + intros a I. rewrite <- (firstn_skipn k (fold_left insert w xs)). now apply in_or_app; left.
        + split; [apply length_firstn|]. split.
          * unfold representatives. rewrite length_firstn. lia.
          * apply representatives_readout; [now apply (run_closed insert (@NoDup K) insert_closed)|reflexivity].
    Qed.
  End Distinct.

  Definition add := insert Nat.eq_dec.
  Definition from_empty := reachable add [].

  (* Both prefixes reach cap two. The same input 1 repeats an existing
     value in one group and raises the other group to three. *)
  Theorem capped_count_counterexample :
    determines from_empty (cap 3) eq (threshold 3) eq /\
    ~ compatible add from_empty (cap 3) eq /\
    ~ compatible add from_empty (threshold 3) eq.
  Proof.
    assert (L : from_empty [0; 1]) by (exists [0; 1]; reflexivity).
    assert (R : from_empty [0; 2]) by (exists [0; 2]; reflexivity).
    split.
    - intros x y _ _ E. unfold cap in E. unfold threshold. apply Bool.eq_true_iff_eq.
      rewrite !Nat.leb_le. lia.
    - split; intro C; specialize (C 1 _ _ L R eq_refl); discriminate.
  Qed.
End Stage1.

Print Assumptions canonical_rewriting.
Print Assumptions rewriting_iff_determines.
Print Assumptions rewriting_functional.
Print Assumptions rewriting_unique.
Print Assumptions program_graph.
Print Assumptions definable_determines.
Print Assumptions monotone_language_limit.
Print Assumptions reachable_closed.
Print Assumptions compatible_iff_step_rewriting.
Print Assumptions step_preserves_image.
Print Assumptions fgh_compatible.
Print Assumptions fgh_run.
Print Assumptions fgh_observe.
Print Assumptions behavioral_equivalence.
Print Assumptions behavioral_coarsest.
Print Assumptions compatible_refines_behavior.
Print Assumptions Stage1.inserted_values.
Print Assumptions Stage1.cap_readout.
Print Assumptions Stage1.fresh_cap_step.
Print Assumptions Stage1.fresh_cap_run.
Print Assumptions Stage1.representatives_fgh.
Print Assumptions Stage1.representatives_readout.
Print Assumptions Stage1.bounded_distinct_run.
Print Assumptions Stage1.capped_count_counterexample.
