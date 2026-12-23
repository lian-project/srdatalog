From Stdlib Require Import List PeanoNat.
From Calculus Require Import Symbolic Parameters Outcomes Eligibility.
Import ListNotations.
Set Universe Polymorphism.

(* Rows are the matching terminals, in traversal order. The outer None is
   exhaustion, not a successful search with no eligible plan (Some (inl None)).
   A terminal beyond the limit witnesses overflow without being assessed. *)
Section Streaming.
  Context {R X C E : Type} (eligible : X -> bool + E) (price : X -> C + E)
    (before : C * R -> C * R -> bool).
  Local Notation Row := (R * (X + E))%type.
  Local Notation Candidate := (C * R * X)%type.

  Definition prefer (best next : option Candidate) :=
    match best, next with
    | None, _ => next
    | _, None => best
    | Some a, Some b => if before (fst a) (fst b) then best else next
    end.

  Fixpoint scan limit (rows : list Row) (best : option Candidate) : option (option Candidate + E) :=
    match rows with
    | [] => Some (inl best)
    | (b,r) :: tail => match limit with
      | 0 => None
      | S n => match assess eligible price b r with
        | inr e => Some (inr e)
        | inl next => scan n tail (prefer best next)
        end
      end
    end.
  Definition bounded limit rows := scan limit rows None.

  (* Only the specification collects a list. Even assess = inl None spends
     one unit; assessment errors abort before the tail is visited. *)
  Lemma scan_spec limit rows best : scan limit rows best =
    match collect eligible price (firstn limit rows) with
    | inr e => Some (inr e)
    | inl cs => if length rows <=? limit then
        Some (inl (fold_left (fun acc a => prefer acc (Some a)) cs best)) else None
    end.
  Proof.
    revert rows best. induction limit as [|n IH]; intros [|[b r] tail] best; try reflexivity.
    cbn [scan firstn collect length Nat.leb].
    destruct (assess eligible price b r) as [[a|]|e]; [|destruct best; apply IH|reflexivity].
    rewrite IH. now destruct (collect eligible price (firstn n tail)).
  Qed.

  Theorem prefix_error limit rows e : bounded limit rows = Some (inr e) <->
      Outcomes.select eligible price before (firstn limit rows) = inr e.
  Proof.
    unfold bounded, Outcomes.select. rewrite scan_spec.
    destruct (collect eligible price (firstn limit rows)); [destruct (length rows <=? limit)|];
      split; congruence.
  Qed.

  Theorem no_partial limit rows answer : limit < length rows ->
      bounded limit rows <> Some (inl answer).
  Proof.
    intro L. unfold bounded. rewrite scan_spec, (proj2 (Nat.leb_gt _ _) L).
    destruct (collect eligible price (firstn limit rows)); discriminate.
  Qed.

  Definition clean (rows : list Row) := forall b r, In (b,r) rows ->
    exists next, assess eligible price b r = inl next.

  Lemma clean_spec rows : clean rows <-> exists cs, collect eligible price rows = inl cs.
  Proof.
    split.
    - induction rows as [|[b r] tail IH]; intro H; [now exists []|].
      destruct (H b r (or_introl eq_refl)) as [[a|] A];
        destruct (IH (fun k v I => H k v (or_intror I))) as [cs D];
        cbn [collect]; rewrite A,D; eexists; reflexivity.
    - intros [cs D] b r I. destruct (collected eligible price rows cs D b r I) as [o [A _]].
      now exists o.
  Qed.

  (* No order laws or assumptions on the unvisited suffix are needed. *)
  Theorem overflow limit rows : bounded limit rows = None <->
      limit < length rows /\ clean (firstn limit rows).
  Proof.
    unfold bounded. rewrite scan_spec, clean_spec, <- Nat.leb_gt.
    destruct (collect eligible price (firstn limit rows)) as [cs|].
    - destruct (length rows <=? limit).
      + split; [discriminate|intros [H _]; discriminate].
      + split; [intro; split; [reflexivity|now exists cs]|reflexivity].
    - split; [discriminate|intros [_ [l H]]; discriminate].
  Qed.

  (* A static space can supply its cardinality independently of running the
     checks. This guard is intentionally NOT the dependent stream's policy. *)
  Definition preflight count limit rows :=
    if count <=? limit then bounded limit rows else None.

  Theorem preflight_precedence count limit rows e : count = length rows -> limit < length rows ->
      Outcomes.select eligible price before (firstn limit rows) = inr e ->
      preflight count limit rows = None /\ bounded limit rows = Some (inr e).
  Proof.
    intros -> L H. unfold preflight. rewrite (proj2 (Nat.leb_gt _ _) L).
    split; [reflexivity|now apply prefix_error].
  Qed.

  Hypothesis total : forall a b, before a b = false -> before b a = true.
  Hypothesis trans : forall a b c, before a b = true -> before b c = true -> before a c = true.

  (* Both folds keep the earlier candidate when the keys tie. *)
  Lemma prefer_assoc best a rest :
      prefer (prefer best (Some a)) rest = prefer best (prefer (Some a) rest).
  Proof.
    destruct best as [b|]; [|reflexivity]. destruct rest as [c|]; cbn [prefer].
    - destruct (before (fst b) (fst a)) eqn:B, (before (fst a) (fst c)) eqn:A; cbn [prefer].
      + now rewrite B, (trans _ _ _ B A).
      + reflexivity.
      + now rewrite B,A.
      + rewrite A. destruct (before (fst b) (fst c)) eqn:D; [|reflexivity].
        pose proof (trans _ _ _ (total _ _ B) D). congruence.
    - now destruct (before (fst b) (fst a)).
  Qed.

  Lemma fold_minimum cs best : fold_left (fun acc a => prefer acc (Some a)) cs best =
      prefer best (minimum before cs).
  Proof.
    revert best. induction cs as [|a cs IH]; intro best; [now destruct best|].
    cbn [fold_left minimum]. rewrite IH, prefer_assoc. now destruct (minimum before cs).
  Qed.

  Theorem within_budget limit rows : length rows <= limit ->
      bounded limit rows = Some (Outcomes.select eligible price before rows).
  Proof.
    intro L. unfold bounded, Outcomes.select. rewrite scan_spec, firstn_all2 by exact L.
    rewrite (proj2 (Nat.leb_le _ _) L). destruct (collect eligible price rows); [|reflexivity].
    now rewrite fold_minimum.
  Qed.

  Theorem preflight_spec count limit rows : count = length rows ->
      preflight count limit rows =
      if count <=? limit then Some (Outcomes.select eligible price before rows) else None.
  Proof.
    intros ->. unfold preflight. destruct (length rows <=? limit) eqn:L; [|reflexivity].
    apply within_budget. now apply Nat.leb_le.
  Qed.

  (* Unlike strict search, stop before forcing the next terminal. At the
     exact boundary even an empty tail is unobserved. true means that the
     traversal returned normally, not that the cost model is exact. *)
  Fixpoint prefix limit (rows : list Row) (best : option Candidate)
      : (bool * option Candidate) + E :=
    match limit with
    | 0 => inl (false,best)
    | S n => match rows with
      | [] => inl (true,best)
      | (b,r)::tail => match assess eligible price b r with
        | inr e => inr e
        | inl next => prefix n tail (prefer best next)
        end
      end
    end.

  Lemma prefix_spec limit rows best : prefix limit rows best =
    match collect eligible price (firstn limit rows) with
    | inr e => inr e
    | inl cs => inl (length rows <? limit,
        fold_left (fun acc a => prefer acc (Some a)) cs best)
    end.
  Proof.
    revert rows best. induction limit as [|n IH]; intros [|[b r] tail] best; try reflexivity.
    cbn [prefix firstn collect length Nat.ltb Nat.leb].
    destruct (assess eligible price b r) as [[a|]|e]; [|destruct best; apply IH|reflexivity].
    rewrite IH. now destruct (collect eligible price (firstn n tail)).
  Qed.

  Theorem anytime_spec limit rows : prefix limit rows None =
    match Outcomes.select eligible price before (firstn limit rows) with
    | inr e => inr e
    | inl answer => inl (length rows <? limit, answer)
    end.
  Proof.
    unfold Outcomes.select. rewrite prefix_spec.
    destruct (collect eligible price (firstn limit rows)); [|reflexivity].
    now rewrite fold_minimum.
  Qed.

  Lemma incumbent limit rows done answer :
    prefix limit rows None = inl (done,answer) ->
    (length rows <? limit) = done /\
    Outcomes.select eligible price before (firstn limit rows) = inl answer.
  Proof.
    rewrite anytime_spec. destruct (Outcomes.select _ _ _ _) as [a|] eqn:S;
      [now injection 1 as -> ->|discriminate].
  Qed.

  Theorem completed limit rows answer :
    prefix limit rows None = inl (true,answer) ->
    Outcomes.select eligible price before rows = inl answer.
  Proof.
    intro H. apply incumbent in H as [L W]. apply Nat.ltb_lt in L.
    now rewrite firstn_all2 in W by (apply Nat.lt_le_incl; exact L).
  Qed.

  Theorem no_incumbent limit rows done :
    prefix limit rows None = inl (done,None) ->
    forall b x, In (b,inl x) (firstn limit rows) -> eligible x <> inl true.
  Proof.
    intro H. apply incumbent in H as [_ W]. unfold Outcomes.select in W.
    destruct (collect eligible price (firstn limit rows)) as [cs|] eqn:L; [|discriminate].
    injection W as W. pose proof (minimum_spec before total trans cs) as M.
    rewrite W in M. subst cs. intros b x I A.
    destruct (collected eligible price _ _ L b _ I) as [o [O D]].
    cbn [assess] in O. rewrite A in O. destruct (price x); [|discriminate].
    injection O as <-. exact (D _ eq_refl).
  Qed.

  (* More budget cannot worsen the incumbent, provided the longer prefix
     also succeeds. A newly reached error is not a successful selection. *)
  Theorem improves n m rows done done' c b x c' b' x' :
    n <= m -> prefix n rows None = inl (done,Some (c,b,x)) ->
    prefix m rows None = inl (done',Some (c',b',x')) ->
    before (c',b') (c,b) = true.
  Proof.
    intros L A B. apply incumbent in A as [_ A]. apply incumbent in B as [_ B].
    apply Optimization.selected_row in A as [I [E1 P]].
    apply (Outcomes.selected_minimal eligible price before total trans _ _ _ _ B b x c);
      try assumption.
    rewrite <- (Nat.min_l n m L), <- firstn_firstn in I.
    rewrite <- (firstn_skipn n (firstn m rows)). apply in_or_app. now left.
  Qed.
End Streaming.

Section Dependent.
  Context {K V X C E : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b}) (t : @Tree K V (X + E))
    (eligible : X -> bool + E) (price : X -> C + E).
  Local Notation Receipt := (list (K * V)).
  Variable before : C * Receipt -> C * Receipt -> bool.
  Hypothesis total : forall a b, before a b = false -> before b a = true.
  Hypothesis trans : forall a b c, before a b = true -> before b c = true -> before a c = true.

  Definition search pins limit := bounded eligible price before limit (Outcomes.restrict ke ve pins t).

  Theorem search_success pins limit answer : search pins limit = Some (inl answer) <->
      length (Outcomes.restrict ke ve pins t) <= limit /\
      Outcomes.select eligible price before (Outcomes.restrict ke ve pins t) = inl answer.
  Proof.
    unfold search. set (rows := Outcomes.restrict ke ve pins t).
    destruct (Nat.le_gt_cases (length rows) limit) as [L|L].
    - rewrite (within_budget eligible price before total trans _ _ L). split; intuition congruence.
    - pose proof (no_partial eligible price before limit rows answer L).
      apply Nat.nle_gt in L. tauto.
  Qed.

  Theorem selected_agreement pins limit c b x : search pins limit = Some (inl (Some (c,b,x))) ->
      NoDup (map fst b) ->
      incl pins b /\ eligible x = inl true /\ price x = inl c /\
      Symbolic.exact (interpret ke ve t) b (inl x) /\
      Symbolic.exact (Eligibility.validated ke ve t eligible) b (inl (Some x)).
  Proof.
    intro H. apply search_success in H as [_ W].
    exact (Eligibility.selected_agreement ke ve t eligible price before pins c b x W).
  Qed.

  Theorem selected_minimal pins limit c b x : search pins limit = Some (inl (Some (c,b,x))) ->
      forall k y d, In (k,inl y) (paths t) -> incl pins k ->
        eligible y = inl true -> price y = inl d -> before (c,b) (d,k) = true.
  Proof.
    intro H. apply search_success in H as [_ W]. intros k y d I P.
    apply (Outcomes.selected_minimal eligible price before total trans _ _ _ _ W k y d).
    now apply Outcomes.restricted_path.
  Qed.

  Definition anytime pins limit :=
    prefix eligible price before limit (Outcomes.restrict ke ve pins t) None.

  Theorem anytime_agreement pins limit done c b x :
      anytime pins limit = inl (done,Some (c,b,x)) -> NoDup (map fst b) ->
      incl pins b /\ eligible x = inl true /\ price x = inl c /\
      Symbolic.exact (interpret ke ve t) b (inl x) /\
      Symbolic.exact (Eligibility.validated ke ve t eligible) b (inl (Some x)).
  Proof.
    unfold anytime. intros H N.
    apply (incumbent eligible price before total trans) in H as [_ W].
    apply Optimization.selected_row in W as [I [A P]].
    set (rows := Outcomes.restrict ke ve pins t) in *.
    assert (J : In (b,inl x) rows).
    { rewrite <- (firstn_skipn limit rows). apply in_or_app. now left. }
    unfold rows in J. apply Outcomes.restricted_path in J as [J B].
    assert (R : Symbolic.exact (interpret ke ve t) b (inl x)).
    { apply enumeration_exact. split; [exact N|]. exists b. now split. }
    split; [exact B|]. split; [exact A|]. split; [exact P|]. split; [exact R|].
    apply (Eligibility.validated_exact ke ve t eligible b _ R). cbn [Eligibility.validate].
    now rewrite A.
  Qed.

  Theorem anytime_minimal pins limit done c b x :
      anytime pins limit = inl (done,Some (c,b,x)) ->
      forall k y d, In (k,inl y) (firstn limit (Outcomes.restrict ke ve pins t)) ->
        eligible y = inl true -> price y = inl d -> before (c,b) (d,k) = true.
  Proof.
    unfold anytime. intro H.
    apply (incumbent eligible price before total trans) in H as [_ W].
    exact (Outcomes.selected_minimal eligible price before total trans _ _ _ _ W).
  Qed.
End Dependent.

Print Assumptions scan_spec.
Print Assumptions prefix_error.
Print Assumptions no_partial.
Print Assumptions overflow.
Print Assumptions preflight_precedence.
Print Assumptions fold_minimum.
Print Assumptions within_budget.
Print Assumptions preflight_spec.
Print Assumptions search_success.
Print Assumptions selected_agreement.
Print Assumptions selected_minimal.
Print Assumptions prefix_spec.
Print Assumptions anytime_spec.
Print Assumptions incumbent.
Print Assumptions completed.
Print Assumptions no_incumbent.
Print Assumptions improves.
Print Assumptions anytime_agreement.
Print Assumptions anytime_minimal.
