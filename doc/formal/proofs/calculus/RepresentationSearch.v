From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Catalogue ViewExtension ProjectionMaintenance GroupMemo.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RelationalSelection RecursiveViews ConjunctiveRound RecursiveSelection FactoredRound MaintenanceClosure.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Keys retain input order and distinguish equal clauses at different slots.
   No decision procedure for equality of views is involved in deletion. *)
Definition root (hs : list clause) := seq 0 (length hs).
Definition views hs := map (ViewExtension.template hs).
Definition canonical hs k := exists f, k = filter f (root hs).

Lemma root_views hs : views hs (root hs) = hs.
Proof. apply ProjectionMaintenance.enumerate. Qed.
Lemma root_key hs : canonical hs (root hs).
Proof. exists (fun _ => true). now rewrite filter_true. Qed.
Lemma key_spec hs k : canonical hs k -> NoDup k /\ incl k (root hs).
Proof.
  intros [f ->]. split; [apply NoDup_filter, seq_NoDup|].
  intros i I. now apply filter_In in I as [I _].
Qed.
Lemma filter_key hs k f : canonical hs k -> canonical hs (filter f k).
Proof.
  intros [g ->]. exists (fun i => g i && f i). generalize (root hs).
  induction l as [|i l IH]; [reflexivity|]. cbn [filter].
  destruct (g i); cbn [filter andb]; [destruct (f i)|]; now rewrite IH.
Qed.
Theorem key_unique hs k l : canonical hs k -> canonical hs l ->
    incl k l -> incl l k -> k = l.
Proof.
  intros [f ->] [g ->] F G. apply filter_ext_in. intros i I. apply eq_true_iff_eq.
  split; intro A.
  - pose proof (F i (proj2 (filter_In f i _) (conj I A))) as X. now apply filter_In in X as [_ X].
  - pose proof (G i (proj2 (filter_In g i _) (conj I A))) as X. now apply filter_In in X as [_ X].
Qed.
Theorem key_exists hs k : incl k (root hs) -> exists l, canonical hs l /\ incl k l /\ incl l k.
Proof.
  intro K. set (f := fun i => existsb (Nat.eqb i) k). exists (filter f (root hs)).
  split; [now exists f|]. split; intros i I.
  - apply filter_In. split; [now apply K|]. apply existsb_exists. exists i. now rewrite Nat.eqb_refl.
  - apply filter_In in I as [_ X]. apply existsb_exists in X as [j [J E]].
    now apply Nat.eqb_eq in E as ->.
Qed.

Definition represents p ds ps u := exists q updates reader,
  simulates u p q /\ Forall2 (maintains u ds) u updates /\ exact_rewriting u ps reader.
Definition erase i := filter (fun j => negb (Nat.eqb i j)).
Lemma erase_spec i k j : In j (erase i k) <-> In j k /\ i <> j.
Proof. unfold erase. now rewrite filter_In, negb_true_iff, Nat.eqb_neq. Qed.
Lemma erase_incl i k : incl (erase i k) k.
Proof. intros j J. now apply erase_spec in J as [J _]. Qed.
Lemma difference k l : incl k l \/ exists i : nat, In i k /\ ~ In i l.
Proof.
  induction k as [|i k IH]; [left; intros j I; contradiction|].
  destruct (in_dec Nat.eq_dec i l) as [I|I]; [|right; exists i; now split; [left|]].
  destruct IH as [L|[j [J N]]]; [left; now apply incl_cons|right; exists j; now split; [right|]].
Qed.

Section Search.
  Variable (p : program) (ds hs ps : list clause).
  Definition available k i := usable p ds (views hs k) (ViewExtension.template hs i).
  Definition normalize := Catalogue.greatest available.
  Definition stable := Catalogue.closed available.
  Definition answers k := check (views hs k) ps.

  (* The positional loop and the existing compiler eliminate in lockstep,
     even on catalogues containing multiple copies of one clause. *)
  Theorem normalize_views k : views hs (normalize k) = choose p ds (views hs k).
  Proof.
    unfold normalize, choose, Catalogue.greatest, views. rewrite length_map.
    generalize (length k). intro n. revert k. induction n as [|n IH]; intro k; [reflexivity|].
    cbn [Catalogue.descend]. unfold Catalogue.prune, available, views.
    rewrite filter_map_swap, !length_map. destruct (_ =? _); [reflexivity|apply IH].
  Qed.
  Lemma stable_views k : stable k <-> Catalogue.closed (usable p ds) (views hs k).
  Proof.
    split.
    - intros C v I. apply in_map_iff in I as [i [<- I]]. exact (C i I).
    - intros C i I. apply C, in_map, I.
  Qed.
  Lemma normalize_key k : canonical hs k -> canonical hs (normalize k).
  Proof.
    unfold normalize, Catalogue.greatest. generalize (length k). intro n. revert k.
    induction n as [|n IH]; intros k K; [exact K|]. cbn [Catalogue.descend].
    destruct (_ =? _); [exact K|]. now apply IH, filter_key.
  Qed.
  Lemma fixed k : stable k -> normalize k = k.
  Proof.
    intro K. assert (F : Catalogue.prune available k = k) by
      (apply forallb_filter_id, forallb_forall; exact K).
    unfold normalize, Catalogue.greatest. destruct (length k); [reflexivity|].
    cbn [Catalogue.descend]. now rewrite F, Nat.eqb_refl.
  Qed.

  Hypothesis N : named_program p.
  Hypothesis J : Forall well_formed ds.
  Hypothesis H : Forall well_formed hs.
  Hypothesis P : Forall named ps.
  Lemma views_wf k : incl k (root hs) -> Forall well_formed (views hs k).
  Proof.
    intro K. eapply subset_valid; [|exact H]. rewrite <- (root_views hs) at 2. now apply incl_map.
  Qed.
  Theorem normalize_spec k : incl k (root hs) ->
      incl (normalize k) k /\ stable (normalize k) /\
      forall t, incl t k -> stable t -> incl t (normalize k).
  Proof.
    intro K. apply Catalogue.greatest_spec. intros u s L R i I.
    pose proof (views_wf s (incl_tran R K)) as S0.
    pose proof (views_wf u (incl_tran L (incl_tran R K))) as U.
    pose proof (proj1 (proj1 (Forall_forall _ _) U _ (in_map _ _ _ I))) as V.
    assert (M : provides (views hs s) (views hs u)) by (now apply subcatalogue, incl_map).
    unfold available, usable. rewrite !andb_true_iff. intros [A B]. split.
    - exact (transfer _ _ _ (valid_list _ U) (valid_list _ S0) (next_named _ _ N V) M A).
    - exact (update_transfer _ _ _ _ _ U S0 J J V M (subcatalogue _ _ (incl_refl ds)) B).
  Qed.
  Theorem interior k : incl k (root hs) -> incl (normalize k) k /\
      normalize (normalize k) = normalize k /\
      forall t, incl t k -> incl (normalize t) (normalize k).
  Proof.
    intro K. destruct (normalize_spec _ K) as [L [F G]]. split; [exact L|].
    split; [now apply fixed|]. intros t T. destruct (normalize_spec _ (incl_tran T K)) as [R [B _]].
    exact (G _ (incl_tran R T) B).
  Qed.
  Lemma query_transfer t k : incl t k -> incl k (root hs) -> answers t = true -> answers k = true.
  Proof.
    intros T K. apply (transfer _ _ _ (valid_list _ (views_wf _ (incl_tran T K)))
      (valid_list _ (views_wf _ K)) P). now apply subcatalogue, incl_map.
  Qed.
  Theorem normalized_feasible k : incl k (root hs) ->
      (answers (normalize k) = true <-> exists u, incl u (views hs k) /\ represents p ds ps u).
  Proof.
    intro K. unfold answers, represents. rewrite normalize_views,
      (RecursiveSelection.feasible _ _ _ _ N J (views_wf _ K) P).
    split.
    - intros [u [q [us [r [I X]]]]]. exists u. split; [exact I|now exists q, us, r].
    - intros [u [I [q [us [r X]]]]]. now exists u, q, us, r.
  Qed.
  Theorem query_failure k : incl k (root hs) -> answers (normalize k) = false ->
      forall t, incl t k -> answers (normalize t) = false /\ ~ represents p ds ps (views hs t).
  Proof.
    intros K F t T. assert (A : ~ exists u, incl u (views hs k) /\ represents p ds ps u).
    { rewrite <- normalized_feasible by exact K. now rewrite F. }
    split.
    - apply not_true_iff_false. rewrite normalized_feasible by exact (incl_tran T K).
      intros [u [L R]]. apply A. exists u. split; [eapply incl_tran; [exact L|now apply incl_map]|exact R].
    - intro R. apply A. exists (views hs t). split; [now apply incl_map|exact R].
  Qed.

  (* Only successful, normalized keys enter the frontier. Two deletions
     can yield the same key; child generation does not assume unique paths. *)
  Definition offer k := let u := normalize k in if answers u then [u] else [].
  Definition starts := offer (root hs).
  Definition children k := flat_map (fun i => offer (erase i k)) k.
  Definition emitted := GroupMemo.reachable children starts.
  Lemma offer_spec t k : In t (offer k) <-> t = normalize k /\ answers t = true.
  Proof.
    unfold offer. split.
    - destruct (answers (normalize k)) eqn:E; [intros [<-|[]]; auto|contradiction].
    - intros [-> E]. rewrite E. now left.
  Qed.
  Lemma offered t k : canonical hs k -> In t (offer k) ->
      canonical hs t /\ stable t /\ answers t = true.
  Proof.
    intros K I. apply offer_spec in I as [-> A]. split; [now apply normalize_key|].
    split; [exact (proj1 (proj2 (normalize_spec _ (proj2 (key_spec _ _ K)))))|exact A].
  Qed.
  Lemma sound k : emitted k -> canonical hs k /\ stable k /\ answers k = true.
  Proof.
    induction 1 as [k I|k t E [K _] I].
    - exact (offered _ _ (root_key _) I).
    - apply in_flat_map in I as [i [_ A]]. exact (offered _ _ (filter_key _ _ _ K) A).
  Qed.
  Theorem smaller k t : emitted k -> In t (children k) -> length t < length k.
  Proof.
    intros E I. apply in_flat_map in I as [i [I A]]. apply offer_spec in A as [-> _].
    pose proof (proj1 (sound _ E)) as K. pose proof (filter_key _ _ (fun j => negb (i =? j)) K) as D.
    pose proof (proj1 (normalize_spec _ (proj2 (key_spec _ _ D)))) as L.
    assert (B : NoDup (i :: normalize (erase i k))).
    { constructor; [intro X; apply L in X; apply erase_spec in X; tauto|].
      exact (proj1 (key_spec _ _ (normalize_key _ D))). }
    exact (NoDup_incl_length B (incl_cons I (incl_tran L (erase_incl i k)))).
  Qed.

  (* Preserve a fixed target by removing any position outside it. The
     greatest-closed-subset property prevents collateral loss of the target. *)
  Theorem reachable k : emitted k <-> canonical hs k /\ stable k /\ answers k = true.
  Proof.
    split; [apply sound|]. intros [K [S0 A]].
    assert (F : forall l, incl l (root hs) -> incl k l ->
        incl k (normalize l) /\ In (normalize l) (offer l)).
    { intros l L T. destruct (normalize_spec _ L) as [B [_ G]].
      pose proof (G _ T S0) as R. split; [exact R|]. apply offer_spec.
      split; [reflexivity|exact (query_transfer _ _ R (incl_tran B L) A)]. }
    assert (G : forall n l, length l <= n -> emitted l -> incl k l -> emitted k).
    { induction n as [|n IH]; intros l B E T.
      - destruct l; [destruct k; [exact E|exfalso; now apply incl_cons_inv in T as [[] _]]|cbn in B; lia].
      - pose proof (proj1 (sound _ E)) as L. destruct (difference l k) as [R|[i [I X]]].
        + now rewrite (key_unique _ _ _ K L T R).
        + assert (U : incl k (erase i l)).
          { intros j Y. apply erase_spec. split; [now apply T|intros ->; contradiction]. }
          destruct (F _ (incl_tran (erase_incl i l) (proj2 (key_spec _ _ L))) U) as [R O].
          assert (C : In (normalize (erase i l)) (children l)) by
            (apply in_flat_map; now exists i).
          pose proof (smaller _ _ E C). eapply IH; [|exact (GroupMemo.step _ _ _ _ E C)|exact R]. lia. }
    destruct (F _ (incl_refl _) (proj2 (key_spec _ _ K))) as [T O].
    exact (G _ _ (Nat.le_refl _) (GroupMemo.seed children _ _ O) T).
  Qed.
  (* Even a subset presented in a different order has exactly one emitted
     representative with those positions, not merely those view clauses. *)
  Theorem subset_complete k : incl k (root hs) -> stable k -> answers k = true ->
      exists! l, emitted l /\ incl k l /\ incl l k.
  Proof.
    intros K B A. destruct (key_exists _ _ K) as [l [L [I R]]].
    destruct (normalize_spec _ (incl_tran R K)) as [D [S0 G]].
    pose proof (G _ I B) as U. pose proof (incl_tran D R) as V.
    exists (normalize l). split.
    - split; [apply reachable|now split]. split; [now apply normalize_key|].
      split; [exact S0|exact (query_transfer _ _ U (incl_tran V K) A)].
    - intros m [E [X Y]]. exact (key_unique _ _ _ (normalize_key _ L) (proj1 (sound _ E))
        (incl_tran V X) (incl_tran Y U)).
  Qed.
  Theorem search_exact k : emitted k <-> canonical hs k /\ represents p ds ps (views hs k).
  Proof.
    rewrite reachable, stable_views, obligations. unfold answers, represents. split.
    - intros [K [[R M] A]]. pose proof (views_wf _ (proj2 (key_spec _ _ K))) as U.
      apply (proj1 (compile_complete _ _ N U)) in R as [q R].
      apply (proj1 (proj2 (joint _ _ U J))) in M as [us M].
      apply (proj1 (complete _ _ (valid_list _ U) P)) in A as [r A].
      split; [exact K|now exists q, us, r].
    - intros [K [q [us [r [R [M A]]]]]]. pose proof (views_wf _ (proj2 (key_spec _ _ K))) as U.
      split; [exact K|]. split; [split|].
      + apply (proj2 (compile_complete _ _ N U)). now exists q.
      + apply (proj2 (proj2 (joint _ _ U J))). now exists us.
      + apply (proj2 (complete _ _ (valid_list _ U) P)). now exists r.
  Qed.

  (* This cover is used only to bound the number of distinct expansions.
     The worklist never needs to enumerate all subsets in advance. *)
  Theorem memo_bound : exists ks, GroupMemo.explore (list_eq_dec Nat.eq_dec) children starts
      (2 ^ length hs) = Some ks.
  Proof.
    apply GroupMemo.cutoff.
    assert (C : forall l : list nat, exists domain, length domain = 2 ^ length l /\
        forall f, In (filter f l) domain).
    { induction l as [|i l [xs [L X]]].
      - exists [[]]. split; [reflexivity|intro; now left].
      - exists (xs ++ map (cons i) xs). split.
        + rewrite length_app, length_map, L. cbn [length Nat.pow]. lia.
        + intro f. cbn [filter]. apply in_app_iff. destruct (f i); [right; apply in_map|left]; apply X. }
    destruct (C (root hs)) as [domain [L X]]. exists domain. split.
    - unfold root in L. rewrite length_seq in L. now rewrite L.
    - intros k E. destruct (proj1 (sound k E)) as [f ->]. apply X.
  Qed.

  Section Physical.
    Context {A : Type} {V : list nat -> Type} (variants : forall k, list (V k))
      (finish : forall k, V k -> A) (eligible : A -> bool) (price : A -> nat).
    Definition realizable x := exists k, canonical hs k /\ represents p ds ps (views hs k) /\
      exists v, In v (variants k) /\ finish k v = x.
    Theorem memo_minimum fuel answer :
        GroupMemo.select (list_eq_dec Nat.eq_dec) children starts
          (fun k => map (finish k) (variants k)) eligible price fuel = Some answer ->
        GroupMemo.optimal eligible price realizable answer.
    Proof.
      unfold GroupMemo.select. destruct (GroupMemo.explore _ _ _ _) as [ks|] eqn:E; [|discriminate].
      injection 1 as <-. destruct (GroupMemo.coverage _ _ _ _ _ E) as [_ [_ C]].
      apply GroupMemo.choose_spec. intro x. rewrite in_flat_map. split.
      - intros [k [I J0]]. apply C in I. apply search_exact in I as [K R].
        apply in_map_iff in J0 as [v [F B]]. exists k. split; [exact K|].
        split; [exact R|now exists v].
      - intros [k [K [R [v [B <-]]]]]. exists k. split; [now apply C, search_exact|now apply in_map].
    Qed.
  End Physical.

  (* Initial states are indexed by their own representation and source.
     Comparisons quantify over two such states, not one shared table. *)
  Section Observation.
    Context {D : Type} (r : db D).
    Record initial (k : list nat) := initialize {
      tables : db D;
      initialized : agrees (catalogue (views hs k) (close p r)) tables
    }.
    Definition load k := initialize k (catalogue (views hs k) (close p r)) (fun _ _ => iff_refl _).
    Variable batches : list (db D).
    Definition execute k cut (s : initial k) :=
      let u := views hs k in let b := generate p u cut in let qs := map (candidate u) ps in
      fold_left (insert u ds b qs) (map (catalogue ds) batches) (extend b qs (tables k s)).
    Theorem observation k cut (s : initial k) : emitted k -> Forall well_formed cut ->
        let y := execute k cut s in let full := close p (fold_left join_db batches r) in
        agrees (catalogue (views hs k) full) (stored y) /\
        (forall xs, y (Answer xs) <-> rows full ps xs).
    Proof.
      intros E C. destruct (sound _ E) as [K [B A]].
      pose proof (views_wf _ (proj2 (key_spec _ _ K))) as U.
      pose proof (MaintenanceClosure.selected p ds cut (views hs k) ps batches r
        (tables k s) N J C U P) as M.
      rewrite (same_catalogue _ _ _ _ N C U), <- normalize_views, (fixed _ B) in M.
      destruct (M A (initialized k s)) as [S0 [_ F]]. now split.
    Qed.
    Theorem same_answers k l cut other (s : initial k) (t : initial l) :
        emitted k -> emitted l -> Forall well_formed cut -> Forall well_formed other ->
        forall xs, execute k cut s (Answer xs) <-> execute l other t (Answer xs).
    Proof.
      intros K L C O xs. now rewrite (proj2 (observation _ _ s K C) xs),
        (proj2 (observation _ _ t L O) xs).
    Qed.
  End Observation.
End Search.

Print Assumptions key_unique.
Print Assumptions key_exists.
Print Assumptions normalize_views.
Print Assumptions normalize_spec.
Print Assumptions interior.
Print Assumptions normalized_feasible.
Print Assumptions query_failure.
Print Assumptions smaller.
Print Assumptions reachable.
Print Assumptions subset_complete.
Print Assumptions search_exact.
Print Assumptions memo_bound.
Print Assumptions memo_minimum.
Print Assumptions observation.
Print Assumptions same_answers.
