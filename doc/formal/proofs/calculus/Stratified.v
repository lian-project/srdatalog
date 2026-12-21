From Stdlib Require Import Lia PeanoNat List Bool Sorting.Permutation.
From Calculus Require Substitution.
From Calculus Require Import ProjectionFold ProjectionRules ViewExtension.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The first argument interprets negative literals, the second positive
   ones. R guess is the positive reduct. Only the former must be fixed
   strictly below the head; there is no order on negative inputs. *)
Section Strata.
  Context {A : Type} (rank : A -> nat) (R : (A -> Prop) -> (A -> Prop) -> A -> Prop).
  Definition agrees n (p q : A -> Prop) := forall a, rank a < n -> (p a <-> q a).
  Definition stratified := forall a g h p q,
    agrees (rank a) g h -> (forall b, rank b <= rank a -> p b -> q b) ->
    R g p a -> R h q a.
  Hypothesis respects : stratified.

  Lemma reduct_positive g : positive (R g).
  Proof.
    intros p q B a. apply respects; [intros b _; reflexivity|intros b _; apply B].
  Qed.

  (* Lower strata are copied, never recomputed. Higher strata are empty.
     The current stratum can be nonlinear and contain several SCCs. *)
  Definition layer n (lo p : A -> Prop) a :=
    (rank a < n /\ lo a) \/ (rank a = n /\ R lo p a).
  Fixpoint stages n : A -> Prop := match n with
    | 0 => fun _ => False
    | S k => lfp (layer k (stages k))
    end.
  Definition evaluate a := stages (S (rank a)) a.

  Lemma unfold_stage n : fixed (layer n (stages n)) (stages (S n)).
  Proof.
    apply lfp_fixed. intros p q B a [L|[E H]]; [now left|].
    right. split; [exact E|now apply (reduct_positive _ _ _ B)].
  Qed.

  Lemma retained n a : rank a < n -> (stages (S n) a <-> stages n a).
  Proof.
    intro H. rewrite <- (unfold_stage n a). unfold layer. intuition lia.
  Qed.

  Lemma prefix n : agrees n (stages n) evaluate.
  Proof.
    induction n as [|n IH]; intros a H; [lia|].
    destruct (Nat.eq_dec (rank a) n) as [E|E].
    - unfold evaluate. now rewrite E.
    - rewrite retained by lia. apply IH. lia.
  Qed.

  (* Fix a guess agreeing only on completed strata. Its reduct has exactly
     this prefix. In the reverse inclusion close the candidate by admitting
     every higher fact; this does not demand continuity or finite domains. *)
  Lemma reduct_step n g : agrees n (stages n) g ->
      agrees n (stages n) (lfp (R g)) ->
      agrees (S n) (stages (S n)) (lfp (R g)).
  Proof.
    intros L IH a H.
    split.
    - intro X. apply X. intros b [[B Y]|[B Y]].
      + now apply (IH b B).
      + apply (proj1 (lfp_fixed _ (reduct_positive g) b)).
        apply (respects b (stages n) g (lfp (R g)) (lfp (R g))); [now rewrite B|auto|exact Y].
    - intro X. apply (X (fun b => rank b < S n -> stages (S n) b)); [|exact H].
      intros b Y B. destruct (Nat.eq_dec (rank b) n) as [E|E].
      + apply (proj1 (unfold_stage n b)). right. split; [exact E|].
        eapply respects; [..|exact Y].
        * intros c C. symmetry. apply L. lia.
        * intros c C P. apply P. lia.
      + apply (proj2 (retained n b ltac:(lia))). apply (proj2 (IH b ltac:(lia))).
        apply (proj1 (lfp_fixed _ (reduct_positive g) b)).
        eapply respects; [..|exact Y].
        * intros c _. reflexivity.
        * intros c C P. apply (proj1 (IH c ltac:(lia))).
          apply (proj1 (retained n c ltac:(lia))). apply P. lia.
  Qed.

  Lemma reduct_prefix n g : agrees n (stages n) g ->
      agrees (S n) (stages (S n)) (lfp (R g)).
  Proof.
    induction n as [|n IH]; intro G; apply reduct_step; try exact G.
    - intros a H. lia.
    - apply IH. intros a H. rewrite <- (retained n a H). apply G. lia.
  Qed.

  Theorem evaluate_stable a : evaluate a <-> lfp (R evaluate) a.
  Proof. apply (reduct_prefix _ evaluate (prefix (rank a)) a). lia. Qed.

  Theorem stable_unique g : (forall a, g a <-> lfp (R g) a) ->
      forall a, evaluate a <-> g a.
  Proof.
    intro Sg. assert (P : forall n, agrees n (stages n) g).
    { induction n as [|n IH]; intros a H; [lia|].
      rewrite Sg. exact (reduct_prefix n g IH a H). }
    intro a. apply (P (S (rank a)) a). lia.
  Qed.
End Strata.

(* A rewrite identifies each old fact in the next vocabulary. Restrict
   both the negative interpretation and the positive answer along that
   map. This stronger, pointwise law composes BEFORE solving for the
   negative interpretation. No correspondence of intermediate ranks. *)
Unset Universe Minimization ToSet.
Definition reduct_map {A B : Type} (f : A -> B)
    (R : (A -> Prop) -> (A -> Prop) -> A -> Prop)
    (T : (B -> Prop) -> (B -> Prop) -> B -> Prop) :=
  forall g a, lfp (R (fun x => g (f x))) a <-> lfp (T g) (f a).

Theorem compose {A B C : Type} (f : A -> B) (h : B -> C) R T U :
    reduct_map f R T -> reduct_map h T U -> reduct_map (fun a => h (f a)) R U.
Proof.
  intros F H g a. transitivity (lfp (T (fun b => g (h b))) (f a)).
  - exact (F (fun b => g (h b)) a).
  - apply H.
Qed.

Theorem transport {A B : Type} (f : A -> B) R T r t :
    reduct_map f R T -> stratified r R -> stratified t T ->
    forall a, evaluate r R a <-> evaluate t T (f a).
Proof.
  intros M S V. apply (stable_unique r R S (fun a => evaluate t T (f a))).
  intro a. transitivity (lfp (T (evaluate t T)) (f a)).
  - apply evaluate_stable, V.
  - symmetry. exact (M (evaluate t T) a).
Qed.

(* Projection reuse is the identity map on facts. Negative clauses may
   remain, but cannot silently add another arm to a certified producer. *)
Definition reuse_law kept edges := forall (D : Type) (input : nat * list D -> Prop)
    (context : (nat * list D -> Prop) -> (nat * list D -> Prop) -> nat * list D -> Prop),
  let keep := fun g s a => ProjectionRules.retained input kept s a \/ context g s a in
  let old := fun g => original edges (lookup input) (keep g) in
  let new := fun g => redirected edges (keep g) in
  (forall g s e, List.In e edges -> forall xs, ~ context g s (producer_id e, xs)) ->
  (forall g, positive (old g)) -> (forall g, positive (new g)) ->
  reduct_map (fun a => a) old new.

Theorem reuse_certificate rank kept edges :
    check_forest rank edges = true -> check_equations kept edges = true ->
    reuse_law kept edges.
Proof.
  intros F E D input context keep old new A P Q g a.
  refine (checked_forest rank edges F D (lookup input) (keep g) _ (P g) (Q g) a).
  intros s e I xs. rewrite (equations_complete input kept edges E s e I xs).
  split.
  - intros [B|B]; [left; now left|now right].
  - intros [[B|B]|B]; [now left|exfalso; exact (A g s e I xs B)|now right].
Qed.

(* Recompute the strata independently, even if a helper becomes recursive
   or lies between two old strata. The unchanged rules never inspect a
   private fact, including through a negative literal. *)
Import ViewExtension.Certificate.
Definition stratified_law hs src dst := forall (D : Type)
    (input : nat * list D -> Prop)
    (keep : (nat * list D -> Prop) -> (nat * list D -> Prop) -> nat * list D -> Prop)
    old_rank new_rank,
  let old := fun g => source_rules input (keep g) src in
  let new := fun g => extension (helpers hs input) (target_rules input (keep (project g)) dst) in
  (forall g, positive (keep g)) -> stratified old_rank old -> stratified new_rank new ->
  forall a, evaluate old_rank old a <-> evaluate new_rank new (inl a).

Theorem factor_map hs src dst (C : law hs src dst) (D : Type)
    (input : nat * list D -> Prop)
    (keep : (nat * list D -> Prop) -> (nat * list D -> Prop) -> nat * list D -> Prop) :
    (forall g, positive (keep g)) ->
    reduct_map inl (fun g => source_rules input (keep g) src)
      (fun g => extension (helpers hs input) (target_rules input (keep (project g)) dst)).
Proof. intros K g a. exact (C D input _ (K (project g)) a). Qed.

Theorem lift_certificate hs src dst : law hs src dst -> stratified_law hs src dst.
Proof.
  intros C D input keep r t old new K S T.
  exact (transport inl old new r t (factor_map hs src dst C D input keep K) S T).
Qed.

(* Reuse describes a union per predicate; factoring describes a list of
   labelled clauses. Derive the former from the latter, never assume that
   two separately supplied intermediate programs have equal meaning. *)
Definition by_owner (src : list (nat * clause)) k :=
  flat_map (fun r => if Nat.eqb (fst r) k then cons (snd r) nil else nil) src.

Section Regroup.
  Context {D : Type}.
  Local Notation DB := (nat * list D -> Prop).
  Variable input : DB.
  Lemma by_owner_spec src s a :
      ProjectionRules.retained input (by_owner src) s a <->
      exists r, In r src /\ fst r = fst a /\ answer (lookup input s) (snd r) (snd a).
  Proof.
    unfold ProjectionRules.retained, rows, by_owner.
    split.
    - intros [p [I B]]. apply in_flat_map in I as [r [I H]].
      destruct (Nat.eqb (fst r) (fst a)) eqn:E; [|contradiction].
      destruct H as [<-|[]]. exists r. apply Nat.eqb_eq in E. auto.
    - intros [r [I [E B]]]. exists (snd r). split; [|exact B].
      apply in_flat_map. exists r. split; [exact I|].
      rewrite E, Nat.eqb_refl. now left.
  Qed.

  Lemma regroup edges src (context : DB -> DB -> DB) :
    reduct_map (fun a => a)
      (fun g => redirected edges (fun s a =>
        ProjectionRules.retained input (by_owner src) s a \/ context g s a))
      (fun g => source_rules input (redirected edges (context g)) src).
  Proof.
    intros g a. assert (E : forall s b,
      redirected edges (fun t x => ProjectionRules.retained input (by_owner src) t x \/
        context g t x) s b <-> source_rules input (redirected edges (context g)) src s b).
    { intros s b. unfold source_rules, redirected, forest_step. rewrite by_owner_spec. tauto. }
    split; intros X p P; apply X; intros b B; apply P; now apply E.
  Qed.
End Regroup.

(* The forest theorem uses images, whereas the intermediate Source
   contains single-read clauses. Check the emitted head and binders, not
   just the slot numbers supplied by the exporter. *)
Import ListNotations.
Definition binders (args : list (option nat)) :=
  flat_map (fun x => match x with Some v => [v] | None => [] end) args.
Fixpoint copies (args : list (option nat)) (indices out : list nat) :=
  match indices, out with
  | [], [] => true
  | i :: rest, v :: vs => match nth_error args i with
    | Some (Some x) => (x =? v) && copies args rest vs
    | _ => false
    end
  | _, _ => false
  end.

Section Copy.
  Context {D : Type}.
  Lemma match_row (default : D) args (xs : list D) :
    NoDup (binders args) -> length xs = length args ->
    exists rho, Substitution.fits (map (option_map rho) args) xs.
  Proof.
    revert xs. induction args as [|[v|] args IH]; intros [|x xs] N L;
      try discriminate.
    - exists (fun _ => default). constructor.
    - cbn [binders flat_map app] in N. inversion N as [|? ? F U]; subst.
      destruct (IH xs U (Nat.succ_inj _ _ L)) as [rho B].
      set (tau := fun y => if Nat.eq_dec y v then x else rho y).
      exists tau. constructor.
      + cbn. unfold tau. destruct (Nat.eq_dec v v); congruence.
      + change (Substitution.fits (map (option_map tau) args) xs).
        replace (map (option_map tau) args) with (map (option_map rho) args); [exact B|].
        apply map_ext_in. intros [y|] I; [|reflexivity].
        cbn. unfold tau. destruct (Nat.eq_dec y v) as [->|]; [|reflexivity].
        exfalso. apply F. apply in_flat_map. exists (Some v). split; [exact I|now left].
    - destruct (IH xs N (Nat.succ_inj _ _ L)) as [rho B].
      exists rho. constructor; [exact I|exact B].
  Qed.

  Lemma bound_column (rho : nat -> D) args xs i v :
    Substitution.fits (map (option_map rho) args) xs ->
    nth_error args i = Some (Some v) -> nth_error xs i = Some (rho v).
  Proof.
    revert args xs. induction i; intros [|[x|] args] xs F E; try discriminate;
      inversion F; subst.
    - injection E as ->. cbn in *. congruence.
    - eapply IHi; eauto.
    - eapply IHi; eauto.
  Qed.

  Lemma copied_columns (rho : nat -> D) args xs indices out :
    Substitution.fits (map (option_map rho) args) xs ->
    copies args indices out = true -> select indices xs = map rho out.
  Proof.
    intros F. revert out. induction indices as [|i rest IH]; intros [|v vs] C;
      try discriminate; [reflexivity|].
    cbn [copies] in C. destruct (nth_error args i) as [[x|]|] eqn:E; try discriminate.
    apply andb_true_iff in C as [X C]. apply Nat.eqb_eq in X. subst x.
    unfold select in *. cbn [flat_map]. now rewrite (bound_column rho args xs i v F E), (IH vs C).
  Qed.
End Copy.

Definition linear args :=
  let vs := binders args in
  if list_eq_dec Nat.eq_dec (nodup Nat.eq_dec vs) vs then true else false.
Lemma linear_sound args : linear args = true -> NoDup (binders args).
Proof.
  unfold linear. destruct (list_eq_dec Nat.eq_dec _ _) as [E|]; [|discriminate].
  intro. rewrite <- E. apply NoDup_nodup.
Qed.

Definition check_image (e : reuse_edge) (r : nat * clause) :=
  match body (snd r) with
  | [(p, args)] => linear args && (fst r =? consumer_id e) &&
      (p =? producer_id e) && copies args (slots e) (head (snd r)) &&
      forallb (fun q => length (head q) =? length args) (producer_clauses e)
  | _ => false
  end.
Definition image_law (e : reuse_edge) (r : nat * clause) :=
  fst r = consumer_id e /\ exists args,
    body (snd r) = [(producer_id e, args)] /\
    forall (D : Type) (rel full : nat -> list D -> Prop),
      below (rel (producer_id e)) (rows full (producer_clauses e)) ->
      forall row, answer rel (snd r) row <->
        image (select (slots e)) (rel (producer_id e)) row.

Lemma checked_image e r : check_image e r = true -> image_law e r.
Proof.
  destruct r as [k [[|[p args] [|b bs]] out]]; try discriminate.
  cbn [check_image fst snd body head]. rewrite !andb_true_iff, !Nat.eqb_eq.
  intros [[[[N ->] ->] C] W]. apply linear_sound in N. rewrite forallb_forall in W.
  split; [reflexivity|]. exists args. split; [reflexivity|].
  intros D rel full L row. split.
  - intros [rho [B H]]. inversion B as [|? ? [xs [F R]] _]; subst.
    exists xs. split; [exact R|]. exact (copied_columns rho args xs _ _ F C).
  - intros [xs [R <-]]. destruct (L xs R) as [q [I [tau [_ E]]]].
    assert (A : length xs = length args).
    { rewrite <- E, length_map. apply Nat.eqb_eq, W, I. }
    destruct (match_row (tau 0) args xs N A) as [rho F].
    exists rho. split.
    + constructor; [now exists xs|constructor].
    + symmetry. exact (copied_columns rho args xs _ _ F C).
Qed.

Example repeated_output_not_repeated_input :
  let e := edge 1 0 [2;0;2] [] [] in
  check_image e (1, rule [(0,[Some 5;None;Some 3])] [3;5;3]) = true /\
  check_image e (1, rule [(0,[Some 5;Some 5;Some 3])] [3;5;3]) = false /\
  check_image e (1, rule [(0,[Some 5;None;Some 3])] [5;3;3]) = false.
Proof. repeat split; reflexivity. Qed.

(* The width of a read is not determined by its selected columns. A
   trailing wildcard still changes which rows can match. *)
Example wrong_width :
  let e := edge 1 0 [0] [rule [(2,[Some 0])] [0]] [] in
  check_image e (1, rule [(0,[Some 0])] [0]) = true /\
  check_image e (1, rule [(0,[Some 0;None])] [0]) = false.
Proof. split; reflexivity. Qed.

(* Agreement below the first least model suffices. In particular we need
   not assign a schema to arbitrary candidate closed sets in lfp. *)
Lemma bounded_lfp {A : Type} (F G : (A -> Prop) -> A -> Prop) :
    positive F -> positive G ->
    (forall s, below s (lfp F) -> forall a, F s a <-> G s a) ->
    forall a, lfp F a <-> lfp G a.
Proof.
  intros P Q E.
  assert (B : below (lfp G) (lfp F)).
  { intros a X. apply X. intros b Y. apply (proj1 (lfp_fixed F P b)).
    apply (proj2 (E _ (fun _ H => H) b)), Y. }
  intro a. split; [|apply B]. intro X. apply X.
  intros b Y. apply (proj1 (lfp_fixed G Q b)), (proj1 (E _ B b)), Y.
Qed.

Section Concrete.
  Context {D : Type}.
  Local Notation DB := (nat * list D -> Prop).
  Variable input : DB.

  Lemma source_positive (keep : DB -> DB) src :
      positive keep -> positive (source_rules input keep src).
  Proof.
    intros P s t U a [K|R].
    - left. exact (P s t U a K).
    - right. apply by_owner_spec in R. apply by_owner_spec.
      exact (rows_positive input _ s t U _ R).
  Qed.

  Lemma redirects_spec (keep : DB -> DB) edges redirects (s : DB) full :
      Forall2 image_law edges redirects ->
      (forall e, In e edges -> forall xs, ~ input (producer_id e, xs)) ->
      (forall e, In e edges -> below (fun xs => s (producer_id e, xs))
        (rows full (producer_clauses e))) ->
      forall a, redirected edges keep s a <-> source_rules input keep redirects s a.
  Proof.
    intros C. induction C as [|e r es rs H C IH]; intros A B a.
    - unfold redirected, forest_step, source_rules. cbn. firstorder.
    - destruct H as [O [args [_ L]]].
      assert (M : forall row, answer (lookup input s) (snd r) row <->
        image (select (slots e)) (fun xs => s (producer_id e, xs)) row).
      { intro row. rewrite (L D (lookup input s) full).
        - unfold image, lookup. split.
          + intros [xs [[X|X] E]]; [exfalso; exact (A e (or_introl eq_refl) xs X)|now exists xs].
          + intros [xs [X E]]. exists xs. auto.
        - intros xs [X|X]; [exfalso; exact (A e (or_introl eq_refl) xs X)|].
          exact (B e (or_introl eq_refl) xs X). }
      specialize (IH (fun d I => A d (or_intror I)) (fun d I => B d (or_intror I)) a).
      split.
      + intros [K|[d [[<-|I] [J X]]]]; [now left| |].
        * right. exists r. split; [now left|]. rewrite O, M. auto.
        * destruct (proj1 IH (or_intror (ex_intro _ d (conj I (conj J X)))))
            as [K|[u [U V]]]; [now left|]. right. exists u. auto using in_cons.
      + intros [K|[u [[<-|I] [J X]]]]; [now left| |].
        * right. exists e. split; [now left|]. rewrite O in J. apply M in X. auto.
        * destruct (proj2 IH (or_intror (ex_intro _ u (conj I (conj J X)))))
            as [K|[d [U V]]]; [now left|]. right. exists d. auto using in_cons.
  Qed.
End Concrete.

(* Compare flat programs, including repeated clauses. The grouping used
   in the proof is a witness, not part of the program being interpreted. *)
Definition removed_rules edges := flat_map (fun e =>
  map (fun q => (consumer_id e, q)) (removed_clauses e)) edges.
Definition partition_ok edges redirects kept initial middle :=
  same_bag source_eq_dec initial (kept ++ removed_rules edges) &&
  same_bag source_eq_dec middle (kept ++ redirects).

Example clause_accounting :
  let a := (0, rule [] [0]) in let b := (1, rule [] [0]) in
  partition_ok [] [] [a;b] [b;a] [a;b] = true /\
  partition_ok [] [] [a;b] [a] [a;b] = false /\
  partition_ok [] [] [a;b] [a;b] [a;b;b] = false /\
  partition_ok [] [] [a;b] [a;a] [a;b] = false.
Proof. repeat split; reflexivity. Qed.

Section Accounting.
  Context {D : Type}.
  Local Notation DB := (nat * list D -> Prop).
  Variable input : DB.
  Lemma permute_rules (ctx : DB -> DB) xs ys s a :
      Permutation xs ys ->
      (source_rules input ctx xs s a <-> source_rules input ctx ys s a).
  Proof.
    intro P. split; intros [H|[q [I B]]]; try (now left); right; exists q; split; try exact B.
    - exact (Permutation_in _ P I).
    - exact (Permutation_in _ (Permutation_sym P) I).
  Qed.

  Lemma initial_rules (ctx : DB -> DB) edges kept initial :
      Permutation initial (kept ++ removed_rules edges) ->
      forall s a, source_rules input ctx initial s a <->
        original edges (lookup input)
          (fun u b => ProjectionRules.retained input (by_owner kept) u b \/ ctx u b) s a.
  Proof.
    intros P s a. rewrite (permute_rules ctx _ _ s a P).
    unfold original, forest_step. rewrite by_owner_spec. split.
    - intros [K|[r [I [O R]]]]; [now left; right|].
      apply in_app_iff in I as [I|I]; [left; left; now exists r|].
      apply in_flat_map in I as [e [I H]]. apply in_map_iff in H as [q [<- J]].
      right. exists e. split; [exact I|]. split; [exact O|now exists q].
    - intros [[[r [I B]]|K]|[e [I [O [q [J R]]]]]]; [|now left|].
      + right. exists r. split; [apply in_app_iff; now left|exact B].
      + right. exists (consumer_id e,q). split; [|now split].
        apply in_app_iff. right. apply in_flat_map. exists e. split; [exact I|].
        apply in_map_iff. now exists q.
  Qed.

  Lemma middle_rules (ctx : DB -> DB) redirects kept middle :
      Permutation middle (kept ++ redirects) ->
      forall s a, source_rules input (source_rules input ctx redirects) kept s a <->
        source_rules input ctx middle s a.
  Proof.
    intros P s a. rewrite (permute_rules ctx _ _ s a P). unfold source_rules.
    split.
    - intros [[K|[r [I B]]]|[r [I B]]]; [now left| |];
        right; exists r; split; try exact B; apply in_app_iff; auto.
    - intros [K|[r [I B]]]; [now left; left|]. apply in_app_iff in I as [I|I].
      + right. now exists r.
      + left. right. now exists r.
  Qed.
End Accounting.

Lemma pointwise_lfp {A : Type} (F G : (A -> Prop) -> A -> Prop) :
    (forall s a, F s a <-> G s a) -> forall a, lfp F a <-> lfp G a.
Proof.
  intros E a. split; intros X p P; apply X; intros b B; apply P; now apply E.
Qed.

Definition joint_law edges initial hs dst := forall (D : Type)
    (input : nat * list D -> Prop)
    (context : (nat * list D -> Prop) -> (nat * list D -> Prop) -> nat * list D -> Prop)
    old_rank new_rank,
  let old := fun g => source_rules input (context g) initial in
  let new := fun g => extension (helpers hs input)
    (target_rules input (context (project g)) dst) in
  (forall e, In e edges -> forall xs, ~ input (producer_id e, xs)) ->
  (forall g s e, In e edges -> forall xs, ~ context g s (producer_id e, xs)) ->
  (forall g, positive (context g)) -> stratified old_rank old -> stratified new_rank new ->
  forall a, evaluate old_rank old a <-> evaluate new_rank new (inl a).

Theorem joint_certificate rank edges redirects kept initial middle hs dst :
    partition_ok edges redirects kept initial middle = true ->
    check_forest rank edges = true -> check_equations (by_owner kept) edges = true ->
    Forall2 image_law edges redirects ->
    law hs middle dst -> joint_law edges initial hs dst.
Proof.
  unfold partition_ok. rewrite andb_true_iff, !same_bag_spec.
  intros [I J] F E W C D input context r t start new Z A K S T.
  pose (keep := fun g s a => ProjectionRules.retained input (by_owner kept) s a \/ context g s a).
  pose (old := fun g => original edges (lookup input) (keep g)).
  assert (L : forall g s a, start g s a <-> old g s a).
  { intro g. exact (initial_rules input (context g) _ _ _ I). }
  assert (O : forall g, positive (old g)).
  { intros g s u U a H. apply (proj1 (L g u a)).
    exact (reduct_positive r start S g s u U a (proj2 (L g s a) H)). }
  clear I.
  assert (P : forall g, positive (keep g)).
  { intros g s u U [k xs] [H|H].
    - left. exact (rows_positive input (by_owner kept k) s u U xs H).
    - right. exact (K g s u U _ H). }
  assert (Q : forall (f : (nat * list D -> Prop) -> nat * list D -> Prop),
      positive f -> positive (redirected edges f)).
  { intros f M s u U a [H|[e [I [B [xs [X Y]]]]]].
    - left. exact (M s u U a H).
    - right. exists e. split; [exact I|]. split; [exact B|].
      exists xs. split; [now apply U|exact Y]. }
  pose proof (reuse_certificate rank (by_owner kept) edges F E D input context A
    O (fun g => Q _ (P g))) as M.
  pose proof (compose (fun a => a) (fun a => a) _ _ _ M (regroup input edges kept context)) as R.
  refine (transport inl start new r t _ S T).
  refine (compose (fun a => a) inl _ _ _ _ (factor_map hs middle dst C D input context K)).
  intros g a. transitivity (lfp (old g) a); [apply pointwise_lfp, L|].
  transitivity (lfp (source_rules input (redirected edges (context g)) kept) a);
    [exact (R g a)|].
  transitivity (lfp (source_rules input (source_rules input (context g) redirects) kept) a);
    [|apply pointwise_lfp; exact (middle_rules input (context g) _ _ _ J)].
  revert a. apply bounded_lfp.
  - apply source_positive, Q, K.
  - apply source_positive, source_positive, K.
  - intros s U a.
    assert (B : forall e, In e edges -> forall xs, s (producer_id e, xs) ->
        rows (lookup input (lfp (old g))) (producer_clauses e) xs).
    { intros e I xs X. apply (equations_complete input _ _ E _ e I xs).
      pose proof (proj2 (R g _) (U _ X)) as Y.
      apply (proj2 (lfp_fixed _ (O g) _)) in Y.
      destruct Y as [[H|H]|H]; [now left|exfalso; exact (A g _ e I xs H)|now right]. }
    unfold source_rules at 1 2.
    rewrite (redirects_spec input (context g) edges redirects s _ W Z B a). reflexivity.
Qed.

Print Assumptions clause_accounting.
Print Assumptions permute_rules.
Print Assumptions initial_rules.
Print Assumptions middle_rules.
Print Assumptions pointwise_lfp.
Print Assumptions wrong_width.
Print Assumptions bounded_lfp.
Print Assumptions source_positive.
Print Assumptions redirects_spec.
Print Assumptions match_row.
Print Assumptions bound_column.
Print Assumptions copied_columns.
Print Assumptions checked_image.
Print Assumptions repeated_output_not_repeated_input.
Print Assumptions by_owner_spec.
Print Assumptions regroup.
Print Assumptions joint_certificate.
Print Assumptions reduct_positive.
Print Assumptions unfold_stage.
Print Assumptions retained.
Print Assumptions prefix.
Print Assumptions reduct_step.
Print Assumptions reduct_prefix.
Print Assumptions evaluate_stable.
Print Assumptions stable_unique.
Print Assumptions compose.
Print Assumptions transport.
Print Assumptions reuse_certificate.
Print Assumptions factor_map.
Print Assumptions lift_certificate.
