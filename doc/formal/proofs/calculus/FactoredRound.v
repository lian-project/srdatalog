From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Catalogue ViewExtension Stratified SignedRules.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RelationalSelection RecursiveViews ConjunctiveRound RecursiveSelection.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Compute intermediate views on the NEXT snapshot from the stored views
   on the OLD snapshot. Read the desired next views from these intermediates.
   A temporary relation need not survive the round or admit batch updates.
   The cut is a proposal, not part of the language of stored states. *)
Definition accepts p hs cut := forallb (readable p hs) cut && reconstructs cut hs.
Definition readers hs (queries : clause -> list clause) targets :=
  map (fun v => map (candidate hs) (queries v)) targets.
Definition run {D} (plans : list (list clause)) (s : db D) : db D :=
  fun i xs => exists qs, nth_error plans i = Some qs /\ rows s qs xs.
Definition factored {D} p hs cut (s : db D) :=
  let mid := run (readers hs (next p) cut) s in
  run (readers cut (fun v => [v]) hs) mid.

Lemma run_exact {D} hs queries targets (r s t : db D) :
    valid hs -> agrees (catalogue hs r) s ->
    (forall v, In v targets -> Forall named (queries v) /\ check hs (queries v) = true /\
      forall xs, rows r (queries v) xs <-> answer t v xs) ->
    agrees (catalogue targets t) (run (readers hs queries targets) s).
Proof.
  intros V A E i xs. rewrite entry. unfold run, readers. rewrite nth_error_map.
  destruct (nth_error targets i) as [v|] eqn:K; [|split; intros [u [F _]]; discriminate].
  destruct (E v (nth_error_In _ _ K)) as [N [C R]].
  pose proof (proj1 (check_exact _ _ V N) C D r xs) as B. rewrite (rows_ext _ _ A) in B.
  split; intros [u [F X]]; injection F as <-.
  - eexists. split; [reflexivity|now rewrite B, R].
  - exists v. split; [reflexivity|now rewrite B, R in X].
Qed.

Theorem factored_exact p hs cut : named_program p -> Forall well_formed hs ->
    Forall well_formed cut -> accepts p hs cut = true -> forall D (r s : db D),
    agrees (catalogue hs r) s -> agrees (catalogue hs (step p r)) (factored p hs cut s).
Proof.
  intros N H T B D r s A. unfold accepts, reconstructs in B. rewrite andb_true_iff, !forallb_forall in B.
  destruct B as [C R]. unfold factored.
  apply (run_exact _ _ _ (step p r) _ _ (valid_list _ T)).
  - apply (run_exact _ _ _ r _ _ (valid_list _ H) A).
    intros v I. pose proof (proj1 (proj1 (Forall_forall _ _) T v I)) as V.
    split; [now apply next_named|]. split; [now apply C|intro; now apply next_exact].
  - intros v I. split; [constructor; [exact (proj1 (proj1 (Forall_forall _ _) H v I))|constructor]|].
    split; [now apply R|]. intro xs. split; [intros [q [[<-|[]] X]]; exact X|].
    intro X. exists v. split; [now left|exact X].
Qed.

(* A two-stage plan cannot make an impossible UCQ round possible:
   homomorphisms are preserved by each stage separately. No distribution
   of intermediate queries through their consumers is needed. *)
Lemma run_hom {D E} plans (r : db D) (s : db E) f : hom r s f -> hom (run plans r) (run plans s) f.
Proof.
  intros H i xs [qs [K [c [I X]]]]. exists qs. split; [exact K|]. exists c.
  split; [exact I|exact (transport _ _ _ H _ _ X)].
Qed.
Theorem sufficient p hs cut : named_program p -> Forall well_formed hs ->
    Forall well_formed cut -> accepts p hs cut = true -> forall v, In v hs -> readable p hs v = true.
Proof.
  intros N H T B v I. destruct (In_nth_error _ _ I) as [i K].
  pose proof (proj1 (proj1 (Forall_forall _ _) H v I)) as V.
  apply (proj2 (rewriting_iff _ _ (valid_list _ H) (next_named p v N V))).
  assert (E : forall (D : Type) (r : db D) xs,
      rows r (next p v) xs <-> factored p hs cut (catalogue hs r) i xs).
  { intros D r xs. rewrite <- (factored_exact p hs cut N H T B D r _ (fun _ _ => iff_refl _) i xs).
    rewrite entry, K, (next_exact _ _ _ _ V). split; [intro; now exists v|intros [w [F X]]; now injection F as <-]. }
  intros D U r s f F xs X. apply E. apply E in X.
  exact (run_hom _ _ _ _ (run_hom _ _ _ _ F) _ _ X).
Qed.

(* Take the branch before constructing the full products. The batch
   check remains mandatory. Only the current members are being tested. *)
Definition test p ds cut hs := if accepts p hs cut then possible hs ds else usable p ds hs.
Definition select p ds cut := Catalogue.greatest (test p ds cut).
Theorem same_catalogue p ds cut hs : named_program p -> Forall well_formed cut ->
    Forall well_formed hs -> select p ds cut hs = choose p ds hs.
Proof.
  intros N T H. unfold select, choose, Catalogue.greatest.
  generalize (length hs). intro n. revert hs H. induction n as [|n IH]; intros hs H; [reflexivity|].
  assert (E : Catalogue.prune (test p ds cut) hs = Catalogue.prune (usable p ds) hs).
  { unfold Catalogue.prune, test. destruct (accepts p hs cut) eqn:B; [|reflexivity].
    apply filter_ext_in. intros v I. unfold usable. now rewrite (sufficient _ _ _ N H T B v I). }
  cbn [Catalogue.descend]. rewrite E. destruct (_ =? _); [reflexivity|]. apply IH.
  apply Forall_forall. intros v I. apply filter_In in I as [I _]. exact (proj1 (Forall_forall _ _) H v I).
Qed.

(* A compiled round is either two nonrecursive blocks or the direct
   recursive program. Neither the test nor compilation is in the loop. *)
Inductive plan := direct (q : program) | stages (first last : list (list clause)).
Definition build p hs cut := if accepts p hs cut then
  stages (readers hs (next p) cut) (readers cut (fun v => [v]) hs)
  else direct (compile p hs).
Definition evaluate {D} b (s : db D) := match b with
  | direct q => step q s | stages first last => run last (run first s) end.
Fixpoint iterate {D} b (s : db D) n := match n with
  | 0 => s | S k => evaluate b (iterate b s k) end.
Theorem rounds {D} p ds cut hs (r s : db D) : named_program p -> Forall well_formed ds ->
    Forall well_formed cut -> Forall well_formed hs -> let u := select p ds cut hs in
    agrees (catalogue u r) s -> forall n,
      agrees (catalogue u (stage p r n)) (iterate (build p u cut) s n).
Proof.
  intros N J T H. rewrite (same_catalogue p ds cut hs N T H). intros u A n.
  destruct (choice p ds hs N J H) as [I [K _]]. pose proof (subset_valid _ _ I H) as U.
  apply obligations in K as [R _]. induction n as [|n IH]; [exact A|].
  cbn [iterate stage]. unfold build at 1. destruct (accepts p u cut) eqn:B.
  - exact (factored_exact p u cut N U T B _ _ _ IH).
  - exact (compile_correct p u N U R _ _ _ IH).
Qed.

(* A Rust Source pair supplies both the program and proposed temporary
   views. Interpreting the definitions on the current snapshot is NOT
   the extra-IDB schedule: that schedule can lag by a round. *)
Module Source.
  Import ViewExtension.Certificate.
  Definition snapshot {D} defs dst (r : db D) : db D :=
    let s := fun a : nat * list D => r (fst a) (snd a) in
    let empty := fun _ : nat * list D => False in
    let mid := SignedRules.run_definitions empty defs s in
    fun i xs => target_rules empty (fun x => x) dst s mid (i,xs).

  Definition exact defs src dst := forall (D : Type) (r s : db D),
    agrees r s -> agrees (step (Stratified.by_owner src) r) (snapshot defs dst s).

  Theorem checked defs cs src dst : SignedRules.indexed defs ->
      certify (map snd defs) cs src dst = true -> exact defs src dst.
  Proof.
    intros I C D r s A i xs.
    pose (t := fun a : nat * list D => s (fst a) (snd a)).
    pose (e := fun _ : nat * list D => False).
    assert (E : agrees r (lookup e t)).
    { intros k ys. unfold lookup, e, t. cbn. rewrite (A k ys). tauto. }
    assert (M : forall a, SignedRules.run_definitions e defs t a <->
        ViewExtension.helpers (map snd defs) e t a).
    { intro a. now apply SignedRules.index_definitions. }
    change (step (Stratified.by_owner src) r i xs <->
      target_rules e (fun x => x) dst t (SignedRules.run_definitions e defs t) (i,xs)).
    transitivity (source_rules e (fun x => x) src t (i,xs)).
    - unfold step, join_db. rewrite (A i xs), (rows_ext _ _ E).
      unfold source_rules. rewrite <- Stratified.by_owner_spec. reflexivity.
    - rewrite (local_binding _ _ _ _ C D e (fun x => x) t (i,xs)).
      assert (B : forall rho bs,
        Forall (reads e t (SignedRules.run_definitions e defs t) rho) bs <->
        Forall (reads e t (ViewExtension.helpers (map snd defs) e t) rho) bs).
      { intros rho bs. induction bs as [|a bs IH]; [split; constructor|].
        rewrite !Forall_cons_iff, IH. destruct a; cbn [reads]; [reflexivity|now rewrite M]. }
      unfold target_rules. now setoid_rewrite B.
  Qed.

  Fixpoint repeat_round {D} defs dst (r : db D) n : db D := match n with
    | 0 => r | S k => snapshot defs dst (repeat_round defs dst r k) end.

  (* Pass the actual helper clauses to the decision procedure, together
     with any other views the caller wants to carry through the cut. *)
  Theorem compare defs src dst ds extra hs : exact defs src dst ->
      let p := Stratified.by_owner src in let cut := map snd defs ++ extra in
      named_program p -> Forall well_formed ds -> Forall well_formed cut ->
      Forall well_formed hs -> let u := select p ds cut hs in
      forall D (r s : db D), agrees (catalogue u r) s -> forall n,
      agrees (catalogue u (repeat_round defs dst r n)) (iterate (build p u cut) s n).
  Proof.
    intros X p cut N J T H u D r s A n i xs.
    assert (R : agrees (stage p r n) (repeat_round defs dst r n)).
    { induction n; [intros j ys; reflexivity|now apply X]. }
    transitivity (catalogue u (stage p r n) i xs).
    2: exact (rounds p ds cut hs r s N J T H A n i xs).
    unfold catalogue, ViewExtension.views. cbn [fst snd]. now rewrite (answer_ext _ _ R).
  Qed.
End Source.

Module Examples.
  (* Reach(x,z) :- Reach(x,y), Edge(y,z). Compute the composition
     Reach;Reach from the new Reach table instead of four mixed arms. *)
  Definition reach x y := atom 1 [x;y].
  Definition edges := rule [atom 0 [0;1]] [0;1].
  Definition paths := rule [reach 0 1] [0;1].
  Definition twice := rule [reach 0 1;reach 1 2] [0;2].
  Definition p : program := fun i => match i with
    | 1 => [rule [reach 0 1;atom 0 [1;2]] [0;2]] | _ => [] end.
  Definition cut := [edges;paths].
  Definition stored := [twice;paths;edges].
  Example reuse : accepts p stored cut = true /\ select p cut cut stored = stored /\
      accepts p stored [paths] = false /\ select p cut [paths] stored = stored /\
      select p [edges] cut stored = [edges].
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions factored_exact.
Print Assumptions sufficient.
Print Assumptions same_catalogue.
Print Assumptions rounds.
Print Assumptions Source.checked.
Print Assumptions Source.compare.
Print Assumptions Examples.reuse.
