From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import ProjectionFold ProjectionRules ViewExtension Stratified.
Import ListNotations ViewExtension.Certificate.
Unset Implicit Arguments.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* Unchanged clauses share one valuation across both polarities. A negative
   literal excludes every matching row, not just one choice of wildcards. *)
Record signed_rule := signed { predicate : nat; present : list read;
  absent : list read; result : list nat;
  parameters : list (nat * nat); guards : list (nat * list nat) }.
(* A closed argument pins a fresh variable, outside any negation. The
   host interpretation is fixed across rules, strata and both programs.
   Predicates receive their written logical arguments, never a database. *)
Record environment (D : Type) := host {
  value : nat -> D;
  test : nat -> list D -> Prop
}.
Definition within (rank : nat -> nat) n (xs : list read) :=
  forallb (fun x => rank (fst x) <=? n) xs.
Definition check_context rank rs := forallb (fun r =>
  within rank (rank (predicate r)) (present r) &&
  forallb (fun x => rank (fst x) <? rank (predicate r)) (absent r)) rs.
Definition check_source rank (src : list (nat * clause)) :=
  forallb (fun r => within rank (rank (fst r)) (body (snd r))) src.
Definition check_target rank aux hs dst :=
  forallb (fun i => within rank (aux i) (body (template hs i))) (seq 0 (length hs)) &&
  forallb (fun r => forallb (fun x => match x with
    | original_read a => rank (fst a) <=? rank (lhs r)
    | private_read i _ => aux i <=? rank (lhs r)
    end) (rhs r)) dst.
Definition excludes inputs rs edges := forallb (fun e =>
  forallb (fun i => negb (i =? producer_id e)) inputs &&
  forallb (fun r => negb (predicate r =? producer_id e)) rs) edges.

Section Semantics.
  Context {D : Type}.
  Local Notation Fact := (nat * list D)%type.
  Local Notation DB := (Fact -> Prop).
  Variable input : DB.
  Variable env : environment D.
  Definition accepts r (rho : nat -> D) :=
    Forall (fun binding => rho (fst binding) = value D env (snd binding)) (parameters r) /\
    Forall (fun guard => test D env (fst guard) (map rho (snd guard))) (guards r).
  Definition context rs (g p : DB) (a : Fact) := exists r, In r rs /\
    predicate r = fst a /\ exists rho,
    Forall (hit (lookup input p) rho) (present r) /\
    Forall (fun x => ~ hit (lookup input g) rho x) (absent r) /\
    accepts r rho /\ map rho (result r) = snd a.
  Definition original_rank (rank : nat -> nat) (a : Fact) := rank (fst a).
  Definition extended_rank rank aux (a : Fact + Fact) := match a with
    | inl b => original_rank rank b | inr b => original_rank aux b end.

  Lemma move_hit (p q : DB) rho x :
      (forall row, p (fst x,row) -> q (fst x,row)) ->
      hit (lookup input p) rho x -> hit (lookup input q) rho x.
  Proof.
    intros U [row [M R]]. exists row. split; [exact M|].
    destruct R as [I|X]; [now left|right; exact (U row X)].
  Qed.
  Lemma move_body rank n (p q : DB) rho xs :
      within rank n xs = true ->
      (forall b, original_rank rank b <= n -> p b -> q b) ->
      Forall (hit (lookup input p) rho) xs -> Forall (hit (lookup input q) rho) xs.
  Proof.
    unfold within. rewrite forallb_forall, !Forall_forall. intros C U B x I.
    apply (move_hit p q); [intro row; apply U; exact (proj1 (Nat.leb_le _ _) (C x I))|auto].
  Qed.
  Lemma context_rank rank rs : check_context rank rs = true ->
      stratified (original_rank rank) (context rs).
  Proof.
    unfold check_context. rewrite forallb_forall.
    intros C a g h p q G U [r [I [O [rho [B [N H]]]]]].
    specialize (C r I). rewrite andb_true_iff, forallb_forall in C.
    destruct C as [P L]. rewrite O in P, L.
    exists r. split; [exact I|]. split; [exact O|]. exists rho.
    split; [exact (move_body rank _ p q rho _ P U B)|]. split; [|exact H].
    rewrite Forall_forall in N |- *. intros x J X. apply (N x J).
    apply (move_hit h g); [|exact X]. intro row.
    exact (proj2 (G (fst x,row) (proj1 (Nat.ltb_lt _ _) (L x J)))).
  Qed.
  Lemma source_rank rank rs src :
      check_context rank rs = true -> check_source rank src = true ->
      stratified (original_rank rank) (fun g => source_rules input (context rs g) src).
  Proof.
    unfold check_source. rewrite forallb_forall.
    intros F C a g h p q G U [X|[r [I [O [rho [B H]]]]]].
    - left. exact (context_rank rank rs F a g h p q G U X).
    - specialize (C r I). rewrite O in C. right. exists r. split; [exact I|].
      split; [exact O|]. exists rho. split; [exact (move_body rank _ p q rho _ C U B)|exact H].
  Qed.
  Lemma target_rank rank aux rs hs dst :
      check_context rank rs = true -> check_target rank aux hs dst = true ->
      stratified (extended_rank rank aux) (fun g => extension (helpers hs input)
        (target_rules input (context rs (project g)) dst)).
  Proof.
    unfold check_target. rewrite andb_true_iff, !forallb_forall.
    intros F [C T] [a|a] g h p q G U.
    - intros [X|[r [I [O [rho [B H]]]]]].
      + left. exact (context_rank rank rs F a (project g) (project h) (project p) (project q)
          (fun b => G (inl b)) (fun b => U (inl b)) X).
      + right. exists r. split; [exact I|]. split; [exact O|]. exists rho. split; [|exact H].
        specialize (T r I). rewrite forallb_forall in T. rewrite Forall_forall in B |- *.
        intros x J. specialize (T x J). specialize (B x J). rewrite O in T.
        destruct x as [x|i args]; cbn in T; apply Nat.leb_le in T.
        * apply (move_hit (project p) (project q)); [intro row; exact (U (inl (fst x,row)) T)|exact B].
        * exact (U (inr (i,map rho args)) T B).
    - intros [I [rho [B H]]]. split; [exact I|]. exists rho. split; [|exact H].
      apply (move_body rank (aux (fst a)) (project p) (project q));
        [apply C, in_seq; auto with arith|exact (fun b => U (inl b))|exact B].
  Qed.
End Semantics.

(* Restrict arbitrary input data to the declared EDB. The intermediate
   frame is checked too, but its ranks are irrelevant to composition. *)
Definition program_law inputs old_rules new_rules src hs dst r t u :=
  forall (D : Type) (data : nat * list D -> Prop) (env : environment D),
  let input := fun a => In (fst a) inputs /\ data a in
  let old := fun g => source_rules input (context input env old_rules g) src in
  let new := fun g => extension (helpers hs input)
    (target_rules input (context input env new_rules (project g)) dst) in
  forall a, evaluate (original_rank r) old a <-> evaluate (extended_rank t u) new (inl a).

Theorem checked_program inputs edges first middle last src hs dst r t u :
    first = middle -> middle = last ->
    excludes inputs first edges = true ->
    check_context r first = true -> check_source r src = true ->
    check_context t last = true -> check_target t u hs dst = true ->
    joint_law edges src hs dst -> program_law inputs first last src hs dst r t u.
Proof.
  intros <- <- E F S G T J D data env input old new.
  unfold excludes in E. rewrite forallb_forall in E.
  apply (J D input (context input env first)).
  - intros e I xs [X _]. specialize (E e I). rewrite andb_true_iff, !forallb_forall in E.
    pose proof (proj1 E _ X) as B. cbn in B. now rewrite Nat.eqb_refl in B.
  - intros g s e I xs [v [V [O _]]]. specialize (E e I).
    rewrite andb_true_iff, !forallb_forall in E. pose proof (proj2 E v V) as B.
    rewrite O in B. cbn in B. now rewrite Nat.eqb_refl in B.
  - apply (reduct_positive _ _ (context_rank input env r first F)).
  - exact (source_rank input env r first src F S).
  - exact (target_rank input env t u first hs dst G T).
Qed.

Theorem no_reuse src hs dst : stratified_law hs src dst -> joint_law [] src hs dst.
Proof. intros L D input ctx r t old new _ _. exact (L D input ctx r t). Qed.

Example signed_checks :
  let r := signed 1 [(1,[Some 0])] [(0,[Some 0;None])] [0] [] [] in
  check_context (fun k => k) [r] = true /\
  check_context (fun _ => 0) [r] = false /\
  check_target (fun _ => 0) (fun _ => 1) [rule [] []] [emit 0 [private_read 0 []] []] = false /\
  check_target (fun _ => 1) (fun _ => 0) [rule [(0,[])] []] [] = false /\
  check_source (fun k => k) [(0,rule [(1,[])] [])] = false /\
  excludes [1] [] [edge 2 1 [] [] []] = false /\
  excludes [] [r] [edge 2 1 [] [] []] = false.
Proof. repeat split; reflexivity. Qed.

Print Assumptions context_rank.
Print Assumptions source_rank.
Print Assumptions target_rank.
Print Assumptions checked_program.
Print Assumptions no_reuse.
Print Assumptions signed_checks.
