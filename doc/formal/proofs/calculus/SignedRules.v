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

Theorem no_reuse src hs dst : stratified_law hs src dst -> joint_law [] src hs dst.
Proof. intros L D input ctx r t old new _ _. exact (L D input ctx r t). Qed.

(* One syntax for every public clause, independent of the proof's division
   into a positive rewrite and its signed context. The helpers still have
   their own vocabulary. No occurrence number or rewrite flag is interpreted. *)
Record public_rule := public { statement_of : statement; negative : list read;
  bindings : list (nat * nat); tests : list (nat * list nat) }.
Definition plain s := public s [] [] [].
Definition direct (r : nat * clause) :=
  emit (fst r) (map original_read (body (snd r))) (head (snd r)).
Definition unchanged r := public
  (emit (predicate r) (map original_read (present r)) (result r))
  (absent r) (parameters r) (guards r).
Definition relational r := match negative r, bindings r, tests r with
  | [], [], [] => true | _, _, _ => false end.
Definition frame rs := map (fun r =>
  let s := statement_of r in
  signed (lhs s) (flat_map (fun x => match x with
    | original_read a => [a] | private_read _ _ => [] end) (rhs s))
    (negative r) (columns s) (bindings r) (tests r))
  (filter (fun r => negb (relational r)) rs).
(* Rebuilding both lists rules out silently dropping e.g. a private call
   in a negative clause. List equality accounts for duplicate occurrences. *)
Definition split_rules rs :=
  (filter relational rs, filter (fun r => negb (relational r)) rs).
Definition accounts rs ctx ss :=
  split_rules rs = (map plain ss, map unchanged ctx).

(* A helper call uses a declaration index, not the position of a rule.
   Only a dense, ordered table of actual heads licenses positional lookup. *)
Definition indexed (ds : list (nat * clause)) :=
  map fst ds = seq 0 (length ds).

Lemma definition_at ds i q :
    indexed ds -> nth_error ds i = Some q ->
    fst q = i /\ template (map snd ds) i = snd q.
Proof.
  intros E N. unfold indexed in E.
  assert (I : i < length ds) by (apply nth_error_Some; congruence).
  split.
  - assert (H : nth i (map fst ds) 0 = fst q).
    { apply nth_error_nth. now rewrite nth_error_map, N. }
    rewrite E, seq_nth in H by exact I. now symmetry.
  - unfold template. apply nth_error_nth. now rewrite nth_error_map, N.
Qed.

Section Whole.
  Context {D : Type}.
  Local Notation Fact := (nat * list D)%type.
  Local Notation DB := (Fact -> Prop).
  Variable input : DB.
  Variable env : environment D.
  Definition run_definitions (ds : list (nat * clause)) (p : DB) (a : Fact) :=
    exists q, In q ds /\ fst q = fst a /\ answer (lookup input p) (snd q) (snd a).

  Lemma index_definitions ds p a : indexed ds ->
      (run_definitions ds p a <-> helpers (map snd ds) input p a).
  Proof.
    intro E. unfold helpers, views. rewrite length_map. split.
    - intros [q [H [O R]]]. apply In_nth_error in H as [i N].
      destruct (definition_at ds i q E N) as [F T].
      rewrite <- O, F, T. split; [apply nth_error_Some; congruence|exact R].
    - intros [I R]. apply nth_error_Some in I.
      destruct (nth_error ds (fst a)) as [q|] eqn:N; [|contradiction].
      destruct (definition_at ds _ q E N) as [F T].
      exists q. split; [eapply nth_error_In; exact N|]. rewrite T in R. now split.
  Qed.

  Definition run_rules rs (g p h : DB) (a : Fact) :=
    exists r, In r rs /\ lhs (statement_of r) = fst a /\ exists rho,
      Forall (reads input p h rho) (rhs (statement_of r)) /\
      Forall (fun x => ~ hit (lookup input g) rho x) (negative r) /\
      Forall (fun b => rho (fst b) = value D env (snd b)) (bindings r) /\
      Forall (fun b => test D env (fst b) (map rho (snd b))) (tests r) /\
      map rho (columns (statement_of r)) = snd a.

  Lemma regroup_public rs ctx ss g p h a :
    accounts rs ctx ss ->
    (run_rules rs g p h a <-> target_rules input (context input env ctx g) ss p h a).
  Proof.
    intro E.
    assert (I : forall r, In r rs <-> In r (map plain ss) \/ In r (map unchanged ctx)).
    { intro r. unfold accounts, split_rules in E. injection E as P N.
      rewrite <- P, <- N, !filter_In. destruct (relational r); cbn; intuition discriminate. }
    split.
    - intros [r [X [L [rho [P [N [B [T R]]]]]]]].
      apply I in X. rewrite !in_map_iff in X. destruct X as [[s [<- X]]|[s [<- X]]].
      + right. exists s. split; [exact X|]. split; [exact L|]. now exists rho.
      + left. exists s. split; [exact X|]. split; [exact L|]. exists rho.
        cbn in P. rewrite Forall_map in P. exact (conj P (conj N (conj (conj B T) R))).
    - intros [[r [X [L [rho [P [N [[B T] R]]]]]]]|[s [X [L [rho [P R]]]]]].
      + exists (unchanged r). split; [apply I; right; now apply in_map|].
        split; [exact L|]. exists rho. split; [cbn; now rewrite Forall_map|].
        exact (conj N (conj B (conj T R))).
      + exists (plain s). split; [apply I; left; now apply in_map|].
        split; [exact L|]. exists rho. split; [exact P|].
        exact (conj (Forall_nil _) (conj (Forall_nil _) (conj (Forall_nil _) R))).
  Qed.

  Lemma regroup_original rs ctx src g p a :
    accounts rs ctx (map direct src) ->
    (run_rules rs g p (fun _ => False) a <-> source_rules input (context input env ctx g) src p a).
  Proof.
    intro E. rewrite (regroup_public _ _ _ _ _ _ _ E).
    split; intros [K|[r [X [L [rho [P R]]]]]]; try (now left); right.
    - apply in_map_iff in X as [s [<- X]]. exists s. split; [exact X|].
      split; [exact L|]. exists rho. cbn in P. rewrite Forall_map in P. now split.
    - exists (direct r). split; [now apply in_map|]. split; [exact L|].
      exists rho. cbn. rewrite Forall_map. now split.
  Qed.
End Whole.

Lemma same_evaluation {A : Type} rank (R S : (A -> Prop) -> (A -> Prop) -> A -> Prop) :
    stratified rank S -> (forall g p a, R g p a <-> S g p a) ->
    forall a, evaluate rank R a <-> evaluate rank S a.
Proof.
  intros H E. apply (transport (fun a => a) R S rank rank).
  - intros g a. apply pointwise_lfp, E.
  - intros a g h p q G P X. apply E. apply (H a g h p q G P). now apply E.
  - exact H.
Qed.

Definition whole_law inputs first last ds r t u :=
  forall (D : Type) (data : nat * list D -> Prop) (env : environment D),
  let input := fun a => In (fst a) inputs /\ data a in
  let old := fun g p => run_rules input env first g p (fun _ => False) in
  let new := fun g => extension (run_definitions input ds) (run_rules input env last (project g)) in
  forall a, evaluate (original_rank r) old a <-> evaluate (extended_rank t u) new (inl a).

(* The intermediate list is checked against the actual input of the
   factor certificate. It needs no choice of intermediate strata. *)
Definition middle_law first middle mid := accounts middle (frame first) (map direct mid) /\
  forall (D : Type) (input : nat * list D -> Prop) (env : environment D) g p a,
    run_rules input env middle g p (fun _ => False) a <->
    source_rules input (context input env (frame first) g) mid p a.

Lemma checked_middle first middle mid :
    accounts middle (frame first) (map direct mid) -> middle_law first middle mid.
Proof. intro M. split; [exact M|]. intros. now apply regroup_original. Qed.

Theorem checked_program inputs edges first last src ds dst r t u :
    let hs := map snd ds in
    indexed ds ->
    accounts first (frame first) (map direct src) ->
    accounts last (frame first) dst ->
    excludes inputs (frame first) edges = true ->
    check_context r (frame first) = true -> check_source r src = true ->
    check_context t (frame first) = true -> check_target t u hs dst = true ->
    joint_law edges src hs dst -> whole_law inputs first last ds r t u.
Proof.
  intros hs Idefs F L X C P B T J D data env input old new a.
  pose (ctx := context input env (frame first)).
  pose (start := fun g => source_rules input (ctx g) src).
  pose (finish := fun g : nat * list D + nat * list D -> Prop =>
    extension (helpers hs input) (target_rules input (ctx (project g)) dst)).
  pose proof (source_rank input env r _ _ C P) as S.
  pose proof (target_rank input env t u _ _ _ B T) as V.
  transitivity (evaluate (original_rank r) start a).
  - apply same_evaluation; [exact S|].
    intros g p b. exact (regroup_original input env _ _ _ g p b F).
  - transitivity (evaluate (extended_rank t u) finish (inl a)).
    + unfold excludes in X. rewrite forallb_forall in X.
      apply (J D input ctx).
      * intros e I xs [Y _]. specialize (X e I). rewrite andb_true_iff, !forallb_forall in X.
        pose proof (proj1 X _ Y) as Z. cbn in Z. now rewrite Nat.eqb_refl in Z.
      * intros g s e I xs [v [W [O _]]]. specialize (X e I).
        rewrite andb_true_iff, !forallb_forall in X. pose proof (proj2 X v W) as Z.
        rewrite O in Z. cbn in Z. now rewrite Nat.eqb_refl in Z.
      * apply (reduct_positive _ _ (context_rank input env r _ C)).
      * exact S.
      * exact V.
    + symmetry. apply same_evaluation; [exact V|].
      intros g p [b|b]; [exact (regroup_public input env _ _ _ (project g) (project p)
        (fun x => p (inr x)) b L)|exact (index_definitions input ds (project p) b Idefs)].
Qed.

Example private_ownership :
  let q := rule [] [] in
  indexed [(0,q);(1,q)] /\ ~ indexed [(1,q);(0,q)] /\ ~ indexed [(0,q);(0,q)].
Proof. repeat split; discriminate. Qed.

Print Assumptions definition_at.
Print Assumptions index_definitions.
Print Assumptions regroup_public.
Print Assumptions regroup_original.
Print Assumptions same_evaluation.
Print Assumptions checked_middle.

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

Example public_accounting :
  let a := emit 1 [] [0] in let b := signed 1 [] [(0,[Some 0])] [0] [] [] in
  accounts [plain a; unchanged b; plain a] [b] [a;a] /\
  ~ accounts [plain a; unchanged b] [b] [a;a] /\
  ~ accounts [plain a; unchanged b; unchanged b] [b] [a] /\
  ~ accounts [public a [] [] [(0,[0])]] [] [a] /\
  ~ accounts [public (emit 1 [private_read 0 []] [0]) (absent b) [] []] [b] [].
Proof. repeat split; discriminate. Qed.
Print Assumptions public_accounting.

Print Assumptions context_rank.
Print Assumptions source_rank.
Print Assumptions target_rank.
Print Assumptions checked_program.
Print Assumptions no_reuse.
Print Assumptions signed_checks.
