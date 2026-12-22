From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Substitution ViewExtension.
From Calculus Require Import ProjectionRules CanonicalViews.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Expand the canonical view query back over the base schema. Only a
   head variable is shared with the caller. Each occurrence reserves
   a separate interval of names for existential witnesses. *)
Fixpoint slot (xs ys : list nat) (x : nat) : option nat :=
  match xs,ys with
  | a :: rest,b :: tail => if x =? a then Some b else slot rest tail x
  | _,_ => None end.
Definition instantiate base v ys x :=
  match slot (head v) ys x with Some y => y | None => base + x end.

Lemma slot_spec xs f x : slot xs (map f xs) x =
    if in_dec Nat.eq_dec x xs then Some (f x) else None.
Proof.
  induction xs as [|y xs IH]; [reflexivity|]. cbn [slot map].
  destruct (x =? y) eqn:E, (in_dec Nat.eq_dec x (y :: xs)) as [I|I].
  - now apply Nat.eqb_eq in E; subst.
  - apply Nat.eqb_eq in E. exfalso. apply I. now left.
  - apply Nat.eqb_neq in E. rewrite IH. destruct (in_dec Nat.eq_dec x xs); [reflexivity|].
    destruct I; congruence.
  - rewrite IH. destruct (in_dec Nat.eq_dec x xs); [exfalso; apply I; now right|reflexivity].
Qed.

Definition bound xs := S (fold_right Nat.max 0 xs).
Lemma bounded xs x : In x xs -> x < bound xs.
Proof.
  unfold bound. induction xs as [|y xs IH]; [contradiction|]. cbn [fold_right].
  intros [<-|I]; [lia|specialize (IH I); lia].
Qed.
Definition start p := bound (head p ++ ViewExtension.vars p).
Definition local hs (t : tuple) := ViewExtension.template hs (fst t).
Fixpoint expand hs base (ts : list tuple) : list read :=
  match ts with
  | [] => []
  | t :: rest => let v := local hs t in
    body (rename (instantiate base v (snd t)) v) ++
    expand hs (base + bound (ViewExtension.vars v)) rest end.
Definition unfold_candidate hs p := rule (expand hs (start p) (calls hs p)) (head p).

Lemma call_shape hs p t : valid hs -> In t (calls hs p) ->
    named (local hs t) /\ fst t < length hs /\
    (exists f, snd t = map f (head (local hs t))) /\
    (forall x, In x (snd t) -> x < start p).
Proof.
  destruct t as [i xs]. intros V I. apply (calls_spec _ _ _ _ V) in I as [K A].
  destruct (V i K) as [N S0]. split; [exact N|]. split; [exact K|]. split.
  - destruct A as [f [_ E]]. exists f. now symmetry.
  - intros x X. apply bounded, in_or_app. right. exact (active_domain _ _ _ N S0 A x X).
Qed.

Lemma named_expansion hs p : valid hs -> named (unfold_candidate hs p).
Proof.
  intro V. unfold named, unfold_candidate. cbn [body].
  enough (H : forall ts base, incl ts (calls hs p) ->
      forall a, In a (expand hs base ts) -> exists i xs, a = atom i xs)
    by (apply H, incl_refl).
  intros ts. induction ts as [|t ts IH]; intros base L a I; [contradiction|].
  cbn [expand] in I. apply in_app_iff in I as [I|I].
  - apply in_map_iff in I as [b [<- B]].
    destruct (proj1 (call_shape _ _ _ V (L t (or_introl eq_refl))) b B) as [i [xs ->]].
    rewrite rename_atom. eauto.
  - eapply IH; [|exact I]. intros u U. apply L. now right.
Qed.

Section Expansion.
  Context {D : Type} (r : db D) (hs : list clause) (p : clause) (V : valid hs).
  Local Notation hits := (hit (catalogue hs r)).
  Definition prefix n (rho tau : nat -> D) := forall x, x < n -> tau x = rho x.

  Lemma expansion ts base rho : incl ts (calls hs p) -> start p <= base ->
      (Forall (hits rho) (map encode ts) <->
       exists tau, prefix base rho tau /\ Forall (hit r tau) (expand hs base ts)).
  Proof.
    revert base rho. induction ts as [|t ts IH]; intros base rho L B.
    { split; [intro; exists rho; split; [intros x _; reflexivity|constructor]|intro; constructor]. }
    destruct (call_shape _ _ _ V (L _ (or_introl eq_refl))) as [N [K [[f F] R]]].
    set (v := local hs t) in *. set (n := base + bound (ViewExtension.vars v)).
    assert (T : incl ts (calls hs p)) by (intros u U; apply L; now right).
    assert (G : start p <= n) by (unfold n; lia).
    assert (P : forall x, In x (head v) -> f x < base).
    { intros x X. apply Nat.lt_le_trans with (start p); [apply R; rewrite F; now apply in_map|exact B]. }
    cbn [map expand]. rewrite Forall_cons_iff. unfold encode at 1. rewrite hit_atom.
    unfold catalogue at 1. unfold ViewExtension.views. cbn [fst snd]. fold (local hs t). fold v.
    rewrite F, map_map. split.
    - intros [[_ [sigma [H E]]] A].
      (* Install this call's witnesses before recursing, not into an
         environment already used to interpret the remaining calls. *)
      pose (mid := fun x => if x <? base then rho x else sigma (x - base)).
      assert (M : prefix base rho mid).
      { intros x X. unfold mid. now rewrite (proj2 (Nat.ltb_lt _ _) X). }
      assert (A' : Forall (hits mid) (map encode ts)).
      { rewrite Forall_map, Forall_forall in A |- *. intros u I.
        specialize (A u I). unfold encode in A |- *. rewrite hit_atom in A |- *.
        replace (map mid (snd u)) with (map rho (snd u)); [exact A|].
        apply map_ext_in. intros x X. symmetry. apply M.
        destruct (call_shape _ _ _ V (T u I)) as [_ [_ [_ W]]]. specialize (W x X). lia. }
      destruct (proj1 (IH n mid T G) A') as [w [W Y]]. exists w. split.
      + intros x X. rewrite W by (unfold n; lia). now apply M.
      + apply Forall_app. split; [|exact Y]. apply ViewExtension.renamed_hits.
        apply (ViewExtension.hits_scoped r v sigma); [|exact H].
        intros x X. unfold instantiate. rewrite slot_spec. destruct (in_dec Nat.eq_dec x (head v)) as [J|J].
        * specialize (P x J). rewrite W by (unfold n; lia). rewrite M by exact P.
          exact (ViewExtension.map_agree (head v) _ _ E x J).
        * rewrite W by (unfold n; pose proof (bounded _ _ X); lia).
          unfold mid. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r base x)).
          now replace (base + x - base) with x by lia.
    - intros [tau [U A]]. apply Forall_app in A as [H Z]. split.
      + split; [exact K|]. exists (fun x => tau (instantiate base v (map f (head v)) x)).
        split; [now apply ViewExtension.renamed_hits|]. apply map_ext_in. intros x X.
        unfold instantiate. rewrite slot_spec. destruct (in_dec Nat.eq_dec x (head v)); [now apply U, P|contradiction].
      + assert (A : Forall (hits tau) (map encode ts)).
        { apply (proj2 (IH n tau T G)). exists tau. split; [intros x _; reflexivity|exact Z]. }
        rewrite Forall_map, Forall_forall in A |- *. intros u I. specialize (A u I).
        unfold encode. unfold encode in A. rewrite hit_atom in A |- *.
        replace (map rho (snd u)) with (map tau (snd u)); [exact A|].
        apply map_ext_in. intros x X. apply U.
        destruct (call_shape _ _ _ V (T u I)) as [_ [_ [_ W]]]. specialize (W x X). lia.
  Qed.

  Theorem expand_exact xs : answer (catalogue hs r) (candidate hs p) xs <->
      answer r (unfold_candidate hs p) xs.
  Proof.
    split; intros [rho [A E]].
    - destruct (proj1 (expansion _ _ rho (incl_refl _) (le_n _)) A) as [tau [P H]].
      exists tau. split; [exact H|]. rewrite <- E. apply map_ext_in. intros x X.
      apply P, bounded, in_or_app. now left.
    - exists rho. split; [|exact E]. apply (proj2 (expansion _ _ rho (incl_refl _) (le_n _))).
      exists rho. split; [intros x _; reflexivity|exact A].
  Qed.
End Expansion.

Definition check hs ps := covered (map (unfold_candidate hs) ps) ps.
Definition exact_rewriting hs ps qs := forall (D : Type) (r : db D) xs,
    rows (catalogue hs r) qs xs <-> rows r ps xs.

Theorem check_exact hs ps : valid hs -> Forall named ps ->
    (check hs ps = true <-> exact_rewriting hs ps (map (candidate hs) ps)).
Proof.
  intros V N. unfold check. rewrite containment; [|rewrite Forall_map; apply Forall_forall;
    intros; now apply named_expansion|exact N].
  split.
  - intros H D r xs. split.
    + intros [q [I A]]. apply in_map_iff in I as [p [<- I]]. apply H.
      exists (unfold_candidate hs p). split; [now apply in_map|now apply expand_exact].
    + intros [p [I A]]. exists (candidate hs p). split; [now apply in_map|].
      rewrite Forall_forall in N. now apply cover; auto.
  - intros H D r xs [q [I A]]. apply in_map_iff in I as [p [<- I]]. apply H.
    exists (candidate hs p). split; [now apply in_map|now apply expand_exact].
Qed.

Theorem complete hs ps : valid hs -> Forall named ps ->
    (check hs ps = true <-> exists qs, exact_rewriting hs ps qs).
Proof.
  intros V N. rewrite (check_exact hs ps V N). split; [intro H; eexists; exact H|].
  intros [qs H] D r xs. rewrite Forall_forall in N. split.
  - intros [q [I A]]. apply in_map_iff in I as [p [<- I]]. apply H.
    eapply (least_cover hs p (fun T s ys => rows s qs ys)); [| |exact V|now apply N|exact A].
    + intros X Y u v f M ys [k [J K]]. exists k. split; [exact J|exact (transport u v f M _ _ K)].
    + intros X u ys P. apply H. now exists p.
  - intros [p [I A]]. exists (candidate hs p). split; [now apply in_map|now apply cover; auto].
Qed.

(* An unbound output of a candidate could be changed to a fresh value
   without changing any read. On a canonical input no safe source arm
   can return that value, even if a different arm covers the candidate. *)
Theorem range_restricted hs ps : valid hs -> Forall named ps -> Forall safe ps ->
    check hs ps = true -> Forall safe (map (candidate hs) ps).
Proof.
  intros V N S0 C. apply (check_exact hs ps V N) in C.
  rewrite Forall_map, Forall_forall. intros p I x X.
  destruct (in_dec Nat.eq_dec x (ViewExtension.vars (candidate hs p))) as [J|J]; [exact J|].
  pose (fresh := bound (ViewExtension.vars p)).
  pose (f := fun y => if Nat.eq_dec y x then fresh else y).
  assert (A : rows (catalogue hs (canonical p)) (map (candidate hs) ps) (map f (head p))).
  { exists (candidate hs p). split; [now apply in_map|]. exists f. split; [|reflexivity].
    apply (ViewExtension.hits_scoped _ _ (fun y => y)).
    - intros y Y. unfold f. destruct (Nat.eq_dec y x); congruence.
    - apply candidate_body; [exact V|]. intros i ys R. now rewrite map_id. }
  apply C in A as [q [Q A]]. rewrite Forall_forall in S0,N.
  assert (F : In (f x) (ViewExtension.vars p)).
  { apply (active_domain _ _ _ (N q Q) (S0 q Q) A). now apply in_map. }
  unfold f in F. destruct (Nat.eq_dec x x); [|contradiction].
  exact (False_rect _ (Nat.lt_irrefl fresh (bounded _ _ F))).
Qed.

Module Examples.
  Definition edge x y := atom 0 [x;y].
  Definition path := rule [edge 0 1; edge 1 2] [0;2].
  Definition from_node := rule [edge 4 5] [4].
  Definition to_node := rule [edge 4 5] [5].
  Definition both := rule [edge 4 5] [4;5].
  Definition diagonal := rule [edge 4 4] [4;4].

  Example joins :
    check [from_node;to_node] [path] = false /\
    check [both] [path] = true /\
    check [diagonal] [path] = false /\
    check [diagonal] [rule [edge 0 0] [0]] = true /\
    check [both] [rule [edge 0 0] [0;0]] = true /\
    check [from_node] [rule [edge 0 1] [0;0]] = true /\
    check [from_node] [rule [edge 0 1] [1]] = false.
  Proof. vm_compute. repeat split. Qed.

  (* The two calls on the same view must have independent local names.
     A spurious shared witness would incorrectly prove this query. *)
  Example independent :
    check [from_node] [rule [edge 0 2; edge 1 2] [0;1]] = false /\
    check [from_node] [rule [edge 0 2; edge 1 3] [0;1]] = true /\
    check [from_node] [rule [edge 0 2; edge 1 2] [0;1];
                       rule [edge 0 2; edge 1 3] [0;1]] = true /\
    check [] [] = true /\
    check [] [rule [] []] = true /\
    check [] [rule [edge 0 1] []] = false /\
    check [rule [edge 0 1] []] [rule [edge 3 4] []] = true.
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions named_expansion.
Print Assumptions expansion.
Print Assumptions expand_exact.
Print Assumptions check_exact.
Print Assumptions complete.
Print Assumptions range_restricted.
Print Assumptions Examples.joins.
Print Assumptions Examples.independent.
