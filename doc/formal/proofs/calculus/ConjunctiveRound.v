From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require ViewExtension.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting RecursiveViews.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A call to a rule with a repeated head variable may identify two
   variables of the caller. Solve those equalities on the whole branch,
   including the output, not just inside the replacement atom. *)
Definition equations := list (nat * nat).
Definition solves {D} (rho : nat -> D) (es : equations) :=
  Forall (fun e => rho (fst e) = rho (snd e)) es.
Fixpoint unify (es : equations) : nat -> nat := match es with
  | [] => fun x => x
  | (x,y) :: rest => let f := unify rest in
    let a := f x in let b := f y in
    fun z => let u := f z in if u =? a then b else u
  end.
Lemma unifier es : solves (unify es) es.
Proof.
  induction es as [|[x y] es IH]; [constructor|]. constructor.
  - cbn [unify fst snd]. rewrite Nat.eqb_refl. now destruct (_ =? _).
  - unfold solves in *. rewrite Forall_forall in *. intros e I. cbn [unify]. now rewrite (IH e I).
Qed.
Lemma factors {D} (rho : nat -> D) es : solves rho es -> forall x, rho (unify es x) = rho x.
Proof.
  induction es as [|[a b] es IH]; [reflexivity|]. unfold solves. rewrite Forall_cons_iff.
  intros [E H] x. specialize (IH H). cbn [fst snd] in E. cbn [unify].
  destruct (unify es x =? unify es a) eqn:T; [|apply IH].
  apply Nat.eqb_eq in T. rewrite IH, <- E, <- (IH a), <- T. apply IH.
Qed.
Lemma paired {D} (rho : nat -> D) xs ys : length xs = length ys ->
    (solves rho (combine xs ys) <-> map rho xs = map rho ys).
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] L; try discriminate.
  - split; constructor.
  - injection L as L. unfold solves in *. cbn [combine map]. rewrite Forall_cons_iff, IH by exact L.
    cbn [fst snd]. split; [intros [-> ->]; reflexivity|intro E; now injection E].
Qed.

Record branch := arm { atoms : list read; equalities : equations }.
Definition append a b := arm (atoms a ++ atoms b) (equalities a ++ equalities b).
Definition flat xs t := rename (unify (equalities t)) (rule (atoms t) xs).
Definition holds {D} (r : db D) rho t := Forall (hit r rho) (atoms t) /\ solves rho (equalities t).
Lemma append_holds {D} (r : db D) rho a b :
    holds r rho (append a b) <-> holds r rho a /\ holds r rho b.
Proof. unfold holds, solves, append. cbn [atoms equalities]. rewrite !Forall_app. tauto. Qed.
Lemma flat_exact {D} (r : db D) xs t ys : answer r (flat xs t) ys <->
    exists rho, holds r rho t /\ map rho xs = ys.
Proof.
  unfold flat, answer. split.
  - intros [rho [B E]]. apply (proj1 (ViewExtension.renamed_hits r (rule (atoms t) xs) _ rho)) in B.
    exists (fun x => rho (unify (equalities t) x)). split; [split; [exact B|]|rewrite <- map_map; exact E].
    unfold solves. apply Forall_forall. intros e I. f_equal.
    exact (proj1 (Forall_forall _ _) (unifier _) e I).
  - intros [rho [[B H] E]]. exists rho. split.
    + apply (proj2 (ViewExtension.renamed_hits r (rule (atoms t) xs) _ rho)).
      apply (ViewExtension.hits_scoped r (rule (atoms t) xs) rho); [|exact B].
      intros x _. symmetry. now apply factors.
    + cbn [rename head]. rewrite map_map, <- E. apply map_ext. now apply factors.
Qed.

(* Fresh intervals are disjoint across occurrences. Alternatives for one
   occurrence share an interval, so the suffix is constructed only once.
   [arguments] is used on named reads only. *)
Definition arguments (a : read) := map (fun x => match x with Some n => n | None => 0 end) (snd a).
Lemma arguments_atom i xs : arguments (atom i xs) = xs.
Proof. unfold arguments, atom. cbn [snd]. rewrite map_map. apply map_id. Qed.
Definition producers (p : program) (a : read) :=
  filter (fun c => length (head c) =? length (arguments a)) (p (fst a)).
Definition allocate p a := fold_right Nat.max 0 (map start (producers p a)).
Lemma fits p a c : In c (producers p a) -> start c <= allocate p a.
Proof.
  intro C. pose proof (in_map start _ _ C) as I. unfold allocate.
  induction (map start (producers p a)) as [|n ns IH]; [contradiction|].
  cbn [fold_right]. destruct I as [<-|I]; [lia|specialize (IH I); lia].
Qed.
Definition derive base a c := let f := Nat.add base in
  arm (body (rename f c)) (combine (arguments a) (map f (head c))).
Definition options p base a := arm [a] [] :: map (derive base a) (producers p a).
Fixpoint branches p base (bs : list read) := match bs with
  | [] => [arm [] []]
  | a :: rest => let tail := branches p (base + allocate p a) rest in
    flat_map (fun t => map (append t) tail) (options p base a)
  end.
Lemma branches_cons p base a bs t : In t (branches p base (a :: bs)) <->
    exists u w, In u (options p base a) /\ In w (branches p (base + allocate p a) bs) /\
      t = append u w.
Proof.
  cbn [branches]. rewrite in_flat_map. split.
  - intros [u [I J]]. apply in_map_iff in J as [w [<- J]]. now exists u,w.
  - intros [u [w [I [J ->]]]]. exists u. split; [exact I|now apply in_map].
Qed.
Definition scoped base (a : read) := exists i xs, a = atom i xs /\ forall x, In x xs -> x < base.
Section Semantics.
  Context {D : Type} (r : db D) (p : program).
  Lemma backward base a rho tau t : scoped base a -> prefix base rho tau ->
      In t (options p base a) -> holds r tau t -> hit (step p r) rho a.
  Proof.
    intros [i [xs [-> L]]] U [<-|I] [B H]; rewrite hit_atom.
    - left. inversion B as [|? ? X]; subst. apply hit_atom in X.
      replace (map rho xs) with (map tau xs); [exact X|apply map_ext_in; intros; now apply U, L].
    - apply in_map_iff in I as [c [<- C]]. apply filter_In in C as [J K].
      apply Nat.eqb_eq in K. rewrite arguments_atom in K. right. exists c. split; [exact J|].
      exists (fun x => tau (base + x)). split;
        [exact (proj1 (ViewExtension.renamed_hits r c (Nat.add base) tau) B)|].
      cbn [derive equalities] in H. rewrite arguments_atom in H.
      apply (proj1 (paired tau xs (map (Nat.add base) (head c)) ltac:(rewrite length_map; auto))) in H.
      rewrite map_map in H. rewrite <- H. apply map_ext_in. intros; now apply U, L.
  Qed.
  Lemma forward base a rho : scoped base a -> hit (step p r) rho a ->
      exists u mid, In u (options p base a) /\ prefix base rho mid /\
        forall tau, prefix (base + allocate p a) mid tau -> holds r tau u.
  Proof.
    intros [i [xs [-> L]]] A. apply hit_atom in A as [R|[c [J [sigma [B E]]]]].
    - exists (arm [atom i xs] []), rho. split; [now left|]. split; [intros x _; reflexivity|].
      intros tau T. split; [constructor; [apply hit_atom|constructor]|constructor].
      replace (map tau xs) with (map rho xs); [exact R|].
      apply map_ext_in. intros x X. symmetry. apply T. specialize (L x X). lia.
    - assert (C : In c (producers p (atom i xs))).
      { apply filter_In. split; [exact J|]. apply Nat.eqb_eq. rewrite arguments_atom.
        apply (f_equal (@length D)) in E. now rewrite !length_map in E. }
      pose (mid := fun x => if x <? base then rho x else sigma (x - base)).
      assert (U : prefix base rho mid).
      { intros x X. unfold mid. now rewrite (proj2 (Nat.ltb_lt _ _) X). }
      exists (derive base (atom i xs) c), mid. split; [right; now apply in_map|].
      split; [exact U|]. intros tau T. pose proof (fits _ _ _ C) as F.
      assert (V : forall x, In x (head c ++ ViewExtension.vars c) -> tau (base+x) = sigma x).
      { intros x X. rewrite T by (unfold start in F; pose proof (bounded _ _ X); lia).
        unfold mid. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
        now replace (base + x - base) with x by lia. }
      split; cbn [derive atoms equalities].
      + apply (proj2 (ViewExtension.renamed_hits r c (Nat.add base) tau)).
        apply (ViewExtension.hits_scoped r c sigma); [|exact B].
        intros x X. symmetry. apply V, in_or_app. now right.
      + rewrite arguments_atom. apply (proj2 (paired tau xs (map (Nat.add base) (head c)) ltac:(rewrite length_map;
          apply (f_equal (@length D)) in E; now rewrite !length_map in E))).
        rewrite map_map. transitivity (map rho xs).
        * apply map_ext_in. intros x X. specialize (L x X). rewrite T by lia. now apply U.
        * rewrite <- E. apply map_ext_in. intros x X. symmetry. apply V, in_or_app. now left.
  Qed.
  Lemma branches_exact bs base rho : Forall (scoped base) bs ->
      (Forall (hit (step p r) rho) bs <-> exists t tau, In t (branches p base bs) /\
        prefix base rho tau /\ holds r tau t).
  Proof.
    revert base rho. induction bs as [|a bs IH]; intros base rho S0.
    - split; [intro|intros; constructor]. exists (arm [] []), rho.
      split; [now left|]. split; [intros x _; reflexivity|split; constructor].
    - rewrite Forall_cons_iff in S0 |- *. destruct S0 as [L K].
      assert (Z : Forall (scoped (base + allocate p a)) bs).
      { eapply Forall_impl; [|exact K]. intros b [i [xs [-> W]]].
        exists i,xs. split; [reflexivity|]. intros x X. specialize (W x X). lia. }
      split.
      + intros [A B]. destruct (forward _ _ _ L A) as [u [mid [I [U M]]]].
        assert (B' : Forall (hit (step p r) mid) bs).
        { rewrite Forall_forall in B, K |- *. intros b J. specialize (B b J).
          destruct (K b J) as [i [xs [-> W]]]. rewrite hit_atom in B |- *.
          replace (map mid xs) with (map rho xs); [exact B|]. apply map_ext_in. intros x X. symmetry. now apply U, W. }
        destruct (proj1 (IH _ _ Z) B') as [w [tau [J [T H]]]].
        exists (append u w), tau. split; [apply branches_cons; now exists u,w|].
        split; [intros x X; rewrite T by lia; now apply U|apply append_holds; auto].
      + intros [t [tau [I [U H]]]]. apply branches_cons in I as [u [w [J [K' ->]]]].
        apply append_holds in H as [A B]. split; [exact (backward _ _ _ _ _ L U J A)|].
        pose proof (proj2 (IH _ tau Z) (ex_intro _ w (ex_intro _ tau
          (conj K' (conj (fun _ _ => eq_refl) B))))) as R.
        rewrite Forall_forall in R, K |- *. intros b Y. specialize (R b Y).
        destruct (K b Y) as [i [xs [-> W]]]. rewrite hit_atom in R |- *.
        replace (map rho xs) with (map tau xs); [exact R|apply map_ext_in; intros; now apply U, W].
  Qed.
End Semantics.

(* The first branch reads only old rows. The target round already keeps
   those, but its expressibility check must include them. *)
Definition consequences p v := map (flat (head v)) (tl (branches p (start v) (body v))).
Definition next p v := v :: consequences p v.
Lemma old_first p base bs : branches p base bs = arm bs [] :: tl (branches p base bs).
Proof.
  revert base. induction bs as [|a bs IH]; intro base; [reflexivity|].
  cbn [branches options flat_map]. specialize (IH (base + allocate p a)).
  destruct (branches p (base + allocate p a) bs) as [|t ts]; [discriminate|].
  injection IH as ->. reflexivity.
Qed.
Lemma next_all p v : next p v = map (flat (head v)) (branches p (start v) (body v)).
Proof.
  unfold next, consequences. generalize (old_first p (start v) (body v)).
  generalize (branches p (start v) (body v)). intros [|t ts] H; [discriminate|].
  injection H as ->. destruct v as [bs xs]. cbn [tl map]. f_equal.
  change (rule bs xs = rule (map (rename_read (fun x => x)) bs) (map (fun x => x) xs)).
  rewrite map_id. f_equal. rewrite <- (map_id bs) at 1. apply map_ext.
  intros [i args]. unfold rename_read. cbn. f_equal. rewrite <- (map_id args) at 1.
  apply map_ext. intros [x|]; reflexivity.
Qed.
Theorem next_exact {D} p v (r : db D) xs : named v ->
    (rows r (next p v) xs <-> answer (step p r) v xs).
Proof.
  intro N. rewrite next_all. assert (S0 : Forall (scoped (start v)) (body v)).
  { apply Forall_forall. intros a I. destruct (N a I) as [i [ys E]]. subst a.
    exists i,ys. split; [reflexivity|]. intros x X. apply bounded, in_or_app. right.
    apply occurrence. exists (atom i ys). split; [exact I|now apply in_map]. }
  split.
  - intros [c [I A]]. apply in_map_iff in I as [t [<- J]]. apply flat_exact in A as [rho [B E]].
    exists rho. split; [|exact E]. apply (proj2 (branches_exact r p _ _ rho S0)).
    exists t,rho. split; [exact J|]. split; [intros x _; reflexivity|exact B].
  - intros [rho [B E]]. destruct (proj1 (branches_exact r p _ _ rho S0) B) as [t [tau [I [U H]]]].
    exists (flat (head v) t). split; [now apply in_map|]. apply flat_exact. exists tau.
    split; [exact H|]. rewrite <- E. apply map_ext_in. intros x X. apply U, bounded, in_or_app. now left.
Qed.

Definition named_program (p : program) := forall i, Forall named (p i).
Lemma next_named p v : named_program p -> named v -> Forall named (next p v).
Proof.
  intros N V. rewrite next_all, Forall_map, Forall_forall. intros t I a A.
  apply in_map_iff in A as [b [<- B]].
  assert (L : forall bs base u, named (rule bs []) -> In u (branches p base bs) -> named (rule (atoms u) [])).
  { intros bs. induction bs as [|c bs IH]; intros base u S0 K.
    - destruct K as [<-|[]]. intros x [].
    - apply branches_cons in K as [d [w [J [W ->]]]]. intros x X. apply in_app_iff in X as [X|X].
      + destruct J as [<-|J].
        * destruct X as [<-|[]]. apply S0. now left.
        * apply in_map_iff in J as [q [<- Q]]. apply filter_In in Q as [Q _].
          apply in_map_iff in X as [y [<- Y]]. destruct (proj1 (Forall_forall _ _) (N _) q Q y Y)
            as [i [ys ->]]. rewrite rename_atom. eauto.
      + eapply IH; [|exact W|exact X]. intros y Y. apply S0. now right. }
  destruct (L (body v) (start v) t V I b B) as [i [ys ->]]. rewrite rename_atom. eauto.
Qed.

Print Assumptions unifier.
Print Assumptions factors.
Print Assumptions flat_exact.
Print Assumptions branches_exact.
Print Assumptions next_exact.
Print Assumptions next_named.
