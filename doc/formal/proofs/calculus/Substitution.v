From Stdlib Require Import List Bool.
From Calculus Require Import FiniteClosure Unfolding.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* One positive occurrence, at a fixed interpretation of all other calls.
   Variables have decidable equality; values do not need it. A closed term
   denotes its value after fixing the capture-free parameters. Valuations
   are total (use an inhabited value domain for variable-free rules). *)
Section Substitution.
  Context {V D R : Type} (dec : forall x y : V, {x = y} + {x <> y}).
  Definition Valuation := V -> D.
  Definition Term := (V + D)%type.
  Definition value (rho : Valuation) (t : Term) :=
    match t with inl x => rho x | inr d => d end.
  Definition agree (xs : list V) (rho tau : Valuation) :=
    forall x, In x xs -> rho x = tau x.

  (* None matches one column independently of all other columns, including
     other wildcards. A negative literal negates the entire existential. *)
  Definition fits (pat : list (option D)) (row : list D) :=
    Forall2 (fun o d => match o with Some v => v = d | None => True end) pat row.
  Inductive Kind := positive | frozen_negative | constraint.
  Record Atom := atom { kind : Kind; symbol : R; args : list (option Term) }.
  Variables (live frozen test : R -> list D -> Prop).
  Definition literal (a : Atom) (pat : list (option D)) :=
    let hit := fun (rel : R -> list D -> Prop) =>
      exists row, fits pat row /\ rel (symbol a) row in
    match kind a with
    | positive => hit live
    | frozen_negative => ~ hit frozen
    | constraint => hit test
    end.
  Definition satisfies (rho : Valuation) (a : Atom) :=
    literal a (map (option_map (value rho)) (args a)).
  Definition conjunction rho := Forall (satisfies rho).
  Definition variables (p : option Term) :=
    match p with Some (inl x) => [x] | _ => [] end.
  Definition names (code : list Atom) :=
    flat_map (fun a => flat_map variables (args a)) code.
  Definition rename_term (f : V -> V) (t : Term) : Term :=
    match t with inl x => inl (f x) | inr d => inr d end.
  Definition rename_atom f a := atom (kind a) (symbol a)
    (map (option_map (rename_term f)) (args a)).
  Definition restrict (f : V -> V) (w : Valuation) := fun x => w (f x).

  Lemma rename_body f w code : conjunction w (map (rename_atom f) code) <->
      conjunction (restrict f w) code.
  Proof.
    unfold conjunction. rewrite Forall_map, !Forall_forall.
    assert (E : forall a, satisfies w (rename_atom f a) <-> satisfies (restrict f w) a).
    { intros [k r ps]. unfold satisfies. cbn. rewrite map_map.
      assert (H : map (fun p => option_map (value w) (option_map (rename_term f) p)) ps =
                  map (option_map (value (restrict f w))) ps).
      { apply map_ext. intros [[x|d]|]; reflexivity. }
      now rewrite H. }
    now setoid_rewrite E.
  Qed.

  Lemma body_frame code rho tau : agree (names code) rho tau ->
      (conjunction rho code <-> conjunction tau code).
  Proof.
    intros A. unfold conjunction. rewrite !Forall_forall.
    assert (E : forall a, In a code -> satisfies rho a <-> satisfies tau a).
    { intros a I. unfold satisfies.
      assert (H : map (option_map (value rho)) (args a) = map (option_map (value tau)) (args a)).
      { apply map_ext_in. intros [[x|d]|] J; try reflexivity. cbn. f_equal. apply A.
        apply in_flat_map. exists a. split; [exact I|]. apply in_flat_map.
        exists (Some (inl x)). split; [exact J|now left]. }
      now rewrite H. }
    split; intros P a I; apply (E a I), P, I.
  Qed.

  (* Ports pair equal-arity producer head and call columns. Selecting by
     the first key implements projection; selecting by the second implements
     closed-output forwarding. NoDup ignores constants and wildcards. *)
  Definition Port := (Term * option V)%type.
  Definition projection (p : Port) :=
    match fst p with inl x => Some x | inr _ => None end.
  Definition keys (key : Port -> option V) (ps : list Port) :=
    flat_map (fun p => match key p with Some x => [x] | None => [] end) ps.
  Definition select (key : Port -> option V) (x : V) :=
    find (fun p => match key p with Some y => if dec x y then true else false | None => false end).

  Lemma select_sound key x ps p : select key x ps = Some p -> In p ps /\ key p = Some x.
  Proof.
    unfold select. intros H. apply find_some in H as [I H]. split; [exact I|].
    destruct (key p) as [y|]; [destruct (dec x y)|]; congruence.
  Qed.

  Lemma key_in key ps p x : In p ps -> key p = Some x -> In x (keys key ps).
  Proof.
    intros I E. apply in_flat_map. exists p. split; [exact I|]. rewrite E. now left.
  Qed.

  Lemma select_exact key x ps p : NoDup (keys key ps) -> In p ps -> key p = Some x ->
      select key x ps = Some p.
  Proof.
    induction ps as [|q ps IH]; [intros _ []|].
    cbn [keys flat_map select find]. destruct (key q) as [y|] eqn:Q.
    - intros N I E. inversion N as [|? ? F U]; subst. destruct (dec x y) as [->|Dxy].
      + destruct I as [->|I]; [reflexivity|]. exfalso. apply F. eapply key_in; eauto.
      + destruct I as [->|I]; [congruence|]. now apply IH.
    - intros N [->|I] E; [congruence|]. now apply IH.
  Qed.

  Definition binding ps x :=
    match select projection x ps with Some p => snd p | None => None end.
  Definition forwarded ps y :=
    match select snd y ps with Some (inr d, _) => Some d | _ => None end.
  Definition substitute_name ps (fresh : V -> V) x :=
    match binding ps x with Some y => y | None => fresh x end.
  Definition restore ps (w : Valuation) y :=
    match forwarded ps y with Some d => d | None => w y end.
  Definition projected (ps : list Port) sigma := map (value sigma) (map fst ps).
  Definition accepts (actuals : list (option V)) (rho : Valuation) :=
    fits (map (option_map rho) actuals).

  Lemma ports_iff ps rho sigma : accepts (map snd ps) rho (projected ps sigma) <->
      forall t y, In (t, Some y) ps -> rho y = value sigma t.
  Proof.
    unfold accepts, projected, fits. induction ps as [|[s [z|]] ps IH]; cbn.
    - split; [intros _ t y []|intros; constructor].
    - split.
      + intros H t y [E|I]; inversion H; subst; [now injection E as -> ->|].
        now apply IH.
      + intro H. constructor; [apply (H s z); auto|]. apply IH. intros t y I. apply H. auto.
    - split.
      + intros H t y [E|I]; [discriminate|]. inversion H; subst. now apply IH.
      + intro H. constructor; [exact I|]. apply IH. intros t y I. apply H. auto.
  Qed.

  (* Every use of a restored caller valuation sees the original tuple.
     Conversely a successful match fixes all the forwarded actuals. *)
  Lemma restrict_match ps fresh w : NoDup (keys projection ps) -> NoDup (keys snd ps) ->
      accepts (map snd ps) (restore ps w) (projected ps (restrict (substitute_name ps fresh) w)).
  Proof.
    intros P A. apply ports_iff. intros [x|d] y I; unfold restore, forwarded;
      rewrite (select_exact snd y ps _ A I eq_refl); [|reflexivity].
    change (w y = w (substitute_name ps fresh x)). unfold substitute_name, binding.
    now rewrite (select_exact projection x ps _ P I eq_refl).
  Qed.

  (* Finite inverse lookup: no global inverse, choice, or enumeration of D.
     Allocate only unbound locals (including wildcarded projections). *)
  Definition locals ps xs :=
    filter (fun x => match binding ps x with Some _ => false | None => true end) xs.
  Definition extend (fresh : V -> V) (xs : list V) (rho sigma : Valuation) y :=
    match find (fun x => if dec (fresh x) y then true else false) xs with
    | Some x => sigma x | None => rho y end.
  Definition allocation (fresh : V -> V) (xs old : list V) :=
    (forall x z, In x xs -> In z xs -> fresh x = fresh z -> x = z) /\
    (forall x, In x xs -> ~ In (fresh x) old).

  Lemma extend_old fresh xs old rho sigma : allocation fresh xs old ->
      agree old (extend fresh xs rho sigma) rho.
  Proof.
    intros [_ F] y Y. unfold extend. destruct (find _ xs) as [x|] eqn:H; [|reflexivity].
    apply find_some in H as [I H]. destruct (dec (fresh x) y) as [<-|]; [|discriminate].
    now destruct (F x I Y).
  Qed.

  Lemma extend_local fresh xs old rho sigma : allocation fresh xs old ->
      agree xs (restrict fresh (extend fresh xs rho sigma)) sigma.
  Proof.
    intros [U _] x I. unfold restrict, extend. destruct (find _ xs) as [z|] eqn:H.
    - apply find_some in H as [Z H]. destruct (dec (fresh z) (fresh x)); [|discriminate].
      f_equal. now apply U.
    - apply (find_none _ _ H x) in I. destruct (dec (fresh x) (fresh x)); congruence.
  Qed.

  Lemma extend_match ps fresh xs old rho sigma : allocation fresh (locals ps xs) old ->
      (forall y, In y (keys snd ps) -> In y old) ->
      accepts (map snd ps) rho (projected ps sigma) ->
      agree xs (restrict (substitute_name ps fresh) (extend fresh (locals ps xs) rho sigma)) sigma.
  Proof.
    intros F O M x I. unfold restrict, substitute_name. destruct (binding ps x) as [y|] eqn:E.
    - unfold binding in E. destruct (select projection x ps) as [[t a]|] eqn:S; [|discriminate].
      apply select_sound in S as [P S]. cbn in E. subst a.
      destruct t as [z|d]; cbn in S; [|discriminate]. injection S as <-.
      rewrite (extend_old _ _ _ rho sigma F y).
      + exact (proj1 (ports_iff ps rho sigma) M _ _ P).
      + apply O. exact (key_in snd ps _ y P eq_refl).
    - apply (extend_local _ _ _ rho sigma F x).
      apply filter_In. split; [exact I|now rewrite E].
  Qed.

  Lemma restore_match ps rho sigma w xs : accepts (map snd ps) rho (projected ps sigma) ->
      agree xs w rho -> agree xs (restore ps w) rho.
  Proof.
    intros M A y I. unfold restore, forwarded.
    destruct (select snd y ps) as [[[x|d] a]|] eqn:E; try apply A, I.
    apply select_sound in E as [P E]. cbn in E. subst a.
    symmetry. exact (proj1 (ports_iff ps rho sigma) M _ _ P).
  Qed.

  (* Caller slots distinguish direct projections from other pure expressions.
     A computed slot records all its free variables and is never rewritten. *)
  Inductive Slot := direct (t : Term) | compute (inputs : list V) (op : list D -> D).
  Definition indirect s := match s with direct _ => [] | compute xs _ => xs end.
  Definition reads s := match s with direct t => variables (Some t) | compute xs _ => xs end.
  Definition output (rho : Valuation) s :=
    match s with direct t => value rho t | compute xs op => op (map rho xs) end.
  Definition forward ps s :=
    match s with
    | direct (inl y) => match forwarded ps y with Some d => direct (inr d) | None => s end
    | _ => s end.
  Definition absent ps xs := forall y, In y xs -> forwarded ps y = None.

  Lemma head_frame h rho tau : agree (flat_map reads h) rho tau ->
      map (output rho) h = map (output tau) h.
  Proof.
    intro A. apply map_ext_in. intros [[x|d]|xs op] I; cbn; [apply A|reflexivity|].
    - apply in_flat_map. exists (direct (inl x)). split; [exact I|now left].
    - f_equal. apply map_ext_in. intros x X. apply A, in_flat_map. now exists (compute xs op).
  Qed.

  Lemma forward_head ps h w : absent ps (flat_map indirect h) ->
      map (output w) (map (forward ps) h) = map (output (restore ps w)) h.
  Proof.
    intros A. rewrite map_map. apply map_ext_in. intros [[x|d]|xs op] I; cbn.
    - unfold restore. now destruct (forwarded ps x).
    - reflexivity.
    - f_equal. apply map_ext_in. intros x X. unfold restore. rewrite A; [reflexivity|].
      apply in_flat_map. now exists (compute xs op).
  Qed.

  (* The continuation may relate a valuation and the returned tuple in any
     way, provided it only reads variables in scope. In particular, it can
     contain other calls to the very same relation, with independent choices. *)
  Definition Continuation := Valuation -> list D -> Prop.
  Definition scoped (scope : list V) (K : Continuation) :=
    forall rho tau row, agree scope rho tau -> (K rho row <-> K tau row).
  Definition produces ps code row :=
    exists sigma, conjunction sigma code /\ projected ps sigma = row.
  Definition invoke (rel : list D -> Prop) actuals (K : Continuation) h :=
    exists rho row, accepts actuals rho row /\ rel row /\ K rho (map (output rho) h).
  Definition inlined ps fresh code (K : Continuation) h :=
    exists w, conjunction w (map (rename_atom (substitute_name ps fresh)) code) /\
              K w (map (output w) (map (forward ps) h)).
  Definition caller ps scope h := keys snd ps ++ scope ++ flat_map reads h.
  Record admissible ps fresh code scope h : Prop := {
    distinct_projections : NoDup (keys projection ps);
    distinct_actuals : NoDup (keys snd ps);
    apart : allocation fresh (locals ps (names code)) (caller ps scope h);
    no_join : absent ps scope;
    direct_only : absent ps (flat_map indirect h)
  }.

  Theorem unfold_occurrence ps fresh code scope K h : scoped scope K ->
      admissible ps fresh code scope h ->
      (invoke (produces ps code) (map snd ps) K h <-> inlined ps fresh code K h).
  Proof.
    intros C [P A F J H]. split.
    - intros [rho [row [M [[sigma [B <-]] T]]]].
      pose (w := extend fresh (locals ps (names code)) rho sigma). exists w. split.
      + apply rename_body.
        assert (E : agree (names code) (restrict (substitute_name ps fresh) w) sigma).
        { apply (extend_match ps fresh _ (caller ps scope h)); [exact F| |exact M].
          intros y I. apply in_or_app. now left. }
        now apply (body_frame code _ _ E).
      + pose proof (extend_old _ _ _ rho sigma F) as E.
        pose proof (restore_match _ _ _ _ _ M E) as L.
        rewrite (forward_head ps h w H), (head_frame h _ rho).
        * assert (U : agree scope w rho).
          { intros x I. apply E. apply in_or_app. right. apply in_or_app. now left. }
          now apply (C w rho _ U).
        * intros x I. apply L. apply in_or_app. right. apply in_or_app. now right.
    - intros [w [B T]]. rewrite (forward_head ps h w H) in T.
      exists (restore ps w), (projected ps (restrict (substitute_name ps fresh) w)).
      split; [now apply restrict_match|]. split.
      + exists (restrict (substitute_name ps fresh) w). split; [|reflexivity].
        exact (proj1 (rename_body _ _ _) B).
      + assert (U : agree scope w (restore ps w)).
        { intros x I. unfold restore. now rewrite J. }
        now apply (C w _ _ U).
  Qed.

  (* Concrete splice at any position, with the closed-output check covering
     both sides, including negative atoms and constraints. *)
  Definition around pre post out : Continuation := fun rho row =>
    conjunction rho pre /\ conjunction rho post /\ row = out.
  Lemma around_scoped pre post out : scoped (names (pre ++ post)) (around pre post out).
  Proof.
    intros rho tau row A. unfold around.
    assert (E : conjunction rho (pre ++ post) <-> conjunction tau (pre ++ post)) by
      now apply body_frame.
    unfold conjunction in *. rewrite !Forall_app in E. tauto.
  Qed.

  Definition call (r : R) (actuals : list (option V)) :=
    atom positive r (map (option_map (@inl V D)) actuals).
  Definition returns code h out :=
    exists rho, conjunction rho code /\ map (output rho) h = out.
  Definition splice ps fresh code pre post :=
    pre ++ map (rename_atom (substitute_name ps fresh)) code ++ post.

  Lemma caller_iff r actuals pre post h out :
      returns (pre ++ call r actuals :: post) h out <->
      invoke (live r) actuals (around pre post out) h.
  Proof.
    assert (E : forall rho, satisfies rho (call r actuals) <->
        exists row, accepts actuals rho row /\ live r row).
    { intro rho. unfold satisfies, call. cbn. rewrite map_map.
      assert (H : map (fun p => option_map (value rho) (option_map (@inl V D) p)) actuals =
                  map (option_map rho) actuals).
      { apply map_ext. intros [x|]; reflexivity. }
      now rewrite H. }
    unfold returns, invoke, around, conjunction. split.
    - intros [rho [B O]]. apply Forall_app in B as [P B]. apply Forall_cons_iff in B as [C Q].
      apply E in C as [row [A L]]. exists rho, row. auto.
    - intros [rho [row [A [L [P [Q O]]]]]]. exists rho. split; [|exact O].
      apply Forall_app. split; [exact P|]. constructor; [apply E; now exists row|exact Q].
  Qed.

  Lemma inlined_iff ps fresh code pre post h out :
      inlined ps fresh code (around pre post out) h <->
      returns (splice ps fresh code pre post) (map (forward ps) h) out.
  Proof.
    unfold returns, splice, inlined, around, conjunction.
    setoid_rewrite Forall_app. setoid_rewrite Forall_app.
    split; intros [w H]; exists w; tauto.
  Qed.

  Theorem splice_iff ps fresh code pre post h out :
      admissible ps fresh code (names (pre ++ post)) h ->
      (invoke (produces ps code) (map snd ps) (around pre post out) h <->
       returns (splice ps fresh code pre post) (map (forward ps) h) out).
  Proof.
    intro G. rewrite (unfold_occurrence _ _ _ _ _ _ (around_scoped pre post out) G).
    apply inlined_iff.
  Qed.

  (* Distribute the call over all definitions. Each arm has its own head,
     fresh allocation and syntax; the actual argument list is shared. *)
  Record Arm := arm { ports : list Port; fresh_for : V -> V; code_of : list Atom }.
  Definition alternatives (arms : list Arm) row :=
    exists a, In a arms /\ produces (ports a) (code_of a) row.
  Definition branches (arms : list Arm) K h :=
    exists a, In a arms /\ inlined (ports a) (fresh_for a) (code_of a) K h.

  Theorem unfold_alternatives arms actuals scope K h : scoped scope K ->
      (forall a, In a arms -> map snd (ports a) = actuals /\
        admissible (ports a) (fresh_for a) (code_of a) scope h) ->
      (invoke (alternatives arms) actuals K h <-> branches arms K h).
  Proof.
    intros C G. split.
    - intros [rho [row [M [[a [I B]] T]]]]. exists a. split; [exact I|].
      destruct (G a I) as [E U]. apply (unfold_occurrence _ _ _ _ _ _ C U).
      rewrite E. now exists rho, row.
    - intros [a [I L]]. destruct (G a I) as [E U].
      apply (unfold_occurrence _ _ _ _ _ _ C U) in L. rewrite E in L.
      destruct L as [rho [row [M [B T]]]]. exists rho, row. split; [exact M|].
      split; [now exists a|exact T].
  Qed.

  (* A whole relational rule at a fixed interpretation satisfying the
     eliminated equation. No other occurrence in the context is replaced. *)
  Theorem unfold_rule r arms actuals pre post h out :
      (forall row, live r row <-> alternatives arms row) ->
      (forall a, In a arms -> map snd (ports a) = actuals /\
        admissible (ports a) (fresh_for a) (code_of a) (names (pre ++ post)) h) ->
      (returns (pre ++ call r actuals :: post) h out <->
       exists a, In a arms /\
         returns (splice (ports a) (fresh_for a) (code_of a) pre post)
           (map (forward (ports a)) h) out).
  Proof.
    intros E G. rewrite caller_iff.
    assert (U := unfold_alternatives arms actuals _ _ h (around_scoped pre post out) G).
    unfold invoke, branches in *. setoid_rewrite E. setoid_rewrite inlined_iff in U. exact U.
  Qed.

  (* Interface to the ground proof. Grounding completeness/soundness is a
     separate premise, not an assumption of the valuation argument above. *)
  Corollary ground_occurrence {X} (defs : list D -> list (list X)) (p : Facts X)
      arms actuals scope K h :
      (forall row, Unfolding.auxiliary defs p row = true <-> alternatives arms row) ->
      scoped scope K ->
      (forall a, In a arms -> map snd (ports a) = actuals /\
        admissible (ports a) (fresh_for a) (code_of a) scope h) ->
      (invoke (fun row => Unfolding.auxiliary defs p row = true) actuals K h <-> branches arms K h).
  Proof.
    intros E C G. rewrite <- (unfold_alternatives _ _ _ _ _ C G).
    unfold invoke. now setoid_rewrite E.
  Qed.
End Substitution.

Section Counterexamples.
  (* Two singleton tables One and Zero, and a single variable named false. *)
  Local Definition table (b : bool) (row : list bool) := row = [b].
  Local Definition at_x (b : bool) := @call bool bool bool b [Some false].
  Local Definition zero_x := around table table table [] [at_x false] [].

  Local Lemma singleton rho b :
      conjunction table table table rho [at_x b] <-> rho false = b.
  Proof.
    unfold conjunction. rewrite Forall_cons_iff. split.
    - intros [[row [M E]] _]. unfold table in E. subst row.
      change (fits [Some (rho false)] [b]) in M. inversion M; assumption.
    - intro E. split; [|constructor]. exists [b]. split; [|reflexivity].
      change (fits [Some (rho false)] [b]). now rewrite E; repeat constructor.
  Qed.

  Local Lemma zero_witness : zero_x (fun _ => false) [].
  Proof. split; [constructor|]. split; [now apply singleton|reflexivity]. Qed.

  (* P(x) :- One(x). Q() :- P(_), Zero(x).
     Reusing x for the wildcard witness introduces a spurious join. *)
  Example wildcard_capture :
      invoke (produces table table table [(inl false, None)] [at_x true]) [None] zero_x [] /\
      ~ inlined bool_dec table table table [(inl false, None)] (fun x => x) [at_x true] zero_x [].
  Proof.
    split.
    - exists (fun _ => false), [true]. split; [repeat constructor|]. split; [|exact zero_witness].
      exists (fun _ => true). split; [now apply singleton|reflexivity].
    - intros [w [B [_ [Z _]]]].
      change (conjunction table table table w [at_x true]) in B.
      apply singleton in B. apply singleton in Z. congruence.
  Qed.

  (* P(true). Q() :- P(x), Zero(x).
     Merely forwarding the constant to the head loses the join on x. *)
  Example dropped_join :
      ~ invoke (produces table table table [(inr true, Some false)] []) [Some false] zero_x [] /\
      inlined bool_dec table table table [(inr true, Some false)] negb [] zero_x [].
  Proof.
    split.
    - intros [rho [row [M [[sigma [_ <-]] [_ [Z _]]]]]]. apply singleton in Z.
      change (fits [Some (rho false)] [true]) in M. rewrite Z in M.
      inversion M; discriminate.
    - exists (fun _ => false). split; [constructor|exact zero_witness].
  Qed.
End Counterexamples.

Print Assumptions rename_body.
Print Assumptions restrict_match.
Print Assumptions extend_match.
Print Assumptions unfold_occurrence.
Print Assumptions splice_iff.
Print Assumptions unfold_alternatives.
Print Assumptions unfold_rule.
Print Assumptions ground_occurrence.
Print Assumptions wildcard_capture.
Print Assumptions dropped_join.
