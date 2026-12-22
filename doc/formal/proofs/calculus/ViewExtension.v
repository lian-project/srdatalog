From Stdlib Require Import List Bool PeanoNat Sorting.Permutation.
From Calculus Require Import ProjectionFold ProjectionRules.
From Calculus Require Substitution.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A and H tag all original and all fresh facts, respectively. Definitions
   see the whole original component, but never another fresh predicate.
   Consumers can read any number of original and fresh facts together. *)
Section Extension.
  Context {A H : Type}.
  Variables (original : (A -> Prop) -> A -> Prop)
    (define : (A -> Prop) -> H -> Prop)
    (consume : (A -> Prop) -> (H -> Prop) -> A -> Prop).
  Definition combined (s : A -> Prop) (h : H -> Prop) (x : A + H) :=
    match x with inl a => s a | inr b => h b end.
  Definition project (s : A + H -> Prop) a := s (inl a).
  Definition private (s : A + H -> Prop) b := s (inr b).
  Definition extension s := combined (consume (project s) (private s)) (define (project s)).

  Hypothesis definitions_positive : positive define.
  Hypothesis consumers_positive : forall s t h k,
    below s t -> below h k -> below (consume s h) (consume t k).
  Hypothesis inline : forall s a, original s a <-> consume s (define s) a.

  Lemma original_positive : positive original.
  Proof.
    intros s t U a. rewrite !inline. now apply consumers_positive, definitions_positive.
  Qed.

  Lemma extension_positive : positive extension.
  Proof.
    intros s t U [a|b].
    - apply consumers_positive; intros x X; apply U; exact X.
    - apply definitions_positive. intros x X. now apply U.
  Qed.

  (* The new equations determine the private part uniquely, pointwise. *)
  Theorem extension_fixed s : fixed extension s <->
      fixed original (project s) /\ (forall b, define (project s) b <-> private s b).
  Proof.
    assert (E : (forall b, define (project s) b <-> private s b) ->
      forall a, original (project s) a <-> consume (project s) (private s) a).
    { intros D a. rewrite inline. split; apply consumers_positive;
        [exact (fun _ X => X)|intros x X; now apply D|
         exact (fun _ X => X)|intros x X; now apply D]. }
    split.
    - intro F. split; [intro a|exact (fun b => F (inr b))].
      rewrite (E (fun b => F (inr b)) a). exact (F (inl a)).
    - intros [F D] [a|b]; [|exact (D b)].
      change (consume (project s) (private s) a <-> project s a).
      rewrite <- (E D a). apply F.
  Qed.

  (* Projection preserves closure even with surplus helper facts. Lifting
     the original least solution uses exactly its existential images. This
     is not an equality of round sequences or a delta-driver rewrite. *)
  Theorem least_extension x : lfp extension x <->
      combined (lfp original) (define (lfp original)) x.
  Proof.
    split.
    - intro X. apply X. intros [a|b] B; [|exact B].
      apply (proj1 (lfp_fixed _ original_positive a)), inline. exact B.
    - intros X s C.
      assert (L : below (lfp original) (project s)).
      { intros a U. apply U. intros y Y. apply C. apply inline in Y.
        apply (consumers_positive (project s) (project s) (define (project s)) (private s));
          [exact (fun _ Z => Z)|intros b B; now apply C|exact Y]. }
      destruct x as [a|b]; [now apply L|]. apply C. exact (definitions_positive _ _ L b X).
  Qed.
End Extension.

(* Concrete positive bodies use ProjectionRules' numbered variables and
   independent None wildcards. A call carries a local alpha-renaming for
   ALL variables of the helper, including the ones hidden by projection.
   Only its projected arguments occur in the factored rule. *)
Inductive piece := atom (a : read) | call (id : nat) (actual : list nat).
Record consumer := use { owner : nat; parts : list piece; output : list nat }.
Definition template (hs : list clause) i := nth i hs (rule [] []).
Definition vars p := flat_map (fun a : read =>
  flat_map (fun x => match x with Some v => [v] | None => [] end) (snd a)) (body p).
Definition arg (actual : list nat) x := nth x actual 0.
Definition segment hs p := match p with
  | atom a => [a]
  | call i actual => body (rename (arg actual) (template hs i))
  end.
Definition expand hs := flat_map (segment hs).
Definition names hs p := match p with
  | atom a => vars (rule [a] [])
  | call i actual => map (arg actual) (vars (template hs i))
  end.

Record site := at_call { helper : nat; actuals : list nat; outside : list nat }.
(* Every other piece contributes dependencies. Look through other calls,
   not just their chosen projections: two calls must not be able to hide
   the same join key from each other. *)
Fixpoint survey hs before ps := match ps with
  | [] => []
  | p :: rest =>
    let tail := survey hs (names hs p ++ before) rest in
    match p with
    | atom _ => tail
    | call i actual => at_call i actual (before ++ flat_map (names hs) rest) :: tail
    end
  end.
Definition sites hs cs := flat_map (fun c => survey hs (output c) (parts c)) cs.
Definition live hs u := filter (fun x => existsb (Nat.eqb (arg (actuals u) x)) (outside u))
  (vars (template hs (helper u))).
Definition required hs cs i := nodup Nat.eq_dec (flat_map (live hs)
  (filter (fun u => helper u =? i) (sites hs cs))).

(* The finite inverse check rules out collapsing distinct formal variables
   into one caller variable. Neither a value equality test nor choice of a
   witness for every projected row is needed. *)
Definition inverse (xs : list nat) f y := find (fun x => Nat.eqb (f x) y) xs.
Definition alpha xs actual := forallb (fun x => (x <? length actual) &&
  match inverse xs (arg actual) (arg actual x) with
  | Some y => x =? y | None => false end) xs.
Definition valid hs u :=
  let p := template hs (helper u) in
  (helper u <? length hs) && alpha (vars p) (actuals u) &&
  classes_in (head p) (vars p) && classes_in (live hs u) (head p).
Definition check hs cs := forallb (valid hs) (sites hs cs).

Lemma live_spec hs u x : In x (live hs u) <->
    In x (vars (template hs (helper u))) /\ In (arg (actuals u) x) (outside u).
Proof.
  unfold live. rewrite filter_In, existsb_exists. split.
  - intros [X [y [I E]]]. now apply Nat.eqb_eq in E; subst.
  - intros [X I]. split; [exact X|]. eexists. split; [exact I|apply Nat.eqb_refl].
Qed.

(* This is the least sufficient set according to the syntactic liveness
   test, not a claim that every variable affects every interpretation. *)
Theorem union_requirements hs cs i cols : incl (required hs cs i) cols <->
    forall u, In u (sites hs cs) -> helper u = i -> incl (live hs u) cols.
Proof.
  unfold required, incl. split.
  - intros H u U E x X. apply H, nodup_In, in_flat_map. exists u.
    rewrite filter_In, Nat.eqb_eq. auto.
  - intros H x X. apply nodup_In in X. apply in_flat_map in X as [u [U X]].
    apply filter_In in U as [U E]. apply Nat.eqb_eq in E. now apply (H u U E).
Qed.

(* Removing callers can only shrink the necessary projection. Hold the
   template and the expanded context of each retained caller fixed. *)
Theorem fewer_callers hs cs ds i :
    incl cs ds -> incl (required hs cs i) (required hs ds i).
Proof.
  intro C. apply union_requirements. intros u U H.
  apply (proj1 (union_requirements hs ds i (required hs ds i)) (incl_refl _) u); [|exact H].
  unfold sites in *. apply in_flat_map in U as [c [I E]].
  apply in_flat_map. exists c. split; [now apply C|exact E].
Qed.

Theorem checked_union hs cs : check hs cs = true ->
    forall i, incl (required hs cs i) (head (template hs i)).
Proof.
  unfold check. rewrite forallb_forall. intros C i. apply union_requirements.
  intros u U <-. specialize (C u U). unfold valid in C.
  apply andb_true_iff in C as [_ C]. now apply classes_in_spec.
Qed.

Section Scope.
  Context {D : Type} (rel : nat -> list D -> Prop).
  Local Notation Val := (nat -> D).
  Definition scoped xs (k : Val -> Prop) := forall rho tau,
    Substitution.agree xs rho tau -> k rho -> k tau.

  Lemma hits_scoped p : scoped (vars p) (fun rho => Forall (hit rel rho) (body p)).
  Proof.
    intros rho tau A B. rewrite Forall_forall in B |- *. intros a I.
    assert (E : map (option_map rho) (snd a) = map (option_map tau) (snd a)).
    { apply map_ext_in. intros [x|] X; [|reflexivity]. cbn. f_equal. apply A.
      unfold vars. apply in_flat_map. exists a. split; [exact I|].
      apply in_flat_map. exists (Some x). split; [exact X|now left]. }
    unfold hit. rewrite <- E. exact (B a I).
  Qed.

  Lemma renamed_hits p f (rho : Val) :
    Forall (hit rel rho) (body (rename f p)) <->
    Forall (hit rel (fun x => rho (f x))) (body p).
  Proof.
    cbn. rewrite Forall_map, !Forall_forall.
    assert (E : forall a : read,
      map (option_map rho) (map (option_map f) (snd a)) =
      map (option_map (fun x => rho (f x))) (snd a)).
    { intro a. rewrite map_map. apply map_ext. intros [x|]; reflexivity. }
    unfold hit, rename_read. cbn. now setoid_rewrite E.
  Qed.

  Lemma map_agree (xs : list nat) (rho tau : Val) :
    map rho xs = map tau xs -> Substitution.agree xs rho tau.
  Proof.
    induction xs as [|x xs IH]; [intros _ y []|]. cbn. intro H. injection H as E T.
    intros y [<-|Y]; [exact E|now apply IH].
  Qed.

  (* A projected row has some full witness. Restore its local variables
     using the inverse renaming and keep the caller everywhere else. The
     only potential conflict is on the live intersection. *)
  Theorem scoped_projection p actual xs k :
    alpha (vars p) actual = true ->
    (forall x, In x (vars p) -> In (arg actual x) xs -> In x (head p)) ->
    scoped xs k ->
    ((exists rho, Forall (hit rel rho) (body (rename (arg actual) p)) /\ k rho) <->
     (exists rho, answer rel p (map rho (map (arg actual) (head p))) /\ k rho)).
  Proof.
    intros A L K. split.
    - intros [rho [B R]]. exists rho. split; [|exact R]. rewrite map_map.
      exists (fun x => rho (arg actual x)). split; [now apply renamed_hits|reflexivity].
    - intros [rho [[tau [B E]] R]]. rewrite map_map in E. apply map_agree in E.
      pose (f := arg actual).
      pose (w := fun y => match inverse (vars p) f y with
        | Some x => tau x | None => rho y end).
      exists w. split.
      + apply renamed_hits. apply (hits_scoped p tau); [|exact B].
        intros x X. unfold alpha in A. rewrite forallb_forall in A.
        specialize (A x X). apply andb_true_iff in A as [_ A]. unfold w, f.
        destruct (inverse _ _ _) as [y|]; [now apply Nat.eqb_eq in A; subst|discriminate].
      + apply (K rho w); [|exact R]. intros y Y. unfold w.
        destruct (inverse _ _ _) as [x|] eqn:J; [|reflexivity].
        unfold inverse in J. apply find_some in J as [X J]. apply Nat.eqb_eq in J.
        subst y. symmetry. now apply E, L.
  Qed.

  Definition views hs (row : nat * list D) := fst row < length hs /\
    answer rel (template hs (fst row)) (snd row).
End Scope.

Definition read_piece {D : Type} hs (rel : nat -> list D -> Prop)
    (h : nat * list D -> Prop) (rho : nat -> D) p := match p with
  | atom a => hit rel rho a
  | call i actual => h (i, map rho (map (arg actual) (head (template hs i))))
  end.

Section Factoring.
  Context {D : Type} (rel : nat -> list D -> Prop) (hs : list clause).
  Local Notation Val := (nat -> D).
  Local Notation placed := (read_piece hs rel (views rel hs)).

  Lemma expanded_scoped ps : scoped (flat_map (names hs) ps)
      (fun rho => Forall (hit rel rho) (expand hs ps)).
  Proof.
    induction ps as [|p ps IH]; [intros rho tau _ _; constructor|].
    intros rho tau A B. unfold expand in B |- *. cbn [flat_map] in B |- *.
    apply Forall_app in B as [P R]. apply Forall_app. split.
    - assert (U : Substitution.agree (names hs p) rho tau).
      { intros x X. apply A, in_or_app. now left. }
      destruct p as [a|i actual].
      + exact (hits_scoped rel (rule [a] []) rho tau U P).
      + unfold segment in P |- *. rewrite renamed_hits in P |- *.
        apply (hits_scoped rel (template hs i) (fun x => rho (arg actual x))); [|exact P].
        intros x X. now apply U, in_map.
    - apply (IH rho tau); [|exact R]. intros x X. apply A, in_or_app. now right.
  Qed.

  Lemma one_piece p xs :
    (match p with atom _ => true | call i actual => valid hs (at_call i actual xs) end) = true ->
    scoped (names hs p) (fun rho => placed rho p) /\
    forall k, scoped xs k ->
      ((exists rho, Forall (hit rel rho) (segment hs p) /\ k rho) <->
       (exists rho, placed rho p /\ k rho)).
  Proof.
    destruct p as [a|i actual].
    - intros _. split.
      + intros rho tau A H. apply (Forall_inv (hits_scoped rel (rule [a] []) rho tau A
          (Forall_cons a H (Forall_nil _)))).
      + intros k _. split; intros [rho [B K]]; exists rho; split; try exact K.
        * exact (Forall_inv B).
        * now constructor.
    - intro V. unfold valid in V. rewrite !andb_true_iff, Nat.ltb_lt, !classes_in_spec in V.
      destruct V as [[[I A] P] L]. split.
      + intros rho tau U B. unfold read_piece in B |- *.
        assert (E : map rho (map (arg actual) (head (template hs i))) =
                    map tau (map (arg actual) (head (template hs i)))).
        { apply map_ext_in. intros y Y. apply in_map_iff in Y as [x [<- X]].
          now apply U, in_map, P. }
        now rewrite <- E.
      + intros k K. cbn [segment]. rewrite (scoped_projection rel _ _ xs k A).
        * split; intros [rho [H R]]; exists rho; split; try exact R;
            [now split|exact (proj2 H)].
        * intros x X Y. apply L, live_spec. now split.
        * exact K.
  Qed.

  Theorem checked_body ps before k : forallb (valid hs) (survey hs before ps) = true ->
      scoped before k ->
      ((exists rho, Forall (hit rel rho) (expand hs ps) /\ k rho) <->
       (exists rho, Forall (placed rho) ps /\ k rho)).
  Proof.
    revert before k. induction ps as [|p ps IH]; intros before k C K.
    - split; intros [rho [_ R]]; exists rho; split; [constructor|exact R|constructor|exact R].
    - pose (xs := before ++ flat_map (names hs) ps).
      assert (U : (match p with atom _ => true | call i a => valid hs (at_call i a xs) end) = true /\
        forallb (valid hs) (survey hs (names hs p ++ before) ps) = true).
      { destruct p; [now split|now apply andb_true_iff]. }
      destruct U as [V C']. destruct (one_piece p xs V) as [S E].
      specialize (E (fun rho => Forall (hit rel rho) (expand hs ps) /\ k rho)).
      assert (T : scoped xs (fun rho => Forall (hit rel rho) (expand hs ps) /\ k rho)).
      { intros rho tau A [B R]. split.
        - apply (expanded_scoped ps rho tau); [|exact B]. intros x X. apply A, in_or_app. now right.
        - apply (K rho tau); [|exact R]. intros x X. apply A, in_or_app. now left. }
      specialize (IH _ (fun rho => placed rho p /\ k rho) C').
      assert (J : scoped (names hs p ++ before) (fun rho => placed rho p /\ k rho)).
      { intros rho tau A [B R]. split.
        - apply (S rho tau); [|exact B]. intros x X. apply A, in_or_app. now left.
        - apply (K rho tau); [|exact R]. intros x X. apply A, in_or_app. now right. }
      split.
      + intros [rho [B R]]. apply Forall_app in B as [P B].
        destruct (proj1 (E T) (ex_intro _ rho (conj P (conj B R)))) as [w [W [Q Y]]].
        destruct (proj1 (IH J) (ex_intro _ w (conj Q (conj W Y)))) as [u [F [G Z]]].
        exists u. split; [now constructor|exact Z].
      + intros [rho [B R]]. apply Forall_cons_iff in B as [P B].
        destruct (proj2 (IH J) (ex_intro _ rho (conj B (conj P R)))) as [w [W [Q Y]]].
        destruct (proj2 (E T) (ex_intro _ w (conj Q (conj W Y)))) as [u [F [G Z]]].
        exists u. split; [now apply Forall_app|exact Z].
  Qed.
End Factoring.

Section Program.
  Context {D : Type}.
  Local Notation Fact := (nat * list D)%type.
  Local Notation DB := (Fact -> Prop).
  Variables (hs : list clause) (cs : list consumer) (originals : list (list read))
    (input : DB) (keep : DB -> DB).

  Definition helpers s := views (lookup input s) hs.
  Definition source (s : DB) (fact : Fact) := keep s fact \/
    exists c, In c cs /\ owner c = fst fact /\
    answer (lookup input s) (rule (expand hs (parts c)) (output c)) (snd fact).
  Definition rewritten (s h : DB) (fact : Fact) := keep s fact \/
    exists c, In c cs /\ owner c = fst fact /\ exists rho,
    Forall (read_piece hs (lookup input s) h rho) (parts c) /\ map rho (output c) = snd fact.

  Lemma checked_inline : check hs cs = true ->
      forall s a, source s a <-> rewritten s (helpers s) a.
  Proof.
    unfold check. rewrite forallb_forall. intros C s a.
    assert (E : forall c, In c cs ->
      answer (lookup input s) (rule (expand hs (parts c)) (output c)) (snd a) <->
      exists rho, Forall (read_piece hs (lookup input s) (helpers s) rho) (parts c) /\
        map rho (output c) = snd a).
    { intros c I. apply (checked_body (lookup input s) hs (parts c) (output c)
        (fun rho => map rho (output c) = snd a)).
      - apply forallb_forall. intros u U. apply C, in_flat_map. now exists c.
      - intros rho tau A R. rewrite <- R. apply map_ext_in. intros x X. symmetry. now apply A. }
    split; intros [R|[c [I [O B]]]]; try (left; exact R).
    - right. exists c. split; [exact I|]. split; [exact O|now apply (E c I)].
    - right. exists c. split; [exact I|]. split; [exact O|now apply (E c I)].
  Qed.

  (* Pair each consumer with its independently supplied, ungrouped body.
     Forall2 ensures that combine drops no rules, even for repeated owners. *)
  Definition original_source (s : DB) (fact : Fact) := keep s fact \/
    exists c b, In (c,b) (combine cs originals) /\ owner c = fst fact /\
    answer (lookup input s) (rule b (output c)) (snd fact).

  Lemma permuted_inline : check hs cs = true ->
      Forall2 (fun c b => Permutation (expand hs (parts c)) b) cs originals ->
      forall s a, original_source s a <-> rewritten s (helpers s) a.
  Proof.
    intros C P s a. rewrite <- (checked_inline C s a). clear C.
    assert (A : map fst (combine cs originals) = cs /\
      forall c b, In (c,b) (combine cs originals) -> Permutation (expand hs (parts c)) b).
    { induction P as [|d b ds bs E P [M F]].
      - split; [reflexivity|intros c b []].
      - split; [cbn; now rewrite M|].
        intros c r [H|I]; [inversion H; subst; exact E|now apply F]. }
    destruct A as [M F]. split.
    - intros [R|[c [b [I [O [rho [B H]]]]]]]; [now left|].
      right. exists c. split.
      + rewrite <- M. apply in_map_iff. exists (c,b). now split.
      + split; [exact O|]. exists rho. split; [|exact H].
        apply (Permutation_Forall (Permutation_sym (F c b I))). exact B.
    - intros [R|[c [I [O [rho [B H]]]]]]; [now left|].
      rewrite <- M in I. apply in_map_iff in I as [[d b] [E I]]. cbn in E. subst c.
      right. exists d, b. split; [exact I|]. split; [exact O|].
      exists rho. split; [|exact H]. apply (Permutation_Forall (F d b I)). exact B.
  Qed.

  Lemma helpers_positive : positive helpers.
  Proof.
    intros s t U [i row] [I B]. split; [exact I|].
    assert (R : rows (lookup input s) [template hs i] row).
    { exists (template hs i). split; [now left|exact B]. }
    destruct (rows_positive input _ _ _ U _ R) as [p [[<-|[]] P]]. exact P.
  Qed.

  Lemma rewritten_positive : positive keep -> forall s t h k,
      below s t -> below h k -> below (rewritten s h) (rewritten t k).
  Proof.
    intros M s t h k U V a [R|[c [I [O [rho [B E]]]]]].
    - left. exact (M _ _ U a R).
    - right. exists c. split; [exact I|]. split; [exact O|]. exists rho. split; [|exact E].
      rewrite Forall_forall in B |- *. intros [r|i args] J; specialize (B _ J).
      + destruct B as [row [F [R|R]]]; exists row; split; try exact F;
          [now left|right; now apply U].
      + now apply V.
  Qed.
End Program.

Definition program_law hs cs := forall (D : Type) (input : nat * list D -> Prop)
    (keep : (nat * list D -> Prop) -> nat * list D -> Prop),
    positive keep -> forall fact,
    lfp (source hs cs input keep) fact <->
    lfp (extension (helpers hs input) (rewritten hs cs input keep)) (inl fact).

Theorem checked_program hs cs : check hs cs = true -> program_law hs cs.
Proof.
  intros C D input keep M fact. symmetry.
  exact (least_extension (source hs cs input keep) _ _ (helpers_positive hs input)
    (rewritten_positive hs cs input keep M) (checked_inline hs cs input keep C) (inl fact)).
Qed.

Definition permuted_program_law hs cs originals := forall (D : Type) (input : nat * list D -> Prop)
    (keep : (nat * list D -> Prop) -> nat * list D -> Prop),
    positive keep -> forall fact,
    lfp (original_source cs originals input keep) fact <->
    lfp (extension (helpers hs input) (rewritten hs cs input keep)) (inl fact).

Theorem checked_permuted_program hs cs originals : check hs cs = true ->
    Forall2 (fun c b => Permutation (expand hs (parts c)) b) cs originals ->
    permuted_program_law hs cs originals.
Proof.
  intros C P D input keep M fact. symmetry.
  exact (least_extension (original_source cs originals input keep) _ _ (helpers_positive hs input)
    (rewritten_positive hs cs input keep M) (permuted_inline hs cs originals input keep C P)
    (inl fact)).
Qed.

(* The proof witness knows the hidden variables. The emitted query does
   not. Interpret the latter independently, without access to the witness
   or to the projection chosen by the generator. *)
Module Certificate.
  Inductive access := original_read (a : read) | private_read (i : nat) (args : list nat).
  Record statement := emit { lhs : nat; rhs : list access; columns : list nat }.

  Definition erase hs p := match p with
    | atom a => original_read a
    | call i xs => private_read i (map (arg xs) (head (template hs i)))
    end.
  Definition written hs c := emit (owner c) (map (erase hs) (parts c)) (output c).
  Definition ungrouped cs bs := map (fun cb =>
    (owner (fst cb), rule (snd cb) (output (fst cb)))) (combine cs bs).

  Definition read_eq_dec (x y : read) : {x = y} + {x <> y}.
  Proof. decide equality; [apply list_eq_dec; decide equality; apply Nat.eq_dec|apply Nat.eq_dec]. Defined.

  (* Compare multiplicities, not just mutual inclusion. Checking the
     finite union of the two supports suffices, including repeated reads. *)
  Definition same_bag {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) xs ys :=
    forallb (fun a => count_occ dec xs a =? count_occ dec ys a) (xs ++ ys).
  Lemma same_bag_spec {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) xs ys :
      same_bag dec xs ys = true <-> Permutation xs ys.
  Proof.
    unfold same_bag. rewrite forallb_forall, (Permutation_count_occ dec).
    split.
    - intros H a. destruct (in_dec dec a (xs ++ ys)) as [I|N].
      + now apply Nat.eqb_eq, H.
      + rewrite in_app_iff in N. rewrite (proj1 (count_occ_not_In dec xs a)) by tauto.
        symmetry. apply count_occ_not_In. tauto.
    - intros H a _. apply Nat.eqb_eq, H.
  Qed.

  Fixpoint matches hs cs bs := match cs, bs with
    | [], [] => true
    | c :: cs', b :: bs' => same_bag read_eq_dec (expand hs (parts c)) b && matches hs cs' bs'
    | _, _ => false
    end.
  Lemma matches_spec hs cs bs : matches hs cs bs = true <->
      Forall2 (fun c b => Permutation (expand hs (parts c)) b) cs bs.
  Proof.
    revert bs. induction cs; intros [|b bs]; cbn [matches];
      try (split; [discriminate|intro F; inversion F]).
    - split; constructor.
    - rewrite andb_true_iff, same_bag_spec, IHcs.
      split; [intros [P Q]; now constructor|intros F; inversion F; auto].
  Qed.

  Section Semantics.
    Context {D : Type}.
    Local Notation DB := (nat * list D -> Prop).
    Variables (input : DB) (keep : DB -> DB).
    Definition source_rules (src : list (nat * clause)) (s : DB) (a : nat * list D) :=
      keep s a \/ exists r, In r src /\ fst r = fst a /\ answer (lookup input s) (snd r) (snd a).
    Definition reads (s h : DB) (rho : nat -> D) p := match p with
      | original_read a => hit (lookup input s) rho a
      | private_read i args => h (i, map rho args)
      end.
    Definition target_rules (dst : list statement) (s h : DB) (a : nat * list D) :=
      keep s a \/ exists r, In r dst /\ lhs r = fst a /\ exists rho,
        Forall (reads s h rho) (rhs r) /\ map rho (columns r) = snd a.

    Lemma before cs bs s a :
        source_rules (ungrouped cs bs) s a <-> original_source cs bs input keep s a.
    Proof.
      unfold source_rules, original_source, ungrouped.
      split.
      - intros [K|[r [I B]]]; [now left|right].
        apply in_map_iff in I as [[c b] [<- I]]. now exists c, b.
      - intros [K|[c [b [I B]]]]; [now left|right].
        exists (owner c, rule b (output c)).
        split; [apply in_map_iff; now exists (c,b)|exact B].
    Qed.

    Lemma after hs cs s h a :
        target_rules (map (written hs) cs) s h a <-> rewritten hs cs input keep s h a.
    Proof.
      assert (E : forall rho p, reads s h rho (erase hs p) = read_piece hs (lookup input s) h rho p)
        by (intros rho []; reflexivity).
      unfold target_rules, rewritten.
      split; intros [K|[r [I [O [rho [B R]]]]]]; try (now left); right.
      - apply in_map_iff in I as [c [<- I]]. exists c. split; [exact I|].
        split; [exact O|]. exists rho. split; [|exact R].
        cbn [written rhs] in B. rewrite Forall_map, Forall_forall in B.
        rewrite Forall_forall. intros x X. rewrite <- E. now apply B.
      - exists (written hs r). split; [now apply in_map|]. split; [exact O|].
        exists rho. split; [|exact R]. cbn [written rhs]. rewrite Forall_map, Forall_forall.
        rewrite Forall_forall in B. intros x X. rewrite E. now apply B.
    Qed.
  End Semantics.

  Definition law hs src dst := forall (D : Type) (input : nat * list D -> Prop)
      (keep : (nat * list D -> Prop) -> nat * list D -> Prop),
      positive keep -> forall a,
      lfp (source_rules input keep src) a <->
      lfp (extension (helpers hs input) (target_rules input keep dst)) (inl a).

  Definition source_eq_dec (x y : nat * clause) : {x = y} + {x <> y}.
  Proof.
    decide equality; [|apply Nat.eq_dec]. decide equality;
      apply list_eq_dec; [apply Nat.eq_dec|apply read_eq_dec].
  Defined.
  Definition access_eq_dec (x y : access) : {x = y} + {x <> y}.
  Proof.
    decide equality; [apply read_eq_dec|apply list_eq_dec, Nat.eq_dec|apply Nat.eq_dec].
  Defined.
  Definition statement_eq_dec (x y : statement) : {x = y} + {x <> y}.
  Proof.
    decide equality; [apply list_eq_dec, Nat.eq_dec|apply list_eq_dec, access_eq_dec|apply Nat.eq_dec].
  Defined.

  Definition certify hs cs src dst :=
    let bs := map (fun p => body (snd p)) src in
    check hs cs && matches hs cs bs &&
    (if list_eq_dec source_eq_dec (ungrouped cs bs) src then true else false) &&
    (if list_eq_dec statement_eq_dec (map (written hs) cs) dst then true else false).

  (* The same certificate licenses two distinct implementations: an
     extra recursive predicate, or a local binding on one snapshot. *)
  Lemma checked_parts hs cs src dst : certify hs cs src dst = true ->
      exists bs, check hs cs = true /\
        Forall2 (fun c b => Permutation (expand hs (parts c)) b) cs bs /\
        ungrouped cs bs = src /\ map (written hs) cs = dst.
  Proof.
    unfold certify. remember (map (fun p => body (snd p)) src) as bs. clear Heqbs.
    rewrite !andb_true_iff. intros [[[C P] S] T].
    destruct (list_eq_dec source_eq_dec (ungrouped cs bs) src) as [<-|]; [|discriminate].
    destruct (list_eq_dec statement_eq_dec (map (written hs) cs) dst) as [<-|]; [|discriminate].
    exists bs. apply matches_spec in P. auto.
  Qed.

  Theorem local_binding hs cs src dst : certify hs cs src dst = true ->
      forall (D : Type) (input : nat * list D -> Prop) keep s a,
        source_rules input keep src s a <->
        target_rules input keep dst s (helpers hs input s) a.
  Proof.
    intros H D input keep s a. destruct (checked_parts _ _ _ _ H) as [bs [C [P [<- <-]]]].
    rewrite before, after. now apply permuted_inline.
  Qed.

  Theorem checked hs cs src dst : certify hs cs src dst = true -> law hs src dst.
  Proof.
    intros H D input keep M a. symmetry.
    refine (least_extension (source_rules input keep src)
      (helpers hs input) (target_rules input keep dst)
      (helpers_positive hs input) _ (local_binding _ _ _ _ H D input keep) (inl a)).
    destruct (checked_parts _ _ _ _ H) as [bs [_ [_ [_ <-]]]].
    intros s t h k S U x X. apply after. apply after in X.
    exact (rewritten_positive hs cs input keep M s t h k S U x X).
  Qed.

  (* Liveness and expansion are identical for both targets. Only the
     comparison with the emitted arguments detects the swapped columns. *)
  Example swapped_arguments :
    let p := rule [(0,[Some 0; Some 1]); (1,[Some 1; Some 2])] [0;2] in
    let cs := [use 2 [call 0 [0;1;2]] [0;2]] in
    let dst := fun args => [emit 2 [private_read 0 args] [0;2]] in
    certify [p] cs [(2,p)] (dst [0;2]) = true /\
    certify [p] cs [(2,p)] (dst [2;0]) = false.
  Proof. split; reflexivity. Qed.

  Example repeated_read :
    let a := (0,[Some 1]) in let b := (1,[Some 0]) in
    same_bag read_eq_dec [a;a;b] [b;a;a] = true /\ same_bag read_eq_dec [a;a;b] [a;b;b] = false.
  Proof. split; reflexivity. Qed.
End Certificate.

(* The first and third reads share a private key. Expanding their call
   puts the third read before the second, which still needs column 2. *)
Example noncontiguous_projection :
  let hs := [rule [(0,[Some 0; Some 1]); (2,[Some 1; Some 2])] [0;2]] in
  let cs := [use 3 [call 0 [0;1;2]; atom (1,[Some 2])] [0]] in
  let originals := [[(0,[Some 0; Some 1]); (1,[Some 2]); (2,[Some 1; Some 2])]] in
  permuted_program_law hs cs originals.
Proof.
  cbn zeta. apply checked_permuted_program; [reflexivity|].
  constructor; [cbn; apply perm_skip, perm_swap|constructor].
Qed.

(* Two local namings of a three-variable join. One site needs its first
   variable for the head, the other its last to join a suffix. *)
Example shared_projection :
  let hs := [rule [(0,[Some 0; Some 1]); (1,[Some 1; Some 2])] [0;2]] in
  let cs := [use 2 [call 0 [4;5;6]] [4];
             use 3 [call 0 [1;2;3]; atom (2,[Some 3])] []] in
  required hs cs 0 = [0;2] /\ program_law hs cs.
Proof. split; [reflexivity|apply checked_program; reflexivity]. Qed.

(* Two disjoint unary inputs have no common key. A nullary view forgets
   that constraint and permits a spurious result. *)
Example lost_join :
  let p := rule [(0,[Some 0])] [] in
  let cs := [use 2 [call 0 [0]; atom (1,[Some 0])] []] in
  let rel := fun i row => row = [i] in
  check [p] cs = false /\
  (exists rho, answer rel p (map rho (head p)) /\ rel 1 [rho 0]) /\
  ~ (exists rho, Forall (hit rel rho) (body p) /\ rel 1 [rho 0]).
Proof.
  cbn zeta. split; [reflexivity|]. split.
  - exists (fun _ => 1). split; [|reflexivity]. exists (fun _ => 0). split; [|reflexivity].
    constructor; [exists [0]; split; [repeat constructor|reflexivity]|constructor].
  - intros [rho [B R]]. destruct (Forall_inv B) as [row [F E]].
    cbn in E, F. subst row. inversion F; subst. congruence.
Qed.

Print Assumptions original_positive.
Print Assumptions extension_positive.
Print Assumptions extension_fixed.
Print Assumptions least_extension.
Print Assumptions union_requirements.
Print Assumptions fewer_callers.
Print Assumptions checked_union.
Print Assumptions scoped_projection.
Print Assumptions checked_body.
Print Assumptions checked_inline.
Print Assumptions checked_program.
Print Assumptions permuted_inline.
Print Assumptions checked_permuted_program.
Print Assumptions Certificate.same_bag_spec.
Print Assumptions Certificate.matches_spec.
Print Assumptions Certificate.local_binding.
Print Assumptions Certificate.checked.
Print Assumptions Certificate.swapped_arguments.
Print Assumptions Certificate.repeated_read.
Print Assumptions noncontiguous_projection.
Print Assumptions shared_projection.
Print Assumptions lost_join.
