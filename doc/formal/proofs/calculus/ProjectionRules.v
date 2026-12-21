From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Substitution.
From Calculus Require Import ProjectionFold.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Positive clauses with direct heads. Symbols and variables are interned,
   not alpha-normalized. Each None matches a column independently. *)
Definition read := (nat * list (option nat))%type.
Record clause := rule { body : list read; head : list nat }.
Definition rename_read (f : nat -> nat) (a : read) :=
  (fst a, map (option_map f) (snd a)).
Definition rename (f : nat -> nat) (p : clause) :=
  rule (map (rename_read f) (body p)) (map f (head p)).

(* For containment p ⊆ q, bind variables of q to variables of p, starting
   with the head. A repeated variable must keep its binding, but distinct
   variables may coincide. Anonymous columns match only anonymous columns. *)
Definition binding := nat -> option nat.
Definition bind (s : binding) x y : option binding :=
  match s x with
  | Some z => if z =? y then Some s else None
  | None => Some (fun u => if u =? x then Some y else s u)
  end.
Fixpoint bind_args (s : binding) (xs ys : list (option nat)) : option binding :=
  match xs, ys with
  | [], [] => Some s
  | None :: xs, None :: ys => bind_args s xs ys
  | Some x :: xs, Some y :: ys =>
      match bind s x y with Some t => bind_args t xs ys | None => None end
  | _, _ => None
  end.
Definition bind_atom s (a b : read) :=
  if fst a =? fst b then bind_args s (snd a) (snd b) else None.

(* Stop at the first successful branch, even under eager evaluation.
   No atom is consumed: several reads of q may use the same read of p. *)
Fixpoint match_body (ps qs : list read) (state : option binding) : bool :=
  match state with
  | None => false
  | Some s =>
      match qs with
      | [] => true
      | a :: rest =>
          match find (fun b => match_body ps rest (bind_atom s a b)) ps with
          | Some _ => true | None => false
          end
      end
  end.
Definition aligns (p q : clause) :=
  match_body (body p) (body q)
    (bind_args (fun _ => None) (map (@Some nat) (head q)) (map (@Some nat) (head p))).

(* A failed branch has no extension; a partial binding constrains only
   variables already encountered. *)
Definition agrees (s : binding) (f : nat -> nat) :=
  forall x y, s x = Some y -> f x = y.
Definition extends_binding (state : option binding) f :=
  match state with Some s => agrees s f | None => False end.

Lemma bind_spec s x y f :
    extends_binding (bind s x y) f <-> agrees s f /\ f x = y.
Proof.
  unfold bind. destruct (s x) as [z|] eqn:E.
  - destruct (z =? y) eqn:T.
    + apply Nat.eqb_eq in T. subst y. split.
      * intro A. split; [exact A|exact (A x z E)].
      * intros [A _]. exact A.
    + split; [contradiction|]. intros [A H]. apply Nat.eqb_neq in T.
      apply T. now rewrite <- (A x z E).
  - cbn [extends_binding]. split.
    + intro A. split.
      * intros u v I. apply A. destruct (u =? x) eqn:T; [|exact I].
        apply Nat.eqb_eq in T. subst u. congruence.
      * apply A. now rewrite Nat.eqb_refl.
    + intros [A H] u v I. destruct (u =? x) eqn:T.
      * apply Nat.eqb_eq in T. congruence.
      * exact (A u v I).
Qed.

Lemma bind_args_spec s xs ys f :
    extends_binding (bind_args s xs ys) f <->
    agrees s f /\ map (option_map f) xs = ys.
Proof.
  revert s ys. induction xs as [|[x|] xs IH]; intros s [|[y|] ys];
    cbn [bind_args extends_binding map option_map];
    try (split; [contradiction|intros [_ E]; discriminate]).
  - tauto.
  - pose proof (bind_spec s x y f) as B. destruct (bind s x y) as [t|].
    + rewrite IH. cbn [extends_binding] in B. rewrite B.
      split; [intros [[A ->] ->]; auto|intros [A E]; injection E as H T; auto].
    + split; [contradiction|]. intros [A E]. injection E as H T. apply B. auto.
  - rewrite IH. split; [intros [A ->]; auto|intros [A E]; injection E as T; auto].
Qed.

Lemma bind_atom_spec s a b f :
    extends_binding (bind_atom s a b) f <-> agrees s f /\ rename_read f a = b.
Proof.
  destruct a as [r xs], b as [k ys]. unfold bind_atom, rename_read. cbn [fst snd].
  destruct (r =? k) eqn:E.
  - apply Nat.eqb_eq in E. subst k. rewrite bind_args_spec.
    split; [intros [A ->]; auto|intros [A H]; injection H as H; auto].
  - apply Nat.eqb_neq in E. split; [contradiction|intros [_ H]; congruence].
Qed.

Lemma match_body_spec ps qs state :
    match_body ps qs state = true <->
    exists f, extends_binding state f /\ incl (map (rename_read f) qs) ps.
Proof.
  revert state. induction qs as [|a qs IH]; intros [s|]; cbn [match_body extends_binding map];
    try (split; [discriminate|intros [f [[] _]]]).
  - split; [|reflexivity]. intros _.
    exists (fun x => match s x with Some y => y | None => x end).
    split; [intros x y E; now rewrite E|intros a []].
  - destruct (find (fun b => match_body ps qs (bind_atom s a b)) ps) as [b|] eqn:E.
    + split; [|reflexivity]. intros _. apply find_some in E as [I H].
      apply IH in H as [f [B L]]. apply bind_atom_spec in B as [A K].
      exists f. split; [exact A|]. apply incl_cons; [now rewrite K|exact L].
    + split; [discriminate|]. intros [f [A L]].
      pose proof (find_none _ _ E (rename_read f a) (L _ (or_introl eq_refl))) as F.
      rewrite <- F. apply IH. exists f. split.
      * apply bind_atom_spec. auto.
      * intros b I. apply L. now right.
Qed.

Theorem aligns_spec p q : aligns p q = true <->
    exists f, incl (body (rename f q)) (body p) /\ map f (head q) = head p.
Proof.
  unfold aligns. rewrite match_body_spec. split.
  - intros [f [B L]]. exists f. split; [exact L|].
    apply bind_args_spec in B as [_ E].
    apply (f_equal (map (fun x => match x with Some n => n | None => 0 end))) in E.
    rewrite !map_map in E. change (map f (head q) = map (fun x => x) (head p)) in E.
    now rewrite map_id in E.
  - intros [f [L H]]. exists f. split; [|exact L]. apply bind_args_spec.
    split; [intros x y E; discriminate|]. rewrite <- H, !map_map. reflexivity.
Qed.
Definition covered (ps qs : list clause) := forallb (fun p => existsb (aligns p) qs) ps.
Definition select {A} (slots : list nat) (xs : list A) :=
  flat_map (fun i => match nth_error xs i with Some x => [x] | None => [] end) slots.
Definition project slots p := rule (body p) (select slots (head p)).
Definition check slots ps ms :=
  let projected := map (project slots) ps in
  forallb (fun p => forallb (fun i => i <? length (head p)) slots) ps &&
  covered projected ms && covered ms projected.

Section Interpretation.
  Context {D : Type} (rel : nat -> list D -> Prop).
  Definition hit (rho : nat -> D) (a : read) := exists row,
    Substitution.fits (map (option_map rho) (snd a)) row /\ rel (fst a) row.
  Definition answer p row := exists rho, Forall (hit rho) (body p) /\ map rho (head p) = row.
  Definition rows ps row := exists p, In p ps /\ answer p row.

  Lemma rename_answer f p row : answer (rename f p) row -> answer p row.
  Proof.
    intros [rho [B H]]. exists (fun x => rho (f x)). cbn in B, H. split.
    - rewrite Forall_map, Forall_forall in B. rewrite Forall_forall. intros [r args] I.
      specialize (B (r,args) I). unfold hit in *. cbn in B |- *. rewrite map_map in B.
      assert (E : map (fun x => option_map rho (option_map f x)) args =
                  map (option_map (fun x => rho (f x))) args).
      { apply map_ext. intros [x|]; reflexivity. }
      now rewrite E in B.
    - now rewrite map_map in H.
  Qed.

  Lemma covered_sound ps qs : covered ps qs = true -> below (rows ps) (rows qs).
  Proof.
    unfold covered. rewrite forallb_forall. intros C row [p [I A]].
    specialize (C p I). apply existsb_exists in C as [q [J H]].
    exists q. split; [exact J|]. apply aligns_spec in H as [f [L K]].
    apply (rename_answer f). destruct A as [rho [B E]]. exists rho. split.
    - rewrite Forall_forall in B |- *. intros a T. apply B, L, T.
    - cbn [rename head]. now rewrite K.
  Qed.

  Lemma select_map slots (xs : list nat) (rho : nat -> D) :
      select slots (map rho xs) = map rho (select slots xs).
  Proof.
    induction slots as [|i slots IH]; [reflexivity|]. unfold select in *.
    cbn [flat_map]. rewrite nth_error_map, map_app, IH. destruct (nth_error xs i); reflexivity.
  Qed.

  Lemma select_rows slots ps row :
      image (select slots) (rows ps) row <-> rows (map (project slots) ps) row.
  Proof.
    split.
    - intros [xs [[p [I [rho [B <-]]]] E]]. exists (project slots p).
      split; [now apply in_map|]. exists rho. split; [exact B|now rewrite select_map in E].
    - intros [q [I [rho [B E]]]]. apply in_map_iff in I as [p [<- I]].
      exists (map rho (head p)). split; [|now rewrite select_map].
      exists p. split; [exact I|now exists rho].
  Qed.

  Theorem check_sound slots ps ms : check slots ps ms = true ->
      forall row, image (select slots) (rows ps) row <-> rows ms row.
  Proof.
    unfold check. rewrite !andb_true_iff. intros [[_ F] B] row. rewrite select_rows.
    split; [apply (covered_sound _ _ F)|apply (covered_sound _ _ B)].
  Qed.
End Interpretation.
(* The Rust matcher need not search the powerset of consumer rules. Work
   in the finite preorder decided by aligns, not an order on syntax. *)
Lemma aligns_refl p : aligns p p = true.
Proof.
  apply aligns_spec. exists (fun x => x). split; [|apply map_id].
  intros a H. apply in_map_iff in H as [[r xs] [<- I]].
  unfold rename_read. cbn. replace (map (option_map (fun x : nat => x)) xs) with xs.
  - exact I.
  - rewrite <- (map_id xs) at 1. apply map_ext. intros [x|]; reflexivity.
Qed.

Lemma aligns_trans p q r : aligns p q = true -> aligns q r = true -> aligns p r = true.
Proof.
  rewrite !aligns_spec. intros [f [F A]] [g [G B]].
  exists (fun x => f (g x)). split.
  - intros a H. apply in_map_iff in H as [[k xs] [<- I]].
    apply F. cbn [rename body].
    replace (rename_read (fun x => f (g x)) (k,xs))
      with (rename_read f (rename_read g (k,xs))).
    + apply in_map, G, in_map, I.
    + unfold rename_read. cbn. rewrite map_map. f_equal. apply map_ext. intros [x|]; reflexivity.
  - now rewrite <- map_map, B.
Qed.

Lemma maximal_above ps p :
  exists m, (m = p \/ In m ps) /\ aligns p m = true /\
    forall r, In r ps -> aligns m r = true -> aligns r m = true.
Proof.
  revert p. induction ps as [|a ps IH]; intro p.
  - exists p. split; [now left|]. split; [apply aligns_refl|intros r []].
  - destruct (aligns p a) eqn:H.
    + destruct (IH a) as [m [M [A T]]]. exists m. split.
      * right. destruct M as [->|I]; [now left|now right].
      * split; [exact (aligns_trans _ _ _ H A)|]. intros r [<-|I] E; auto.
    + destruct (IH p) as [m [M [A T]]]. exists m. split.
      * destruct M as [->|I]; [now left|right; now right].
      * split; [exact A|]. intros r [<-|I] E; [|now apply T].
        pose proof (aligns_trans _ _ _ A E) as C. rewrite H in C. discriminate.
Qed.

Lemma coverage ps qs : covered ps qs = true <->
  forall p, In p ps -> exists q, In q qs /\ aligns p q = true.
Proof.
  unfold covered. rewrite forallb_forall. split; intros H p I;
    apply existsb_exists; now apply H.
Qed.

Definition matching ps qs :=
  filter (fun q => existsb (fun p => aligns p q && aligns q p) ps) qs.

Lemma matching_spec ps qs q : In q (matching ps qs) <->
    In q qs /\ exists p, In p ps /\ aligns p q = true /\ aligns q p = true.
Proof.
  unfold matching. rewrite filter_In, existsb_exists.
  now setoid_rewrite andb_true_iff.
Qed.

Theorem matching_exact ps qs :
  covered ps (matching ps qs) = true <->
    exists ms, incl ms qs /\ covered ps ms = true /\ covered ms ps = true.
Proof.
  split.
  - intro F. exists (matching ps qs). split.
    + intros q I. now apply matching_spec in I as [I _].
    + split; [exact F|]. apply coverage. intros q I.
      apply matching_spec in I as [_ [p [P [_ B]]]]. now exists p.
  - intros [ms [I [F B]]]. rewrite coverage in F, B.
    apply coverage. intros p P.
    destruct (maximal_above ps p) as [m [M [A T]]].
    assert (J : In m ps) by (destruct M as [->|J]; assumption).
    destruct (F m J) as [q [Q U]]. destruct (B q Q) as [r [R V]].
    exists q. split; [|exact (aligns_trans _ _ _ A U)].
    apply matching_spec. split; [now apply I|]. exists m.
    split; [exact J|]. split; [exact U|]. apply (aligns_trans _ _ _ V).
    apply T; [exact R|exact (aligns_trans _ _ _ U V)].
Qed.

(* In particular, a common singleton or prefix restriction cannot destroy
   mutual coverage. Separate witnesses need not extend to a joint one. *)
Theorem covered_project positions ps qs : covered ps qs = true ->
    covered (map (project positions) ps) (map (project positions) qs) = true.
Proof.
  rewrite !coverage. intros H p P. apply in_map_iff in P as [a [<- A]].
  destruct (H _ A) as [b [B C]]. exists (project positions b).
  split; [now apply in_map|]. apply aligns_spec in C as [f [I E]].
  apply aligns_spec. exists f. split; [exact I|]. cbn [project head].
  now rewrite <- select_map, E.
Qed.


(* Other includes the consumer and every other predicate of the component.
   The same interpretation is used for the two sets of rule bodies. *)
Definition fold_law slots ps ms := forall (D Other : Type)
    (tag : list D -> Other)
    (rel : ((list D + Other)%type -> Prop) -> nat -> list D -> Prop)
    (keep : ((list D + Other)%type -> Prop) -> Other -> Prop),
    let produce := fun s => rows (rel s) ps in
    let remove := fun s => image tag (rows (rel s) ms) in
    let full := system produce keep remove in
    let folded := system produce keep (reuse (fun xs => tag (select slots xs))) in
    positive full -> positive folded -> forall fact, lfp full fact <-> lfp folded fact.

Theorem checked_fold slots ps ms : check slots ps ms = true -> fold_law slots ps ms.
Proof.
  intros C D Other tag rel keep produce remove full folded F G fact.
  apply (same_fixed_lfp full folded F G). unfold full, folded. apply reuse_fixed.
  intros s b. unfold remove, produce, image. setoid_rewrite <- (check_sound (rel s) _ _ _ C).
  split.
  - intros [xs [A E]]. exists (select slots xs). split; [now exists xs|exact E].
  - intros [ys [[xs [A <-]] E]]. now exists xs.
Qed.

(* Discovery checks partial heads before extending a column map. Any
   complete witness is also a witness for every prefix, using the SAME
   consumer clause and renaming for all positions in that prefix. *)
Theorem surviving_prefix prefix suffix ps ms :
    check (prefix ++ suffix) ps ms = true ->
    forall p, In p ps -> exists q f rest, In q ms /\
      incl (body (rename f q)) (body p) /\
      map f (head q) = select prefix (head p) ++ rest.
Proof.
  unfold check, covered. rewrite !andb_true_iff. intros [[_ F] _] p I.
  rewrite forallb_forall in F.
  specialize (F _ (in_map (project (prefix ++ suffix)) ps p I)).
  apply existsb_exists in F as [q [J H]]. apply aligns_spec in H as [f [B K]].
  cbn [project head] in K. unfold select in K. rewrite flat_map_app in K.
  exists q, f, (select suffix (head p)). split; [exact J|]. split; [exact B|exact K].
Qed.

(* A representative may depend on the original column, not on the
   particular producer clause. Existence can use representatives even when
   physical enumeration must keep the source spelling. Equal nth_error also
   preserves bounds. Schema compatibility is separately required by Rust. *)
Definition aliases ps i j :=
  forall p, In p ps -> nth_error (head p) i = nth_error (head p) j.

Theorem check_aliases ps ms xs ys :
  Forall2 (aliases ps) xs ys -> check xs ps ms = check ys ps ms.
Proof.
  intro H.
  assert (E : forall p, In p ps ->
    forallb (fun i => i <? length (head p)) xs = forallb (fun i => i <? length (head p)) ys /\
    select xs (head p) = select ys (head p)).
  { intros p P. induction H as [|i j xs ys A H [B S]]; [now split|].
    specialize (A p P).
    assert (D : (i <? length (head p)) = (j <? length (head p))).
    { apply Bool.eq_true_iff_eq. rewrite !Nat.ltb_lt, <- !nth_error_Some, A. reflexivity. }
    unfold select in S |- *. cbn [forallb flat_map]. now rewrite D, B, A, S. }
  unfold check.
  assert (M : map (project xs) ps = map (project ys) ps).
  { apply map_ext_in. intros p P. unfold project. now rewrite (proj2 (E p P)). }
  rewrite M. f_equal. f_equal. clear H M.
  induction ps as [|p ps IH]; [reflexivity|].
  cbn [forallb]. rewrite (proj1 (E p (or_introl eq_refl))).
  f_equal. apply IH. intros q Q. apply E. now right.
Qed.

(* Each site has one chosen projection; unselected clauses stay in keep.
   The producer may read ALL the consumers recursively. Its equation is
   unchanged. Equalities are required only at solutions of that equation. *)
Record consumer := view { owner : nat; columns : list nat; clauses : list clause }.
Definition check_family ps sites :=
  forallb (fun c => check (columns c) ps (clauses c)) sites.

Definition family_law ps sites := forall (D Other : Type)
    (tag : nat -> list D -> Other)
    (rel : ((list D + Other)%type -> Prop) -> nat -> list D -> Prop)
    (keep : ((list D + Other)%type -> Prop) -> Other -> Prop),
    let produce := fun s => rows (rel s) ps in
    let direct := fun s b => exists c, In c sites /\
      image (tag (owner c)) (rows (rel s) (clauses c)) b in
    let shared := fun (s : (list D + Other)%type -> Prop) b => exists c, In c sites /\
      image (tag (owner c)) (image (select (columns c)) (fun a => s (inl a))) b in
    let full := system produce keep direct in
    let folded := system produce keep shared in
    positive full -> positive folded -> forall fact, lfp full fact <-> lfp folded fact.

(* Use the same polymorphic row universe for image and system, and
   the same interpretation universes on both sides of each check. *)
Theorem checked_family@{data other pat val state} ps sites :
    check_family ps sites = true ->
    family_law@{data other pat val data pat val state} ps sites.
Proof.
  unfold check_family. rewrite forallb_forall.
  intros C D Other tag rel keep produce direct shared full folded F G fact.
  apply (same_fixed_lfp full folded F G). unfold full, folded. apply system_fixed.
  intros s S b. unfold shared, direct.
  assert (E : forall c, In c sites -> forall row,
      image (select (columns c)) (fun a => s (inl a)) row <->
      rows (rel s) (clauses c) row).
  { intros c I row. transitivity (image (select (columns c)) (produce s) row).
    - split; intros [xs [H K]]; exists xs; split; [exact (proj2 (S xs) H)|exact K|
        exact (proj1 (S xs) H)|exact K].
    - exact (check_sound (rel s) _ _ _ (C c I) row). }
  split; intros [c [I [row [A B]]]]; exists c; split; [exact I| |exact I|].
  - exists row. split; [now apply (E c I)|exact B].
  - exists row. split; [now apply (E c I)|exact B].
Qed.

(* Edges point from a consumer to the producer it now reads. Only these
   new reads decrease rank; the original rule bodies may be recursive. *)
Record reuse_edge := edge {
  consumer_id : nat;
  producer_id : nat;
  slots : list nat;
  producer_clauses : list clause;
  removed_clauses : list clause
}.
Definition check_edge e := check (slots e) (producer_clauses e) (removed_clauses e).
Definition check_forest (rank : nat -> nat) edges :=
  forallb (fun e => (rank (producer_id e) <? rank (consumer_id e)) && check_edge e) edges.

Section Forest.
  Context {D : Type}.
  Local Notation DB := ((nat * list D)%type -> Prop).
  Variables (edges : list reuse_edge) (rel : DB -> nat -> list D -> Prop) (keep : DB -> DB).

  (* All retained rules, including seeds, stay in keep. Removed arms are
     grouped by their original owner, even if it is itself a producer. *)
  Definition forest_step (extra : DB -> reuse_edge -> list D -> Prop) (s : DB) : DB :=
    fun fact => keep s fact \/ exists e, In e edges /\ consumer_id e = fst fact /\
      extra s e (snd fact).
  Definition original := forest_step (fun s e => rows (rel s) (removed_clauses e)).
  Definition redirected := forest_step (fun s e =>
    image (select (slots e)) (fun xs => s (producer_id e, xs))).

  (* A source obligation only: the certificate describes the WHOLE
     original equation at each referenced predicate, not just its keep
     part, and not the equation after any rewrites. *)
  Definition complete_producers := forall s e, In e edges -> forall xs,
    rows (rel s) (producer_clauses e) xs <-> original s (producer_id e, xs).

  Lemma forest_fixed rank : check_forest rank edges = true -> complete_producers ->
      forall s, fixed original s <-> fixed redirected s.
  Proof.
    unfold check_forest. rewrite forallb_forall. intros C P s.
    (* At a predicate whose selected producers already satisfy their
       original equations, the two right-hand sides coincide. *)
    assert (E : forall k,
      (forall e, In e edges -> consumer_id e = k -> forall xs,
        original s (producer_id e, xs) <-> s (producer_id e, xs)) ->
      forall row, original s (k, row) <-> redirected s (k, row)).
    { intros k H row.
      assert (A : forall e, In e edges -> consumer_id e = k ->
        rows (rel s) (removed_clauses e) row <->
        image (select (slots e)) (fun xs => s (producer_id e, xs)) row).
      { intros e I K. destruct (proj1 (andb_true_iff _ _) (C e I)) as [_ B].
        rewrite <- (check_sound (rel s) _ _ _ B). unfold image.
        setoid_rewrite (P s e I). now setoid_rewrite (H e I K). }
      split; intros [R|[e [I [K R]]]]; try now left.
      - right. exists e. split; [exact I|]. split; [exact K|exact (proj1 (A e I K) R)].
      - right. exists e. split; [exact I|]. split; [exact K|exact (proj2 (A e I K) R)]. }
    split.
    - intros F [k row]. rewrite <- (E k (fun e _ _ xs => F (producer_id e, xs))).
      apply F.
    - intros F [k row].
      assert (T : forall n k, rank k < n -> forall row, original s (k, row) <-> s (k, row)).
      { induction n as [|n IH]; intros j J xs; [inversion J|].
        rewrite (E j); [apply F|]. intros e I K.
        destruct (proj1 (andb_true_iff _ _) (C e I)) as [L _]. apply Nat.ltb_lt in L.
        rewrite K in L. apply IH. exact (Nat.lt_le_trans _ _ _ L (proj1 (Nat.lt_succ_r _ _) J)). }
      exact (T _ k (Nat.lt_succ_diag_r _) row).
  Qed.
End Forest.

Definition forest_law edges := forall (D : Type)
    (rel : ((nat * list D)%type -> Prop) -> nat -> list D -> Prop)
    (keep : ((nat * list D)%type -> Prop) -> (nat * list D)%type -> Prop),
    complete_producers edges rel keep ->
    positive (original edges rel keep) -> positive (redirected edges keep) ->
    forall fact, lfp (original edges rel keep) fact <-> lfp (redirected edges keep) fact.

Theorem checked_forest rank edges : check_forest rank edges = true -> forest_law edges.
Proof.
  intros C D rel keep P F G fact.
  exact (same_fixed_lfp _ _ F G (forest_fixed edges rel keep rank C P) fact).
Qed.

(* Close the premises of forest_law on a positive program. The original
   program consists of the retained clauses plus the removed clauses of
   every edge, grouped by head predicate. A producer certificate must
   describe exactly that union, including arms removed by other edges. *)
Definition equation (kept : nat -> list clause) edges k :=
  kept k ++ flat_map (fun e =>
    if consumer_id e =? k then removed_clauses e else []) edges.
Definition check_equations kept edges := forallb (fun e =>
  let ps := producer_clauses e in
  let qs := equation kept edges (producer_id e) in
  covered ps qs && covered qs ps) edges.

Section Program.
  Context {D : Type}.
  Local Notation DB := ((nat * list D)%type -> Prop).
  Variable input : DB.
  Definition lookup (s : DB) k row := input (k, row) \/ s (k, row).
  Definition retained (kept : nat -> list clause) (s : DB) : DB :=
    fun fact => rows (lookup s) (kept (fst fact)) (snd fact).

  Lemma rows_positive ps : positive (fun s => rows (lookup s) ps).
  Proof.
    intros s t U row [p [I [rho [B H]]]]. exists p. split; [exact I|].
    exists rho. split; [|exact H]. rewrite Forall_forall in B |- *.
    intros a J. destruct (B a J) as [xs [F R]]. exists xs. split; [exact F|].
    destruct R as [R|R]; [now left|right; now apply U].
  Qed.

  Lemma equation_rows kept edges s k row :
    rows (lookup s) (equation kept edges k) row <->
    original edges lookup (retained kept) s (k, row).
  Proof.
    split.
    - intros [p [I A]]. unfold equation in I. apply in_app_iff in I as [I|I].
      + left. now exists p.
      + apply in_flat_map in I as [e [J I]].
        destruct (consumer_id e =? k) eqn:E; [|contradiction].
        right. exists e. split; [exact J|]. split; [now apply Nat.eqb_eq|now exists p].
    - intros [[p [I A]]|[e [J [K [p [I A]]]]]]; exists p; split; try exact A;
        unfold equation; apply in_app_iff.
      + now left.
      + right. apply in_flat_map. exists e. split; [exact J|].
        cbn in K. now rewrite K, Nat.eqb_refl.
  Qed.

  Lemma equations_complete kept edges : check_equations kept edges = true ->
    complete_producers edges lookup (retained kept).
  Proof.
    unfold check_equations. rewrite forallb_forall. intros C s e I row.
    rewrite <- equation_rows. specialize (C e I). apply andb_true_iff in C as [F B].
    split; [apply (covered_sound _ _ _ F)|apply (covered_sound _ _ _ B)].
  Qed.

  Lemma original_positive kept edges : positive (original edges lookup (retained kept)).
  Proof.
    intros s t U [k row]. rewrite <- !equation_rows. apply rows_positive, U.
  Qed.

  Lemma redirected_positive kept edges : positive (redirected edges (retained kept)).
  Proof.
    intros s t U fact [R|[e [I [K [xs [X E]]]]]].
    - left. exact (rows_positive _ s t U _ R).
    - right. exists e. split; [exact I|]. split; [exact K|].
      exists xs. split; [now apply U|exact E].
  Qed.
End Program.

Definition program_law kept edges := forall (D : Type)
    (input : (nat * list D)%type -> Prop) fact,
    lfp (original edges (lookup input) (retained input kept)) fact <->
    lfp (redirected edges (retained input kept)) fact.

Theorem checked_program rank kept edges :
    check_forest rank edges = true -> check_equations kept edges = true ->
    program_law kept edges.
Proof.
  intros F C D input fact.
  exact (checked_forest rank edges F D (lookup input) (retained input kept)
    (equations_complete input kept edges C) (original_positive input kept edges)
    (redirected_positive input kept edges) fact).
Qed.

(* Two identical unconditional facts pass both individual checks. A
   simultaneous swap loses their only seed: the empty state is closed. *)
Definition seed_edge i j := edge i j [] [rule [] []] [rule [] []].
Example missing_producer :
  check_forest (fun k => if k =? 0 then 1 else 0) [seed_edge 0 1] = true /\
  check_equations (fun _ => []) [seed_edge 0 1] = false.
Proof. split; reflexivity. Qed.

Definition seed_cycle := [seed_edge 0 1; seed_edge 1 0].
Example cyclic_failure : forallb check_edge seed_cycle = true /\
    (forall rank, check_forest rank seed_cycle = false) /\ ~ forest_law seed_cycle.
Proof.
  split; [reflexivity|]. split.
  - intro rank.
    change ((rank 1 <? rank 0) && true && ((rank 0 <? rank 1) && true && true) = false).
    rewrite !andb_true_r. destruct (rank 1 <? rank 0) eqn:L; [|reflexivity].
    apply Nat.ltb_lt in L. apply Nat.ltb_ge. now apply Nat.lt_le_incl.
  - intro Law.
    pose (rel := fun (_ : (nat * list nat)%type -> Prop) (_ : nat) (_ : list nat) => False).
    pose (keep := fun (_ : (nat * list nat)%type -> Prop) (_ : (nat * list nat)%type) => False).
    assert (P : complete_producers seed_cycle rel keep).
    { intros s e I xs. split.
      - intro R. right. destruct I as [<-|[<-|[]]].
        + exists (seed_edge 1 0). split; [now right; left|]. split; [reflexivity|exact R].
        + exists (seed_edge 0 1). split; [now left|]. split; [reflexivity|exact R].
      - intros [K|[d [J [_ R]]]]; [contradiction|].
        destruct I as [<-|[<-|[]]]; destruct J as [<-|[<-|[]]]; exact R. }
    assert (F : positive (original seed_cycle rel keep)).
    { intros p q _ a R. exact R. }
    assert (G : positive (redirected seed_cycle keep)).
    { intros p q U a [K|[e [I [J [xs [R E]]]]]]; [contradiction|].
      right. exists e. split; [exact I|]. split; [exact J|].
      exists xs. split; [now apply U|exact E]. }
    assert (S : lfp (original seed_cycle rel keep) (0, [])).
    { intros p H. apply H. right. exists (seed_edge 0 1). split; [now left|].
      split; [reflexivity|]. exists (rule [] []). split; [now left|].
      exists (fun _ => 0). split; constructor. }
    apply (proj1 (Law nat rel keep P F G (0, [])) S (fun _ => False)).
    intros a [K|[e [_ [_ [xs [R _]]]]]]; contradiction.
Qed.

Example repeated_columns : check [2;0;2]
    [rule [(0,[Some 4;None;Some 4]);(1,[Some 4;Some 1;Some 5])] [4;1;5]]
    [rule [(0,[Some 3;None;Some 3]);(1,[Some 3;Some 7;Some 2])] [2;3;2]] = true.
Proof. reflexivity. Qed.
Example lost_join : check [0] [rule [(0,[Some 1;Some 1])] [1]]
    [rule [(0,[Some 1;Some 2])] [1]] = false.
Proof. reflexivity. Qed.

(* The first candidate for the leading edge matches locally, but only
   the second extends to the shared middle variable of the path. *)
Example permuted_self_join : check [0]
    [rule [(0,[Some 1;Some 2]); (0,[Some 2;Some 3])] [1]]
    [rule [(0,[Some 5;Some 6]); (0,[Some 4;Some 5])] [4]] = true.
Proof. reflexivity. Qed.

(* In the forward direction both 5 and 6 must map to 2, and all three
   reads must map to the single read. The reverse direction also holds. *)
Example nonbijective_pair : check [0]
    [rule [(0,[Some 1;Some 2])] [1]]
    [rule [(0,[Some 4;Some 5]); (0,[Some 4;Some 6]); (0,[Some 4;Some 5])] [4]] = true.
Proof. reflexivity. Qed.

Example strict_containment :
  let p := rule [(0,[Some 1]); (1,[Some 1])] [1] in
  let q := rule [(0,[Some 4])] [4] in
  aligns p q = true /\ aligns q p = false /\ check [0] [p] [q] = false.
Proof. repeat split; reflexivity. Qed.

Example incompatible_reads :
  let p := rule [(0,[Some 1;None]); (1,[Some 2])] [1] in
  aligns p (rule [(0,[Some 4;None]); (1,[Some 4])] [4]) = false /\
  aligns p (rule [(0,[Some 4;Some 5])] [4]) = false /\
  aligns p (rule [(0,[Some 4])] [4]) = false /\
  aligns p (rule [(0,[Some 4;None])] [5;4]) = false.
Proof. repeat split; reflexivity. Qed.

Print Assumptions bind_spec.
Print Assumptions bind_args_spec.
Print Assumptions bind_atom_spec.
Print Assumptions match_body_spec.
Print Assumptions aligns_spec.
Print Assumptions rename_answer.
Print Assumptions covered_sound.
Print Assumptions select_rows.
Print Assumptions check_sound.
Print Assumptions checked_fold.
Print Assumptions matching_exact.
Print Assumptions covered_project.
Print Assumptions surviving_prefix.
Print Assumptions check_aliases.
Print Assumptions checked_family.
Print Assumptions forest_fixed.
Print Assumptions checked_forest.
Print Assumptions checked_program.
Print Assumptions missing_producer.
Print Assumptions cyclic_failure.
Print Assumptions repeated_columns.
Print Assumptions lost_join.
Print Assumptions permuted_self_join.
Print Assumptions nonbijective_pair.
Print Assumptions strict_containment.
Print Assumptions incompatible_reads.
