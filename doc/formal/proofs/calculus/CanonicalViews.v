From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Substitution ViewExtension.
From Calculus Require Import ProjectionRules.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Relational analogue of PositiveRewriting.profile. A source clause is
   a finite database on its own variable names. Evaluate the catalogue
   on that database and read back every resulting tuple as a view atom.
   Each catalogue index denotes one CQ; base and view symbols are separate. *)
Definition db (D : Type) := nat -> list D -> Prop.
Definition catalogue {D} (hs : list clause) (r : db D) : db D :=
  fun i xs => ViewExtension.views r hs (i,xs).
Definition hom {D E} (r : db D) (s : db E) (f : D -> E) :=
  forall i xs, r i xs -> s i (map f xs).

Lemma transport {D E} (r : db D) (s : db E) f (H : hom r s f) q xs :
    answer r q xs -> answer s q (map f xs).
Proof.
  intros [rho [B <-]]. exists (fun x => f (rho x)). split; [|now rewrite map_map].
  rewrite Forall_forall in B |- *. intros a I. destruct (B a I) as [ys [F R]].
  exists (map f ys). split; [|now apply H].
  replace (map (option_map (fun x => f (rho x))) (snd a)) with
      (map (option_map f) (map (option_map rho) (snd a))).
  - clear R. unfold Substitution.fits in *. induction F as [|[x|] y os zs K T IH];
      constructor; cbn in *; auto; congruence.
  - rewrite map_map. apply map_ext. intros [x|]; reflexivity.
Qed.

Lemma catalogue_hom {D E} hs (r : db D) (s : db E) f :
    hom r s f -> hom (catalogue hs r) (catalogue hs s) f.
Proof. intros H i xs [I A]. split; [exact I|exact (transport r s f H _ _ A)]. Qed.

Definition atom i xs : read := (i, map (@Some nat) xs).
Definition named (p : clause) := forall a, In a (body p) -> exists i xs, a = atom i xs.
Definition safe (p : clause) := incl (head p) (ViewExtension.vars p).
Definition canonical (p : clause) : db nat := fun i xs => In (atom i xs) (body p).

Lemma hit_atom {D} (r : db D) rho i xs : hit r rho (atom i xs) <-> r i (map rho xs).
Proof.
  unfold hit, atom. cbn [fst snd]. rewrite map_map.
  assert (K : forall ys, Substitution.fits (map (fun x => Some (rho x)) xs) ys <->
      map rho xs = ys).
  { intro ys. unfold Substitution.fits. revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn.
    - split; constructor.
    - split; [intro F; inversion F|discriminate].
    - split; [intro F; inversion F|discriminate].
    - split.
      + intro F. inversion F; subst. f_equal. now apply IH.
      + intro E. injection E as X Y. constructor; [exact X|now apply IH]. }
  split; [intros [ys [F R]]; apply K in F; now subst|].
  intro R. exists (map rho xs). split; [apply K; reflexivity|exact R].
Qed.

Lemma canonical_body {D} (r : db D) p rho : named p ->
    (Forall (hit r rho) (body p) <-> hom (canonical p) r rho).
Proof.
  intro N. rewrite Forall_forall. split.
  - intros H i xs I. apply hit_atom, H, I.
  - intros H a I. destruct (N a I) as [i [xs E]]. subst a. apply hit_atom, H. exact I.
Qed.

Lemma identity p : named p -> answer (canonical p) p (head p).
Proof.
  intro N. exists (fun x => x). split; [|apply map_id]. apply canonical_body; [exact N|].
  intros i xs I. now rewrite map_id.
Qed.

Lemma rename_atom f i xs : rename_read f (atom i xs) = atom i (map f xs).
Proof. unfold rename_read, atom. cbn [fst snd]. now rewrite !map_map. Qed.

Lemma matches p q xs : named q ->
    (aligns (rule (body p) xs) q = true <-> answer (canonical p) q xs).
Proof.
  intro N. rewrite aligns_spec. split.
  - intros [f [L E]]. exists f. split; [|exact E]. apply canonical_body; [exact N|].
    intros i ys I. unfold canonical. rewrite <- rename_atom. apply L, in_map, I.
  - intros [f [H E]]. apply (canonical_body _ _ _ N) in H. exists f. split; [|exact E].
    intros a I. apply in_map_iff in I as [b [<- J]]. destruct (N b J) as [i [ys ->]].
    rewrite rename_atom. apply H. exact J.
Qed.

(* For named clauses the existing homomorphism check is complete for
   semantic containment, not only for its syntactic matching problem. *)
Theorem containment ps qs : Forall named ps -> Forall named qs ->
    (covered ps qs = true <-> forall (D : Type) (r : db D) xs, rows r ps xs -> rows r qs xs).
Proof.
  intros P Q. split; [intros C D r; exact (covered_sound r ps qs C)|].
  intro C. rewrite Forall_forall in P,Q. apply coverage. intros p I.
  destruct (C nat (canonical p) (head p) (ex_intro _ p (conj I (identity p (P p I)))))
    as [q [J A]]. exists q. split; [exact J|].
  pose proof (proj2 (matches p q (head p) (Q q J)) A) as E. now destruct p.
Qed.

Lemma occurrence p x : In x (ViewExtension.vars p) <->
    exists a, In a (body p) /\ In (Some x) (snd a).
Proof.
  unfold ViewExtension.vars. rewrite in_flat_map. split.
  - intros [a [I J]]. apply in_flat_map in J as [[y|] [K L]]; [|contradiction].
    destruct L as [->|[]]. now exists a.
  - intros [a [I J]]. exists a. split; [exact I|]. apply in_flat_map.
    exists (Some x). split; [exact J|now left].
Qed.

Lemma active_domain p v xs : named v -> safe v -> answer (canonical p) v xs ->
    incl xs (ViewExtension.vars p).
Proof.
  intros N S [rho [H <-]] y Y. apply in_map_iff in Y as [x [<- X]].
  destruct (proj1 (occurrence v x) (S x X)) as [a [I J]].
  destruct (N a I) as [i [args E]]. subst a. apply (canonical_body _ _ _ N) in H.
  apply occurrence. exists (atom i (map rho args)). split; [now apply H|].
  unfold atom in *. cbn [snd] in *. apply in_map_iff in J as [z [Z T]].
  injection Z as ->. now apply in_map, in_map.
Qed.

Fixpoint tuples (domain : list nat) (n : nat) : list (list nat) :=
  match n with 0 => [[]] | S k => let rest := tuples domain k in
    flat_map (fun x => map (cons x) rest) domain end.
Lemma tuples_spec domain n xs : In xs (tuples domain n) <-> length xs = n /\ incl xs domain.
Proof.
  revert xs. induction n as [|n IH]; intros [|x xs]; cbn [tuples length].
  - split; [intros; split; [reflexivity|intros y []]|now left].
  - split; [intros [E|[]]; discriminate|intros [E _]; discriminate].
  - rewrite in_flat_map. split; [|intros [E _]; discriminate].
    intros [y [_ I]]. apply in_map_iff in I as [ys [E _]]. discriminate.
  - rewrite in_flat_map. split.
    + intros [y [I J]]. apply in_map_iff in J as [ys [E K]]. injection E as -> ->.
      apply IH in K as [L T]. split; [now f_equal|now apply incl_cons].
    + intros [L T]. exists x. split; [apply T; now left|]. apply in_map, IH.
      split; [now injection L|intros z Z; apply T; now right].
Qed.

Definition tuple := (nat * list nat)%type.
Definition calls (hs : list clause) p : list tuple :=
  let domain := nodup Nat.eq_dec (ViewExtension.vars p) in
  flat_map (fun i => let v := ViewExtension.template hs i in
    map (pair i) (filter (fun xs => aligns (rule (body p) xs) v)
      (tuples domain (length (head v))))) (seq 0 (length hs)).
Definition valid hs := forall i, i < length hs ->
    named (ViewExtension.template hs i) /\ safe (ViewExtension.template hs i).
Definition encode (t : tuple) := atom (fst t) (snd t).
Definition candidate hs p := rule (map encode (calls hs p)) (head p).

Theorem calls_spec hs p i xs : valid hs ->
    (In (i,xs) (calls hs p) <-> catalogue hs (canonical p) i xs).
Proof.
  intro V. unfold calls. rewrite in_flat_map. split.
  - intros [j [J T]]. apply in_map_iff in T as [ys [E K]]. injection E as -> ->.
    apply in_seq in J. assert (I : i < length hs) by lia. split; [exact I|].
    apply filter_In in K as [_ K]. exact (proj1 (matches p _ xs (proj1 (V i I))) K).
  - intros [I A]. change (i < length hs) in I. destruct (V i I) as [N S].
    exists i. split; [apply in_seq; lia|]. apply in_map, filter_In. split.
    + apply tuples_spec. split.
      * destruct A as [rho [_ E]]. cbn [snd fst] in E. subst xs. apply length_map.
      * intros x X. apply nodup_In. exact (active_domain p _ xs N S A x X).
    + exact (proj2 (matches p _ xs N) A).
Qed.

Lemma candidate_body {D} hs p (r : db D) rho : valid hs ->
    (Forall (hit r rho) (body (candidate hs p)) <-> hom (catalogue hs (canonical p)) r rho).
Proof.
  intro V. cbn [candidate body]. rewrite Forall_map, Forall_forall. split.
  - intros H i xs A. apply hit_atom. apply (H (i,xs)). now apply calls_spec.
  - intros H [i xs] I. apply hit_atom, H. now apply calls_spec.
Qed.

(* The least cover property ranges over arbitrary homomorphism-preserving
   queries on view instances. In particular it covers every UCQ, even if
   that rewriting uses anonymous positions. *)
Theorem cover {D} hs p (r : db D) xs : valid hs -> named p ->
    answer r p xs -> answer (catalogue hs r) (candidate hs p) xs.
Proof.
  intros V N [rho [B E]]. exists rho. split; [|exact E].
  apply candidate_body; [exact V|]. apply catalogue_hom. now apply canonical_body.
Qed.

Theorem least_cover hs p (g : forall D, db D -> list D -> Prop)
    (M : forall D E (r : db D) (s : db E) f, hom r s f -> forall xs, g D r xs -> g E s (map f xs))
    (C : forall D (r : db D) xs, answer r p xs -> g D (catalogue hs r) xs) :
    valid hs -> named p -> forall D (s : db D) xs,
    answer s (candidate hs p) xs -> g D s xs.
Proof.
  intros V N D s xs [rho [B <-]]. apply (candidate_body _ _ _ _ V) in B.
  exact (M _ _ _ _ _ B _ (C _ _ _ (identity p N))).
Qed.

Print Assumptions transport.
Print Assumptions containment.
Print Assumptions calls_spec.
Print Assumptions cover.
Print Assumptions least_cover.
