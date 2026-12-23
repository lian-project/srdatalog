From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation.
From Calculus Require Import Determinacy ViewExtension MaterializationPlan.
From Calculus Require LiveCounts.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* First-binding ordinals. Suffix-local bindings have ordinals >= width.
   Repeated reads and permutations of the consumers leave the layout alone. *)
Definition columns (width : nat) (reads : list nat) :=
  filter (fun x => existsb (Nat.eqb x) reads) (seq 0 width).

Lemma member n reads x : In x (columns n reads) <-> x < n /\ In x reads.
Proof.
  unfold columns. rewrite filter_In, in_seq, existsb_exists. split.
  - intros [[_ L] [y [I E]]]. apply Nat.eqb_eq in E. now subst.
  - intros [L I]. split; [lia|]. exists x. now rewrite Nat.eqb_refl.
Qed.

Lemma unique n reads : NoDup (columns n reads).
Proof. apply NoDup_filter, seq_NoDup. Qed.

(* Each consumer gets its own ordered projection, including repetitions.
   The joint row determines these, and conversely. This is a statement
   about a SINGLE row, not a claim of minimality for a bag of rows. *)
Definition required_by n (reads : list nat) := filter (fun i => i <? n) reads.
Definition observed {D : Type} n sinks (w : nat -> D) :=
  map (fun reads => map w (required_by n reads)) sinks.

Lemma map_agree {D : Type} (f g : nat -> D) xs :
    map f xs = map g xs <-> forall x, In x xs -> f x = g x.
Proof.
  split; [|apply map_ext_in]. induction xs as [|x xs IH]; cbn; [tauto|].
  intros E y [<-|I]; injection E as A B; [exact A|now apply IH].
Qed.

Theorem row_exact {D : Type} n sinks (w v : nat -> D) :
    map w (columns n (concat sinks)) = map v (columns n (concat sinks)) <->
    observed n sinks w = observed n sinks v.
Proof.
  rewrite map_agree. unfold observed. split.
  - intros E. apply map_ext_in. intros reads I. apply map_agree. intros x X.
    apply filter_In in X as [X L]. apply E, member. split; [now apply Nat.ltb_lt|].
    apply in_concat. now exists reads.
  - induction sinks as [|reads sinks IH]; cbn; intros E x X.
    + apply member in X. cbn in X. tauto.
    + injection E as A B. apply member in X as [L X]. apply in_app_iff in X as [X|X].
      * apply (proj1 (map_agree w v _) A). apply filter_In. now rewrite Nat.ltb_lt.
      * apply (IH B x), member. auto.
Qed.

(* A missing bit is a separating row. Necessity quantifies over arbitrary
   Boolean valuations, not one particular input with dependencies. *)
Theorem least n sinks kept :
    determines (fun _ => True) (fun w : nat -> bool => map w kept) eq
      (observed n sinks) eq <-> incl (columns n (concat sinks)) kept.
Proof.
  split.
  - intros H x X. destruct (in_dec Nat.eq_dec x kept) as [I|N]; [exact I|].
    assert (E : map (Nat.eqb x) kept = map (fun _ => false) kept).
    { apply map_agree. intros y Y. apply Nat.eqb_neq. now intros ->. }
    pose proof (proj2 (row_exact n sinks _ _) (H _ _ I I E)) as F.
    pose proof (proj1 (map_agree _ _ _) F x X) as A. now rewrite Nat.eqb_refl in A.
  - intros C w v _ _ E. apply row_exact, map_agree. intros x X.
    exact (proj1 (map_agree w v kept) E x (C x X)).
Qed.

(* The trie indexes a common template by first-use numbering. Count the
   occurrences once there, then compare to each renamed caller's total. *)
Lemma renamed_count (xs : list nat) (f : nat -> nat) x :
    (forall y, In y xs -> f y = f x -> y = x) ->
    LiveCounts.uses (map f xs) (f x) = LiveCounts.uses xs x.
Proof.
  induction xs as [|y xs IH]; intro A; [reflexivity|].
  assert (E := IH (fun z I => A z (or_intror I))).
  cbn [map]. destruct (Nat.eq_dec y x) as [->|N].
  - now rewrite !LiveCounts.uses_here, E.
  - assert (B : f x <> f y) by (intro B; apply N, A; [now left|auto]).
    rewrite !LiveCounts.uses_other by congruence. exact E.
Qed.

Theorem caller_read xs actual rest whole x :
    alpha xs actual = true -> In x xs ->
    Permutation whole (map (arg actual) xs ++ rest) ->
    (LiveCounts.uses xs x < LiveCounts.uses whole (arg actual x) <->
      In (arg actual x) rest).
Proof.
  intros A X P. rewrite <- (LiveCounts.outside_count _ _ _ _ P).
  rewrite renamed_count; [reflexivity|]. intros y Y E.
  unfold alpha in A. rewrite forallb_forall in A.
  pose proof (A x X) as AX. specialize (A y Y).
  apply andb_true_iff in AX as [_ AX]. apply andb_true_iff in A as [_ A].
  rewrite E in A. destruct (inverse _ _ _) as [z|]; [|discriminate].
  apply Nat.eqb_eq in A. apply Nat.eqb_eq in AX. congruence.
Qed.

(* DL-Factor: compare with the independent Source checker, which numbers
   all variables (including repeated occurrences) in the original calls. *)
Theorem factor_columns hs cs i width :
    (forall x, In x (vars (template hs i)) -> x < width) ->
    let calls := filter (fun u => helper u =? i) (sites hs cs) in
    forall x, In x (columns width (flat_map (live hs) calls)) <-> In x (required hs cs i).
Proof.
  intros B calls x. unfold required. rewrite member, nodup_In. split; [tauto|].
  intro X. split; [|exact X]. apply in_flat_map in X as [u [U X]].
  apply filter_In in U as [_ E]. apply Nat.eqb_eq in E.
  apply live_spec in X as [X _]. now rewrite E in X; apply B.
Qed.

(* A checked range probe consumes its leading keys and binds fresh
   consecutive variables. Its immutable lookup returns zero or more
   assignments. Neither ordering nor uniqueness of matches is assumed. *)
Section Traversal.
  Context {D R : Type} (default : D) (lookup : R -> list D -> list (nat -> D)).
  Local Notation Row := (nat -> D).
  Local Notation Probe := (R * list nat * nat)%type.
  Definition uses (head : list nat) (tail : list Probe) :=
    head ++ flat_map (fun a => snd (fst a)) tail.
  Fixpoint run (head : list nat) (tail : list Probe) (n : nat) (w : Row) : list (list D) :=
    match tail with
    | [] => [map w head]
    | (r, keys, fresh) :: rest =>
        flat_map (fun row => run head rest (n + fresh)
          (fun i => if i <? n then w i else row (i - n))) (lookup r (map w keys))
    end.
  Fixpoint scoped (head : list nat) (tail : list Probe) (n : nat) : Prop :=
    match tail with
    | [] => forall i, In i head -> i < n
    | (_, keys, fresh) :: rest =>
        (forall i, In i keys -> i < n) /\ scoped head rest (n + fresh)
    end.

  Local Lemma same_outputs {A B : Type} (f g : A -> list B) xs :
      (forall x, f x = g x) -> flat_map f xs = flat_map g xs.
  Proof. intro E. induction xs; cbn; [reflexivity|now rewrite E, IHxs]. Qed.

  Theorem reads_suffice head tail n (w v : Row) : scoped head tail n ->
      (forall i, i < n -> In i (uses head tail) -> w i = v i) ->
      run head tail n w = run head tail n v.
  Proof.
    revert n w v. induction tail as [|[[r keys] fresh] tail IH]; intros n w v S A.
    - cbn. f_equal. apply map_ext_in. intros i I. apply A; [now apply S|].
      unfold uses. apply in_or_app. auto.
    - destruct S as [K S]. cbn [run]. assert (E : map w keys = map v keys).
      { apply map_ext_in. intros i I. apply A; [now apply K|].
        unfold uses. cbn. apply in_or_app. right. apply in_or_app. auto. }
      rewrite E. apply same_outputs. intros row. apply IH; [exact S|].
      intros i L I. destruct (i <? n) eqn:B; [|reflexivity].
      apply A; [now apply Nat.ltb_lt|]. unfold uses in *. cbn. rewrite !in_app_iff in *. tauto.
  Qed.

  Fixpoint unpack (cols : list nat) (values : list D) (i : nat) : D :=
    match cols, values with
    | x :: xs, y :: ys => if x =? i then y else unpack xs ys i
    | _, _ => default
    end.
  Lemma roundtrip cols (w : Row) i : In i cols -> unpack cols (map w cols) i = w i.
  Proof.
    induction cols as [|x xs IH]; cbn; [tauto|]. destruct (x =? i) eqn:E.
    - now apply Nat.eqb_eq in E; subst.
    - apply Nat.eqb_neq in E. tauto.
  Qed.

  Context {H : Type} (head : H -> list nat) (tail : H -> list Probe) (n : nat) (holes : list H).
  Definition layout := columns n (flat_map (fun h => uses (head h) (tail h)) holes).
  Definition branch h w := run (head h) (tail h) n w.
  Definition resume h row := branch h (unpack layout row).
  Definition pack (w : Row) := map w layout.

  Theorem cut h : In h holes -> scoped (head h) (tail h) n ->
      implements (fun _ => True) pack eq (branch h) eq (resume h).
  Proof.
    intros Hh S w row _ <-. apply reads_suffice; [exact S|]. intros i L I.
    symmetry. apply roundtrip, member. split; [exact L|]. apply in_flat_map. now exists h.
  Qed.

  (* Discharge the cut premise of MaterializationPlan.shared, with
     sink-tagged results so no two consumers can cancel one another. *)
  Definition tagged (h : H) (rows : list (list D)) := map (fun row => (h,row)) rows.
  Theorem shared_bag (prefix : list Row) buffer :
      (forall h, In h holes -> scoped (head h) (tail h) n) ->
      Permutation buffer (map pack prefix) ->
      Permutation (flat_map (fun h => flat_map (fun row => tagged h (resume h row)) buffer) holes)
        (flat_map (fun h => flat_map (fun w => tagged h (branch h w)) prefix) holes).
  Proof.
    intros S P. eapply (MaterializationPlan.shared _ holes prefix pack
      (fun h row => tagged h (resume h row))); [|exact P].
    intros h Hh.
    assert (E : forall w, tagged h (resume h (pack w)) = tagged h (branch h w)).
    { intro w. f_equal. symmetry. exact (cut h Hh (S h Hh) w (pack w) I eq_refl). }
    now rewrite (same_outputs _ _ prefix E).
  Qed.
End Traversal.

Print Assumptions row_exact.
Print Assumptions least.
Print Assumptions caller_read.
Print Assumptions factor_columns.
Print Assumptions reads_suffice.
Print Assumptions cut.
Print Assumptions shared_bag.
