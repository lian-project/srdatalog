From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Catalogue.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A homomorphism on view instances must carry each answer to an
   answer. This is the relational counterpart of PositiveRewriting.ordered.
   Unlike a test on equal rows it permits a map to identify variables. *)
Definition determines hs ps := forall D E (r : db D) (s : db E) f,
  hom (catalogue hs r) (catalogue hs s) f ->
  forall xs, rows r ps xs -> rows s ps (map f xs).

Theorem rewriting_iff hs ps : valid hs -> Forall named ps ->
    (check hs ps = true <-> determines hs ps).
Proof.
  intros V N. rewrite (check_exact hs ps V N). split.
  - intros C D E r s f H xs A. apply C. apply C in A as [q [I B]].
    exists q. split; [exact I|exact (transport _ _ _ H _ _ B)].
  - intros M D r xs. rewrite Forall_forall in N. split.
    + intros [q [I [rho [B <-]]]]. apply in_map_iff in I as [p [<- I]].
      apply (candidate_body _ _ _ _ V) in B. apply (M _ _ _ _ _ B).
      exists p. split; [exact I|exact (identity p (N p I))].
    + intros [p [I A]]. exists (candidate hs p). split; [now apply in_map|now apply cover; auto].
Qed.

(* [provides large small] compares observations, not their positions.
   The small catalogue can be reconstructed, one UCQ per relation. *)
Definition provides large small := forall D E (r : db D) (s : db E) f,
  hom (catalogue large r) (catalogue large s) f ->
  hom (catalogue small r) (catalogue small s) f.

Lemma subcatalogue small large : incl small large -> provides large small.
Proof.
  intros L D E r s f H i xs X. apply entry in X as [p [K A]].
  destruct (In_nth_error _ _ (L p (nth_error_In _ _ K))) as [j J].
  assert (T : catalogue large r j xs) by (apply entry; now exists p).
  apply H in T. apply entry in T as [q [Q Y]]. rewrite J in Q. injection Q as <-.
  apply entry. now exists p.
Qed.

Lemma valid_list hs : Forall well_formed hs -> valid hs.
Proof.
  intros H i I. rewrite Forall_forall in H. apply H, nth_In, I.
Qed.
Lemma subset_valid hs ks : incl hs ks -> Forall well_formed ks -> Forall well_formed hs.
Proof. intros L K. rewrite Forall_forall in *. intros p I. now apply K, L. Qed.

Definition reconstructs large small := forallb (fun p => check large [p]) small.
Theorem provides_iff large small : valid large -> Forall well_formed small ->
    (reconstructs large small = true <-> provides large small).
Proof.
  intros V S0. rewrite Forall_forall in S0. unfold reconstructs. rewrite forallb_forall.
  assert (N : forall p, In p small -> Forall named [p]).
  { intros p I. constructor; [exact (proj1 (S0 p I))|constructor]. }
  split.
  - intros C D E r s f H i xs X. apply entry in X as [p [K A]].
    pose proof (nth_error_In _ _ K) as I. apply entry. exists p. split; [exact K|].
    destruct (proj1 (rewriting_iff _ _ V (N p I)) (C p I) D E r s f H xs
      (ex_intro _ p (conj (or_introl eq_refl) A))) as [q [[<-|[]] Y]]. exact Y.
  - intros P p I. apply (proj2 (rewriting_iff _ _ V (N p I))).
    intros D E r s f H xs [q [[<-|[]] A]]. destruct (In_nth_error _ _ I) as [i K].
    assert (X : catalogue small r i xs) by (apply entry; now exists p).
    apply (P _ _ _ _ _ H) in X. apply entry in X as [q [J Y]]. rewrite K in J.
    injection J as <-. exists p. split; [now left|exact Y].
Qed.

Theorem transfer hs ks ps : valid hs -> valid ks -> Forall named ps ->
    provides ks hs -> check hs ps = true -> check ks ps = true.
Proof.
  intros H K N P. rewrite (rewriting_iff hs ps H N), (rewriting_iff ks ps K N).
  intros M D E r s f F. exact (M _ _ _ _ _ (P _ _ _ _ _ F)).
Qed.

(* Enlarging or permuting the old catalogue shifts ALL incoming symbols.
   Split the two parts semantically before composing either substitution. *)
Lemma inputs_hom {D E} hs ds (r : db D) (s : db E) f :
    hom (catalogue (inputs hs ds) r) (catalogue (inputs hs ds) s) f <->
    hom (catalogue hs (pull old_id r)) (catalogue hs (pull old_id s)) f /\
    hom (catalogue ds (pull new_id r)) (catalogue ds (pull new_id s)) f.
Proof.
  unfold hom. setoid_rewrite inputs_spec. unfold supply. split.
  - intro H. split.
    + intros i xs X. specialize (H i xs). destruct (i <? length hs) eqn:I; [now apply H|].
      apply Nat.ltb_ge in I. destruct X as [K _]. exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ K I))).
    + intros i xs X. specialize (H (i + length hs) xs).
      rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_l _ _)), Nat.add_sub in H. now apply H.
  - intros [O N] i xs. destruct (i <? length hs); [apply O|apply N].
Qed.

Lemma inputs_provide hs ks ds es : provides ks hs -> provides es ds ->
    provides (inputs ks es) (inputs hs ds).
Proof.
  intros P Q D E r s f H. apply inputs_hom in H as [O N]. apply inputs_hom.
  split; [now apply P|now apply Q].
Qed.

Theorem update_transfer hs ks ds es p : Forall well_formed hs -> Forall well_formed ks ->
    Forall well_formed ds -> Forall well_formed es -> named p ->
    provides ks hs -> provides es ds -> possible hs ds p = true -> possible ks es p = true.
Proof.
  intros H K D E N P Q. exact (transfer _ _ _ (inputs_valid _ _ H D) (inputs_valid _ _ K E)
    (target_named _ N) (inputs_provide _ _ _ _ P Q)).
Qed.

Definition next_db {D} (r : db D) := join_db (pull old_id r) (pull new_id r).
Theorem joint_order hs ds : Forall well_formed hs -> Forall well_formed ds ->
    (self_maintaining hs ds = true <-> forall D E (r : db D) (s : db E) f,
      hom (catalogue (inputs hs ds) r) (catalogue (inputs hs ds) s) f ->
      hom (catalogue hs (next_db r)) (catalogue hs (next_db s)) f).
Proof.
  intros H J. pose proof (inputs_valid _ _ H J) as V. rewrite Forall_forall in H.
  unfold self_maintaining, possible. rewrite forallb_forall. split.
  - intros M D E r s f F i xs X. apply entry in X as [p [K A]].
    pose proof (nth_error_In _ _ K) as I. apply entry. exists p. split; [exact K|].
    apply (proj1 (target_exact s p _)). apply (proj1 (rewriting_iff _ _ V (target_named p (proj1 (H p I))))
      (M p I) D E r s f F). exact (proj2 (target_exact r p xs) A).
  - intros M p I. apply (proj2 (rewriting_iff _ _ V (target_named p (proj1 (H p I))))).
    intros D E r s f F xs A. apply target_exact in A. destruct (In_nth_error _ _ I) as [i K].
    assert (X : catalogue hs (next_db r) i xs) by (apply entry; now exists p).
    apply (M _ _ _ _ _ F) in X. apply entry in X as [q [Q Y]]. rewrite K in Q.
    injection Q as <-. now apply target_exact.
Qed.

(* Both directions on stored information are needed: one for the old
   snapshot and one for the new. Incoming information may just increase. *)
Theorem substitute hs ks ds es : Forall well_formed hs -> Forall well_formed ks ->
    Forall well_formed ds -> Forall well_formed es -> provides ks hs -> provides hs ks ->
    provides es ds -> self_maintaining hs ds = true -> self_maintaining ks es = true.
Proof.
  intros H K D E P Q R. rewrite (joint_order _ _ H D), (joint_order _ _ K E).
  intros M U W r s f F. apply Q, M. exact (inputs_provide _ _ _ _ P R _ _ _ _ _ F).
Qed.

Definition can ds hs p := possible hs ds p.
Definition select hs ds := Catalogue.greatest (can ds) hs.
Theorem greatest_spec hs ds : Forall well_formed hs -> Forall well_formed ds ->
    incl (select hs ds) hs /\ self_maintaining (select hs ds) ds = true /\
    forall u, incl u hs -> self_maintaining u ds = true -> incl u (select hs ds).
Proof.
  intros H D. assert (M : forall u s, incl u s -> incl s hs ->
      forall i, In i u -> can ds u i = true -> can ds s i = true).
  { intros u s L T i I. pose proof (subset_valid _ _ T H) as S0.
    pose proof (subset_valid _ _ L S0) as U.
    exact (update_transfer _ _ _ _ i U S0 D D (proj1 (proj1 (Forall_forall _ _) U i I))
      (subcatalogue _ _ L) (subcatalogue _ _ (incl_refl ds))). }
  destruct (Catalogue.greatest_spec _ hs M) as [L [C G]].
  split; [exact L|]. split; [apply forallb_forall; exact C|].
  intros u U A. exact (G u U (proj1 (forallb_forall (can ds u) u) A)).
Qed.

(* Feasibility is a statement about the existence of actual UCQ readers
   and updates, not about the success of two Boolean checkers. *)
Theorem feasible hs ds ps : Forall well_formed hs -> Forall well_formed ds -> Forall named ps ->
    (check (select hs ds) ps = true <-> exists u programs qs, incl u hs /\
      Forall2 (maintains u ds) u programs /\ exact_rewriting u ps qs).
Proof.
  intros H D N. destruct (greatest_spec hs ds H D) as [L [C G]].
  pose proof (subset_valid _ _ L H) as S0. split.
  - intro A. exists (select hs ds), (map (update (select hs ds) ds) (select hs ds)),
      (map (candidate (select hs ds)) ps). split; [exact L|]. split.
    + now apply (proj1 (proj1 (joint _ _ S0 D))).
    + now apply (proj1 (check_exact _ _ (valid_list _ S0) N)).
  - intros [u [programs [qs [I [M Q]]]]]. pose proof (subset_valid _ _ I H) as U.
    assert (B : self_maintaining u ds = true) by (apply (proj2 (proj2 (joint _ _ U D))); now exists programs).
    apply (transfer u _ _ (valid_list _ U) (valid_list _ S0) N (subcatalogue _ _ (G u I B))).
    apply (proj2 (complete _ _ (valid_list _ U) N)). now exists qs.
Qed.

Theorem selected_replay {D} hs ds ps (r s : db D) batches :
    Forall well_formed hs -> Forall well_formed ds -> Forall named ps ->
    let u := select hs ds in check u ps = true -> agrees (catalogue u r) s -> forall xs,
    rows (fold_left (execute u ds) batches s) (map (candidate u) ps) xs <->
    rows (fold_left join_db batches r) ps xs.
Proof.
  intros H J N u C A xs. destruct (greatest_spec _ _ H J) as [L [M _]].
  pose proof (subset_valid _ _ L H) as U.
  pose proof (replay u ds U J M batches r s A) as R.
  rewrite <- (rows_ext _ _ R). exact (proj1 (check_exact _ _ (valid_list _ U) N) C D _ xs).
Qed.

Module Examples.
  Definition a := atom 0 [0].
  Definition b := atom 1 [0].
  Definition c := atom 2 [0].
  Definition abc := rule [a;b;c] [0].
  Definition pairs := [rule [a;b] [0];rule [a;c] [0];rule [b;c] [0]].
  Definition incoming := [rule [c] [0];rule [a] [0];rule [b] [0]].
  (* Unlike one-fact updates, an incoming b and c can expose an old a
     even if no old pair was true. The triple fails in the first round. *)
  Example mixed_batch :
    Catalogue.prune (can incoming) (abc :: pairs) = [] /\
    select (abc :: pairs) incoming = [] /\
    check (select (abc :: pairs) incoming) [abc] = false /\
    select (abc :: pairs ++ incoming) incoming = abc :: pairs ++ incoming.
  Proof. vm_compute. repeat split. Qed.

  Import BatchRewriting.Examples.
  Definition flipped := rule [edge 8 3] [3;8].
  Definition marked := rule [b] [0].
  Definition marked_source := rule [edge 0 1;b] [0].
  (* The incoming projection suffices for marked_source but not for
     raw. Removing raw then loses the old sources needed by new marks. *)
  Example cascade :
    Catalogue.prune (can [marked;left]) [marked_source;raw;marked] = [marked_source;marked] /\
    select [marked_source;raw;marked] [marked;left] = [marked] /\
    check (select [marked_source;raw;marked] [marked;left]) [marked_source] = false /\
    select [marked_source;left;marked] [marked;left] = [marked_source;left;marked].
  Proof. vm_compute. repeat split. Qed.
  Example projection :
    select [path;right;left;right] [raw] = [right;left;right] /\
    check (select [path;right;left] [raw]) [path] = false /\
    check (select [left;flipped] [raw]) [path] = true /\
    select [path;raw] [left;right] = [] /\
    select [] [raw] = [].
  Proof. vm_compute. repeat split. Qed.

  Example redundancy :
    reconstructs [flipped] [raw;flipped;path] = true /\
    reconstructs [raw] [raw;flipped;path] = true /\
    reconstructs [path] [raw;flipped;path] = false /\
    self_maintaining [raw;flipped;path] [raw] = true /\
    self_maintaining [path] [raw] = false.
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions rewriting_iff.
Print Assumptions provides_iff.
Print Assumptions transfer.
Print Assumptions update_transfer.
Print Assumptions joint_order.
Print Assumptions substitute.
Print Assumptions greatest_spec.
Print Assumptions feasible.
Print Assumptions selected_replay.
Print Assumptions Examples.mixed_batch.
Print Assumptions Examples.cascade.
Print Assumptions Examples.projection.
Print Assumptions Examples.redundancy.
