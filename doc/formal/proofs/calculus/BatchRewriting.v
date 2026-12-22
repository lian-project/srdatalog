From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require ViewExtension Determinacy.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Batch insertions. No disjointness premise: a tuple may already be
   present. A snapshot consists of two independent databases. The old
   relations and the incoming relations have disjoint symbol spaces. *)
Fixpoint old_id (i : nat) := match i with 0 => 0 | S j => S (S (old_id j)) end.
Definition new_id i := S (old_id i).
Definition pull {D} (f : nat -> nat) (r : db D) : db D := fun i => r (f i).
Definition join_db {D} (r d : db D) : db D := fun i xs => r i xs \/ d i xs.
Fixpoint pack {D} (r d : db D) (n : nat) : list D -> Prop :=
  match n with
  | 0 => r 0 | 1 => d 0
  | S (S k) => pack (pull S r) (pull S d) k
  end.
Lemma pack_old {D} (r d : db D) i : pack r d (old_id i) = r i.
Proof. revert r d. induction i as [|i IH]; intros r d; [reflexivity|apply IH]. Qed.
Lemma pack_new {D} (r d : db D) i : pack r d (new_id i) = d i.
Proof. revert r d. induction i as [|i IH]; intros r d; [reflexivity|apply IH]. Qed.

Definition tag (f : nat -> nat) (a : read) : read := (f (fst a), snd a).
Definition lift f p := rule (map (tag f) (body p)) (head p).
Definition inputs hs ds := map (lift old_id) hs ++ map (lift new_id) ds.

(* At the boundary a program reads only these two catalogues, never the
   base state. The incoming catalogue may consist of identity views, or
   itself project/filter the input. The offset is the number of old views. *)
Definition supply {D} hs ds (r d : db D) : db D := fun i =>
  if i <? length hs then catalogue hs r i else catalogue ds d (i - length hs).

Lemma lift_answer {D} (r : db D) f p xs :
    answer r (lift f p) xs <-> answer (pull f r) p xs.
Proof.
  unfold answer. cbn [lift head body]. setoid_rewrite Forall_map. reflexivity.
Qed.

Lemma entry {D} (r : db D) hs i xs : catalogue hs r i xs <->
    exists p, nth_error hs i = Some p /\ answer r p xs.
Proof.
  unfold catalogue, ViewExtension.views, ViewExtension.template. cbn [fst snd].
  destruct (nth_error hs i) as [p|] eqn:E.
  - rewrite (nth_error_nth _ _ (rule [] []) E).
    assert (I : i < length hs) by (apply nth_error_Some; congruence).
    split; [intros [_ A]; now exists p|intros [q [K A]]; injection K as <-; now split].
  - apply nth_error_None in E. split; [intros [I _]; lia|intros [p [K _]]; discriminate].
Qed.

Lemma lifted_entry {D} (r : db D) f hs i xs :
    catalogue (map (lift f) hs) r i xs <-> catalogue hs (pull f r) i xs.
Proof.
  rewrite !entry, nth_error_map. destruct (nth_error hs i) as [p|]; cbn [option_map].
  - split; intros [q [E A]]; injection E as <-.
    + exists p. split; [reflexivity|now apply lift_answer].
    + exists (lift f p). split; [reflexivity|now apply lift_answer].
  - split; intros [p [E _]]; discriminate.
Qed.

Lemma inputs_spec {D} (r : db D) hs ds i xs : catalogue (inputs hs ds) r i xs <->
    supply hs ds (pull old_id r) (pull new_id r) i xs.
Proof.
  unfold inputs, supply. destruct (i <? length hs) eqn:E.
  - apply Nat.ltb_lt in E. rewrite <- lifted_entry, !entry.
    rewrite nth_error_app1 by (rewrite length_map; exact E). reflexivity.
  - apply Nat.ltb_ge in E. rewrite <- lifted_entry, !entry.
    rewrite nth_error_app2 by (rewrite length_map; exact E). now rewrite length_map.
Qed.

Lemma answer_ext {D} (r s : db D) (E : forall i xs, r i xs <-> s i xs) p xs :
    answer r p xs <-> answer s p xs.
Proof.
  split; intro H; rewrite <- (map_id xs).
  - eapply transport; [|exact H]. intros i ys Y. rewrite map_id. now apply E.
  - eapply transport; [|exact H]. intros i ys Y. rewrite map_id. now apply E.
Qed.

Lemma rows_ext {D} (r s : db D) (E : forall i xs, r i xs <-> s i xs) ps xs :
    rows r ps xs <-> rows s ps xs.
Proof.
  unfold rows. now setoid_rewrite (answer_ext r s E).
Qed.

(* Distribute the union independently at every occurrence. These arms
   are a specification of the next answer, not an execution schedule. *)
Fixpoint choices (bs : list read) : list (list read) :=
  match bs with
  | [] => [[]]
  | a :: rest => let tail := choices rest in
    map (cons (tag old_id a)) tail ++ map (cons (tag new_id a)) tail
  end.
Definition target p := map (fun bs => rule bs (head p)) (choices (body p)).

Lemma choice_cons a bs c : In c (choices (a :: bs)) <->
    exists t, In t (choices bs) /\ (c = tag old_id a :: t \/ c = tag new_id a :: t).
Proof.
  cbn [choices]. rewrite in_app_iff, !in_map_iff. firstorder congruence.
Qed.

Lemma choices_exact {D} (r : db D) rho bs :
    (exists c, In c (choices bs) /\ Forall (hit r rho) c) <->
    Forall (hit (join_db (pull old_id r) (pull new_id r)) rho) bs.
Proof.
  induction bs as [|a bs IH].
  - split; [intros; constructor|intro; exists []; split; [now left|constructor]].
  - rewrite Forall_cons_iff, <- IH.
    assert (E : hit (join_db (pull old_id r) (pull new_id r)) rho a <->
                hit r rho (tag old_id a) \/ hit r rho (tag new_id a)).
    { unfold hit, join_db, pull, tag. cbn [fst snd]. firstorder. }
    rewrite E. split.
    + intros [c [I H]]. apply choice_cons in I as [t [T [-> | ->]]];
        rewrite Forall_cons_iff in H; destruct H as [X Y]; split; [auto|now exists t|auto|now exists t].
    + intros [[X|X] [t [T Y]]]; [exists (tag old_id a :: t)|exists (tag new_id a :: t)];
        split; try now constructor; auto.
      all: apply choice_cons; exists t; auto.
Qed.

Theorem target_exact {D} (r : db D) p xs : rows r (target p) xs <->
    answer (join_db (pull old_id r) (pull new_id r)) p xs.
Proof.
  split.
  - intros [q [I [rho [B E]]]]. apply in_map_iff in I as [c [<- C]].
    exists rho. split; [apply choices_exact; now exists c|exact E].
  - intros [rho [B E]]. apply choices_exact in B as [c [C H]].
    exists (rule c (head p)). split; [apply in_map_iff; now exists c|now exists rho].
Qed.

Lemma target_named p : named p -> Forall named (target p).
Proof.
  intros N. unfold target. rewrite Forall_map, Forall_forall. unfold named in *. cbn [body].
  revert N. induction (body p) as [|a bs IH]; intros N c C b B.
  - destruct C as [<-|[]]. contradiction.
  - apply choice_cons in C as [t [T [-> | ->]]]; destruct B as [<-|B];
      try (eapply IH; [intros u U; apply N; now right|exact T|exact B]).
    all: destruct (N a (or_introl eq_refl)) as [i [xs ->]]; unfold tag, atom; cbn; eauto.
Qed.

Definition well_formed p := named p /\ safe p.
Lemma lift_valid f p : well_formed p -> well_formed (lift f p).
Proof.
  intros [N S0]. split.
  - intros a I. apply in_map_iff in I as [b [<- B]]. destruct (N b B) as [i [xs ->]].
    exists (f i), xs. reflexivity.
  - intros x X. apply occurrence. destruct (proj1 (occurrence p x) (S0 x X)) as [a [I A]].
    exists (tag f a). split; [now apply in_map|exact A].
Qed.
Lemma inputs_valid hs ds : Forall well_formed hs -> Forall well_formed ds -> valid (inputs hs ds).
Proof.
  intros H J i I. assert (K : Forall well_formed (inputs hs ds)).
  { unfold inputs. rewrite Forall_app, !Forall_map. split.
    - eapply Forall_impl; [|exact H]. apply lift_valid.
    - eapply Forall_impl; [|exact J]. apply lift_valid. }
  rewrite Forall_forall in K. apply K. apply nth_In. exact I.
Qed.

Definition maintains hs ds p qs := forall (D : Type) (r d : db D) xs,
    rows (supply hs ds r d) qs xs <-> answer (join_db r d) p xs.

Theorem reduction hs ds p qs : maintains hs ds p qs <->
    exact_rewriting (inputs hs ds) (target p) qs.
Proof.
  split.
  - intros H D r xs. rewrite target_exact, (rows_ext _ _ (inputs_spec r hs ds)). apply H.
  - intros H D r d xs. specialize (H D (pack r d) xs).
    rewrite target_exact, (rows_ext _ _ (inputs_spec _ hs ds)) in H.
    assert (E : forall i ys, supply hs ds (pull old_id (pack r d)) (pull new_id (pack r d)) i ys <->
        supply hs ds r d i ys).
    { intros i ys. unfold supply. destruct (i <? length hs); rewrite !entry.
      - assert (O : forall j zs, pull old_id (pack r d) j zs <-> r j zs)
          by (intros; unfold pull; now rewrite pack_old).
        now setoid_rewrite (answer_ext _ _ O).
      - assert (N : forall j zs, pull new_id (pack r d) j zs <-> d j zs)
          by (intros; unfold pull; now rewrite pack_new).
        now setoid_rewrite (answer_ext _ _ N). }
    rewrite (rows_ext _ _ E) in H. rewrite H. apply answer_ext.
    intros i ys. unfold join_db, pull. now rewrite pack_old, pack_new.
Qed.

Definition possible hs ds p := check (inputs hs ds) (target p).
Definition update hs ds p := map (candidate (inputs hs ds)) (target p).

Theorem synthesize hs ds p : Forall well_formed hs -> Forall well_formed ds -> named p ->
    (possible hs ds p = true <-> maintains hs ds p (update hs ds p)) /\
    (possible hs ds p = true <-> exists qs, maintains hs ds p qs).
Proof.
  intros H D N. pose proof (inputs_valid hs ds H D) as V. apply target_named in N.
  split; unfold possible, update; [rewrite reduction; now apply check_exact|].
  setoid_rewrite reduction. now apply complete.
Qed.

Definition self_maintaining hs ds := forallb (possible hs ds) hs.
Theorem joint hs ds : Forall well_formed hs -> Forall well_formed ds ->
    (self_maintaining hs ds = true <->
     Forall2 (maintains hs ds) hs (map (update hs ds) hs)) /\
    (self_maintaining hs ds = true <-> exists programs, Forall2 (maintains hs ds) hs programs).
Proof.
  intros H D. assert (K : forall ps, Forall well_formed ps ->
    (forallb (possible hs ds) ps = true -> Forall2 (maintains hs ds) ps (map (update hs ds) ps)) /\
    (forall qs, Forall2 (maintains hs ds) ps qs -> forallb (possible hs ds) ps = true)).
  { intros ps W. induction W as [|p ps [N _] W [A B]].
    - split; [intro; constructor|reflexivity].
    - cbn [forallb map]. destruct (synthesize hs ds p H D N) as [X Y]. split.
      + rewrite andb_true_iff. intros [U V]. constructor; [now apply X|now apply A].
      + intros qs L. inversion L; subst. apply andb_true_iff. split; [apply Y; eauto|eauto]. }
  destruct (K hs H) as [A B]. split; split; [exact A|apply B|intro E; eexists; now apply A|].
  intros [qs Q]. now apply (B qs).
Qed.

(* One relational transition. Every output query reads the same table.
   The new table is observed extensionally, not by equality of functions. *)
Definition agrees {D} (r s : db D) := forall i xs, r i xs <-> s i xs.
Definition execute_views {D} hs ds (stored incoming : db D) : db D :=
  let sources := fun i => if i <? length hs then stored i else incoming (i - length hs) in
  fun i xs => exists p, nth_error hs i = Some p /\ rows sources (update hs ds p) xs.
Definition execute {D} hs ds (stored d : db D) : db D :=
  execute_views hs ds stored (catalogue ds d).

Theorem transition {D} hs ds (H : Forall well_formed hs) (J : Forall well_formed ds)
    (M : self_maintaining hs ds = true) :
    Determinacy.fgh (@join_db D) (fun _ => True) (catalogue hs) agrees (execute hs ds).
Proof.
  intros d r s _ E i xs. rewrite entry. unfold execute, execute_views.
  unfold self_maintaining in M. rewrite forallb_forall in M. rewrite Forall_forall in H.
  assert (L : forall p, nth_error hs i = Some p ->
      answer (join_db r d) p xs <->
      rows (fun k => if k <? length hs then s k else catalogue ds d (k - length hs))
        (update hs ds p) xs).
  { intros p K. pose proof (nth_error_In hs i K) as I.
    pose proof (proj1 (proj1 (synthesize hs ds p (proj2 (Forall_forall _ _) H) J
      (proj1 (H p I)))) (M p I)) as U.
    rewrite <- (U D r d xs). apply rows_ext. intros k ys. unfold supply.
    destruct (k <? length hs); [apply E|reflexivity]. }
  split; intros [p [K A]]; exists p; split; [exact K|now apply (L p K)|exact K|now apply (L p K)].
Qed.

Theorem replay {D} hs ds (H : Forall well_formed hs) (J : Forall well_formed ds)
    (M : self_maintaining hs ds = true) batches (r s : db D) :
    agrees (catalogue hs r) s ->
    agrees (catalogue hs (fold_left join_db batches r)) (fold_left (execute hs ds) batches s).
Proof.
  exact (Determinacy.fgh_run (@join_db D) (fun _ => True) (fun _ _ K => K)
    (catalogue hs) agrees (execute hs ds) (transition hs ds H J M) batches r s I).
Qed.

Module Examples.
  Definition edge x y := atom 0 [x;y].
  Definition raw := rule [edge 0 1] [0;1].
  Definition path := rule [edge 0 1;edge 1 2] [0;2].
  Definition left := rule [edge 0 1] [0].
  Definition right := rule [edge 0 1] [1].
  Example batches :
    self_maintaining [path] [raw] = false /\
    self_maintaining [raw;path] [raw] = true /\
    self_maintaining [left;right;path] [raw] = false /\
    self_maintaining [left] [left] = true /\
    self_maintaining [raw] [left;right] = false /\
    self_maintaining [rule [] []] [] = true /\
    possible [raw] [raw] (rule [edge 0 0] [0;0]) = true.
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions inputs_spec.
Print Assumptions target_exact.
Print Assumptions reduction.
Print Assumptions synthesize.
Print Assumptions joint.
Print Assumptions transition.
Print Assumptions replay.
Print Assumptions Examples.batches.
