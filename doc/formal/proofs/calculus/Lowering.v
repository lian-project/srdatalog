(* Full introducing reads for one variable order. A pinned prefix contributes
   its variables to initial, not its reads to the trace. Draining ready checks
   and testing physical connectivity are separate from this relation. *)
From Stdlib Require Import List PeanoNat Bool Sorting.Permutation.
Import ListNotations.
Unset Implicit Arguments.

(* Occurrence identity is a source position, even for equal variable lists.
   No rule can skip an unsupplied variable, even if it has no holder. *)
Inductive lowers (q : list (list nat)) : list nat -> list nat -> list nat -> Prop :=
  | done initial : lowers q initial [] []
  | skip initial x xs trace : In x initial -> lowers q initial xs trace ->
      lowers q initial (x :: xs) trace
  | read initial x xs i vs trace : ~ In x initial -> nth_error q i = Some vs ->
      In x vs -> lowers q (vs ++ initial) xs trace ->
      lowers q initial (x :: xs) (i :: trace).

(* Number the body once, so branching doesn't repeatedly index into q. *)
Fixpoint numbered (start : nat) (q : list (list nat)) := match q with
  | [] => []
  | vs :: rest => (start, vs) :: numbered (S start) rest end.
Fixpoint descend (body : list (nat * list nat)) (initial variables : list nat)
    : list (list nat) := match variables with
  | [] => [[]]
  | x :: xs => if in_dec Nat.eq_dec x initial then descend body initial xs
      else flat_map (fun '(i,vs) => if in_dec Nat.eq_dec x vs
        then map (cons i) (descend body (vs ++ initial) xs) else []) body end.
Definition lower (q : list (list nat)) (initial variables : list nat) : list (list nat) :=
  descend (numbered 0 q) initial variables.

Lemma numbered_spec q start i vs : In (i,vs) (numbered start q) <->
    exists j, i = start + j /\ nth_error q j = Some vs.
Proof.
  revert start. induction q as [|w q IH]; intros start; cbn [numbered In].
  - split; [contradiction|intros [[|j] [_ E]]; discriminate].
  - rewrite IH. split.
    + intros [E|[j [E H]]].
      * inversion E; subst. exists 0. rewrite Nat.add_0_r. now split.
      * exists (S j). rewrite Nat.add_succ_r. now split.
    + intros [[|j] [E H]].
      * rewrite Nat.add_0_r in E. cbn in H. left. congruence.
      * rewrite Nat.add_succ_r in E. right. exists j. now split.
Qed.
Lemma position q i vs : In (i,vs) (numbered 0 q) <-> nth_error q i = Some vs.
Proof.
  rewrite numbered_spec. split; [intros [j [-> H]]; exact H|intro H; now exists i].
Qed.

Theorem lower_sound q initial variables trace :
    In trace (lower q initial variables) -> lowers q initial variables trace.
Proof.
  unfold lower. revert initial trace. induction variables as [|x xs IH]; intros initial trace;
    cbn [descend].
  - intros [<-|[]]. constructor.
  - destruct (in_dec Nat.eq_dec x initial) as [X|X].
    + intro H. apply skip; [exact X|now apply IH].
    + intro H. apply in_flat_map in H as [[i vs] [I H]]. apply position in I.
      cbn in H. destruct (in_dec Nat.eq_dec x vs) as [V|V]; [|contradiction].
      apply in_map_iff in H as [rest [<- H]].
      eapply read; [exact X|exact I|exact V|now apply IH].
Qed.
Theorem lower_complete q initial variables trace :
    lowers q initial variables trace -> In trace (lower q initial variables).
Proof.
  unfold lower. induction 1 as [initial|initial x xs trace X T IH|initial x xs i vs trace X I V T IH];
    cbn [descend].
  - now left.
  - destruct (in_dec Nat.eq_dec x initial); [exact IH|contradiction].
  - destruct (in_dec Nat.eq_dec x initial); [contradiction|].
    apply in_flat_map. exists (i,vs). split; [now apply position|].
    cbn. destruct (in_dec Nat.eq_dec x vs); [now apply in_map|contradiction].
Qed.
Theorem lower_exact q initial variables trace :
    In trace (lower q initial variables) <-> lowers q initial variables trace.
Proof. split; [apply lower_sound|apply lower_complete]. Qed.

(* Check both inclusions, ignoring visit order and multiplicity. *)
Definition subset (xs ys : list (list nat)) :=
  forallb (fun t => if in_dec (list_eq_dec Nat.eq_dec) t ys then true else false) xs.
Definition agrees (q : list (list nat)) (initial variables : list nat)
    (expected : list (list nat)) : bool :=
  let actual := lower q initial variables in subset actual expected && subset expected actual.
Lemma subset_spec xs ys : subset xs ys = true <-> incl xs ys.
Proof.
  unfold subset, incl. rewrite forallb_forall. split; intros H t I; specialize (H t I);
    destruct (in_dec (list_eq_dec Nat.eq_dec) t ys); auto; discriminate.
Qed.
Theorem agrees_spec q initial variables expected : agrees q initial variables expected = true <->
    forall t, In t expected <-> In t (lower q initial variables).
Proof. unfold agrees. rewrite andb_true_iff, !subset_spec. unfold incl. firstorder. Qed.
Theorem agrees_correct q initial variables expected : agrees q initial variables expected = true <->
    forall t, In t expected <-> lowers q initial variables t.
Proof. rewrite agrees_spec. split; intros H t; specialize (H t); now rewrite lower_exact in *. Qed.

(* Without prescribing an order, every read must introduce some fresh
   variable of the requested domain, and the trace must cover that domain.
   For the whole query one can take domain = nodup Nat.eq_dec (concat q). *)
Inductive introducing (q : list (list nat)) (domain : list nat) : list nat -> list nat -> Prop :=
  | covered initial : incl domain initial -> introducing q domain initial []
  | fresh initial i vs trace x : nth_error q i = Some vs -> In x vs -> In x domain ->
      ~ In x initial -> introducing q domain (vs ++ initial) trace ->
      introducing q domain initial (i :: trace).

(* The remaining order may still mention variables supplied incidentally. *)
Definition same_free (initial domain xs : list nat) :=
  forall x, ~ In x initial -> (In x domain <-> In x xs).
Lemma consume initial domain x xs next : same_free initial domain (x :: xs) ->
    incl initial next -> In x next -> same_free next domain xs.
Proof.
  intros H S X y N. specialize (H y (fun I => N (S y I))).
  split; [intro D; apply H in D as [<-|I]; [contradiction|exact I]|intro I; apply H; now right].
Qed.
Lemma rearrange initial domain xs ys : Permutation xs ys ->
    same_free initial domain xs -> same_free initial domain ys.
Proof.
  intros P H x N. rewrite (H x N). split; [exact (Permutation_in x P)|exact (Permutation_in x (Permutation_sym P))].
Qed.
Lemma forget_order q initial variables trace : lowers q initial variables trace ->
    forall domain, same_free initial domain variables -> introducing q domain initial trace.
Proof.
  induction 1 as [initial|initial x xs trace X T IH|initial x xs i vs trace X I V T IH]; intros domain F.
  - constructor. intros x D. destruct (in_dec Nat.eq_dec x initial) as [Y|N]; [exact Y|].
    apply (F x N) in D. contradiction.
  - apply IH. eapply consume; [exact F|apply incl_refl|exact X].
  - eapply fresh; [exact I|exact V|apply (F x X); now left|exact X|].
    apply IH. eapply consume; [exact F|apply incl_appr, incl_refl|now apply in_or_app; left].
Qed.
Lemma all_supplied q initial xs : incl xs initial -> lowers q initial xs [].
Proof.
  induction xs as [|x xs IH]; intro H; [constructor|].
  apply skip; [apply H; now left|apply IH; intros y I; apply H; now right].
Qed.
(* Put one witness of freshness first, then permute the remaining variables.
   At the end any leftover variables can be skipped in their original order. *)
Lemma choose_order q domain initial trace : introducing q domain initial trace ->
    forall xs, same_free initial domain xs ->
      exists variables, Permutation xs variables /\ lowers q initial variables trace.
Proof.
  induction 1 as [initial C|initial i vs trace x I V D N T IH]; intros xs F.
  - exists xs. split; [reflexivity|apply all_supplied]. intros x X.
    destruct (in_dec Nat.eq_dec x initial) as [Y|N]; [exact Y|now apply C, (F x N)].
  - destruct (in_split x xs (proj1 (F x N) D)) as [l [r ->]].
    pose proof (Permutation_sym (Permutation_middle l r x)) as P.
    assert (R : same_free (vs ++ initial) domain (l ++ r)).
    { eapply consume; [exact (rearrange _ _ _ _ P F)|apply incl_appr, incl_refl|now apply in_or_app; left]. }
    destruct (IH _ R) as [ys [Q H]]. exists (x :: ys). split.
    + eapply Permutation_trans; [exact P|now apply perm_skip].
    + eapply read; eassumption.
Qed.
Theorem reverse_coverage q domain initial trace : introducing q domain initial trace <->
    exists variables, Permutation domain variables /\ In trace (lower q initial variables).
Proof.
  split.
  - intro H. destruct (choose_order _ _ _ _ H domain (fun _ _ => iff_refl _)) as [xs [P L]].
    exists xs. split; [exact P|now apply lower_complete].
  - intros [xs [P I]]. apply lower_sound in I. eapply forget_order; [exact I|].
    eapply rearrange; [exact P|intros x N; reflexivity].
Qed.

Lemma distinct q domain initial trace : introducing q domain initial trace ->
    NoDup trace /\ forall i vs, nth_error q i = Some vs -> incl vs initial -> ~ In i trace.
Proof.
  induction 1 as [initial C|initial i vs trace x I V D N T [U E]].
  - split; [constructor|intros j ws J W; simpl; tauto].
  - split.
    + constructor; [eapply E; [exact I|apply incl_appl, incl_refl]|exact U].
    + intros j ws J W [<-|A].
      * assert (ws = vs) by congruence. subst ws. exact (N (W x V)).
      * eapply E; [exact J|now apply incl_appr|exact A].
Qed.
Theorem lower_nodup q initial variables trace : In trace (lower q initial variables) -> NoDup trace.
Proof.
  intro I. apply lower_sound in I.
  pose proof (forget_order _ _ _ _ I variables (fun _ _ => iff_refl _)) as H.
  exact (proj1 (distinct _ _ _ _ H)).
Qed.
Theorem lower_coverage q initial variables trace : In trace (lower q initial variables) ->
    forall x, In x variables -> In x initial \/
      exists i vs, In i trace /\ nth_error q i = Some vs /\ In x vs.
Proof.
  intro I. apply lower_sound in I.
  pose proof (forget_order _ _ _ _ I variables (fun _ _ => iff_refl _)) as H. clear I.
  induction H as [initial C|initial i vs trace y I V D N T IH]; intros x X.
  - left. now apply C.
  - destruct (IH x X) as [B|[j [ws [J W]]]].
    + apply in_app_iff in B as [B|B]; [right; exists i, vs; split; [now left|now split]|now left].
    + right. exists j, ws. split; [now right|exact W].
Qed.

Module Examples.
  (* R(x), S(x): both first scans, not the subsequent mandatory check. *)
  Example both_roots : lower [[0];[0]] [] [0] = [[0];[1]].
  Proof. reflexivity. Qed.
  Example non_root_choice : lower [[0;1];[1;2];[1;2]] [] [0;1;2] = [[0;1];[0;2]].
  Proof. reflexivity. Qed.
  Example pinned_skip : lower [[0];[0;1;2]] [0] [0;1;2] = [[1]].
  Proof. reflexivity. Qed.
  Example missing_holder : lower [[0]] [] [0;1] = [].
  Proof. reflexivity. Qed.
End Examples.

Print Assumptions lower_sound.
Print Assumptions lower_complete.
Print Assumptions lower_exact.
Print Assumptions agrees_spec.
Print Assumptions agrees_correct.
Print Assumptions reverse_coverage.
Print Assumptions lower_nodup.
Print Assumptions lower_coverage.
Print Assumptions Examples.both_roots.
Print Assumptions Examples.non_root_choice.
Print Assumptions Examples.pinned_skip.
Print Assumptions Examples.missing_holder.
