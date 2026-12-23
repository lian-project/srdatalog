From Stdlib Require Import List Bool PeanoNat.
From Calculus Require FiniteClosure Unfolding.
From Calculus Require Import ProjectionFold ViewExtension Stratified.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* One round of all rules: calls left alone read p, calls to be replaced
   read q. The source reads one state at both. After substitution a replaced
   call reads all definitions of its relation instead, i.e. a source round.
   Which calls are replaced is arbitrary: those between the relations of a
   component, those of a relation to itself, or those to a lower relation. *)
Section Anywhere.
  Context {A : Type} (B : (A -> Prop) -> (A -> Prop) -> A -> Prop).
  Hypothesis monotone : forall p q u v,
    below p q -> below u v -> below (B p u) (B q v).
  Definition source p := B p p.
  Definition unfolded p := B p (source p).

  Lemma source_positive : positive source.
  Proof. intros p q U. now apply monotone. Qed.

  Lemma unfolded_positive : positive unfolded.
  Proof. intros p q U. now apply monotone, source_positive. Qed.

  (* A state closed under the result need not be closed under the source.
     Inside it take the largest state each of whose facts has a source rule.
     That one is closed: no induction on rounds and no finite domain. *)
  Definition supported (m : A -> Prop) a := exists s, s a /\ below s m /\ below s (source s).

  Lemma supported_inside m : below (supported m) m.
  Proof. intros a [s [I [L _]]]. exact (L a I). Qed.

  Lemma supported_sound m : below (supported m) (source (supported m)).
  Proof.
    intros a [s [I [L P]]]. apply (source_positive s); [|exact (P a I)].
    intros b J. now exists s.
  Qed.

  Lemma supported_closed m : below (unfolded m) m -> below (source (supported m)) (supported m).
  Proof.
    intros C a I. exists (source (supported m)). split; [exact I|]. split.
    - intros b J. apply C. apply (unfolded_positive _ _ (supported_inside m)).
      exact (monotone _ _ _ _ (fun _ K => K) (supported_sound m) b J).
    - apply source_positive, supported_sound.
  Qed.

  Theorem unfold_anywhere a : lfp source a <-> lfp unfolded a.
  Proof.
    split; intros H m C.
    - apply (supported_inside m), H, supported_closed, C.
    - apply H. intros b I. apply C. exact (monotone m m _ m (fun _ J => J) C b I).
  Qed.

  (* If every changing call is replaced, a round of the result is two of the
     source. This is the gain; the theorem above does not depend on it. *)
  Fixpoint rounds (F : (A -> Prop) -> A -> Prop) n : A -> Prop :=
    match n with 0 => fun _ => False | S k => F (rounds F k) end.
  Theorem half_the_rounds : (forall p q r a, B p r a <-> B q r a) ->
      forall n a, rounds unfolded n a <-> rounds source (2 * n) a.
  Proof.
    intros N n. induction n as [|n IH]; [reflexivity|]. intro a.
    replace (2 * S n) with (S (S (2 * n))) by (simpl; now rewrite <- !plus_n_Sm).
    change (B (rounds unfolded n) (source (rounds unfolded n)) a <->
            B (source (rounds source (2 * n))) (source (rounds source (2 * n))) a).
    rewrite (N _ (source (rounds source (2 * n)))).
    assert (E : forall b, source (rounds unfolded n) b <-> source (rounds source (2 * n)) b).
    { intro b. split; apply source_positive; intros c; apply IH. }
    split; apply monotone; try (intros b I; exact I); intros b; apply E.
  Qed.
End Anywhere.

(* Negative literals read the fixed interpretation g, also those inside a
   substituted definition. The old ranks remain valid: a new dependency
   only shortcuts a path through the replaced call. *)
Section Strata.
  Context {A : Type} (rank : A -> nat).
  Variable B : (A -> Prop) -> (A -> Prop) -> (A -> Prop) -> A -> Prop.
  Hypothesis respects : forall a g h p q u v, agrees rank (rank a) g h ->
    (forall b, rank b <= rank a -> p b -> q b) ->
    (forall b, rank b <= rank a -> u b -> v b) -> B g p u a -> B h q v a.

  Lemma source_stratified : stratified rank (fun g => source (B g)).
  Proof. intros a g h p q N P. now apply respects. Qed.

  Lemma unfolded_stratified : stratified rank (fun g => unfolded (B g)).
  Proof.
    intros a g h p q N P. apply respects; [exact N|exact P|].
    intros b L. apply respects.
    - intros c C. apply N. exact (Nat.lt_le_trans _ _ _ C L).
    - intros c C. apply P. exact (Nat.le_trans _ _ _ C L).
    - intros c C. apply P. exact (Nat.le_trans _ _ _ C L).
  Qed.

  Theorem unfold_stratified a :
      evaluate rank (fun g => source (B g)) a <-> evaluate rank (fun g => unfolded (B g)) a.
  Proof.
    apply (transport (fun a => a) _ _ rank rank); [|exact source_stratified|exact unfolded_stratified].
    intros g b. apply unfold_anywhere. intros p q u v P U c.
    apply respects; [intros d _; reflexivity|intros d _; apply P|intros d _; apply U].
  Qed.
End Strata.

(* A definition no remaining rule reads, not even itself, can be dropped. *)
Corollary unread_definition {A H : Type} (rules : (A -> Prop) -> A -> Prop)
    (define : (A -> Prop) -> H -> Prop) : positive rules -> positive define ->
    forall a, lfp (extension define (fun s _ => rules s)) (inl a) <-> lfp rules a.
Proof.
  intros R D a. apply (least_extension rules define (fun s _ => rules s)); [exact D| |reflexivity].
  intros s t h k U _. now apply R.
Qed.

(* The syntactic step after grounding: inl is a call left alone, inr one to
   replace. The definitions are the rules themselves, so a relation may call
   itself. Each occurrence chooses its definition independently. *)
Section Rules.
  Context {T : Type} (rules : T -> list (list (T + T))).
  Definition fact (a : T + T) := match a with inl x => x | inr x => x end.
  Definition original x := map (map fact) (rules x).
  Definition replaced := Unfolding.unfolded original rules.
  Definition holds (p : T -> Prop) (cs : list (list T)) := exists c, In c cs /\ Forall p c.
  Definition round (r : T -> list (list T)) p x := holds p (r x).
  Definition reads (p q : T -> Prop) (a : T + T) := match a with inl x => p x | inr x => q x end.
  Definition fire p q x := exists c, In c (rules x) /\ Forall (reads p q) c.

  Lemma holds_product p a b : holds p (Unfolding.product a b) <-> holds p a /\ holds p b.
  Proof.
    unfold holds, Unfolding.product. split.
    - intros [c [I F]]. apply in_flat_map in I as [l [L R]].
      apply in_map_iff in R as [r [<- R]]. apply Forall_app in F as [P Q].
      split; [now exists l|now exists r].
    - intros [[l [L P]] [r [R Q]]]. exists (l ++ r). split; [|now apply Forall_app].
      apply in_flat_map. exists l. split; [exact L|now apply in_map].
  Qed.

  Lemma holds_clause p c : holds p (Unfolding.expand original c) <->
      Forall (reads p (round original p)) c.
  Proof.
    induction c as [|a c IH]; [split; [constructor|intros _; exists []; split; [now left|constructor]]|].
    change (holds p (Unfolding.product (Unfolding.choices original a) (Unfolding.expand original c)) <->
            Forall (reads p (round original p)) (a :: c)).
    rewrite holds_product, IH, Forall_cons_iff. destruct a as [x|x]; [|reflexivity].
    unfold holds. cbn. split; intros [H F]; split; try exact F.
    - destruct H as [d [[<-|[]] D]]. now apply Forall_inv in D.
    - exists [x]. split; [now left|now repeat constructor].
  Qed.

  Theorem rules_unchanged x : lfp (round original) x <-> lfp (round replaced) x.
  Proof.
    assert (M : forall p q u v, below p q -> below u v -> below (fire p u) (fire q v)).
    { intros p q u v P U y [c [I F]]. exists c. split; [exact I|].
      revert F. apply Forall_impl. intros [a|a]; [apply P|apply U]. }
    assert (S : forall p y, source fire p y <-> round original p y).
    { intros p y. unfold source, fire, round, holds, original. split.
      - intros [c [I F]]. exists (map fact c). split; [now apply in_map|].
        apply Forall_map. revert F. apply Forall_impl. now intros [a|a].
      - intros [c [I F]]. apply in_map_iff in I as [d [<- I]]. exists d. split; [exact I|].
        rewrite Forall_map in F. revert F. apply Forall_impl. now intros [a|a]. }
    assert (U : forall p y, unfolded fire p y <-> round replaced p y).
    { intros p y. unfold unfolded, fire, round, replaced, Unfolding.unfolded. split.
      - intros [c [I F]]. assert (H : holds p (Unfolding.expand original c)).
        { apply holds_clause. revert F. apply Forall_impl. intros [a|a]; [auto|apply S]. }
        destruct H as [d [J D]]. exists d. split; [|exact D]. apply in_flat_map. now exists c.
      - intros [d [J D]]. apply in_flat_map in J as [c [I J]]. exists c. split; [exact I|].
        assert (H : holds p (Unfolding.expand original c)) by now exists d.
        apply holds_clause in H. revert H. apply Forall_impl. intros [a|a]; [auto|apply S]. }
    transitivity (lfp (source fire) x); [|transitivity (lfp (unfolded fire) x)].
    - split; intros H m C; apply H; intros y I; apply C, S, I.
    - exact (unfold_anywhere fire M x).
    - split; intros H m C; apply H; intros y I; apply C, U, I.
  Qed.
End Rules.

Section Limits.
  (* A chain from 0. The doubled step alone is no definition of the relation:
     without the copy s e, every odd distance is lost. *)
  Example doubled_step_alone :
      lfp (fun p n => n = 0 \/ exists m, p m /\ n = S m) 1 /\
      ~ lfp (fun p n => n = 0 \/ exists m, p m /\ n = S (S m)) 1.
  Proof.
    split.
    - intros p C. apply C. right. exists 0. split; [apply C; now left|reflexivity].
    - intro H. specialize (H (fun n => Nat.even n = true)).
      assert (E : Nat.even 1 = true); [apply H|discriminate].
      intros n [->|[m [E ->]]]; [reflexivity|exact E].
  Qed.

  (* Facts must not enter from outside the rules. Put the even numbers of a
     second chain, false, into the state, though no rule derives them. The
     doubled rules add nothing to it; the source adds the odd ones. *)
  Example closed_states_differ :
      let B := fun (p q : bool * nat -> Prop) (a : bool * nat) =>
        a = (true, 0) \/ exists n, q (fst a, n) /\ snd a = S n in
      let m := fun a : bool * nat => fst a = true \/ Nat.even (snd a) = true in
      below (unfolded B m) m /\ ~ below (source B m) m.
  Proof.
    cbn. split.
    - intros [[|] n] H; [now left|]. right. cbn.
      destruct H as [H|[k [[H|[j [[H|H] E]]] F]]]; cbn in *; try discriminate.
      now subst.
    - intro C. destruct (C (false, 1)) as [H|H]; [|discriminate|discriminate].
      right. exists 0. split; [now right|reflexivity].
  Qed.
End Limits.

Print Assumptions unfold_anywhere.
Print Assumptions half_the_rounds.
Print Assumptions unfold_stratified.
Print Assumptions unread_definition.
Print Assumptions rules_unchanged.
Print Assumptions doubled_step_alone.
Print Assumptions closed_states_differ.
