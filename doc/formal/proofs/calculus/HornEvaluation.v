From Stdlib Require Import List Sorting.Permutation.
From Calculus Require HornReplay HornSchedule HornAgenda HornTrace.
Import ListNotations.
Unset Implicit Arguments.

(* A clause is a relation between its required values and its simultaneous
   outputs. A test has no outputs; a generator can admit many tuples. A
   repeated output name is an equality, never permission to overwrite. The
   relation at a position is fixed, including any frozen or delta input. *)
Section Evaluation.
Context {Value : Type} (rules : list HornReplay.rule)
  (clause : nat -> list Value -> list Value -> Prop).
Definition env := nat -> Value.
Definition agree keys (a b : env) := forall x, In x keys -> a x = b x.
Local Notation ins := (HornSchedule.inputs rules).
Local Notation outs := (HornSchedule.outputs rules).
Definition holds (a : env) i := clause i (map a (ins i)) (map a (outs i)).

(* Only the current domain k of a total environment is observable. Reads
   use the old environment, outputs the extension. Final representatives
   may differ anywhere outside the final domain. *)
Fixpoint execute (k t : list nat) (a z : env) : Prop :=
  match t with
  | [] => agree k a z
  | i :: tail => incl (ins i) k /\ exists b,
      agree k a b /\ clause i (map a (ins i)) (map b (outs i)) /\
      execute (outs i ++ k) tail b z
  end.

Theorem valuation k t result a z : HornReplay.replay rules k t = Some result ->
  (execute k t a z <-> agree k a z /\ Forall (holds z) t).
Proof.
  revert k a. induction t as [|i t IH]; intros k a E.
  - cbn [execute]. split; [intro A; split; [exact A|constructor]|intros [A _]; exact A].
  - cbn [HornReplay.replay] in E. destruct (nth_error rules i) as [r|] eqn:R; [|discriminate].
    destruct (HornReplay.covers (fst r) k) eqn:C; [|discriminate].
    apply HornReplay.covers_spec in C. apply nth_error_nth with (d := ([], [])) in R.
    subst r. change (incl (ins i) k) in C.
    cbn [execute]. split.
    + intros [_ [b [AB [H T]]]]. apply (proj1 (IH _ b E)) in T as [BZ F].
      assert (AZ : agree k a z).
      { intros x X. rewrite (AB x X). apply BZ. apply in_or_app. now right. }
      split; [exact AZ|]. constructor; [|exact F]. unfold holds.
      assert (I : map a (ins i) = map z (ins i)) by (apply map_ext_in; intros x X; now apply AZ, C).
      assert (O : map b (outs i) = map z (outs i)).
      { apply map_ext_in. intros x X. apply BZ, in_or_app. now left. }
      now rewrite <- I, <- O.
    + intros [AZ F]. inversion F as [|? ? H T]; subst. split; [exact C|].
      exists z. split; [exact AZ|]. split.
      * assert (I : map a (ins i) = map z (ins i)) by (apply map_ext_in; intros x X; now apply AZ, C).
        rewrite I. exact H.
      * apply (proj2 (IH _ z E)). split; [intros x _; reflexivity|exact T].
Qed.

Definition written := seq 0 (length rules).
Lemma denotation k t result a z : Permutation t written ->
  HornReplay.replay rules k t = Some result ->
  (execute k t a z <-> agree k a z /\ Forall (holds z) written).
Proof.
  intros P E. rewrite (valuation _ _ _ _ _ E), !Forall_forall.
  split; intros [A F]; split; try exact A; intros i I; apply F.
  - exact (Permutation_in i (Permutation_sym P) I).
  - exact (Permutation_in i P I).
Qed.

(* Read the same head from the final valuation. Existential quantification
   gives set answers, not multiplicity or order of enumeration. *)
Theorem answers {Row : Type} (head : env -> Row -> Prop) k drivers t result initial a row :
  HornSchedule.valid rules drivers -> NoDup drivers ->
  HornAgenda.solve rules drivers k = HornSchedule.Done t result [] ->
  HornReplay.replay rules k written = Some initial ->
  ((exists z, execute k t a z /\ head z row) <->
   (exists z, execute k written a z /\ head z row)).
Proof.
  intros V D S W. destruct (HornTrace.order_certificate _ _ _ _ _ V D S) as [P [_ E]].
  split; intros [z [T H]]; exists z; split; try exact H.
  - apply (proj2 (denotation _ _ _ _ _ (Permutation_refl _) W)).
    exact (proj1 (denotation _ _ _ _ _ P E) T).
  - apply (proj2 (denotation _ _ _ _ _ P E)).
    exact (proj1 (denotation _ _ _ _ _ (Permutation_refl _) W) T).
Qed.
End Evaluation.
Print Assumptions valuation.
Print Assumptions denotation.
Print Assumptions answers.
