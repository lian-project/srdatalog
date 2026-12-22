From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import Determinacy Unfolding Provenance.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A different realization of the same quotient as Provenance.state.
   The schema is fixed by the query. Each column is an ordinary positive
   Boolean query, evaluated with a finite set of inputs assumed present.
   Store the list of true columns in schema order. *)
Fixpoint subsets {A : Type} (c : list A) : list (list A) :=
  match c with
  | [] => [[]]
  | x :: xs => let rest := subsets xs in rest ++ map (cons x) rest
  end.

Lemma filter_subset {A : Type} (test : A -> bool) c : In (filter test c) (subsets c).
Proof.
  induction c as [|x c IH]; [now left|]. cbn [filter subsets]. apply in_or_app.
  destruct (test x); [right; now apply in_map|now left].
Qed.

Section Views.
  Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (f : formula A).
  Definition basis := nodup (list_eq_dec dec) (flat_map subsets f).
  Definition probe (w : list A) := residual (facts dec w) f.
  Definition active p := filter (fun w => holds p (probe w)) basis.
  Definition lookup (s : list (list A)) w := existsb (fun t => contains dec t w) s.
  Definition advance s a := filter (fun w => lookup s (a :: w)) basis.

  Lemma probe_spec p w : holds p (probe w) = holds (facts dec w) (residual p f).
  Proof.
    unfold probe. rewrite !residual_spec. apply Bool.eq_true_iff_eq.
    split; apply holds_mono; intros x; unfold Iteration.union; now rewrite orb_comm.
  Qed.

  (* Every true future has a sufficient sub-batch from a SINGLE clause.
     No cross-product of the subsets of unrelated proofs is needed. *)
  Lemma sufficient p w : holds p (probe w) = true ->
      exists t, In t (active p) /\ incl t w.
  Proof.
    rewrite probe_spec, witness. intros [t [I T]]. exists t. split; [|exact T].
    apply filter_In. split.
    - apply nodup_In, in_flat_map. apply in_map_iff in I as [c [<- C]].
      exists c. split; [exact C|apply filter_subset].
    - rewrite probe_spec. apply witness. exists t. now split.
  Qed.

  Theorem lookup_exact p w : lookup (active p) w = holds p (probe w).
  Proof.
    apply Bool.eq_true_iff_eq. unfold lookup. rewrite existsb_exists. split.
    - intros [t [I L]]. apply filter_In in I as [_ H]. apply contains_spec in L.
      rewrite probe_spec in H |- *. eapply holds_mono; [|exact H].
      intros x X. apply member, L. now apply member in X.
    - intro H. destruct (sufficient p w H) as [t [I T]].
      exists t. split; [exact I|now apply contains_spec].
  Qed.

  Lemma future p w : holds p (probe w) = observe f (fold_left (insert dec) w p).
  Proof. unfold observe. now rewrite after_word, probe_spec. Qed.

  Theorem advance_exact : fgh (insert dec) (fun _ => True) active eq advance.
  Proof.
    intros a p s _ <-. unfold advance. unfold active at 1. apply filter_ext. intro w.
    now rewrite lookup_exact, !future.
  Qed.

  Theorem read_exact : implements (fun _ => True) active eq (observe f) eq (fun s => lookup s []).
  Proof. intros p s _ <-. now rewrite lookup_exact, future. Qed.

  Theorem active_exact p q : active p = active q <-> behavioral (insert dec) (observe f) eq p q.
  Proof.
    split.
    - intros E w. now rewrite <- !future, <- !lookup_exact, E.
    - intro H. unfold active. apply filter_ext. intro w. rewrite !future. exact (H w).
  Qed.

  Corollary two_representations p q : active p = active q <-> same (state dec f p) (state dec f q).
  Proof. now rewrite active_exact, state_exact. Qed.

  (* The least information order is relative to one observation and a
     common input alphabet. A finer representation can retain extra facts. *)
  Theorem least_information {V : Type} (G : Iteration.Facts A -> V) (rel : V -> V -> Prop)
      (C : compatible (insert dec) (fun _ => True) G rel)
      (D : determines (fun _ => True) G rel (observe f) eq) :
      determines (fun _ => True) G rel active eq.
  Proof.
    intros p q _ _ E. apply two_representations. exact (necessary dec f G rel C D p q E).
  Qed.

  (* This criterion is for maintaining the answer itself, not a richer
     auxiliary state. *)
  Theorem answer_only : compatible (insert dec) (fun _ => True) (observe f) eq <->
      determines (fun _ => True) (observe f) eq active eq.
  Proof.
    split.
    - intro C. apply least_information; [exact C|now intros x y _ _].
    - intros D a p q P Q E. exact (proj1 (active_exact p q) (D p q P Q E) [a]).
  Qed.

  (* With one output bit and unrestricted insertions, the only possible
     update is OR with the singleton answer (on reachable bit values).
     Thus every proof must already contain a sufficient singleton, unless
     the answer is constant true. Test the original clauses, not all states. *)
  Definition single a := observe f (facts dec [a]).
  Definition unary := observe f Iteration.empty || forallb (existsb single) f.

  Lemma monotone_answer p q : Iteration.sub p q -> observe f p = true -> observe f q = true.
  Proof. intros H. apply holds_mono, H. Qed.

  Lemma bit_step (C : compatible (insert dec) (fun _ => True) (observe f) eq) p a :
      observe f (insert dec p a) = (observe f p || single a).
  Proof.
    destruct (observe f p) eqn:P.
    - apply (monotone_answer p); [|exact P].
      intros x X. unfold insert, Iteration.union. now rewrite X.
    - assert (E : observe f Iteration.empty = false).
      { destruct (observe f Iteration.empty) eqn:K; [|reflexivity].
        apply (monotone_answer _ p) in K; [congruence|intros x X; discriminate]. }
      rewrite (C a p Iteration.empty I I (eq_trans P (eq_sym E))). reflexivity.
  Qed.

  Lemma clause_test (C : compatible (insert dec) (fun _ => True) (observe f) eq) :
      unary = true.
  Proof.
    unfold unary. destruct (observe f Iteration.empty) eqn:E; [reflexivity|].
    apply forallb_forall. intros c I.
    assert (H : observe f (fold_left (insert dec) c Iteration.empty) = true).
    { unfold observe. rewrite after_word, residual_spec. apply holds_mono with (p := facts dec c).
      - intros x X. exact X.
      - apply witness. exists c. now split. }
    assert (R : forall w p, observe f (fold_left (insert dec) w p) = (observe f p || existsb single w)).
    { induction w as [|x w IH]; intro p; cbn [fold_left existsb].
      - now rewrite orb_false_r.
      - now rewrite IH, bit_step, orb_assoc. }
    rewrite R, E in H. exact H.
  Qed.

  Theorem unary_exact : unary = true <->
      compatible (insert dec) (fun _ => True) (observe f) eq.
  Proof.
    split; [|apply clause_test]. intro U.
    assert (step : forall p a, observe f (insert dec p a) = (observe f p || single a)).
    { intros p a. apply Bool.eq_true_iff_eq. rewrite orb_true_iff. split.
      - intro H. apply orb_true_iff in U as [T|T].
        + left. eapply monotone_answer; [|exact T]. intros x X. discriminate.
        + apply existsb_exists in H as [c [I V]]. rewrite forallb_forall in T.
          specialize (T c I). apply existsb_exists in T as [x [X S]].
          rewrite forallb_forall in V. specialize (V x X). apply orb_true_iff in V as [P|A0].
          * left. unfold single in S. eapply monotone_answer; [|exact S]. intros y Y. apply member in Y.
            destruct Y as [->|[]]. exact P.
          * apply member in A0. destruct A0 as [->|[]]. now right.
      - intros [H|H].
        + eapply monotone_answer; [|exact H]. intros x X. unfold insert, Iteration.union. now rewrite X.
        + unfold single in H. eapply monotone_answer; [|exact H].
          intros x X. unfold insert, Iteration.union. now rewrite X, orb_true_r. }
    intros a p q _ _ E. now rewrite !step, E.
  Qed.
End Views.

Example unary_cases :
  unary Nat.eq_dec [] = true /\
  unary Nat.eq_dec [[]] = true /\
  unary Nat.eq_dec [[0;0]; [0;1]] = true /\
  unary Nat.eq_dec [[0]; [1;2]] = false /\
  unary Nat.eq_dec path = false.
Proof. repeat split; reflexivity. Qed.

Example join_needs_memory :
    ~ compatible (insert Nat.eq_dec) (fun _ => True) (observe path) eq.
Proof.
  intro C. apply answer_only in C.
  specialize (C Iteration.empty (facts Nat.eq_dec [0]) I I eq_refl). discriminate.
Qed.

(* A grounded cyclic component: the left and right inputs seed two
   facts; a third needs both and also has a self-loop. A duplicate left
   input cannot complete it. The right input then makes it true forever. *)
Definition seeds (i : nat) : formula nat := match i with 0 => [[0]] | 1 => [[1]] | _ => [] end.
Definition rules (i : nat) : formula nat := match i with 2 => [[0;1];[2]] | _ => [] end.
Definition goal := minimize Nat.eq_dec (symbolic seeds rules 4 2).
Example cyclic_updates :
  let s := active Nat.eq_dec goal Iteration.empty in
  let left := advance Nat.eq_dec goal s 0 in
  let both := advance Nat.eq_dec goal left 1 in
  lookup Nat.eq_dec left [] = false /\ advance Nat.eq_dec goal left 0 = left /\
  lookup Nat.eq_dec both [] = true /\ advance Nat.eq_dec goal both 7 = both /\
  distinguish Nat.eq_dec (state Nat.eq_dec goal Iteration.empty)
    (state Nat.eq_dec goal (facts Nat.eq_dec [0])) = Some [1].
Proof. vm_compute. repeat split. Qed.

Print Assumptions filter_subset.
Print Assumptions probe_spec.
Print Assumptions sufficient.
Print Assumptions lookup_exact.
Print Assumptions advance_exact.
Print Assumptions read_exact.
Print Assumptions active_exact.
Print Assumptions two_representations.
Print Assumptions least_information.
Print Assumptions answer_only.
Print Assumptions bit_step.
Print Assumptions unary_exact.
Print Assumptions unary_cases.
Print Assumptions join_needs_memory.
Print Assumptions cyclic_updates.
