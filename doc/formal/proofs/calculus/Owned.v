From Stdlib Require Import List Lia.
From Calculus Require Export Resources Iteration.
Unset Implicit Arguments.
Set Universe Polymorphism.

Section Owned.
  Context {A K : Type} (dec : forall i j : K, {i = j} + {i <> j}) (key : K).
  Variable domain : list A.
  Variable d : @Driver A.
  Local Notation Store := (@Heap K (@State A)).
  Local Notation join := (@disjointUnion K (@State A)).

  Definition publish : Command join unit bool :=
    update dec key (fun _ s => let t := advance d s in (done domain t, t)).

  Theorem snapshot (h : Store) s : owns key s h ->
    exec publish tt h = Some (done domain (advance d s), put dec h key (advance d s)).
  Proof. intro H. unfold owns in H. cbn [publish update exec]. now rewrite H. Qed.

  Variable seed : Facts A.
  Variable F : Facts A -> Facts A.
  Hypothesis M : monotone F.
  Hypothesis C : covers F d.
  Hypothesis finite : forall n, inside domain (reference seed F n).

  Definition finished (_ : unit) (h : Store) :=
    exists s, owns key s h /\ least seed F (fst s) /\ equiv (snd s) empty.

  Lemma completes fuel : forall n s (h : Store), invariant seed F n s -> owns key s h ->
      remaining domain (fst s) < fuel ->
      exists h', iterate publish fuel h = Some (tt, h') /\ finished tt h'.
  Proof.
    induction fuel as [|fuel IH]; intros n s h I H B; [lia|].
    cbn [iterate]. rewrite (snapshot h s H).
    pose proof (round seed F M d C n s I) as J.
    destruct (done domain (advance d s)) eqn:E.
    - assert (Q : equiv (snd (advance d s)) empty).
      { apply (stopped domain); [| |exact E].
        - intros x X. rewrite (agrees _ _ _ _ J x) in X. exact (finite _ x X).
        - intros x X. change (union (fst s) (snd (advance d s)) x = true).
          unfold union. now rewrite X, Bool.orb_true_r. }
      exists (put dec h key (advance d s)). split; [reflexivity|].
      exists (advance d s). split; [apply written|]. split; [|exact Q].
      exact (quiescent seed F M d C n s I Q).
    - apply (IH (S n) _ _ J (written dec h key (advance d s))).
      pose proof (progress domain d s E). lia.
  Qed.

  Definition initialized (_ : unit) (h : Store) := owns key (start seed) h.
  Definition saturate := loop publish (S (length domain)).

  Theorem total (Z : strict F) : triple initialized saturate finished.
  Proof.
    intros [] h H. assert (B : remaining domain (fst (start seed)) < S (length domain)).
    { unfold remaining. apply le_n_S. apply filter_length_le. }
    destruct (completes _ 0 _ h (initial seed F Z) H B) as [h' [E Q]].
    exists tt, h'. auto.
  Qed.

  Theorem isolated (Z : strict F) (R : Store -> Prop) :
      triple (separate join initialized R) saturate (separate join finished R).
  Proof. apply frame, total, Z. Qed.
End Owned.

Print Assumptions snapshot.
Print Assumptions completes.
Print Assumptions total.
Print Assumptions isolated.
