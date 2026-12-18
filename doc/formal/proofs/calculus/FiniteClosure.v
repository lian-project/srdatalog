From Stdlib Require Import List Bool Lia.
From Calculus Require Export Iteration.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A finite carrier makes the reference semantics executable for ALL seeds.
   Duplicates in the enumeration only increase the fuel. No equality of
   functions, strictness of F, or choice of a physical driver is required. *)
Section FiniteClosure.
  Context {A : Type} (domain : list A).
  Variable F : Facts A -> Facts A.
  Hypothesis M : monotone F.

  Definition close (seed : Facts A) := reference seed F (S (length domain)).

  Section Bound.
    Variable seed : Facts A.
    Local Notation R := (reference seed F).
    Hypothesis envelope : forall n, inside domain (R n).

    Lemma growing n : sub (R n) (R (S n)).
    Proof. intros x H. change (G seed F (R n) x = true). unfold G, union. now rewrite H. Qed.

    Lemma stable_next n : sub (R (S n)) (R n) -> sub (R (S (S n))) (R (S n)).
    Proof.
      intros U x H. change (G seed F (R (S n)) x = true) in H.
      change (G seed F (R n) x = true). unfold G, union in *.
      rewrite !orb_true_iff in *. destruct H as [H|[H|H]]; auto.
      right. right. exact (M _ _ U x H).
    Qed.

    Lemma budget n : sub (R (S n)) (R n) \/ n + remaining domain (R n) <= length domain.
    Proof.
      induction n as [|n IH].
      - right. unfold remaining. apply filter_length_le.
      - destruct IH as [U|B]; [left; now apply stable_next|].
        destruct (existsb (minus (R (S n)) (R n)) domain) eqn:E.
        + apply existsb_exists in E as [x [I H]]. unfold minus in H.
          apply andb_true_iff in H as [N O]. apply negb_true_iff in O.
          assert (D : remaining domain (R (S n)) < remaining domain (R n)).
          { apply (proj2 (decreases _ _ (growing n) domain)). exists x. auto. }
          right. lia.
        + left. apply stable_next. intros x H. destruct (R n x) eqn:O; [reflexivity|].
          assert (existsb (minus (R (S n)) (R n)) domain = true).
          { apply existsb_exists. exists x. split; [exact (envelope _ x H)|]. unfold minus. now rewrite H, O. }
          congruence.
    Qed.

    Theorem finite_least : least seed F (close seed).
    Proof.
      split; [|exact (bounded seed F M _)].
      destruct (budget (S (length domain))) as [U|B]; [|lia].
      split; intros x H; apply U; change (G seed F (close seed) x = true);
        unfold G, union; now rewrite H, ?orb_true_r.
    Qed.
  End Bound.
End FiniteClosure.

Section Laws.
  Context {A : Type} (domain : list A).
  Hypothesis complete : forall x, In x domain.
  Variable F : Facts A -> Facts A.
  Hypothesis M : monotone F.
  Local Notation closure := (close domain F).

  Theorem close_least seed : least seed F (closure seed).
  Proof. apply finite_least; [exact M|intros n x _; apply complete]. Qed.

  Lemma extensive seed : sub seed (closure seed).
  Proof. exact (proj1 (proj1 (close_least seed))). Qed.

  Lemma saturated seed : sub (F (closure seed)) (closure seed).
  Proof. exact (proj2 (proj1 (close_least seed))). Qed.

  Lemma absorb p q : sub p (closure q) -> sub (closure p) (closure q).
  Proof. intro U. apply (proj2 (close_least p)). split; [exact U|apply saturated]. Qed.

  Theorem increasing : monotone closure.
  Proof. intros p q U. apply absorb. intros x H. exact (extensive q x (U x H)). Qed.

  (* Switching to a closure solver after any sound prefix preserves the
     final state. It need not preserve the number or contents of rounds. *)
  Theorem restart seed p : sub seed p -> sub p (closure seed) -> equiv (closure p) (closure seed).
  Proof.
    intros L U x. apply Bool.eq_true_iff_eq. split; [apply absorb|apply increasing]; assumption.
  Qed.

  Theorem idempotent seed : equiv (closure (closure seed)) (closure seed).
  Proof. apply restart; [apply extensive|intros x H; exact H]. Qed.

  (* Locally saturating one group of rules instead of firing it once
     preserves the common models and hence the least solution. The other
     group need not commute with it. This is not a fairness theorem. *)
  Theorem local_saturation (other : Facts A -> Facts A) seed p :
      least seed (fun q => union (F q) (other q)) p <->
      least seed (fun q => union (closure q) (other q)) p.
  Proof.
    assert (E : forall q, closed seed (fun r => union (F r) (other r)) q <->
                           closed seed (fun r => union (closure r) (other r)) q).
    { intro q. unfold closed. split; intros [S0 H]; split; [exact S0| |exact S0|];
        intros x X; apply orb_true_iff in X as [X|X].
      - apply (proj2 (close_least q) q); [|exact X]. split; [intros y Y; exact Y|].
        intros y Y. apply H. unfold union. now rewrite Y.
      - apply H. unfold union. now rewrite X, orb_true_r.
      - apply H. unfold union. rewrite (saturated q x (M q _ (extensive q) x X)). reflexivity.
      - apply H. unfold union. now rewrite X, orb_true_r. }
    unfold least. split; intros [H L]; split; [apply E| |apply E|]; auto;
      intros q Q; apply L; now apply E.
  Qed.
End Laws.

Print Assumptions finite_least.
Print Assumptions close_least.
Print Assumptions increasing.
Print Assumptions idempotent.
Print Assumptions restart.
Print Assumptions local_saturation.
