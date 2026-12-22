From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Import ProjectionFold ProjectionRules CanonicalViews RelationalRewriting BatchRewriting.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A positive program groups arms by head predicate. All symbols share a
   snapshot, including seeds. An unchanged input symbol has no arms. *)
Definition program := nat -> list clause.
Definition step {D} (p : program) (s : db D) : db D := join_db s (fun i => rows s (p i)).
Fixpoint stage {D} p (seed : db D) n := match n with
  | 0 => seed | S k => step p (stage p seed k) end.
Definition le {D} (r s : db D) := forall i xs, r i xs -> s i xs.
Definition close {D} p (seed : db D) : db D := fun i xs => exists n, stage p seed n i xs.

Section Closure.
  Context {D : Type} (p : program) (seed : db D).
  Lemma stage_le m n : m <= n -> le (stage p seed m) (stage p seed n).
  Proof.
    induction 1 as [|n L IH]; intros i xs A; [exact A|left; now apply IH].
  Qed.

  (* Compactness here uses a finite body, not a finite domain, a finite
     number of valuations, or an assumption on all positive operators. *)
  Lemma finite_witness rho bs : Forall (hit (close p seed) rho) bs ->
      exists n, Forall (hit (stage p seed n) rho) bs.
  Proof.
    induction 1 as [|a bs [ys [F [m R]]] _ [n H]].
    - exists 0. constructor.
    - exists (Nat.max m n). constructor.
      + exists ys. split; [exact F|exact (stage_le _ _ (Nat.le_max_l m n) _ _ R)].
      + rewrite Forall_forall in *. intros b B. destruct (H b B) as [zs [G S0]].
        exists zs. split; [exact G|exact (stage_le _ _ (Nat.le_max_r m n) _ _ S0)].
  Qed.

  Lemma observe_limit q xs : answer (close p seed) q xs <->
      exists n, answer (stage p seed n) q xs.
  Proof.
    split.
    - intros [rho [H E]]. destruct (finite_witness _ _ H) as [n B]. exists n, rho. auto.
    - intros [n [rho [H E]]]. exists rho. split; [|exact E].
      rewrite Forall_forall in *. intros a A. destruct (H a A) as [ys [F R]].
      exists ys. split; [exact F|now exists n].
  Qed.

  Lemma closed : le (step p (close p seed)) (close p seed).
  Proof.
    intros i xs [A|[q [I B]]]; [exact A|]. apply observe_limit in B as [n H].
    exists (S n). right. now exists q.
  Qed.
  Lemma least s : le seed s -> le (step p s) s -> le (close p seed) s.
  Proof.
    intros I K i xs [n H]. revert i xs H. induction n as [|n IH]; [exact I|].
    intros i xs [A|[q [J B]]]; [now apply IH|]. apply K. right. exists q. split; [exact J|].
    destruct B as [rho [F E]]. exists rho. split; [|exact E]. rewrite Forall_forall in *.
    intros a A. destruct (F a A) as [ys [G R]]. exists ys. split; [exact G|now apply IH].
  Qed.

  (* The same intersection of pre-fixed points as in ProjectionFold. *)
  Theorem least_model i xs : close p seed i xs <->
      lfp (fun s (a : nat * list D) => seed (fst a) (snd a) \/
        rows (fun k ys => s (k,ys)) (p (fst a)) (snd a)) (i,xs).
  Proof.
    split.
    - intros H s K. apply (least (fun k ys => s (k,ys))); [| |exact H].
      + intros k ys A. apply (K (k,ys)). now left.
      + intros k ys [A|A]; [exact A|]. apply (K (k,ys)). now right.
    - intro H. apply (H (fun a => close p seed (fst a) (snd a))).
      intros [k ys] [A|A]; [now exists 0|apply closed; now right].
  Qed.

End Closure.

Theorem restart {D} p (seed d : db D) : agrees (close p (join_db (close p seed) d))
    (close p (join_db seed d)).
Proof.
  intros i xs. split; apply least; try apply closed.
  - intros k ys [A|A]; [|exists 0; now right].
    apply (least p seed (close p (join_db seed d))); [|apply closed|exact A].
    intros j zs B. exists 0. now left.
  - intros k ys [A|A]; exists 0; [left; now exists 0|now right].
Qed.

(* A compiler need only solve the one-round view equations. It need not
   reconstruct the base state, the unprojected consequences or a delta. *)
Definition simulates hs p q := forall (D : Type) (r s : db D),
    agrees (catalogue hs r) s -> agrees (catalogue hs (step p r)) (step q s).
Section Simulation.
  Context {D : Type} (hs : list clause) (p q : program) (M : simulates hs p q).
  Theorem rounds (r s : db D) : agrees (catalogue hs r) s -> forall n,
      agrees (catalogue hs (stage p r n)) (stage q s n).
  Proof. intros A n. induction n; [exact A|now apply M]. Qed.

  Theorem recursive (r s : db D) : agrees (catalogue hs r) s ->
      agrees (catalogue hs (close p r)) (close q s).
  Proof.
    intros A i xs. rewrite entry. split.
    - intros [v [K B]]. apply observe_limit in B as [n H]. exists n.
      apply (proj1 (rounds r s A n i xs)), entry. now exists v.
    - intros [n H]. apply (proj2 (rounds r s A n i xs)) in H.
      apply entry in H as [v [K B]]. exists v. split; [exact K|apply observe_limit; now exists n].
  Qed.

  (* Equality of consecutive stored snapshots is enough to stop, even
     when hidden tuples in the reference evaluation are still changing. *)
  Theorem stop (r s : db D) n : agrees (catalogue hs r) s ->
      le (stage q s (S n)) (stage q s n) ->
      agrees (catalogue hs (close p r)) (stage q s n).
  Proof.
    intros A K i xs. rewrite (recursive r s A i xs). split.
    - apply least; [exact (stage_le q s 0 n (Nat.le_0_l n))|exact K].
    - intro X. now exists n.
  Qed.

  Theorem incremental ds (H : Forall well_formed hs) (J : Forall well_formed ds)
      (B : self_maintaining hs ds = true) (r s d : db D) :
      agrees (catalogue hs (close p r)) s ->
      agrees (catalogue hs (close p (join_db r d))) (close q (execute hs ds s d)).
  Proof.
    intros A i xs. rewrite <- (recursive _ _ (transition hs ds H J B d _ _ I A) i xs).
    rewrite !entry. now setoid_rewrite (answer_ext _ _ (restart p r d)).
  Qed.

  Definition resume ds (s incoming : db D) :=
    close q (execute_views hs ds s incoming).
  Theorem history ds (H : Forall well_formed hs) (J : Forall well_formed ds)
      (B : self_maintaining hs ds = true) batches (r s : db D) :
      agrees (catalogue hs (close p r)) s ->
      agrees (catalogue hs (close p (fold_left join_db batches r)))
        (fold_left (resume ds) (map (catalogue ds) batches) s).
  Proof.
    revert r s. induction batches as [|d batches IH]; intros r s A; [exact A|].
    cbn [map fold_left]. apply IH. exact (incremental ds H J B r s d A).
  Qed.
End Simulation.

Print Assumptions observe_limit.
Print Assumptions least_model.
Print Assumptions restart.
Print Assumptions rounds.
Print Assumptions recursive.
Print Assumptions stop.
Print Assumptions incremental.
Print Assumptions history.
