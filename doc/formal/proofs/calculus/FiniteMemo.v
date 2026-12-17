(* Finite-state dynamic programming for an ordered, partial deduction
   system. Only the interface (goal, key) is finite. Neither the cost
   domain nor the set of implementations needs a finite enumeration. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Import Schedule.
From Calculus Require Import Deduction PlanSearch.
Import ListNotations.
Unset Implicit Arguments.

Record signature (G R A K : Type) := {
  goals : list G;
  keys : list K;
  rules : G -> list R;
  key : G -> A -> K;
  rank : A -> nat;
  goal_eq : forall x y : G, {x = y} + {x <> y};
  key_eq : forall x y : K, {x = y} + {x <> y}
}.
Arguments goals {G R A K} _.
Arguments keys {G R A K} _.
Arguments rules {G R A K} _ _.
Arguments key {G R A K} _ _ _.
Arguments rank {G R A K} _ _.
Arguments goal_eq {G R A K} _ _ _.
Arguments key_eq {G R A K} _ _ _.

Section States.
  Context {G R A K : Type} (Sg : signature G R A K).
  Definition better g x y :=
    if key_eq Sg (key Sg g x) (key Sg g y) then rank Sg x <=? rank Sg y else false.
  Definition rounds := length (goals Sg) * length (keys Sg).

  Lemma order g x y : improves better g x y <->
      key Sg g x = key Sg g y /\ rank Sg x <= rank Sg y.
  Proof.
    unfold improves, better. destruct (key_eq Sg (key Sg g x) (key Sg g y));
      [rewrite Nat.leb_le; tauto|intuition discriminate].
  Qed.
  Lemma identity : reflexive (improves better).
  Proof. intros g x. apply order. auto. Qed.
  Lemma compose : transitive (improves better).
  Proof. intros g x y z. rewrite !order. intros [E L] [F M]. split; [congruence|lia]. Qed.

  Definition state_eq (u v : G * K) : {u = v} + {u <> v}.
  Proof. decide equality; [apply (key_eq Sg)|apply (goal_eq Sg)]. Defined.

  Context (T : theory G R A).
  (* Separate enumeration, optimal substructure, and the no-improving-cycle
     condition. The last is a sufficient local inequality, not implied by
     monotonicity or by the finiteness of the interface. *)
  Record laws : Prop := {
    all_goals : forall g, In g (goals Sg);
    all_keys : forall g a, In (key Sg g a) (keys Sg);
    all_rules : forall g r gs, premises T g r = Some gs -> In r (rules Sg g);
    substitution : compatible T (improves better);
    superior : forall g r gs xs a,
      premises T g r = Some gs -> conclude T g r xs = Some a ->
      forall x, In x xs -> rank Sg x <= rank Sg a
  }.

  (* If the next layer is not already covered, there is a chain of fresh
     states. Only membership, not the order along the chain, matters here. *)
  Definition fresh n bound := exists path : list (G * K),
    length path = n /\ NoDup path /\
    forall g k, In (g,k) path -> exists a,
      iterate T n g a /\ key Sg g a = k /\ rank Sg a <= bound.

  Theorem progress (H : laws) n g a : iterate T (S n) g a ->
      up (improves better) (iterate T n) g a \/ fresh (S n) (rank Sg a).
  Proof.
    revert g a. induction n as [|n IH]; intros g a E.
    - right. exists [(g,key Sg g a)]. split; [reflexivity|].
      split; [constructor; [intro B; contradiction|constructor]|].
      intros h k [F|F]; [injection F as <- <-|contradiction]. exists a. auto.
    - destruct E as [r [gs [xs [P [L C]]]]].
      assert (B : Forall2 (up (improves better) (iterate T n)) gs xs \/
                  fresh (S n) (rank Sg a)).
      { pose proof (superior H g r gs xs a P C) as U. clear C P.
        induction L as [|h x hs ys X Y I].
        - left. constructor.
        - destruct (IH h x X) as [A0|[path [Len [N F]]]].
          + destruct (I (fun y M => U y (or_intror M))) as [V|V];
              [left; now constructor|now right].
          + right. exists path. split; [exact Len|]. split; [exact N|].
            intros j k M. destruct (F j k M) as [b [Z [K0 W]]]. exists b.
            split; [exact Z|]. split; [exact K0|]. exact (Nat.le_trans _ _ _ W (U x (or_introl eq_refl))). }
      destruct B as [B|[path [Len [N F]]]].
      + left. apply (simulate T _ (substitution H) (iterate T n)). exists r,gs,xs. auto.
      + destruct (in_dec state_eq (g,key Sg g a) path) as [M|M].
        * (* A cheaper or equal occurrence of this state already fits. *)
          left. destruct (F g _ M) as [b [Z [K0 W]]]. exists b. split; [exact Z|now apply order].
        * right. exists ((g,key Sg g a)::path). split; [cbn; now rewrite Len|].
          split; [now constructor|]. intros j k [J|J].
          -- injection J as <- <-. exists a. split; [exists r,gs,xs; auto|auto].
          -- destruct (F j k J) as [b [Z Q]]. exists b. split; [now apply increasing|exact Q].
  Qed.

  Theorem depth_bound (H : laws) :
      subset (step T (iterate T rounds)) (up (improves better) (iterate T rounds)).
  Proof.
    intros g a E. destruct (progress H rounds g a E) as [B|[path [Len [N F]]]]; [exact B|].
    assert (I : incl path (list_prod (goals Sg) (keys Sg))).
    { intros [j k] M. destruct (F j k M) as [x [_ [<- _]]].
      apply in_prod; [apply (all_goals H)|apply (all_keys H)]. }
    pose proof (NoDup_incl_length N I) as V.
    assert (U : length (list_prod (goals Sg) (keys Sg)) = rounds).
    { unfold rounds. generalize (goals Sg). intro l. induction l as [|h l IH]; [reflexivity|].
      cbn. rewrite length_app, length_map. now rewrite IH. }
    rewrite Len, U in V. lia.
  Qed.

  Theorem bounded_witness (H : laws) :
      subset (collect T) (up (improves better) (iterate T rounds)).
  Proof. exact (coverage T _ compose (substitution H) _ (depth_bound H)). Qed.
End States.

Arguments all_goals {G R A K Sg T} _ _.
Arguments all_keys {G R A K Sg T} _ _ _.
Arguments all_rules {G R A K Sg T} _ _ _ _ _.
Arguments substitution {G R A K Sg T} _.
Arguments superior {G R A K Sg T} _ _ _ _ _ _ _ _ _ _.

Print Assumptions order.
Print Assumptions identity.
Print Assumptions compose.
Print Assumptions progress.
Print Assumptions depth_bound.
Print Assumptions bounded_witness.
