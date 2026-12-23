From Stdlib Require Import List Relations.Relation_Operators Relations.Operators_Properties.
From Calculus Require GroupMemo.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The domain supplies a budget, not a filter. Only reachable keys need
   coverage, and repetitions in any of the input lists are harmless. *)
Definition closure {K : Type} (eqK : forall x y : K, {x = y} + {x <> y})
    (domain : list K) (children : K -> list K) (roots : list K) : list K :=
  fst (GroupMemo.walk eqK children (length domain) [] roots).

Theorem closure_nodup {K : Type} eqK (domain : list K) children roots :
    NoDup (closure eqK domain children roots).
Proof.
  pose proof (GroupMemo.expansion_trace eqK children roots (length domain)) as T.
  unfold closure. destruct (GroupMemo.walk _ _ _ _ _) as [ks done]. exact (proj1 T).
Qed.

Theorem closure_exact {K : Type} eqK (domain : list K) children roots :
    (forall k, GroupMemo.reachable children roots k -> In k domain) ->
    forall x, In x (closure eqK domain children roots) <-> GroupMemo.reachable children roots x.
Proof.
  intro C. destruct (proj2 (GroupMemo.cutoff eqK children roots (length domain))
    (ex_intro _ domain (conj (le_n _) C))) as [ks E].
  destruct (GroupMemo.coverage _ _ _ _ _ E) as [_ [_ H]].
  unfold GroupMemo.explore in E. unfold closure.
  destruct (GroupMemo.walk _ _ _ _ _) as [xs []]; [|discriminate].
  now injection E as <-.
Qed.

(* Source starts at the first edge. The start itself is reached exactly
   when a nonempty path returns to it, including a self-loop. *)
Theorem source_exact {K : Type} eqK (domain : list K) (children : K -> list K) start :
    (forall k, GroupMemo.reachable children (children start) k -> In k domain) ->
    forall x, In x (closure eqK domain children (children start)) <->
      clos_trans K (fun a b => In b (children a)) start x.
Proof.
  intros C x. rewrite closure_exact by exact C. split.
  - intro R. induction R as [k I|k y _ IH I].
    + now apply t_step.
    + apply t_trans with k; [exact IH|now apply t_step].
  - intro P. apply clos_trans_tn1 in P. induction P; eauto using GroupMemo.seed, GroupMemo.step.
Qed.

(* A requirement set can describe ONE observation, not a conjunction of
   independent observations. More requested information implies less
   freedom to change the states. No distributivity over unions is assumed. *)
Section Joint.
  Context {K A B X Y : Type} (R : (K -> Prop) -> A -> B -> Prop)
    (back : (K -> Prop) -> K -> Prop)
    (left : A -> X -> A) (right : B -> Y -> B) (matches : X -> Y -> Prop).
  Hypothesis weaken : forall D E : K -> Prop, (forall k, D k -> E k) ->
    forall s t, R E s t -> R D s t.
  Hypothesis advance : forall D s t x y, matches x y -> R (back D) s t ->
    R D (left s x) (right t y).

  Theorem joint_simulation (D : K -> Prop) (stable : forall k, back D k -> D k)
      xs ys : Forall2 matches xs ys ->
      forall s t, R D s t -> R D (fold_left left xs s) (fold_left right ys t).
  Proof.
    induction 1 as [|x y xs ys M _ IH]; intros s t H; [exact H|].
    apply IH, advance; [exact M|]. exact (weaken _ _ stable s t H).
  Qed.
End Joint.

Section Scope.
  Context {K : Type} (eqK : forall x y : K, {x = y} + {x <> y})
    (domain : list K) (children : K -> list K) (roots : list K).
  Hypothesis cover : forall k, GroupMemo.reachable children roots k -> In k domain.
  Local Notation keys := (closure eqK domain children roots).

  Definition scope (keep : K -> Prop) :=
    (forall k, In k roots -> keep k) /\
    (forall k x, keep k -> In x (children k) -> keep x).

  (* Least under the declared edges, not among all observations that
     happen to suffice for a particular update function. *)
  Theorem closure_least : scope (fun k => In k keys) /\
      forall keep, scope keep -> forall k, In k keys -> keep k.
  Proof.
    pose proof (closure_exact eqK domain children roots cover) as E. split.
    - split.
      + intros k I. now apply E, GroupMemo.seed.
      + intros k x R I. apply E. apply GroupMemo.step with k; [now apply E|exact I].
    - intros keep [S T] k R. apply E in R. induction R; eauto.
  Qed.

  (* The two implementations may have different state representations.
     A common sequence of actions need only respect the local relations. *)
  Theorem closure_simulation {A B Action : Type} (R : K -> A -> B -> Prop)
      (left : A -> Action -> A) (right : B -> Action -> B) :
      (forall k s t a, R k s t -> (forall x, In x (children k) -> R x s t) ->
        R k (left s a) (right t a)) ->
      forall actions s t, (forall k, In k keys -> R k s t) ->
        forall k, In k roots -> R k (fold_left left actions s) (fold_left right actions t).
  Proof.
    destruct closure_least as [[S T] _]. intros U actions s t H k I.
    set (all := fun (D : K -> Prop) a b => forall i, D i -> R i a b).
    set (back := fun (D : K -> Prop) j => D j \/ exists i, D i /\ In j (children i)).
    assert (M : Forall2 eq actions actions) by (induction actions; auto).
    refine (joint_simulation all back left right eq _ _ (fun i => In i keys) _
              actions actions M s t H k (S k I)).
    - intros D E L a b J i P. exact (J i (L i P)).
    - intros D a b x y -> J i P. apply U; [apply J; now left|].
      intros j C. apply J. right. now exists i.
    - intros j [J|[i [P C]]]; [exact J|exact (T i j P C)].
  Qed.
End Scope.

Print Assumptions closure_nodup.
Print Assumptions closure_exact.
Print Assumptions source_exact.
Print Assumptions closure_least.
Print Assumptions joint_simulation.
Print Assumptions closure_simulation.
