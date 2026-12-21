(* Closure of a propagation step R(k,x) :- R(k,y), E(y,x) from committed
   rows `seed`, when every entered point has one successor. The rows a
   committed row derives are the points of its path; pointer jumping
   enumerates each exactly once. *)
From Stdlib Require Import PeanoNat Lia.

Section PointerJumping.
  Context {K V : Type}.
  Variable edge : V -> V -> Prop.
  Variable seed : K -> V -> Prop.

  Definition relation := K -> V -> Prop.
  Definition closed (r : relation) :=
    (forall k x, seed k x -> r k x) /\
    (forall k y x, r k y -> edge y x -> r k x).
  Definition least (r : relation) := closed r /\
    forall q, closed q -> forall k x, r k x -> q k x.

  (* The point exactly n edges after x. *)
  Inductive iter : nat -> V -> V -> Prop :=
  | stay x : iter 0 x x
  | hop n x y z : iter n x y -> edge y z -> iter (S n) x z.

  Definition published k x := exists x0 n, seed k x0 /\ iter n x0 x.
  Definition fresh k x := exists x0 n, seed k x0 /\ iter (S n) x0 x.

  Theorem published_least : least published.
  Proof.
    split; [split|].
    - intros k x Hs. exists x, 0. split; [exact Hs|apply stay].
    - intros k y x [x0 [n [Hs I]]] E. exists x0, (S n). split; [exact Hs|].
      apply hop with y; assumption.
    - intros q [Seed Step] k x [x0 [n [Hs I]]]. induction I; eauto.
  Qed.

  Theorem closure_iff r (L : least r) k x : r k x <-> published k x.
  Proof.
    split; [apply (proj2 L published (proj1 published_least))|
            apply (proj2 published_least r (proj1 L))].
  Qed.

  Theorem closure_split r (L : least r) k x : r k x <-> seed k x \/ fresh k x.
  Proof.
    rewrite (closure_iff r L). split.
    - intros [x0 [[|n] [Hs I]]].
      + inversion I; subst. left. exact Hs.
      + right. exists x0, n. auto.
    - intros [Hs|[x0 [n [Hs I]]]].
      + exists x, 0. split; [exact Hs|apply stay].
      + exists x0, (S n). auto.
  Qed.

  (* A link of length a + b composes links of lengths a and b: one
     doubling launch turns every 2^i link into a 2^(i+1) link. *)
  Lemma iter_add a b x y z : iter a x y -> iter b y z -> iter (a + b) x z.
  Proof.
    intros I J. induction J as [y|n y u v J IH E].
    - rewrite Nat.add_0_r. exact I.
    - rewrite Nat.add_succ_r. apply hop with u; [apply IH; exact I|exact E].
  Qed.

  Lemma iter_split a b x z : iter (a + b) x z -> exists y, iter a x y /\ iter b y z.
  Proof.
    revert z. induction b as [|b IH]; intros z I.
    - rewrite Nat.add_0_r in I. exists z. split; [exact I|apply stay].
    - rewrite Nat.add_succ_r in I. inversion I as [|n u y w J E]; subst.
      destruct (IH y J) as [m [A B]]. exists m. split; [exact A|].
      apply hop with y; assumption.
  Qed.

  (* Function: checked on every committed point and every edge target. *)
  Definition entered x := (exists k, seed k x) \/ (exists w, edge w x).
  Hypothesis functional : forall x y z, entered x -> edge x y -> edge x z -> y = z.

  Lemma iter_entered n x y : entered x -> iter n x y -> entered y.
  Proof.
    intros H I. destruct I as [x|n x y z I E]; [exact H|right; exists y; exact E].
  Qed.

  Lemma iter_unique n x y z : entered x -> iter n x y -> iter n x z -> y = z.
  Proof.
    intros H I. revert z. induction I as [x|n x y w I IH E]; intros z J.
    - inversion J; reflexivity.
    - inversion J as [|m a b c J' E']; subst.
      pose proof (IH H b J') as Q. subst b.
      apply (functional y); [apply (iter_entered n x y H I)|exact E|exact E'].
  Qed.

  Definition terminal x := forall y, ~ edge x y.
  Definition root x r := exists n, iter n x r /\ terminal r.

  (* No point lies beyond the end of a path. *)
  Lemma iter_terminal n x r m y :
      entered x -> iter n x r -> terminal r -> iter m x y -> m <= n.
  Proof.
    intros H I Tr J. destruct (Nat.le_gt_cases m n) as [L|G]; [exact L|exfalso].
    replace m with (n + (1 + (m - n - 1))) in J by lia.
    destruct (iter_split _ _ _ _ J) as [u [A B]].
    assert (Q : u = r) by (apply (iter_unique n x u r H A I)). subst u.
    destruct (iter_split _ _ _ _ B) as [v [C _]].
    inversion C as [|? ? b ? C0 E]; subst. inversion C0; subst.
    exact (Tr _ E).
  Qed.

  Lemma iter_cycle d y t : iter d y y -> iter (t * d) y y.
  Proof.
    intro C. induction t as [|t IH]; [apply stay|].
    simpl. apply (iter_add d (t * d) y y y C IH).
  Qed.

  Lemma shorter_first n x r i j y :
      entered x -> iter n x r -> terminal r -> iter i x y -> iter j x y -> ~ i < j.
  Proof.
    intros H I Tr A B G.
    replace j with (i + (j - i)) in B by lia.
    destruct (iter_split _ _ _ _ B) as [u [A' C]].
    assert (Q : u = y) by (apply (iter_unique i x u y H A' A)). subst u.
    pose proof (iter_cycle (j - i) y (S n) C) as Loop.
    pose proof (iter_add _ _ _ _ _ A Loop) as Far.
    pose proof (iter_terminal n x r _ y H I Tr Far) as Bound.
    assert (S n <= S n * (j - i)) by (apply Nat.le_mul_r; lia).
    lia.
  Qed.

  (* Acyclic: a path that ends visits each of its points at one distance. *)
  Lemma distance_unique n x r i j y :
      entered x -> iter n x r -> terminal r -> iter i x y -> iter j x y -> i = j.
  Proof.
    intros H I Tr A B.
    pose proof (shorter_first n x r i j y H I Tr A B).
    pose proof (shorter_first n x r j i y H I Tr B A).
    lia.
  Qed.

  Lemma root_unique x r s : entered x -> root x r -> root x s -> r = s.
  Proof.
    intros H [n [I Tr]] [m [J Ts]].
    pose proof (iter_terminal n x r m s H I Tr J).
    pose proof (iter_terminal m x s n r H J Ts I).
    assert (Q : n = m) by lia. subst m. apply (iter_unique n x r s H I J).
  Qed.

  Lemma root_through x r i y : entered x -> root x r -> iter i x y -> root y r.
  Proof.
    intros H [n [I Tr]] J.
    pose proof (iter_terminal n x r i y H I Tr J) as L.
    replace n with (i + (n - i)) in I by lia.
    destruct (iter_split _ _ _ _ I) as [u [A B]].
    assert (Q : u = y) by (apply (iter_unique i x u y H A J)). subst u.
    exists (n - i). split; assumption.
  Qed.

  (* Two paths meet exactly when they end at the same root. *)
  Theorem meet_iff_root x0 x1 r s :
      entered x0 -> entered x1 -> root x0 r -> root x1 s ->
      (exists x i j, iter i x0 x /\ iter j x1 x) <-> r = s.
  Proof.
    intros E0 E1 R0 R1. split.
    - intros [x [i [j [I J]]]].
      apply (root_unique x); [apply (iter_entered i x0 x E0 I)|
        apply (root_through x0 r i x E0 R0 I)|apply (root_through x1 s j x E1 R1 J)].
    - intros <-. destruct R0 as [n [I _]], R1 as [m [J _]]. exists r, n, m. auto.
  Qed.

  (* Acyclic: every committed point's path ends. Disjoint: the committed
     rows of one key have distinct roots. *)
  Hypothesis ends : forall k x, seed k x -> exists r, root x r.
  Hypothesis disjoint :
    forall k x0 x1 r, seed k x0 -> seed k x1 -> root x0 r -> root x1 r -> x0 = x1.

  (* Enumerating (committed row, distance) writes every row once. *)
  Theorem written_once k x0 x1 i j x :
      seed k x0 -> seed k x1 -> iter i x0 x -> iter j x1 x -> x0 = x1 /\ i = j.
  Proof.
    intros S0 S1 I J.
    assert (E0 : entered x0) by (left; exists k; exact S0).
    assert (E1 : entered x1) by (left; exists k; exact S1).
    destruct (ends k x0 S0) as [r R0]. destruct (ends k x1 S1) as [s R1].
    assert (Q : r = s).
    { apply (proj1 (meet_iff_root x0 x1 r s E0 E1 R0 R1)). exists x, i, j. auto. }
    subst s. assert (Q : x0 = x1) by (apply (disjoint k x0 x1 r S0 S1 R0 R1)).
    subst x1. split; [reflexivity|]. destruct R0 as [n [P Tr]].
    apply (distance_unique n x0 r i j x E0 P Tr I J).
  Qed.

  (* The fresh rows are disjoint from the committed rows. *)
  Theorem fresh_uncommitted k x : fresh k x -> ~ seed k x.
  Proof.
    intros [x0 [n [S0 I]]] S1.
    destruct (written_once k x0 x (S n) 0 x S0 S1 I (stay x)) as [_ Q].
    discriminate Q.
  Qed.

  (* A committed row with a path of n edges owns exactly n fresh rows:
     the scan sizes its slice by the jumped length alone. *)
  Theorem slice k x0 r n i :
      seed k x0 -> iter n x0 r -> terminal r -> (exists x, iter i x0 x) <-> i <= n.
  Proof.
    intros S0 I Tr.
    assert (E0 : entered x0) by (left; exists k; exact S0). split.
    - intros [x J]. apply (iter_terminal n x0 r i x E0 I Tr J).
    - intro L. replace n with (i + (n - i)) in I by lia.
      destruct (iter_split _ _ _ _ I) as [u [A _]]. exists u. exact A.
  Qed.
End PointerJumping.

Print Assumptions published_least.
Print Assumptions closure_iff.
Print Assumptions closure_split.
Print Assumptions iter_add.
Print Assumptions iter_split.
Print Assumptions meet_iff_root.
Print Assumptions written_once.
Print Assumptions fresh_uncommitted.
Print Assumptions slice.
