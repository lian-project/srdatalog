From Stdlib Require Import List PeanoNat Lia Classes.RelationClasses.
From Calculus Require Import Planning.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Section Dominance.
  Context {K : Type} (dec : forall x y : K, {x=y}+{x<>y}) (quote : K -> nat).
  Local Notation cost := (total dec quote).

  (* Siblings can pay for keys, never for local work. Only the distinct
     keys of the proposed replacement need to be quoted. *)
  Definition marginal (p : Work K) (paid : list K) :=
    fst p + list_sum (map (fun k => if in_dec dec k paid then 0 else quote k)
                          (nodup dec (snd p))).

  Definition dominates (p q : Work K) : bool := marginal p (snd q) <=? fst q.
  Definition strictly_dominates (p q : Work K) : bool := marginal p (snd q) <? fst q.

  Lemma marginal_total (p w : Work K) :
    cost (combine p w) = marginal p (snd w) + cost w.
  Proof.
    destruct p as [n ks]. induction ks as [|k ks IH].
    - unfold total, combine, marginal, list_sum. cbn [fst snd app nodup map fold_right]. lia.
    - change (combine (n,k::ks) w) with (combine (0,[k]) (combine (n,ks) w)).
      rewrite charge_once, IH. unfold marginal, list_sum. cbn [combine fst snd nodup].
      destruct (in_dec dec k (ks ++ snd w)) as [H|H]; rewrite in_app_iff in H;
        destruct (in_dec dec k ks); cbn [map fold_right];
        destruct (in_dec dec k (snd w)); try tauto; lia.
  Qed.

  Lemma marginal_decreases (p : Work K) paid more :
    marginal p (paid ++ more) <= marginal p paid.
  Proof.
    unfold marginal, list_sum. apply Nat.add_le_mono_l.
    induction (nodup dec (snd p)) as [|k ks IH]; cbn [map fold_right]; [lia|].
    destruct (in_dec dec k (paid ++ more)) as [H|H]; rewrite in_app_iff in H;
      destruct (in_dec dec k paid); try tauto; lia.
  Qed.

  Lemma cost_swap (p q w : Work K) :
    cost (combine p (combine q w)) = cost (combine q (combine p w)).
  Proof.
    apply total_extensional.
    - cbn [combine fst]. lia.
    - intro k. rewrite !combine_union. tauto.
  Qed.

  (* The largest possible cost difference is attained by a sibling that
     pays exactly q's keys. Cross-add to avoid truncated subtraction. *)
  Lemma worst_case (p q w : Work K) :
    cost (combine p w) + fst q <= marginal p (snd q) + cost (combine q w).
  Proof.
    pose proof (marginal_total q (combine p w)) as H.
    rewrite cost_swap, marginal_total in H. cbn [combine snd] in H.
    pose proof (marginal_decreases p (snd q) (snd w)). unfold marginal in *. lia.
  Qed.

  Lemma worst_case_attained (p q : Work K) :
    cost (combine p (0,snd q)) + fst q =
    marginal p (snd q) + cost (combine q (0,snd q)).
  Proof.
    assert (E : cost (combine q (0,snd q)) = cost q).
    { apply total_extensional.
      - cbn [combine fst]. lia.
      - intro k. rewrite combine_union. cbn [snd]. tauto. }
    rewrite E, marginal_total. cbn [snd]. unfold total. cbn [fst snd]. lia.
  Qed.

  Theorem dominates_exact p q : dominates p q = true <->
    forall w, cost (combine p w) <= cost (combine q w).
  Proof.
    unfold dominates. rewrite Nat.leb_le. split.
    - intros D w. pose proof (worst_case p q w). lia.
    - intro H. specialize (H (0,snd q)). pose proof (worst_case_attained p q). lia.
  Qed.

  Theorem strictly_dominates_exact p q : strictly_dominates p q = true <->
    forall w, cost (combine p w) < cost (combine q w).
  Proof.
    unfold strictly_dominates. rewrite Nat.ltb_lt. split.
    - intros D w. pose proof (worst_case p q w). lia.
    - intro H. specialize (H (0,snd q)). pose proof (worst_case_attained p q). lia.
  Qed.

  Theorem dominates_separating p q : dominates p q = false <->
    cost (combine q (0,snd q)) < cost (combine p (0,snd q)).
  Proof. unfold dominates. rewrite Nat.leb_gt. pose proof (worst_case_attained p q). lia. Qed.

  Theorem strictly_dominates_separating p q : strictly_dominates p q = false <->
    cost (combine q (0,snd q)) <= cost (combine p (0,snd q)).
  Proof. unfold strictly_dominates. rewrite Nat.ltb_ge. pose proof (worst_case_attained p q). lia. Qed.

  Theorem dominates_preorder : PreOrder (fun p q => dominates p q = true).
  Proof.
    constructor.
    - intro p. apply dominates_exact. intro w. reflexivity.
    - intros p q r H I. rewrite dominates_exact in H, I |- *.
      intro w. exact (Nat.le_trans _ _ _ (H w) (I w)).
  Qed.

  Theorem strictly_dominates_order : StrictOrder (fun p q => strictly_dominates p q = true).
  Proof.
    constructor.
    - intros p H. rewrite strictly_dominates_exact in H. exact (Nat.lt_irrefl _ (H zero)).
    - intros p q r H I. rewrite strictly_dominates_exact in H, I |- *.
      intro w. exact (Nat.lt_trans _ _ _ (H w) (I w)).
  Qed.

  Theorem dominates_combine p q r s :
    dominates p q = true -> dominates r s = true ->
    dominates (combine p r) (combine q s) = true.
  Proof.
    rewrite !dominates_exact. intros H I w. rewrite !combine_assoc.
    eapply Nat.le_trans; [apply H|]. rewrite (cost_swap q r w), (cost_swap q s w). apply I.
  Qed.

  Theorem strictly_dominates_combine p q r s :
    (strictly_dominates p q = true /\ dominates r s = true \/
     dominates p q = true /\ strictly_dominates r s = true) ->
    strictly_dominates (combine p r) (combine q s) = true.
  Proof.
    rewrite !strictly_dominates_exact, !dominates_exact. intros [[H I]|[H I]] w;
      rewrite !combine_assoc; specialize (H (combine r w)); specialize (I (combine q w));
      rewrite (cost_swap r q w), (cost_swap s q w) in I; lia.
  Qed.
End Dominance.

Print Assumptions marginal_total.
Print Assumptions worst_case.
Print Assumptions worst_case_attained.
Print Assumptions dominates_exact.
Print Assumptions strictly_dominates_exact.
Print Assumptions dominates_separating.
Print Assumptions strictly_dominates_separating.
Print Assumptions dominates_preorder.
Print Assumptions strictly_dominates_order.
Print Assumptions dominates_combine.
Print Assumptions strictly_dominates_combine.
