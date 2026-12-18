From Stdlib Require Import List Bool Sorting.Permutation.
From Calculus Require Import Partition.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A bag of occurrences, not a set of values. In particular, different
   occurrences can have equal keys, equal payloads or equal witnesses. *)
Section Exchange.
  Context {A B C : Type}.

  Lemma per_input (f g : A -> list C) xs :
      (forall x, In x xs -> Permutation (f x) (g x)) ->
      Permutation (flat_map f xs) (flat_map g xs).
  Proof.
    induction xs as [|x xs IH]; cbn; intro H; [constructor|].
    apply Permutation_app; [apply H; auto|apply IH; auto].
  Qed.

  (* One prefix feeding many sinks, or one key feeding many payloads.
     C may include the sink identity. All sinks see the same snapshot. *)
  Theorem exchange (emit : A -> B -> list C) xs ys :
      Permutation (flat_map (fun x => flat_map (emit x) ys) xs)
                  (flat_map (fun y => flat_map (fun x => emit x y) xs) ys).
  Proof.
    induction xs as [|x xs IH].
    - induction ys; cbn; auto.
    - cbn. eapply Permutation_trans; [apply Permutation_app_head; exact IH|].
      clear IH. induction ys as [|y ys IH]; cbn; [constructor|].
      rewrite <- !app_assoc. apply Permutation_app_head.
      rewrite app_assoc. eapply Permutation_trans.
      + apply Permutation_app_tail, Permutation_app_comm.
      + rewrite <- app_assoc. now apply Permutation_app_head.
  Qed.
End Exchange.

Section Grouping.
  Context {R K W O : Type} (dec : forall x y : K, {x = y} + {x <> y})
          (key : R -> K) (work : K -> list W) (emit : R -> W -> list O).
  Definition keys (rows : list R) := nodup dec (map key rows).
  Definition matches (k : K) (r : R) := if dec k (key r) then true else false.
  Definition fiber k rows := filter (matches k) rows.
  Definition direct rows := flat_map (fun r => flat_map (emit r) (work (key r))) rows.
  Definition grouped rows := flat_map (fun k =>
    flat_map (fun w => flat_map (fun r => emit r w) (fiber k rows)) (work k)) (keys rows).

  Lemma one_key rows r : In r rows ->
      filter (fun k => matches k r) (keys rows) = [key r].
  Proof.
    intro H. assert (D : NoDup (filter (fun k => matches k r) (keys rows)))
      by apply NoDup_filter, NoDup_nodup.
    assert (E : forall k, In k (filter (fun k => matches k r) (keys rows)) <-> k = key r).
    { intro k. unfold keys, matches. rewrite filter_In, nodup_In.
      destruct (dec k (key r)) as [->|N]; [split; auto using in_map|intuition discriminate]. }
    destruct (filter _ _) as [|k ks]; [specialize (E (key r)); cbn in E; tauto|].
    inversion D as [|? ? N _]; subst. assert (K0 : k = key r) by (apply E; now left).
    subst k. destruct ks as [|a rest]; [reflexivity|].
    assert (a = key r) by (apply E; right; now left). subst a. exfalso. apply N. now left.
  Qed.

  Lemma selected {A : Type} (p : A -> bool) (f : A -> list O) xs :
      flat_map f (filter p xs) = flat_map (fun a => if p a then f a else []) xs.
  Proof. induction xs as [|a xs IH]; cbn; [reflexivity|]. destruct (p a); cbn; now rewrite IH. Qed.

  (* DL-KeyFactorization and DL-RejoinPayload. The fiber can be carried
     or read back by key. Either way it must enumerate the original rows.
     Only work is independent of the payload; emit can inspect both. *)
  Theorem factor rows : Permutation (grouped rows) (direct rows).
  Proof.
    unfold grouped, direct. eapply Permutation_trans.
    - apply per_input. intros k _. apply (exchange (fun w r => emit r w)).
    - unfold fiber. set (f := fun k r => if matches k r then flat_map (emit r) (work k) else []).
      eapply Permutation_trans with (l' := flat_map (fun k => flat_map (f k) rows) (keys rows)).
      + apply per_input. intros k _. rewrite selected. reflexivity.
      + eapply Permutation_trans; [apply exchange|]. apply per_input. intros r H.
        unfold f. rewrite <- (selected (fun k => matches k r) (fun k => flat_map (emit r) (work k))).
        rewrite one_key by exact H. cbn. now rewrite app_nil_r.
  Qed.

  (* A cache of witnesses can be substituted before an arbitrary pure
     continuation exactly when it preserves the bag at every read. *)
  Theorem cache_exact (read : R -> list W) :
      (forall r, Permutation (work (key r)) (read r)) <->
      (forall rows (sink : R -> W -> list W),
        Permutation (flat_map (fun r => flat_map (sink r) (work (key r))) rows)
                    (flat_map (fun r => flat_map (sink r) (read r)) rows)).
  Proof.
    split.
    - intros E rows sink. apply per_input. intros r _.
      pose proof (distribute (sink r) (read r) [work (key r)]) as D.
      unfold partitions in D. cbn in D. rewrite app_nil_r in D. now apply D.
    - intros E r. specialize (E [r] (fun _ w => [w])). cbn in E.
      assert (I : forall xs : list W, flat_map (fun w => [w]) xs = xs)
        by (intro xs; induction xs; cbn; congruence).
      now rewrite !app_nil_r, !I in E.
  Qed.
End Grouping.

Section Projection.
  Context {A B : Type} (by_key : A -> list B).
  (* Grouping without restoring multiplicities is a different law. This
     also permits a union of distinct output sets over join witnesses. *)
  Theorem union_support xs ys :
      (forall a, In a xs <-> In a ys) -> forall b,
      In b (flat_map by_key xs) <-> In b (flat_map by_key ys).
  Proof.
    intros E b. rewrite !in_flat_map. split; intros [a [H V]]; exists a; split; [now apply E|assumption|now apply E|assumption].
  Qed.

  Theorem distinct_keys (dec : forall x y : A, {x = y} + {x <> y}) xs :
      forall b, In b (flat_map by_key (nodup dec xs)) <-> In b (flat_map by_key xs).
  Proof. apply union_support. intro a. apply nodup_In. Qed.
End Projection.

(* Two equal occurrences refute bag equality. A single representative
   cannot restore two different payloads, even under set observation. *)
Example distinct_changes_bag : ~ Permutation (flat_map (fun _ => [true]) [false; false]) [true].
Proof. intro P. apply Permutation_length in P. discriminate. Qed.
Example representative_loses_payload :
    In true (flat_map (fun p => [p]) [false; true]) /\ ~ In true [false].
Proof. cbn. intuition discriminate. Qed.

Print Assumptions exchange.
Print Assumptions one_key.
Print Assumptions factor.
Print Assumptions cache_exact.
Print Assumptions union_support.
Print Assumptions distinct_keys.
Print Assumptions distinct_changes_bag.
Print Assumptions representative_loses_payload.
