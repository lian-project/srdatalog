(* An order analysis does not issue executable steps. Decode the complete
   order from source coordinates, replay it and check its projection back.
   Theorems quantify over the proposed order, not over a fixed optimizer. *)
From Stdlib Require Import List PeanoNat Sorting.Permutation.
From Calculus Require Replay AtomOrder.
Import ListNotations.
Unset Implicit Arguments.

Section Policy.
  Variables q required : AtomOrder.query.
  Variables priority : list nat.
  Variables source : nat -> nat.
  Variables resolve : nat -> option nat.
  Hypothesis numbering : Permutation (seq 0 (length q)) priority.
  Hypothesis inverse : forall i, In i priority -> resolve (source i) = Some i.

  Fixpoint decode (ids : list nat) := match ids with
    | [] => Some []
    | x :: xs => match resolve x with
      | Some i => option_map (cons i) (decode xs)
      | None => None end end.
  Definition accept ids := match decode ids with
    | None => None
    | Some hints => match Replay.admit q required priority hints with
      | Some xs => if list_eq_dec Nat.eq_dec (map source xs) ids then Some xs else None
      | None => None end end.

  Lemma roundtrip xs : incl xs priority -> decode (map source xs) = Some xs.
  Proof.
    induction xs as [|i xs IH]; intro H; [reflexivity|].
    cbn [map decode]. rewrite inverse by (apply H; now left).
    rewrite IH by (intros j J; apply H; now right). reflexivity.
  Qed.

  (* A complete order also mentions the checks. A forced read leaves its
     hint behind until pull discards that already consumed occurrence. *)
  Lemma skip p old xs : (forall i, In i old -> ~ In i p) ->
      Replay.pull p (old ++ xs) = Replay.pull p xs.
  Proof.
    induction old as [|i rest IH]; intro D; [reflexivity|]. cbn [app Replay.pull].
    destruct (in_dec Nat.eq_dec i p); [exfalso; now apply (D i (or_introl eq_refl))|].
    apply IH. intros j J. apply D. now right.
  Qed.
  Lemma self_replay b p xs : Replay.legal q required b p xs -> NoDup p ->
      forall old, (forall i, In i old -> ~ In i p) -> Replay.follows q required b p (old ++ xs) xs.
  Proof.
    induction 1 as [b|b p i xs F L IH|b p i xs F I C L IH]; intros N old D; [exact I| |].
    - pose proof (proj1 (Replay.forced _ _ _ _ _ F)) as I.
      pose proof (Replay.removed i p I) as P. apply (Permutation_NoDup P) in N.
      inversion N as [|? ? X R]; subst. cbn [Replay.follows]. rewrite F.
      replace (old ++ i :: xs) with ((old ++ [i]) ++ xs) by now rewrite <- app_assoc.
      apply IH; [exact R|]. intros j J. apply in_app_iff in J as [J|[<-|[]]]; [|exact X].
      intro H. apply (D j J), (Permutation_in j (Permutation_sym P)). now right.
    - pose proof (Replay.removed i p I) as P. apply (Permutation_NoDup P) in N.
      inversion N as [|? ? X R]; subst. cbn [Replay.follows]. rewrite F.
      exists xs. split.
      + rewrite skip by exact D. cbn [Replay.pull]. destruct (in_dec Nat.eq_dec i p); tauto.
      + apply (IH R []); intros j J; contradiction.
  Qed.
  Theorem exact_order ids xs : accept ids = Some xs <->
      Replay.legal q required [] priority xs /\ map source xs = ids.
  Proof.
    unfold accept. split.
    - destruct (decode ids) as [h|]; [|discriminate].
      destruct (Replay.admit _ _ _ _) as [ys|] eqn:E; [|discriminate].
      destruct (list_eq_dec _ _ _) as [Q|]; [|discriminate]. injection 1 as <-.
      apply Replay.exact_replay in E. tauto.
    - intros [L <-]. pose proof (Replay.permutation _ _ _ _ _ L) as P.
      rewrite roundtrip by (intros i; apply (Permutation_in i (Permutation_sym P))).
      assert (N : NoDup priority) by (apply (Permutation_NoDup numbering), seq_NoDup).
      assert (E : Replay.admit q required priority xs = Some xs).
      { apply Replay.exact_replay. split; [exact L|]. apply (self_replay _ _ _ L N []); intros i J; contradiction. }
      rewrite E. destruct (list_eq_dec _ _ _); congruence.
  Qed.
  Theorem preservation ids xs db env : accept ids = Some xs ->
      (AtomOrder.execute q db env (AtomOrder.full (length q)) xs <->
       Forall (AtomOrder.holds q db env) (seq 0 (length q))).
  Proof.
    intro E. apply exact_order in E as [L _]. rewrite AtomOrder.access.
    pose proof (Permutation_trans numbering (Replay.permutation _ _ _ _ _ L)) as P.
    split; [apply (Permutation_Forall (Permutation_sym P))|apply (Permutation_Forall P)].
  Qed.
End Policy.

(* Source positions may have gaps and may not be in normalized order. *)
Definition fixture ids := accept [[0;1];[0;1];[0;2]] [[];[];[]] [0;1;2]
  (fun i => nth i [7;2;9] 0)
  (fun x => find (fun i => Nat.eqb (nth i [7;2;9] 0) x) [0;1;2]) ids.

Print Assumptions exact_order.
Print Assumptions preservation.
