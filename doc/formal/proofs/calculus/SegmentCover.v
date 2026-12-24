From Stdlib Require Import List Arith Lia Sorting.Sorted.
Import ListNotations.

(* The two orders are independent: x and b are address codes; y and e
   are unsigned words. In particular y may be a wrapped arithmetic result.
   Lists are newest first, i.e. the reverse of the Rust append order. *)
Section Cover.
Variable top : nat.
Definition cell := (nat * nat * nat)%type.

Fixpoint hit (cs : list cell) (x y : nat) : Prop :=
  match cs with
  | [] => False
  | (lo,hi,p) :: rest => (lo <= x /\ x <= hi /\ y <= p) \/ hit rest x y
  end.

Definition extend (b e : nat) (cs : list cell) : list cell :=
  match cs with
  | [] => [(b,top,e)]
  | (lo,hi,p) :: rest =>
      if e <=? p then cs
      else if b =? lo then (lo,hi,e) :: rest
      else (b,top,e) :: (lo,b-1,p) :: rest
  end.

(* The last cell is open through top. Every earlier hit is strictly
   to its left and has an end no greater than the current peak. *)
Definition ready (b : nat) (cs : list cell) : Prop :=
  match cs with
  | [] => True
  | (lo,hi,p) :: rest => lo <= b /\ hi = top /\
      forall x y, hit rest x y -> x < lo /\ y <= p
  end.

Lemma extend_correct b e cs : ready b cs ->
  (forall next, b <= next -> ready next (extend b e cs)) /\
  (forall x y, x <= top ->
    (hit (extend b e cs) x y <-> (b <= x /\ y <= e) \/ hit cs x y)).
Proof.
  destruct cs as [|[[lo hi] p] rest]; cbn.
  - intuition lia.
  - intros [Hlo [Hhi Hrest]]. subst hi.
    destruct (e <=? p) eqn:E.
    + apply Nat.leb_le in E. cbn. split.
      * intros. repeat split; try lia; eapply Hrest; eassumption.
      * intros. intuition lia.
    + apply Nat.leb_gt in E. destruct (b =? lo) eqn:B.
      * apply Nat.eqb_eq in B. subst b. cbn. split.
        -- intros next Hnext. split; [lia|]. split; [reflexivity|].
           intros x y H. specialize (Hrest x y H). lia.
        -- intros. intuition lia.
      * apply Nat.eqb_neq in B. cbn. split.
        -- intros next Hnext. split; [lia|]. split; [reflexivity|].
           intros x y [H|H]; [lia|]. specialize (Hrest x y H). lia.
        -- intros. intuition lia.
Qed.

Definition build (s : list (nat * nat)) :=
  fold_right (fun be => extend (fst be) (snd be)) [] s.

Theorem segment_cover s limit :
  Sorted (fun a b : nat * nat => fst b <= fst a) s ->
  HdRel (fun a b : nat * nat => fst b <= fst a) (limit,0) s ->
  ready limit (build s) /\
  forall x y, x <= top -> (hit (build s) x y <->
    exists b e, In (b,e) s /\ b <= x /\ y <= e).
Proof.
  revert limit. induction s as [|[b e] s IH]; intros limit Hs Hl.
  - cbn. split; [exact I|]. firstorder.
  - inversion Hs as [|? ? Htail Hhead]; subst.
    inversion Hl; subst. assert (Hbl : b <= limit) by assumption.
    assert (Hready : HdRel (fun a b : nat * nat => fst b <= fst a) (b,0) s).
    { inversion Hhead; subst; constructor; assumption. }
    destruct (IH b Htail Hready) as [Hr Hq].
    destruct (extend_correct b e (build s) Hr) as [Hnext Hhit].
    split; [apply Hnext; exact Hbl|]. intros x y Hx.
    replace (build ((b,e)::s)) with (extend b e (build s)) by reflexivity.
    rewrite Hhit, Hq by assumption. cbn.
    split.
    + intros [H|[i [j [Hin H]]]].
      * exists b,e. auto.
      * exists i,j. auto.
    + intros [i [j [[Heq|Hin] H]]].
      * inversion Heq; subst. auto.
      * right. exists i,j. auto.
Qed.
End Cover.

Print Assumptions segment_cover.
