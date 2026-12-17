From Stdlib Require Import List PeanoNat Sorting.Permutation.
From Calculus Require Symbolic.
Import ListNotations.
Unset Implicit Arguments.

(* Relation, is-delta, key length, and the entire ordered column list.
   Provider labels are opaque to replay; placement legality is separate. *)
Definition address := (nat * bool * nat * list nat)%type.
Definition address_eq (x y : address) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition distinct (xs : list address) : {NoDup xs} + {~ NoDup xs}.
Proof.
  induction xs as [|x xs IH]; [left; constructor|].
  destruct (in_dec address_eq x xs), IH;
    [right|right|left|right]; rewrite NoDup_cons_iff; tauto.
Defined.

Definition assignment := list (address * nat).
Fixpoint collect (saved : assignment) (layouts : list address) : option (list nat) :=
  match layouts with
  | [] => Some []
  | k :: ks =>
      match Symbolic.lookup address_eq k saved with
      | Some p => option_map (cons p) (collect saved ks)
      | None => None
      end
  end.

Definition replay (saved : assignment) (layouts : list address) :=
  if Nat.eq_dec (length layouts) (length saved) then
    if distinct layouts then
      if distinct (map fst saved) then collect saved layouts else None
    else None
  else None.

Definition matches (saved : assignment) k p := In (k,p) saved.
Lemma collect_exact saved (N : NoDup (map fst saved)) layouts ps :
    collect saved layouts = Some ps <-> Forall2 (matches saved) layouts ps.
Proof.
  revert ps. induction layouts as [|k ks IH]; intro ps; cbn [collect].
  - split; [intros H; injection H as <-; constructor|intros H; now inversion H].
  - split.
    + destruct (Symbolic.lookup address_eq k saved) as [p|] eqn:L; [|discriminate].
      destruct (collect saved ks) as [qs|] eqn:C; [|discriminate].
      intro H. injection H as <-. constructor.
      * now apply (Symbolic.lookup_entry address_eq k saved N).
      * now apply IH.
    + intro H. inversion H as [|? p ? qs M F]; subst.
      apply (Symbolic.lookup_entry address_eq k saved N) in M.
      now rewrite M, (proj2 (IH qs) F).
Qed.

Lemma collect_total saved (N : NoDup (map fst saved)) layouts :
    incl layouts (map fst saved) -> exists ps, collect saved layouts = Some ps.
Proof.
  induction layouts as [|k ks IH]; intro I; [now exists []|].
  apply incl_cons_inv in I as [K I]. apply in_map_iff in K as [[a p] [E M]].
  cbn in E. subst a. apply (Symbolic.lookup_entry address_eq k saved N) in M.
  destruct (IH I) as [ps P]. exists (p :: ps). cbn [collect]. now rewrite M, P.
Qed.

(* Equal size and successful lookups suffice for exact coverage only
   because the requested addresses are distinct. *)
Definition exact_domain (saved : assignment) layouts :=
  NoDup layouts /\ Permutation layouts (map fst saved).

Theorem replay_exact saved layouts ps : replay saved layouts = Some ps <->
    exact_domain saved layouts /\ Forall2 (matches saved) layouts ps.
Proof.
  unfold replay, exact_domain. split.
  - destruct (Nat.eq_dec _ _) as [L|]; [|discriminate].
    destruct (distinct layouts) as [D|]; [|discriminate].
    destruct (distinct (map fst saved)) as [N|]; [|discriminate].
    intro H. apply (collect_exact saved N) in H. split; [split; [exact D|]|exact H].
    apply NoDup_Permutation_bis; [exact D|now rewrite length_map, L|].
    clear L D. induction H as [|k p ks ps M _ IH]; [apply incl_nil_l|].
    apply incl_cons; [exact (in_map fst _ _ M)|exact IH].
  - intros [[D P] F]. pose proof (Permutation_NoDup P D) as N.
    apply Permutation_length in P. rewrite length_map in P.
    destruct (Nat.eq_dec _ _), (distinct layouts), (distinct (map fst saved));
      try contradiction. now apply (collect_exact saved N).
Qed.

Theorem replay_total saved layouts : exact_domain saved layouts ->
    exists ps, replay saved layouts = Some ps.
Proof.
  intros [D P]. pose proof (Permutation_NoDup P D) as N.
  destruct (collect_total saved N layouts (fun k => Permutation_in k P)) as [ps C].
  exists ps. apply replay_exact. split; [now split|now apply (collect_exact saved N)].
Qed.

Theorem replay_rejects saved layouts : replay saved layouts = None <->
    ~ (NoDup layouts /\ NoDup (map fst saved) /\
       forall k, In k layouts <-> In k (map fst saved)).
Proof.
  split.
  - intros E [D [N I]]. assert (H : exact_domain saved layouts).
    { split; [exact D|now apply NoDup_Permutation]. }
    destruct (replay_total saved layouts H) as [ps P]. congruence.
  - intro H. destruct (replay saved layouts) as [ps|] eqn:E; [|reflexivity].
    apply replay_exact in E as [[D P] _]. exfalso. apply H.
    split; [exact D|]. split; [exact (Permutation_NoDup P D)|].
    intro k. split; [exact (Permutation_in k P)|exact (Permutation_in k (Permutation_sym P))].
Qed.

Theorem replay_permuted saved layouts ps saved' layouts' :
    replay saved layouts = Some ps -> Permutation saved saved' -> Permutation layouts layouts' ->
    exists qs, replay saved' layouts' = Some qs /\ Forall2 (matches saved) layouts' qs.
Proof.
  intros E S L. apply replay_exact in E as [[D P] _].
  assert (H : exact_domain saved' layouts').
  { split; [exact (Permutation_NoDup L D)|].
    transitivity layouts; [now symmetry|]. transitivity (map fst saved); [exact P|now apply Permutation_map]. }
  destruct (replay_total saved' layouts' H) as [qs Q]. exists qs. split; [exact Q|].
  apply replay_exact in Q as [_ F]. eapply Forall2_impl; [|exact F].
  intros k p. exact (Permutation_in (k,p) (Permutation_sym S)).
Qed.

Example mixed : replay [((0,false,1,[0;1]),2); ((0,false,1,[1;0]),1); ((0,true,1,[0;1]),0)]
    [(0,true,1,[0;1]); (0,false,1,[0;1]); (0,false,1,[1;0])] = Some [0;2;1].
Proof. reflexivity. Qed.

Print Assumptions replay_exact.
Print Assumptions replay_total.
Print Assumptions replay_rejects.
Print Assumptions replay_permuted.
Print Assumptions mixed.
