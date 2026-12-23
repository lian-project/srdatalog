From Stdlib Require Import List Bool PeanoNat Lia Sorting.Sorted.
From Calculus Require Import ProjectionRules.
From Calculus Require ViewExtension LiveCounts.
Import ListNotations.
Unset Implicit Arguments.

(* None in a demand is presence, independent of any value column. None
   in an argument is anonymous: it neither joins nor supplies a head.
   All indices are zero-based. *)
Definition coordinate := (nat * option nat)%type.
Definition valid (widths : list nat) (t : coordinate) :=
  fst t < length widths /\
  match snd t with None => True | Some j => j < nth (fst t) widths 0 end.
Definition universe (widths : list nat) := flat_map (fun i =>
  map (pair i) (None :: map (@Some nat) (seq 0 (nth i widths 0))))
  (seq 0 (length widths)).

Lemma universe_spec widths t : In t (universe widths) <-> valid widths t.
Proof.
  destruct t as [i c]. unfold universe, valid. cbn [fst snd].
  rewrite in_flat_map. split.
  - intros [k [K I]]. apply in_seq in K. apply in_map_iff in I as [d [E I]].
    injection E as -> ->. split; [lia|]. destruct c as [j|]; [|constructor].
    destruct I as [E|I]; [discriminate|]. apply in_map_iff in I as [u [E U]].
    injection E as ->. apply in_seq in U. lia.
  - intros [B C]. exists i. split; [apply in_seq; lia|]. apply in_map.
    destruct c as [j|]; [right; apply in_map, in_seq; lia|now left].
Qed.

(* Demand transfers through one arm. Count positions in the entire body,
   including repeated arguments of the same read and duplicate reads.
   The query asks for its whole head; an individual producer obligation
   asks for at most one head position. Both also ask for all joins. *)
Definition needs q (outputs : list nat) (t : coordinate) :=
  exists args, In (fst t, args) (body q) /\
    match snd t with
    | None => True
    | Some j => exists x, nth_error args j = Some (Some x) /\
        (1 < LiveCounts.uses (ViewExtension.vars q) x \/ In x outputs)
    end.
Definition requested q (c : option nat) :=
  match c with None => [] | Some j => select [j] (head q) end.
Definition triggered (p : nat -> list clause) qs (D : coordinate -> Prop) t :=
  (exists q, In q qs /\ needs q (head q) t) \/
  (exists i c q, D (i,c) /\ In q (p i) /\ needs q (requested q c) t).
Definition demand_closed widths p qs D :=
  forall t, valid widths t -> triggered p qs D t -> D t.
Definition required widths p qs t :=
  forall D, demand_closed widths p qs D -> D t.

Lemma trigger_mono p qs (D E : coordinate -> Prop) : (forall t, D t -> E t) ->
    forall t, triggered p qs D t -> triggered p qs E t.
Proof.
  intros U t [H|[i [c [q [K H]]]]]; [now left|]. right. exists i, c, q. auto.
Qed.

Lemma required_closed widths p qs : demand_closed widths p qs (required widths p qs).
Proof.
  intros t B T D C. apply C; [exact B|].
  eapply trigger_mono; [|exact T]. intros x X. now apply X.
Qed.

Lemma required_valid widths p qs t : required widths p qs t -> valid widths t.
Proof. intro R. apply R. intros x B _. exact B. Qed.

Lemma required_presence widths p qs i c :
    required widths p qs (i,c) -> required widths p qs (i,None).
Proof.
  intros R D C. apply (R (fun t => D (fst t,None))).
  intros [k j] [K _] T. apply C; [now split|].
  destruct T as [[q [Q [args [A _]]]]|[n [d [q [N [Q [args [A _]]]]]]]].
  - left. exists q. split; [exact Q|]. exists args. now split.
  - right. exists n, None, q. split; [exact N|]. split; [exact Q|]. exists args. now split.
Qed.

Definition uses_column q outputs args (c : option nat) :=
  match c with
  | None => true
  | Some j => match nth_error args j with
    | Some (Some x) => (1 <? LiveCounts.uses (ViewExtension.vars q) x) ||
                         existsb (Nat.eqb x) outputs
    | _ => false
    end
  end.
Definition needsb q outputs (t : coordinate) := existsb (fun a =>
  (fst a =? fst t) && uses_column q outputs (snd a) (snd t)) (body q).

Lemma needs_spec q outputs t : needsb q outputs t = true <-> needs q outputs t.
Proof.
  unfold needsb, needs. rewrite existsb_exists.
  assert (A : forall args, uses_column q outputs args (snd t) = true <->
    match snd t with
    | None => True
    | Some j => exists x, nth_error args j = Some (Some x) /\
        (1 < LiveCounts.uses (ViewExtension.vars q) x \/ In x outputs)
    end).
  { intro args. unfold uses_column. destruct (snd t) as [j|]; [|tauto].
    destruct (nth_error args j) as [[x|]|];
      try (split; [discriminate|intros [y [E _]]; discriminate]).
    rewrite orb_true_iff, Nat.ltb_lt, existsb_exists. split.
    - intros [L|[y [Y E]]]; exists x; split; try reflexivity; [now left|].
      apply Nat.eqb_eq in E. right. now subst.
    - intros [y [E [L|Y]]]; injection E as <-; [now left|].
      right. exists x. now rewrite Nat.eqb_refl. }
  split.
  - intros [[i args] [I H]]. apply andb_true_iff in H as [E B].
    apply Nat.eqb_eq in E. cbn in E. subst i. exists args. split; [exact I|now apply A].
  - intros [args [I H]]. exists (fst t,args). split; [exact I|]. cbn [fst snd].
    now rewrite Nat.eqb_refl, andb_true_l, A.
Qed.

Section Saturate.
  Context (p : nat -> list clause) (qs : list clause).
  Definition enabled (known : list coordinate) t :=
    existsb (fun q => needsb q (head q) t) qs ||
    existsb (fun src => existsb (fun q => needsb q (requested q (snd src)) t)
                                (p (fst src))) known.

  Lemma enabled_spec known t : enabled known t = true <->
      triggered p qs (fun a => In a known) t.
  Proof.
    unfold enabled, triggered. rewrite orb_true_iff, !existsb_exists. split.
    - intros [[q [Q N]]|[[i c] [K H]]].
      + left. exists q. now apply needs_spec in N.
      + apply existsb_exists in H as [q [Q N]]. right. exists i, c, q.
        apply needs_spec in N. auto.
    - intros [[q [Q N]]|[i [c [q [K [Q N]]]]]].
      + left. exists q. now apply needs_spec in N.
      + right. exists (i,c). split; [exact K|]. apply existsb_exists. exists q.
        split; [exact Q|now apply needs_spec].
  Qed.

  (* Materialize a whole round at once. Each productive round removes at
     least one coordinate from pending; the empty round stops immediately. *)
  Fixpoint saturate fuel pending known :=
    match fuel with
    | 0 => known
    | S n => let '(fresh,rest) := partition (enabled known) pending in
             match fresh with [] => known | _ => saturate n rest (fresh ++ known) end
    end.

  Variable widths : list nat.
  Lemma saturation fuel pending known : length pending <= fuel ->
      (forall t, valid widths t <-> In t pending \/ In t known) ->
      (forall t, In t known -> required widths p qs t) ->
      forall t, In t (saturate fuel pending known) <-> required widths p qs t.
  Proof.
    revert pending known. induction fuel as [|n IH]; intros pending known B U K.
    - destruct pending; [|cbn in B; lia]. intro t. split; [apply K|].
      intro R. apply required_valid, U in R. now destruct R.
    - cbn [saturate]. destruct (partition (enabled known) pending) as [fresh rest] eqn:P.
      assert (L : length pending = length fresh + length rest) by
        (eapply partition_length; exact P).
      rewrite partition_as_filter in P. injection P as F G.
      assert (Y : forall t, In t fresh <-> In t pending /\ enabled known t = true)
        by (intro t; rewrite <- F; apply filter_In).
      destruct fresh as [|a fresh].
      + intro t. split; [apply K|]. intro R. apply (R (fun x => In x known)).
        intros x V T. apply U in V as [X|X]; [|exact X].
        exfalso. apply (proj2 (Y x)). split; [exact X|now apply enabled_spec].
      + apply IH; [cbn in L; lia| |].
        * intro t. rewrite U, in_app_iff, Y, <- G, filter_In, negb_true_iff.
          destruct (enabled known t); intuition congruence.
        * intros t H. apply in_app_iff in H as [H|H]; [|now apply K].
          apply Y in H as [X T]. apply required_closed; [apply U; now left|].
          apply (trigger_mono _ _ _ _ K). now apply enabled_spec.
  Qed.
End Saturate.

Definition coord_dec (a b : coordinate) : {a = b} + {a <> b}.
Proof. decide equality; decide equality; apply Nat.eq_dec. Defined.
Definition marked ds i c := if in_dec coord_dec (i,c) ds then true else false.
Definition infer (widths : list nat) (p : nat -> list clause) (qs : list clause)
    : list (nat * list nat) :=
  let all := universe widths in
  let ds := saturate p qs (length all) all [] in
  map (fun i => (i, filter (fun j => marked ds i (Some j)) (seq 0 (nth i widths 0))))
      (filter (fun i => marked ds i None) (seq 0 (length widths))).

Definition stores (out : list (nat * list nat)) (t : coordinate) :=
  exists cols, In (fst t,cols) out /\
    match snd t with None => True | Some j => In j cols end.

Theorem infer_exact widths p qs t :
    stores (infer widths p qs) t <-> required widths p qs t.
Proof.
  unfold infer, stores. set (all := universe widths).
  set (ds := saturate p qs (length all) all []).
  assert (M : forall i c, marked ds i c = true <-> required widths p qs (i,c)).
  { assert (U : forall x, valid widths x <-> In x all \/ In x []).
    { intro x. unfold all. rewrite universe_spec. cbn. tauto. }
    intros i c. unfold marked.
    rewrite <- (saturation p qs widths _ all [] (Nat.le_refl _) U (fun x H => match H with end)).
    fold ds. destruct (in_dec coord_dec (i,c) ds); intuition congruence. }
  destruct t as [i c]. cbn [fst snd]. split.
  - intros [cols [I C]]. apply in_map_iff in I as [k [E K]]. injection E as -> <-.
    destruct c as [j|].
    + apply filter_In in C as [_ H]. now apply M.
    + apply filter_In in K as [_ H]. now apply M.
  - intro R. pose proof (required_valid _ _ _ _ R) as [B V]. cbn [fst snd] in B, V.
    eexists. split; [apply in_map_iff; exists i; split; [reflexivity|]|].
    + apply filter_In. rewrite in_seq, M. split; [lia|now apply required_presence with c].
    + destruct c as [j|]; [|exact I]. rewrite filter_In, in_seq, M. split; [lia|exact R].
Qed.

Theorem infer_least widths p qs :
    demand_closed widths p qs (stores (infer widths p qs)) /\
    forall D, demand_closed widths p qs D -> forall t, stores (infer widths p qs) t -> D t.
Proof.
  split.
  - intros t B T. apply infer_exact, required_closed; [exact B|].
    eapply trigger_mono; [|exact T]. intros x H. now apply infer_exact.
  - intros D C t H. apply infer_exact in H. now apply H.
Qed.

Lemma filtered_order f n k : StronglySorted lt (filter f (seq k n)).
Proof.
  revert k. induction n as [|n IH]; intro k; cbn [seq filter]; [constructor|].
  destruct (f k); [constructor|apply IH]; [apply IH|].
  apply Forall_forall. intros j H. apply filter_In in H as [I _]. apply in_seq in I. lia.
Qed.

Theorem infer_sorted widths p qs :
    StronglySorted lt (map fst (infer widths p qs)) /\
    Forall (fun entry => StronglySorted lt (snd entry)) (infer widths p qs).
Proof.
  unfold infer. split.
  - rewrite map_map. cbn [fst]. rewrite map_id. apply filtered_order.
  - rewrite Forall_map, Forall_forall. intros i _. apply filtered_order.
Qed.

Print Assumptions infer_exact.
Print Assumptions infer_least.
Print Assumptions infer_sorted.
