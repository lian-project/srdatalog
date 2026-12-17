(* Positive full-atom reads only. Occurrence numbers, not relation names,
   identify pending work. The body is in source order; columns are variables.
   A state is a subset. Bound variables and usable key columns are derived,
   never supplied by a schedule. *)
From Stdlib Require Import List PeanoNat Bool Lia Sorting.Permutation.
From Calculus Require Residual.
Import ListNotations.
Unset Implicit Arguments.
Module R := Residual.

Fixpoint mask (n : nat) : Type :=
  match n with 0 => unit | S m => (bool * mask m)%type end.
Fixpoint masks (n : nat) : list (mask n) :=
  match n with
  | 0 => [tt]
  | S m => let tail := masks m in map (pair true) tail ++ map (pair false) tail
  end.
Fixpoint full (n : nat) : mask n :=
  match n with 0 => tt | S m => (true,full m) end.
Definition mask_eq (n : nat) (x y : mask n) : {x = y} + {x <> y}.
Proof.
  revert x y. induction n as [|n IH]; cbn; intros x y; decide equality; apply Bool.bool_dec.
Defined.
Lemma complete n (x : mask n) : In x (masks n).
Proof.
  induction n as [|n IH]; [destruct x; now left|]. destruct x as [b t]. cbn [masks].
  apply in_or_app. destruct b; [left|right]; now apply in_map.
Qed.
Lemma state_count n : length (masks n) = 2 ^ n.
Proof.
  induction n; [reflexivity|]. cbn [masks Nat.pow]. rewrite length_app, !length_map, IHn. lia.
Qed.
Fixpoint pending (n : nat) : mask n -> list nat :=
  match n with
  | 0 => fun _ => []
  | S m => fun s => let rest := map S (pending m (snd s)) in if fst s then 0 :: rest else rest
  end.
Fixpoint clear_at (n : nat) : mask n -> nat -> mask n :=
  match n with
  | 0 => fun _ _ => tt
  | S m => fun s i => match i with
    | 0 => (false,snd s) | S j => (fst s, clear_at m (snd s) j) end
  end.
Lemma initial n : pending n (full n) = seq 0 n.
Proof.
  induction n; [reflexivity|]. cbn. rewrite IHn. f_equal. apply seq_shift.
Qed.
Lemma remove_one n (s : mask n) i : In i (pending n s) ->
    Permutation (pending n s) (i :: pending n (clear_at n s i)).
Proof.
  revert s i. induction n as [|n IH]; intros s i I; [contradiction|].
  destruct s as [b t]. destruct b; cbn in *.
  - destruct I as [<-|I]; [reflexivity|]. apply in_map_iff in I as [j [<- J]].
    eapply Permutation_trans; [apply perm_skip; apply Permutation_map; exact (IH t j J)|].
    apply perm_swap.
  - apply in_map_iff in I as [j [<- J]]. exact (Permutation_map S (IH t j J)).
Qed.

Definition query := list (list nat).
Definition contains (l : list nat) x := if in_dec Nat.eq_dec x l then true else false.
Definition vars (q : query) i := nth i q [].
Definition bound (q : query) (p : list nat) :=
  flat_map (vars q) (filter (fun i => negb (contains p i)) (seq 0 (length q))).
Definition columns (q : query) p i :=
  let held := bound q p in let vs := vars q i in
  filter (fun c => contains held (nth c vs 0)) (seq 0 (length vs)).

(* I2 drains a ready check first. This fragment uses source position to
   break simultaneous filter ties. I3 gives connected introductions priority.
   A pin restricts the resulting language, never bypasses either condition. *)
Definition choices (q : query) (p : list nat) :=
  let held := bound q p in
  match find (fun i => forallb (contains held) (vars q i)) p with
  | Some i => [i]
  | None => match filter (fun i => existsb (contains held) (vars q i)) p with
    | [] => p | connected => connected end
  end.
Lemma pending_choice q p i : In i (choices q p) -> In i p.
Proof.
  unfold choices. destruct (find _ p) as [j|] eqn:F.
  - intros [<-|[]]. exact (proj1 (find_some _ _ F)).
  - destruct (filter _ p) eqn:L; [auto|]. rewrite <- L. intros I. now apply filter_In in I.
Qed.
Definition policy := list nat -> nat -> bool.
Definition estimate := list nat -> nat -> list nat -> nat.
Definition free : policy := fun _ _ => true.
Definition pin (q : query) (order : list nat) : policy := fun p i =>
  Nat.eqb (length q) (length order) &&
  match nth_error order (length q - length p) with Some j => Nat.eqb i j | None => false end.

Section Query.
  Context (q : query) (allow : policy) (cost : estimate).
  Local Notation n := (length q).
  Local Notation start := (full n).
  Definition problem : R.graph (mask n) :=
    {| R.states := masks n; R.equal := mask_eq n;
       R.final := fun s => match pending n s with [] => true | _ => false end;
       R.moves := fun s => let p := pending n s in filter (allow p) (choices q p);
       R.advance := clear_at n;
       R.charge := fun s i => let p := pending n s in cost p i (columns q p i) |}.
  Definition solve := R.plan problem start.
  Definition run := R.run problem start.
  Definition orders := R.paths problem n start.
  Lemma residual s xs w : R.run problem s xs = Some w -> Permutation (pending n s) xs.
  Proof.
    revert s w. induction xs as [|i xs IH]; intros s w E; cbn [R.run] in E.
    - change ((if match pending n s with [] => true | _ => false end then Some 0 else None) = Some w) in E.
      destruct (pending n s); [reflexivity|discriminate].
    - destruct (in_dec Nat.eq_dec i (R.moves problem s)) as [I|]; [|discriminate].
      destruct (R.run problem (R.advance problem s i) xs) as [v|] eqn:F; [|discriminate].
      apply filter_In in I as [J _]. eapply Permutation_trans.
      + apply remove_one, (pending_choice q _ i J).
      + apply perm_skip. exact (IH _ _ F).
  Qed.
  Theorem permutation xs w : run xs = Some w -> Permutation (seq 0 n) xs.
  Proof. intro E. rewrite <- initial. exact (residual start xs w E). Qed.
  Theorem all_orders xs : In xs orders <-> exists w, run xs = Some w.
  Proof.
    unfold orders. rewrite R.enumerated. split; [tauto|]. intros [w W].
    pose proof (Permutation_length (permutation xs w W)) as L. rewrite length_seq in L.
    split; [lia|now exists w].
  Qed.
  Theorem minimum d xs w : solve = Some (d,(xs,w)) ->
      run xs = Some w /\ forall ys v, run ys = Some v -> w <= v.
  Proof.
    intro E. split; [exact (R.sound problem start d (xs,w) E)|].
    exact (R.optimal problem (complete n) start d (xs,w) E).
  Qed.
  Theorem no_order : solve = None <-> forall xs, ~ In xs orders.
  Proof.
    unfold solve. rewrite (R.impossible problem (complete n) start).
    split.
    - intros H xs I. apply all_orders in I as [w E]. exact (H xs w E).
    - intros H xs w E. apply (H xs), all_orders. now exists w.
  Qed.

  (* Set semantics at a whole valuation. A physical lookup may return
     false positives: the residual full tuple test is mandatory. A scan
     is the special case of the empty key. *)
  Variable db : nat -> list (list nat).
  Variable env : nat -> nat.
  Definition tuple i := map env (vars q i).
  Definition holds i := In (tuple i) (db i).
  Definition project (ks row : list nat) := map (fun k => nth k row 0) ks.
  Definition bucket i ks := filter (fun row => if list_eq_dec Nat.eq_dec
    (project ks (tuple i)) (project ks row) then true else false) (db i).
  Lemma exact_key i ks : In (tuple i) (bucket i ks) <-> holds i.
  Proof.
    unfold bucket,holds. rewrite filter_In. destruct (list_eq_dec _ _ _); [tauto|congruence].
  Qed.
  Fixpoint execute (s : mask n) xs : Prop :=
    match xs with
    | [] => True
    | i :: rest => In (tuple i) (bucket i (columns q (pending n s) i)) /\ execute (clear_at n s i) rest
    end.
  Lemma access s xs : execute s xs <-> Forall holds xs.
  Proof.
    revert s. induction xs as [|i xs IH]; intro s; cbn [execute].
    - split; constructor.
    - rewrite exact_key, IH. split; [intros [? ?]; now constructor|intros H; now inversion H].
  Qed.
  Theorem answers d xs w : solve = Some (d,(xs,w)) ->
      (execute start xs <-> Forall holds (seq 0 n)).
  Proof.
    intro W. rewrite access. pose proof (permutation xs w (proj1 (minimum d xs w W))) as E.
    split; intro F; [apply (Permutation_Forall (Permutation_sym E))|apply (Permutation_Forall E)]; exact F.
  Qed.
End Query.

Print Assumptions state_count.
Print Assumptions remove_one.
Print Assumptions permutation.
Print Assumptions all_orders.
Print Assumptions minimum.
Print Assumptions no_order.
Print Assumptions exact_key.
Print Assumptions answers.
