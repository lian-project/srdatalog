From Stdlib Require Import List Bool PeanoNat Lia Sorting.Sorted.
Import ListNotations.
Unset Implicit Arguments.

(* One bucket of the inverted graph. Each premise position contributes
   its rule ID; the conclusions do not affect subscription. *)
Fixpoint subscribers_from (base : nat) (rules : list (list nat * list nat)) (x : nat) :=
  match rules with
  | [] => []
  | (ps, _) :: rest => repeat base (count_occ Nat.eq_dec ps x) ++
                       subscribers_from (S base) rest x
  end.

Lemma copies j n i : count_occ Nat.eq_dec (repeat j n) i =
    if Nat.eq_dec j i then n else 0.
Proof. induction n; cbn; destruct (Nat.eq_dec j i); auto. Qed.

Lemma subscribers_before base rules x i : i < base ->
    count_occ Nat.eq_dec (subscribers_from base rules x) i = 0.
Proof.
  revert base. induction rules as [|[ps cs] rules IH]; intros base H; [reflexivity|].
  cbn [subscribers_from]. rewrite count_occ_app, copies, IH by lia.
  destruct (Nat.eq_dec base i); lia.
Qed.

Theorem subscriber_count base rules x i :
    count_occ Nat.eq_dec (subscribers_from base rules x) (base + i) =
    match nth_error rules i with
    | Some (ps, _) => count_occ Nat.eq_dec ps x
    | None => 0
    end.
Proof.
  revert base i. induction rules as [|[ps cs] rules IH]; intros base [|i];
    cbn [subscribers_from nth_error]; try reflexivity.
  - rewrite Nat.add_0_r, count_occ_app, copies, subscribers_before by lia.
    destruct (Nat.eq_dec base base); lia.
  - rewrite count_occ_app, copies, Nat.add_succ_r.
    destruct (Nat.eq_dec base (S (base + i))); [lia|]. exact (IH (S base) i).
Qed.

Fixpoint missing (known ps : list nat) :=
  match ps with
  | [] => 0
  | x :: rest => if in_dec Nat.eq_dec x known then missing known rest
                 else S (missing known rest)
  end.

Lemma missing_zero known ps : missing known ps = 0 <-> incl ps known.
Proof.
  induction ps as [|x ps IH]; [split; [intros _ y H; contradiction|reflexivity]|].
  cbn [missing]. destruct (in_dec Nat.eq_dec x known) as [H|H].
  - rewrite IH. split; [now apply incl_cons|]. intros I y Y. apply I. now right.
  - split; [discriminate|]. intros I. exfalso. apply H, I. now left.
Qed.

Lemma missing_fresh known ps x : ~ In x known ->
    missing known ps = count_occ Nat.eq_dec ps x + missing (x :: known) ps.
Proof.
  intro F. induction ps as [|y ps IH]; [reflexivity|]. cbn [missing count_occ].
  destruct (Nat.eq_dec y x) as [->|N].
  - destruct (in_dec Nat.eq_dec x known); [contradiction|].
    destruct (in_dec Nat.eq_dec x (x :: known)) as [H|H]; [lia|].
    exfalso. apply H. now left.
  - destruct (in_dec Nat.eq_dec y known) as [K|K],
      (in_dec Nat.eq_dec y (x :: known)) as [H|H]; try lia.
    + exfalso. apply H. now right.
    + destruct H; congruence.
Qed.

(* Project a bucket traversal onto one counter. None denotes an attempted
   decrement at zero. The second result counts actual queue insertions,
   so two insertions cannot be hidden by set semantics. *)
Fixpoint deliver (i : nat) (ids : list nat) (n : nat) : option (nat * nat) :=
  match ids with
  | [] => Some (n, 0)
  | j :: rest =>
      if Nat.eq_dec j i then
        match n with
        | 0 => None
        | S r => match deliver i rest r with
                 | None => None
                 | Some (m, k) => Some (m, if r =? 0 then S k else k)
                 end
        end
      else deliver i rest n
  end.

Definition crossing n m := if (0 <? n) && (m =? 0) then 1 else 0.

Lemma deliver_exact i ids n m : n = count_occ Nat.eq_dec ids i + m ->
    deliver i ids n = Some (m, crossing n m).
Proof.
  revert n. induction ids as [|j ids IH]; intros n E; subst n.
  - destruct m; reflexivity.
  - cbn [deliver count_occ]. destruct (Nat.eq_dec j i).
    + cbn [Nat.add]. rewrite (IH _ eq_refl).
      destruct (count_occ Nat.eq_dec ids i), m; reflexivity.
    + apply IH. reflexivity.
Qed.

Definition learn (known : list nat) x :=
  if in_dec Nat.eq_dec x known then known else x :: known.

Definition notify rules i known x n :=
  if in_dec Nat.eq_dec x known then Some (n, 0)
  else deliver i (subscribers_from 0 rules x) n.

Lemma already_known rules i known x n : In x known ->
    learn known x = known /\ notify rules i known x n = Some (n, 0).
Proof. unfold learn, notify. destruct (in_dec Nat.eq_dec x known); auto; contradiction. Qed.

Theorem notify_exact rules i ps cs known x : nth_error rules i = Some (ps, cs) ->
    let n := missing known ps in
    let m := missing (learn known x) ps in
    m <= n /\ notify rules i known x n = Some (m, crossing n m).
Proof.
  intro R. unfold learn, notify. destruct (in_dec Nat.eq_dec x known) as [H|H].
  - split; [apply Nat.le_refl|]. destruct (missing known ps); reflexivity.
  - pose proof (subscriber_count 0 rules x i) as C. rewrite R in C. cbn [Nat.add] in C.
    pose proof (missing_fresh known ps x H) as E. split; [lia|].
    apply deliver_exact. now rewrite C.
Qed.

(* Before the first fact, only unconditional rules are queued. A pop
   transfers the single insertion from pending to fired, never resetting
   the counter. Facts may come from seeds, reads, or any rule output. *)
Definition at_zero n := if n =? 0 then 1 else 0.
Definition agenda_ok known ps n pending fired :=
  n = missing known ps /\ pending + fired = at_zero n.

Theorem agenda_initial ps :
    agenda_ok [] ps (length ps) (at_zero (length ps)) 0 /\
    (at_zero (length ps) = 1 <-> ps = []).
Proof.
  split.
  - split; [induction ps; cbn; congruence|apply Nat.add_0_r].
  - destruct ps; cbn; intuition discriminate.
Qed.

Theorem ready_iff known ps n pending fired : agenda_ok known ps n pending fired ->
    (pending = 1 <-> fired = 0 /\ incl ps known).
Proof.
  intros [E B]. rewrite <- missing_zero, <- E. destruct n; cbn in B; lia.
Qed.

Theorem agenda_refinement rules i ps cs known x n pending fired :
    nth_error rules i = Some (ps, cs) -> agenda_ok known ps n pending fired ->
    exists m k, notify rules i known x n = Some (m, k) /\
      agenda_ok (learn known x) ps m (pending + k) fired /\
      (k = 1 <-> ~ incl ps known /\ incl ps (learn known x)).
Proof.
  intros R [E B]. pose proof (notify_exact rules i ps cs known x R) as [L D].
  subst n. do 2 eexists. split; [exact D|]. unfold agenda_ok. rewrite <- !missing_zero.
  destruct (missing known ps), (missing (learn known x) ps); cbn in *; lia.
Qed.

Theorem pop_ready known ps n fired : agenda_ok known ps n 1 fired ->
    fired = 0 /\ agenda_ok known ps n 0 1.
Proof.
  intros [E B]. split; [|split; [exact E|]]; destruct n; cbn in B |- *; lia.
Qed.

Theorem fired_stays_off rules i ps cs known x n pending :
    nth_error rules i = Some (ps, cs) -> agenda_ok known ps n pending 1 ->
    n = 0 /\ pending = 0 /\ notify rules i known x n = Some (0, 0) /\
    agenda_ok (learn known x) ps 0 0 1.
Proof.
  intros R A. destruct (agenda_refinement _ _ _ _ _ x _ _ _ R A)
    as [m [k [D [B _]]]]. destruct A as [_ A].
  assert (n = 0 /\ pending = 0) as [-> ->] by (destruct n; cbn in A; lia).
  assert (m = 0 /\ k = 0) as [-> ->] by (destruct m; destruct B; cbn in *; lia).
  auto.
Qed.

(* The remaining IDs may have holes where earlier rules were popped. *)
Theorem find_least_ready (ready : nat -> bool) ids i : StronglySorted le ids ->
    (find ready ids = Some i <-> In i ids /\ ready i = true /\
      forall j, In j ids -> ready j = true -> i <= j).
Proof.
  intro S. induction S as [|x ids S IH L]; cbn [find In].
  - split; [discriminate|tauto].
  - rewrite Forall_forall in L. destruct (ready x) eqn:X.
    + split.
      * intros E. inversion E; subst. repeat split; auto.
        intros j [<-|J] _; [apply Nat.le_refl|now apply L].
      * intros [[E|I] [_ M]]; [congruence|].
        specialize (M x (or_introl eq_refl) X). specialize (L i I). f_equal. lia.
    + rewrite IH. split.
      * intros [I [R M]]. repeat split; auto. intros j [<-|J] H; [congruence|auto].
      * intros [[E|I] [R M]]; [congruence|]. repeat split; auto.
Qed.

Print Assumptions subscriber_count.
Print Assumptions already_known.
Print Assumptions notify_exact.
Print Assumptions agenda_initial.
Print Assumptions ready_iff.
Print Assumptions agenda_refinement.
Print Assumptions pop_ready.
Print Assumptions fired_stays_off.
Print Assumptions find_least_ready.
