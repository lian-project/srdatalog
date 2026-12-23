From Stdlib Require Import List Bool PeanoNat Lia Arith.Wf_nat.
Import ListNotations.
Unset Implicit Arguments.

(* A trace names positions in the original rule list, not in a shrinking
   queue. Facts are sets: duplicates and presentation order are immaterial. *)
Definition rule := (list nat * list nat)%type.

Definition closed (rules : list rule) (known : list nat) :=
  forall r, In r rules -> incl (fst r) known -> incl (snd r) known.

Definition model rules seed known := incl seed known /\ closed rules known.
Definition least rules seed known := model rules seed known /\
  forall other, model rules seed other -> incl known other.

Definition covers (xs known : list nat) :=
  forallb (fun x => existsb (Nat.eqb x) known) xs.

Definition violation known (r : rule) :=
  covers (fst r) known && negb (covers (snd r) known).

Fixpoint replay (rules : list rule) (known trace : list nat) : option (list nat) :=
  match trace with
  | [] => Some known
  | i :: rest =>
      match nth_error rules i with
      | Some r => if covers (fst r) known then replay rules (snd r ++ known) rest else None
      | None => None
      end
  end.

Definition check (rules : list rule) (seed trace result : list nat) : bool :=
  match replay rules seed trace with
  | None => false
  | Some reached => covers reached result && covers result reached &&
      match find (violation result) rules with None => true | Some _ => false end
  end.

Lemma covers_spec xs known : covers xs known = true <-> incl xs known.
Proof.
  unfold covers, incl. rewrite forallb_forall. split; intros H x I.
  - specialize (H x I). apply existsb_exists in H as [y [Y E]].
    now rewrite (proj1 (Nat.eqb_eq _ _) E).
  - apply existsb_exists. exists x. split; [now apply H|apply Nat.eqb_refl].
Qed.

Lemma violation_spec known r : violation known r = true <->
    incl (fst r) known /\ ~ incl (snd r) known.
Proof.
  unfold violation. rewrite andb_true_iff, negb_true_iff, <- !covers_spec.
  now destruct (covers (snd r) known); intuition discriminate.
Qed.

Lemma closed_spec rules known : find (violation known) rules = None <-> closed rules known.
Proof.
  split.
  - intros E r I P. pose proof (find_none _ _ E r I) as N.
    unfold violation in N. rewrite (proj2 (covers_spec _ _) P) in N.
    now apply covers_spec, negb_false_iff.
  - intro C. destruct (find (violation known) rules) as [r|] eqn:E; [|reflexivity].
    apply find_some in E as [I V]. apply violation_spec in V as [P N].
    exfalso. exact (N (C r I P)).
Qed.

Theorem check_spec rules seed trace result : check rules seed trace result = true <->
    exists reached, replay rules seed trace = Some reached /\
      incl reached result /\ incl result reached /\ closed rules result.
Proof.
  unfold check. destruct (replay rules seed trace) as [known|].
  - assert (C : (match find (violation result) rules with None => true | Some _ => false end)
                = true <-> closed rules result).
    { rewrite <- closed_spec. destruct (find (violation result) rules); intuition discriminate. }
    rewrite !andb_true_iff, !covers_spec, C. split.
    + intros [[L R] H]. exists known. auto.
    + intros [reached [E [L [R H]]]]. inversion E; subst. auto.
  - split; [discriminate|intros [reached [E _]]; discriminate].
Qed.

(* Each accepted prefix extends the seed and stays inside every model.
   Replaying a redundant rule is harmless; quiescence is a separate test. *)
Lemma replay_bounds rules seed trace reached : replay rules seed trace = Some reached ->
    incl seed reached /\ forall other, model rules seed other -> incl reached other.
Proof.
  revert seed. induction trace as [|i rest IH]; intros seed E.
  - inversion E; subst. split; [apply incl_refl|intros other [S0 _]; exact S0].
  - cbn [replay] in E. destruct (nth_error rules i) as [r|] eqn:R; [|discriminate].
    destruct (covers (fst r) seed) eqn:P; [|discriminate]. apply covers_spec in P.
    destruct (IH _ E) as [L U]. split.
    + eapply incl_tran; [apply incl_appr, incl_refl|exact L].
    + intros other [S0 C]. apply U. split; [|exact C]. apply incl_app; [|exact S0].
      apply (C r (nth_error_In _ _ R)). now apply incl_tran with seed.
Qed.

Theorem check_sound rules seed trace result : check rules seed trace result = true ->
    least rules seed result.
Proof.
  intro H. apply check_spec in H as [reached [E [L [R C]]]].
  destruct (replay_bounds _ _ _ _ E) as [S0 U]. split.
  - split; [now apply incl_tran with reached|exact C].
  - intros other M. apply incl_tran with reached; [exact R|now apply U].
Qed.

(* A fired rule need not be revisited, even after new seeds arrive: all
   its conclusions are already present in every extension of the state. *)
Definition pending (rules : list rule) (known : list nat) (todo : list rule) :=
  forall r, In r rules -> In r todo \/ incl (snd r) known.

Theorem restart rules seed state todo extra result :
    least rules seed state -> incl todo rules -> pending rules state todo ->
    (least todo (state ++ extra) result <-> least rules (seed ++ extra) result).
Proof.
  intros [[S0 _] U] Sub P.
  assert (E : forall other, model todo (state ++ extra) other <-> model rules (seed ++ extra) other).
  { intro other. unfold model. split; intros [L C]; apply incl_app_inv in L as [L X].
    - split.
      + apply incl_app; [now apply incl_tran with state|exact X].
      + intros r I B. destruct (P r I) as [T|T].
        * exact (C r T B).
        * now apply incl_tran with state.
    - split.
      + apply incl_app; [apply U; now split|exact X].
      + intros r I. exact (C r (Sub r I)). }
  unfold least. split; intros [M B]; split; [now apply E| |now apply E|];
    intros other O; apply B; now apply E.
Qed.

Corollary check_restart rules seed trace state extra next result :
    check rules seed trace state = true -> check rules (state ++ extra) next result = true ->
    least rules (seed ++ extra) result.
Proof.
  intros H K. apply (proj1 (restart rules seed state rules extra result
    (check_sound _ _ _ _ H) (incl_refl _) (fun r I => or_introl I))).
  exact (check_sound _ _ _ _ K).
Qed.

(* Construct a trace by repairing any violated rule. The list of pending
   obligations shrinks by one position, including when rules coincide. *)
Lemma saturating_trace rules seed todo : pending rules seed todo ->
    exists trace reached, length trace <= length todo /\
      replay rules seed trace = Some reached /\ closed rules reached.
Proof.
  remember (length todo) as n eqn:B. revert seed todo B.
  induction n as [n IH] using lt_wf_ind. intros seed todo B P.
  destruct (find (violation seed) rules) as [r|] eqn:E.
  - apply find_some in E as [I V]. apply violation_spec in V as [Body Missing].
    destruct (P r I) as [T|T]; [|contradiction].
    apply in_split in T as [lefts [rights T]]. subst todo.
    assert (D : length (lefts ++ rights) < n).
    { rewrite length_app in B |- *. cbn in B. lia. }
    assert (Q : pending rules (snd r ++ seed) (lefts ++ rights)).
    { intros s S0. destruct (P s S0) as [J|J].
      - apply in_app_iff in J as [J|[J|J]].
        + left. apply in_app_iff. now left.
        + subst s. right. apply incl_appl, incl_refl.
        + left. apply in_app_iff. now right.
      - right. now apply incl_appr. }
    destruct (IH _ D _ _ eq_refl Q) as [trace [reached [L [R C]]]].
    apply In_nth_error in I as [i Index]. exists (i :: trace), reached.
    split; [cbn; lia|]. cbn [replay]. rewrite Index, (proj2 (covers_spec _ _) Body). auto.
  - exists [], seed. split; [cbn; lia|]. split; [reflexivity|now apply closed_spec].
Qed.

Theorem check_complete rules seed result : least rules seed result ->
    exists trace, length trace <= length rules /\ check rules seed trace result = true.
Proof.
  intros [M U]. destruct (saturating_trace rules seed rules (fun r I => or_introl I))
    as [trace [reached [L [R C]]]].
  destruct (replay_bounds _ _ _ _ R) as [S0 B]. exists trace. split; [exact L|].
  apply check_spec. exists reached. split; [exact R|]. split; [now apply B|].
  split; [apply U; now split|exact (proj2 M)].
Qed.

Print Assumptions check_spec.
Print Assumptions check_sound.
Print Assumptions restart.
Print Assumptions check_restart.
Print Assumptions saturating_trace.
Print Assumptions check_complete.
