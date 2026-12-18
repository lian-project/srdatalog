From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Import ProviderV1.
Import ListNotations.

(* The packet lists exclusive ends. A batch must make progress and take
   exactly the selected width, unless fewer rows remain. *)
Fixpoint check (rows width start : nat) (ends : list nat) : bool :=
  match ends with
  | [] => start =? rows
  | stop :: rest =>
      (start <? stop) && (stop =? start + Nat.min width (rows - start)) &&
      check rows width stop rest
  end.

(* Enumerate the rows actually visited, independently of the plan. *)
Fixpoint expand (start : nat) (ends : list nat) : list nat :=
  match ends with
  | [] => []
  | stop :: rest => seq start (stop - start) ++ expand stop rest
  end.

Fixpoint fits (rows width start : nat) (ends : list nat) : Prop :=
  match ends with
  | [] => start = rows
  | stop :: rest =>
      start < stop /\ stop - start = Nat.min width (rows - start) /\
      fits rows width stop rest
  end.

Lemma check_sound rows width start ends : check rows width start ends = true ->
    expand start ends = seq start (rows - start) /\ fits rows width start ends.
Proof.
  revert start. induction ends as [|stop rest IH]; intro start; cbn [check expand fits].
  - rewrite Nat.eqb_eq. intros ->. now rewrite Nat.sub_diag.
  - rewrite !andb_true_iff, Nat.ltb_lt, Nat.eqb_eq.
    intros [[Hlt Hstop] Hrest]. destruct (IH stop Hrest) as [E F].
    split.
    + rewrite E. replace (rows - start) with (stop - start + (rows - stop)) by lia.
      rewrite seq_app. now replace (start + (stop - start)) with stop by lia.
    + split; [exact Hlt|]. split; [lia|exact F].
Qed.

(* Any partition can cover the rows. Only a partition that also fits the
   selected plan is eligible for emission. *)
Definition covers rows ends := expand 0 ends = seq 0 rows /\ NoDup (expand 0 ends).

Definition Input : Stage nat := {| artifact := nat; realizes := eq |}.
Definition Packet : Stage nat := {| artifact := list nat; realizes := covers |}.

Definition accept (_ : nat) := true.
Definition check_packet ends (p : nat * nat) := check (fst p) (snd p) 0 ends.
Definition implements rows (p : nat * nat) ends := fits rows (snd p) 0 ends.
Definition emit (_ : nat) (p : nat * nat) (ends : list nat) := Some (fst p, ends).

Section Provider.
  (* Fix the requested width, not the algorithm that produces the packet.
     Validation includes the positivity guaranteed by Rust's NonZeroUsize. *)
  Variable width : nat.
  Variable produce : unit -> nat * nat -> option (list nat).

  Definition Plan : Stage nat :=
    {| artifact := (nat * nat)%type;
       realizes := fun rows p => rows = fst p /\ width = snd p /\ 0 < width |}.
  Definition validate rows (p : nat * nat) :=
    (rows =? fst p) && (width =? snd p) && (0 <? width).

  Definition Output : Stage nat :=
    {| artifact := (nat * list nat)%type;
       realizes := fun rows out => rows = fst out /\ 0 < width /\
         covers rows (snd out) /\ fits rows width 0 (snd out) |}.

  Theorem provider_laws : @Backend.Laws nat unit Input Plan Packet Output
      tt accept validate produce check_packet emit implements.
  Proof.
    constructor.
    - intros rows x p -> _ H. unfold validate in H.
      rewrite !andb_true_iff, !Nat.eqb_eq, Nat.ltb_lt in H.
      destruct H as [[R W] P]. exact (conj R (conj W P)).
    - intros rows p ends [-> _] _ H. unfold check_packet in H.
      destruct (check_sound _ _ _ _ H) as [E F]. rewrite Nat.sub_0_r in E.
      split; [|exact F]. split; [exact E|]. rewrite E. apply seq_NoDup.
    - intros rows x p ends out _ _ [R [W P]] C F E. injection E as <-.
      split; [exact R|]. split; [exact P|]. split; [exact C|]. rewrite W. exact F.
  Qed.

  Variable select : nat -> option (nat * nat).
  Definition lower := @Backend.compose nat unit Input Plan Packet Output
    tt accept select validate produce check_packet emit.

  Theorem lower_sound rows count ends : lower rows = Some (count, ends) ->
      rows = count /\ 0 < width /\ covers rows ends /\ fits rows width 0 ends.
  Proof.
    exact (@Backend.preservation nat unit Input Plan Packet Output
      tt accept select validate produce check_packet emit implements
      provider_laws rows rows (count, ends) eq_refl).
  Qed.
End Provider.

Print Assumptions check_sound.
Print Assumptions provider_laws.
Print Assumptions lower_sound.
