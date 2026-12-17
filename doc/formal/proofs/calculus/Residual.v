(* Bellman's recurrence over a finite transition system. A state must
   determine ALL future feasibility and charges. In particular, a first-use
   fee generally requires the already-paid set to be part of the state. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Import Schedule.
From Calculus Require Import Deduction PlanSearch FiniteMemo DynamicProgramming.
Import ListNotations.
Unset Implicit Arguments.

Record graph (G : Type) := {
  states : list G;
  equal : forall x y : G, {x = y} + {x <> y};
  final : G -> bool;
  moves : G -> list nat;
  advance : G -> nat -> G;
  charge : G -> nat -> nat
}.
Arguments states {G} _.
Arguments equal {G} _ _ _.
Arguments final {G} _ _.
Arguments moves {G} _ _.
Arguments advance {G} _ _ _.
Arguments charge {G} _ _ _.

Definition result := (list nat * nat)%type.
Definition rule := option nat.
Definition prepend (i w : nat) (p : result) : result := (i :: fst p,w + snd p).
Definition unit_eq (x y : unit) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Fixpoint encode (xs : list nat) : derivation rule :=
  match xs with [] => node None [] | i :: is => node (Some i) [encode is] end.

Section Search.
  Context {G : Type} (P : graph G).

  (* Independent specification: execute the action sequence, not a tree. *)
  Fixpoint run (g : G) (xs : list nat) : option nat :=
    match xs with
    | [] => if final P g then Some 0 else None
    | i :: is => if in_dec Nat.eq_dec i (moves P g) then
        option_map (Nat.add (charge P g i)) (run (advance P g i) is) else None
    end.
  Definition valid g (p : result) := run g (fst p) = Some (snd p).

  Definition T : theory G rule result :=
    {| premises := fun g r => match r with
       | None => if final P g then Some [] else None
       | Some i => if in_dec Nat.eq_dec i (moves P g) then Some [advance P g i] else None end;
       conclude := fun g r xs => match r,xs with
       | None,[] => Some ([],0)
       | Some i,[p] => Some (prepend i (charge P g i) p)
       | _,_ => None end |}.
  Definition catalog : signature G rule result unit :=
    {| goals := states P; goal_eq := equal P; keys := [tt]; key_eq := unit_eq;
       key := fun _ _ => tt; rank := snd;
       rules := fun g => None :: map (@Some nat) (moves P g) |}.
  Local Notation D := (improves (better catalog)).
  Lemma cheaper g a b : D g a b <-> snd a <= snd b.
  Proof. rewrite order. cbn. intuition. Qed.

  Lemma local r : rule_sound T valid r.
  Proof.
    intros g gs xs a E H C. destruct r as [i|]; cbn in E.
    - destruct (in_dec Nat.eq_dec i (moves P g)) as [I|]; [|discriminate].
      injection E as <-. inversion H as [|? p ? ? V L]; subst. inversion L; subst.
      injection C as <-. unfold valid in *. cbn. destruct (in_dec Nat.eq_dec i (moves P g));
        [now rewrite V|contradiction].
    - destruct (final P g) eqn:F; [|discriminate]. injection E as <-. inversion H; subst.
      injection C as <-. unfold valid. cbn. now rewrite F.
  Qed.
  Theorem represent g xs w : run g xs = Some w -> replay T (encode xs) g = Some (xs,w).
  Proof.
    revert g w. induction xs as [|i is IH]; intros g w E; cbn in *.
    - destruct (final P g); [now injection E as <-|discriminate].
    - destruct (in_dec Nat.eq_dec i (moves P g)); [|discriminate].
      destruct (run (advance P g i) is) as [c|] eqn:V; [|discriminate].
      injection E as <-. now rewrite (IH _ _ V).
  Qed.
  Theorem characterization g xs w : collect T g (xs,w) <-> run g xs = Some w.
  Proof.
    split; [intros [d E]; exact (replay_sound T valid local d g _ E)|].
    intro E. exists (encode xs). now apply represent.
  Qed.
  Lemma substitution_law : compatible T D.
  Proof.
    intros g r gs xs ys b E L C. destruct r as [i|]; cbn in E.
    - destruct (in_dec Nat.eq_dec i (moves P g)); [|discriminate]. injection E as <-.
      inversion L as [|? p q ? ? ? U M]; subst. inversion M; subst.
      injection C as <-. exists (prepend i (charge P g i) p). split; [reflexivity|].
      apply cheaper in U. apply cheaper. cbn. lia.
    - destruct (final P g); [|discriminate]. injection E as <-. inversion L; subst.
      injection C as <-. exists ([],0). split; [reflexivity|apply identity].
  Qed.
  Hypothesis finite : forall g, In g (states P).
  Theorem lawful : laws catalog T.
  Proof.
    constructor.
    - exact finite.
    - intros. now left.
    - intros g [i|] gs E; [|now left]. cbn in E.
      destruct (in_dec Nat.eq_dec i (moves P g)); [right; now apply in_map|discriminate].
    - exact substitution_law.
    - intros g r gs xs a E C x I. destruct r as [i|]; destruct xs as [|u [|v vs]];
        try contradiction; try discriminate. injection C as <-.
      destruct I as [<-|[]]. cbn. lia.
  Qed.
  Definition any (_ : result) := true.
  Definition le_cost (p q : result) := snd p <=? snd q.
  Definition plan g := solve catalog T g any le_cost.
  Theorem sound g d p : plan g = Some (d,p) -> valid g p.
  Proof.
    intro W. exact (proj1 (proj2 (sound_solution catalog T g any le_cost valid local d p W))).
  Qed.
  Theorem optimal g d p : plan g = Some (d,p) ->
      forall xs w, run g xs = Some w -> snd p <= w.
  Proof.
    intros W xs w E. apply Nat.leb_le.
    change (le_cost p (xs,w) = true).
    eapply (exact_solution catalog T lawful g any le_cost); [| | | |exact W|apply characterization; exact E|reflexivity].
    - intros. reflexivity.
    - intros x y. unfold le_cost. rewrite !Nat.leb_le. lia.
    - intros x y z. unfold le_cost. rewrite !Nat.leb_le. lia.
    - intros x y H _. apply Nat.leb_le. now apply cheaper in H.
  Qed.
  Theorem impossible g : plan g = None <-> forall xs w, run g xs <> Some w.
  Proof.
    unfold plan. rewrite (infeasible catalog T lawful g any le_cost (fun _ _ _ H => H)).
    split.
    - intros H xs w V. apply (H (xs,w)); [now apply characterization|reflexivity].
    - intros H [xs w] C _. apply (H xs w). now apply characterization.
  Qed.

  (* An enumeration oracle for differential testing; NOT used by plan. *)
  Fixpoint paths (n : nat) (g : G) : list (list nat) :=
    (if final P g then [[]] else []) ++
    match n with
    | 0 => []
    | S k => flat_map (fun i => map (cons i) (paths k (advance P g i))) (moves P g)
    end.
  Theorem enumerated n g xs : In xs (paths n g) <->
      length xs <= n /\ exists w, run g xs = Some w.
  Proof.
    revert g xs. induction n as [|n IH]; intros g [|i is]; cbn [paths length run].
    - destruct (final P g); cbn.
      + split; intro; [split; [lia|now exists 0]|now left].
      + split; [contradiction|intros [_ [w W]]; discriminate].
    - split; [destruct (final P g); cbn; intuition discriminate|intros [L _]; lia].
    - rewrite in_app_iff. assert (Z : ~ In [] (flat_map
        (fun i => map (cons i) (paths n (advance P g i))) (moves P g))).
      { intro E. apply in_flat_map in E as [j [_ V]]. apply in_map_iff in V as [? [F _]]. discriminate. }
      destruct (final P g).
      + split; intro; [split; [lia|now exists 0]|left; now left].
      + split; [intros [F|F]; contradiction|intros [_ [w W]]; discriminate].
    - rewrite in_app_iff. split.
      + intros [B|B]; [destruct (final P g); cbn in B; intuition discriminate|].
        apply in_flat_map in B as [j [J V]]. apply in_map_iff in V as [ys [F I]].
        injection F as -> ->. apply IH in I as [L [w E]].
        split; [lia|]. destruct (in_dec Nat.eq_dec i (moves P g)); [|contradiction].
        exists (charge P g i + w). now rewrite E.
      + intros [L [w W]]. destruct (in_dec Nat.eq_dec i (moves P g)) as [I|]; [|discriminate].
        destruct (run (advance P g i) is) eqn:E; [|discriminate].
        right. apply in_flat_map. exists i. split; [exact I|]. apply in_map. apply IH. split; [lia|eauto].
  Qed.
End Search.

Print Assumptions characterization.
Print Assumptions lawful.
Print Assumptions sound.
Print Assumptions optimal.
Print Assumptions impossible.
Print Assumptions enumerated.
