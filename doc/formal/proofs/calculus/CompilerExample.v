From Stdlib Require Import List PeanoNat Bool Sorting.Permutation.
From Calculus Require Import Reschedule Layouts Positive.
From Calculus Require ClosureExample PhysicalExample.
Import ListNotations.
Module C := ClosureExample.
Module P := PhysicalExample.
Unset Implicit Arguments.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* A client dialect. Compute one head's membership by testing whether
   its list of enabled witnesses is nonempty. Fusion replaces allocation
   and a full traversal by a short-circuit existential. *)
Inductive Sort := request | witnesses | truth.
Definition data (a : Sort) : Type := match a with
  | request => (@State nat * nat)%type
  | witnesses => list (@Witness nat)
  | truth => bool end.
Inductive Op : Ty Sort -> Ty Sort -> Type :=
| expand : Op (atom request) (atom witnesses)
| nonempty : Op (atom witnesses) (atom truth)
| any : Op (atom request) (atom truth).
Definition test (v : data request) := P.enabled (fst (fst v)) (snd (fst v)).
Definition semantics a b (o : Op a b) : Val data a -> Val data b :=
  match o with
  | expand => fun v => filter (test v) (C.rules (snd v))
  | nonempty => fun ws => match ws with [] => false | _ => true end
  | any => fun v => existsb (test v) (C.rules (snd v))
  end.
Definition model : Model Op := {| carrier := data; denote := semantics |}.
Definition original := prim expand ;; prim nonempty.
Definition fused := prim any.
Inductive laws : Laws Op :=
  | fusion : laws (atom request) (atom truth) original fused.
Theorem model_laws : satisfies laws model.
Proof.
  intros a b p q D. destruct D. intro v.
  change ((match filter (test v) (C.rules (snd v)) with [] => false | _ => true end) =
          existsb (test v) (C.rules (snd v))).
  induction (C.rules (snd v)) as [|w ws IH]; [reflexivity|].
  cbn [filter existsb]. destruct (test v w); [reflexivity|exact IH].
Qed.

Definition input (s : @State nat) (x : nat) : Val (carrier model) (atom request) := (s,x).
Definition output (x : nat) (b : Val (carrier model) (atom truth)) := if b then [x] else [].
Definition logical := @source nat nat C.domain _ _ model (atom request) (atom truth) input output.
Definition entry := point logical original.
Definition driver := delta C.rules.

Theorem source_contract : Pipeline.realizes entry driver tt.
Proof.
  intros s t E D x. rewrite in_flat_map. unfold Realization.emit.
  assert (H : forall i, eval model original (input t i) = driver (fst s) (snd s) i).
  { intro i. rewrite (model_laws _ _ _ _ fusion (input t i)).
    change (existsb (P.enabled (fst t) (snd t)) (C.rules i) =
            existsb (P.enabled (fst s) (snd s)) (C.rules i)).
    induction (C.rules i) as [|w ws IH]; [reflexivity|].
    cbn [existsb]. now rewrite (P.extensional _ _ _ _ E D w), IH. }
  split.
  - intros [i [U V]]. rewrite H in V. unfold output in V.
    destruct (driver (fst s) (snd s) i) eqn:T; [|contradiction].
    destruct V as [<-|F]; [exact T|contradiction].
  - intro V. exists x. split.
    + destruct x as [|[|[|[|[|x]]]]]; cbn in V |- *; intuition discriminate.
    + rewrite H, V. now left.
Qed.

Definition rewrites : Script laws (atom request) (atom truth) original :=
  branch (rewriteBy (useLaw _ _ _ _ _ fusion)) (stay original).
Definition optimize : Pipeline entry logical :=
  invoke (@rewritePass nat nat C.domain _ _ model (atom request) (atom truth)
    input output original laws model_laws rewrites).

Definition bits : Access nat := {| storage := list bool; layout := bitmap; member := bitTest |}.
Definition array : Access nat := {| storage := list nat; layout := rows; member := linear |}.
Definition storagePlans : Pipeline entry (@access nat) :=
  alternative (invoke (supply bits)) (invoke (supply array)).
Definition fullPlans : Pipeline entry (@access nat) :=
  storagePlans >>> alternative (invoke (materialize P.evens)) identity.

Definition splitScan : Schedule nat nat := {| chunks := P.chunks; collect := nodup Nat.eq_dec |}.
Definition oneScan : Schedule nat nat := {| chunks := [C.domain]; collect := fun xs => xs |}.
Definition schedules : Pipeline entry (@scheduling nat nat C.domain) :=
  alternative
    (invoke (schedule C.domain splitScan P.partitioned (local_distinct Nat.eq_dec)))
    (invoke (schedule C.domain oneScan (Permutation.Permutation_refl C.domain) (fun _ _ => iff_refl _))).

(* The same access-path program occurs twice. The product chooses full
   and delta layouts independently; stage composition binds each combination
   to its own typed worker, admission operation and publication schedule. *)
Definition compiler : Pipeline entry (@target nat) :=
  fanout optimize (fanout (fanout fullPlans storagePlans) schedules) >>>
  invoke (@synchronize nat nat C.domain _ _ model (atom request) (atom truth) input output Nat.eq_dec) >>>
  alternative identity (invoke (reschedule sequential sequential)).
Definition plans := enumerate compiler tt.

(* An illustrative objective: fewest abstract scheduling steps for the
   load and first round. It ignores work inside atomic tasks, not a forecast
   of hardware time. Correctness below is quantified over ALL prices. *)
Definition overhead (c : Code nat) :=
  let t := init c [0] in ticks tt t + ticks tt (body c (result tt t)).

Theorem selected price prefix path c : complete price plans prefix = Some (path,c) ->
    follow plans path = Some c /\ executes driver c.
Proof.
  intro E. split; [exact (proj1 (optimal _ _ _ _ _ E))|].
  exact (planned compiler driver tt source_contract price prefix path c E).
Qed.

Theorem replayed path c : follow plans path = Some c -> executes driver c.
Proof. exact (manual compiler driver tt source_contract path c). Qed.

Definition automatic := recommend overhead plans.
Definition chosen := [takeRight;takeRight;takeLeft;takeLeft;takeLeft;takeRight].
Example winner : fst automatic = [takeLeft;takeLeft;takeRight;takeLeft;takeRight;takeLeft] /\
    base (snd automatic) = list bool /\ frontier (snd automatic) = list bool.
Proof. repeat split; reflexivity. Qed.
Example mixed : option_map fst (complete overhead plans [takeRight;takeRight;takeLeft]) =
    Some [takeRight;takeRight;takeLeft;takeLeft;takeRight;takeLeft].
Proof. reflexivity. Qed.
Example exact_manual : match follow plans chosen with
  | Some c => base c = (list nat * list nat)%type /\ frontier c = list bool
  | None => False end.
Proof. split; reflexivity. Qed.
Example reject_incomplete : follow plans [takeRight;takeRight;takeLeft] = None.
Proof. reflexivity. Qed.
Example reject_extra : complete overhead plans (chosen ++ [takeRight]) = None.
Proof. reflexivity. Qed.

(* Compare the same pipeline with only the final join interpretation
   changed. Different traces are expected, but the results must agree. *)
Example retimed : match follow plans chosen,
    follow plans [takeRight;takeRight;takeLeft;takeLeft;takeLeft;takeLeft] with
  | Some serial, Some parallel => overhead parallel < overhead serial
  | _, _ => False end.
Proof. repeat constructor. Qed.

Theorem from_seed path c (P0 : follow plans path = Some c) :
    exists w p, execute c C.domain [0] = Some w /\ least C.seed (derive C.rules) p /\
      equiv (observe c w) p /\ fst (snd w) = [].
Proof.
  apply (run_correct driver c (replayed path c P0) C.seed (derive C.rules) C.domain [0]
    (positive C.rules) (no_ground C.rules) (cover_delta C.rules) C.finite).
  split; [constructor; [intro H; inversion H|constructor]|]. intros [|x]; cbn; intuition congruence.
Qed.

(* Run the residual programs, without calling the planner inside a round. *)
Definition answer (c : Code nat) :=
  option_map (fun w => (filter (observe c w) C.domain, fst (snd w))) (execute c C.domain [0]).
Example different_representations :
  answer (snd automatic) = Some ([0;1;2;3], []) /\
  option_map answer (follow plans chosen) = Some (Some ([0;1;2;3], [])).
Proof. split; reflexivity. Qed.

Print Assumptions model_laws.
Print Assumptions source_contract.
Print Assumptions selected.
Print Assumptions replayed.
Print Assumptions winner.
Print Assumptions mixed.
Print Assumptions exact_manual.
Print Assumptions retimed.
Print Assumptions from_seed.
Print Assumptions different_representations.
