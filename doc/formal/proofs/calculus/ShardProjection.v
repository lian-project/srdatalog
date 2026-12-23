From Stdlib Require Import List Bool Arith.
From Calculus Require Import Determinacy ObservationDemand.
Import ListNotations.
Set Universe Polymorphism.

(* After check_shard_certificate: budgets are unique by scan, and each
   ownership table is a permutation. Keep only deviations from the implicit
   functions scan -> 4 and layout -> layout, separately for full and delta. *)
Definition entries := list (nat * nat).
Record tasks := Tasks {
  cutoff : nat; grain : nat; per_task : bool;
  budgets : entries; full : entries; delta : entries
}.
Definition default_budget (p : nat * nat) := Nat.eqb (snd p) 4.
Definition identity_owner (p : nat * nat) := Nat.eqb (fst p) (snd p).
Definition exceptions (f : nat * nat -> bool) := filter (fun p => negb (f p)).
Definition effective t := Tasks (cutoff t) (grain t) (per_task t)
  (exceptions default_budget (budgets t)) (exceptions identity_owner (full t))
  (exceptions identity_owner (delta t)).
Definition stock (async : bool) :=
  Tasks (if async then 0 else 64) (if async then 2 else 64) true [] [] [].
Definition recoverable async t :=
  Nat.eqb (cutoff t) (cutoff (stock async)) && Nat.eqb (grain t) (grain (stock async)) &&
  per_task t && forallb default_budget (budgets t) &&
  forallb identity_owner (full t) && forallb identity_owner (delta t).

Lemma no_exceptions f (xs : entries) :
  forallb f xs = true <-> exceptions f xs = [].
Proof.
  unfold exceptions. induction xs as [|p xs IH]; [easy|].
  simpl. destruct (f p); simpl; [exact IH|split; discriminate].
Qed.

Theorem recoverable_iff async t :
  recoverable async t = true <-> effective t = stock async.
Proof.
  unfold recoverable. rewrite !andb_true_iff, !Nat.eqb_eq, !no_exceptions.
  unfold effective, stock. cbn [cutoff grain]. split.
  - intros [[[[[A B] C] D] E] F]. now rewrite A, B, C, D, E, F.
  - intro H. inversion H. auto 8.
Qed.

(* The retained Round is opaque except for the progress selector. The
   section constructs settings, not a full execution witness. *)
Section Projection.
  Context {Round : Type} (async : Round -> bool).
  Definition project_tasks (x : Round * tasks) : Round + unit :=
    if recoverable (async (fst x)) (snd x) then inl (fst x) else inr tt.
  Definition rebuild_tasks r := (r, stock (async r)).
  Definition observe_tasks (x : Round * tasks) : tasks + unit := inl (effective (snd x)).

  Lemma stock_section r : project_tasks (rebuild_tasks r) = inl r.
  Proof. unfold project_tasks, rebuild_tasks. simpl. now destruct (async r). Qed.

  Theorem round_determines_tasks :
    determines (admitted project_tasks) project_tasks eq observe_tasks eq.
  Proof.
    apply (proj2 (reconstruction project_tasks rebuild_tasks observe_tasks
      (fun _ r _ => stock_section r))).
    intros [r t] v. unfold project_tasks. cbn [fst snd].
    destruct (recoverable (async r) t) eqn:H; [|discriminate].
    intro E. inversion E; subst. apply recoverable_iff in H.
    unfold observe_tasks, rebuild_tasks. cbn [snd]. now rewrite H.
  Qed.
End Projection.

Print Assumptions recoverable_iff.
Print Assumptions stock_section.
Print Assumptions round_determines_tasks.
