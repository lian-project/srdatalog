(* Positive, variable-only CQs. One action reads one occurrence. These
   constructors belong to this compiler, not to the search language. *)
From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation.
From Calculus Require AtomOrder Descending.
Import ListNotations.
Unset Implicit Arguments.
Module A := AtomOrder.
Module D := Descending.

Inductive mode := expand | lookup | bind (variable : nat).
Definition action := (nat * mode)%type.
Definition different (x y : nat) := negb (Nat.eqb x y).
Lemma member xs x : A.contains xs x = true <-> In x xs.
Proof. unfold A.contains. destruct (in_dec Nat.eq_dec x xs); intuition discriminate. Qed.
Lemma shorter (p : nat -> bool) xs : length (filter p xs) <= length xs.
Proof. induction xs; [reflexivity|]. cbn. destruct (p a); cbn; lia. Qed.
Lemma dropped xs x : In x xs -> length (filter (different x) xs) < length xs.
Proof.
  induction xs as [|y xs IH]; [contradiction|]. intros [<-|I]; cbn.
  - unfold different. rewrite Nat.eqb_refl. cbn. apply le_n_S, shorter.
  - specialize (IH I). destruct (different x y); cbn; lia.
Qed.

Section Body.
  Context (q : A.query).
  Local Notation n := (length q).
  (* Unbound is the complement of the variables introduced so far. The
     phase sets persist after expansion because the limit is per query. *)
  Record state := {
    remaining : A.mask n;
    unbound : list nat;
    looked : list nat;
    binding : list nat;
    fresh : list nat;
    last : option nat;
    floor : option nat
  }.
  Definition root := Build_state (A.full n) (nodup Nat.eq_dec (concat q)) [] [] [] None None.
  Definition pending s := A.pending n (remaining s).
  Definition missing s x := A.contains (unbound s) x.
  Definition held s x := negb (missing s x).
  Definition new_vars s i := nodup Nat.eq_dec (filter (missing s) (A.vars q i)).
  Definition ready s i := forallb (held s) (A.vars q i).
  Definition connected s i := existsb (held s) (A.vars q i).
  Definition joins i x := existsb (fun j => different i j && A.contains (A.vars q j) x) (seq 0 n).
  Definition distinct_from_last s i := match last s with None => true | Some j => different i j end.
  Definition eligible s i := negb (existsb (connected s) (pending s)) || connected s i.
  Definition phase_count s := length (looked s) + length (binding s).
  Definition enter s i := if A.contains (binding s) i then binding s else i :: binding s.

  (* I2 drains a check without changing the last introduction or lookup
     floor. Source order resolves simultaneous checks in this fragment. *)
  Definition advance (s : state) (a : action) :=
    let i := fst a in match snd a with
    | expand => Build_state (A.clear_at n (remaining s) i)
        (filter (fun x => negb (A.contains (A.vars q i) x)) (unbound s)) (looked s) (binding s)
        (if ready s i then fresh s else new_vars s i) None (if ready s i then floor s else None)
    | lookup => Build_state (remaining s) (unbound s) (i :: looked s) (binding s)
        (fresh s) (Some i) (Some i)
    | bind x => Build_state (remaining s) (filter (different x) (unbound s)) (looked s) (enter s i)
        [x] (Some i) None
    end.

  (* Column numbers are source positions, not variable names. A lookup
     keeps the key only. A bind also retains all columns of one new variable. *)
  Definition indices i (p : nat -> bool) := let vs := A.vars q i in
    filter (fun c => p (nth c vs 0)) (seq 0 (length vs)).
  Definition key s i := indices i (held s).
  Definition retained s i m := match m with
    | expand => seq 0 (length (A.vars q i))
    | lookup => key s i
    | bind x => indices i (fun y => held s y || Nat.eqb x y)
    end.

  Context (distinct : bool) (cap : nat).
  Definition enabled s i m := match m with
    | expand => match find (ready s) (pending s) with
      | Some j => Nat.eqb i j | None => distinct_from_last s i && eligible s i end
    | lookup => (phase_count s <? cap) &&
        (negb (A.contains (looked s) i) && negb (A.contains (binding s) i) &&
         negb (existsb (ready s) (pending s)) &&
         existsb (A.contains (fresh s)) (A.vars q i) &&
         match floor s with None => true | Some j => j <? i end)
    | bind x => missing s x &&
        (distinct && negb (A.contains (looked s) i) &&
         (A.contains (binding s) i || (phase_count s <? cap)) &&
         negb (existsb (ready s) (pending s)) && distinct_from_last s i && eligible s i &&
         (2 <=? length (new_vars s i)) && joins i x)
    end.
  Definition modes s i := filter (enabled s i)
    (expand :: lookup :: if distinct then map bind (new_vars s i) else []).
  Definition moves s := flat_map (fun i => map (pair i) (modes s i)) (pending s).
  Lemma offered s i m : In (i,m) (moves s) -> In i (pending s) /\ enabled s i m = true.
  Proof.
    intro E. apply in_flat_map in E as [j [J I]]. apply in_map_iff in I as [u [F V]].
    injection F as -> ->. apply filter_In in V. tauto.
  Qed.

  (* Each expansion consumes one pending atom; each lookup consumes a
     phase; each bind consumes a new variable, even on repeated binds. *)
  Definition height s := length (pending s) + length (unbound s) + (cap - phase_count s).
  Theorem decreases s a : In a (moves s) -> height (advance s a) < height s.
  Proof.
    destruct a as [i m]. intro E. apply offered in E as [I V]. destruct m as [| |x].
    - pose proof (Permutation_length (A.remove_one n (remaining s) i I)) as L.
      pose proof (shorter (fun x => negb (A.contains (A.vars q i) x)) (unbound s)) as U.
      unfold height,pending,phase_count. cbn [advance remaining unbound looked binding fst snd length] in *. lia.
    - apply andb_true_iff in V as [B _]. apply Nat.ltb_lt in B.
      unfold height,pending,phase_count in *. cbn [advance remaining unbound looked binding fst snd length]. lia.
    - apply andb_true_iff in V as [B _]. apply member in B. apply dropped in B.
      unfold height,pending,phase_count. cbn [advance remaining unbound looked binding fst snd].
      unfold enter. destruct (A.contains (binding s) i); cbn [length]; lia.
  Qed.
  Definition finished s := match pending s with [] => true | _ => false end.
  Definition space : D.system state action :=
    {| D.done := finished; D.moves := moves; D.after := advance; D.height := height; D.decreases := decreases |}.
  Definition traces := D.paths space root.
  Fixpoint expansions (xs : list action) := match xs with
    | [] => [] | (i,expand) :: rest => i :: expansions rest | _ :: rest => expansions rest end.
  Theorem coverage s xs : D.path space s xs -> Permutation (pending s) (expansions xs).
  Proof.
    intro T. induction T as [s E|s [i m] xs I T IH].
    - change (finished s = true) in E. unfold finished in E. destruct (pending s); [reflexivity|discriminate].
    - apply offered in I as [J _]. destruct m; [|exact IH|exact IH].
      eapply Permutation_trans; [exact (A.remove_one n (remaining s) i J)|]. apply perm_skip. exact IH.
  Qed.

  (* At a complete valuation a projected read asks for a witness agreeing
     on the retained columns. Independent witnesses for partial reads need
     not be the same row: final expansion checks the entire tuple. *)
  Context (db : nat -> list (list nat)) (env : nat -> nat).
  Local Notation holds := (A.holds q db env).
  Definition matches s i m := match m with
    | expand => In (A.tuple q env i) (A.bucket q db env i (key s i))
    | _ => let project := A.project (retained s i m) in
           In (project (A.tuple q env i)) (map project (db i))
    end.
  Fixpoint execute s xs : Prop := match xs with
    | [] => True
    | (i,m) :: rest => matches s i m /\ execute (advance s (i,m)) rest end.
  Theorem semantics s xs : D.path space s xs -> (execute s xs <-> Forall holds (pending s)).
  Proof.
    intro T. induction T as [s E|s [i m] xs I T IH].
    - change (finished s = true) in E. unfold finished in E. destruct (pending s); [split; constructor|discriminate].
    - apply offered in I as [J _]. change (D.after space s (i,m)) with (advance s (i,m)) in IH.
      cbn [execute]. rewrite IH. destruct m.
      + cbn [matches]. rewrite A.exact_key.
        pose proof (A.remove_one n (remaining s) i J) as P.
        split.
        * intros [V W]. apply (Permutation_Forall (Permutation_sym P)). now constructor.
        * intro H. apply (Permutation_Forall P) in H. now inversion H.
      + split; [intros [_ H]; exact H|]. intro H. split; [apply in_map|exact H].
        exact (proj1 (Forall_forall _ _) H i J).
      + split; [intros [_ H]; exact H|]. intro H. split; [apply in_map|exact H].
        exact (proj1 (Forall_forall _ _) H i J).
  Qed.
  Theorem answers accept price xs : D.solve space accept price root = Some xs ->
      (execute root xs <-> Forall holds (seq 0 n)).
  Proof.
    intro W. apply D.sound in W as [T _]. rewrite (semantics _ _ T).
    unfold pending. change (remaining root) with (A.full n). now rewrite A.initial.
  Qed.
End Body.

Print Assumptions decreases.
Print Assumptions coverage.
Print Assumptions semantics.
Print Assumptions answers.
