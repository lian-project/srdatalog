From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import Determinacy FiniteClosure Materialization Unfolding Provenance DerivativeViews.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Can a fixed set of named views replace the inputs? The rewriting
   language is positive Boolean formulas over view names, not arbitrary
   functions of the stored bits. Only the listed names are available. *)
Section Rewriting.
  Context {A B : Type} (dec : forall x y : A, {x = y} + {x <> y})
    (names : forall x y : B, {x = y} + {x <> y})
    (views : B -> formula A) (schema : list B).

  Definition table (p : Facts A) := filter (fun i => holds p (views i)) schema.
  Definition profile c := table (facts dec c).
  Definition compile (f : formula A) := map profile f.
  Definition run (code : formula B) s := holds (facts names s) code.
  Definition correct f code := forall p, run code (table p) = holds p f.
  Definition ordered f := forall p q, incl (table p) (table q) ->
    holds p f = true -> holds q f = true.

  Lemma table_mono p q : sub p q -> incl (table p) (table q).
  Proof.
    intros S i I. apply filter_In in I as [I H]. apply filter_In.
    split; [exact I|exact (holds_mono p q _ S H)].
  Qed.

  Lemma implemented_ordered f code : correct f code -> ordered f.
  Proof.
    intros C p q L. rewrite <- !C. apply holds_mono.
    intros i I. apply member, L. now apply member in I.
  Qed.

  Lemma run_spec f s : run (compile f) s = true <->
      exists c, In c f /\ incl (profile c) s.
  Proof.
    unfold run, compile. rewrite witness. split.
    - intros [t [T L]]. apply in_map_iff in T as [c [<- C]]. now exists c.
    - intros [c [C L]]. exists (profile c). split; [now apply in_map|exact L].
  Qed.

  (* Even on failure this is the least monotone overapproximation on
     views. Every monotone cover must accept the profile of each proof. *)
  Lemma covers f p : holds p f = true -> run (compile f) (table p) = true.
  Proof.
    intros H. apply existsb_exists in H as [c [I V]]. apply run_spec.
    exists c. split; [exact I|]. apply table_mono. intros x X.
    apply member in X. now apply (proj1 (forallb_forall _ _) V).
  Qed.

  Theorem least_cover f (g : list B -> bool)
      (M : forall s t, incl s t -> g s = true -> g t = true)
      (C : forall p, holds p f = true -> g (table p) = true) s :
      run (compile f) s = true -> g s = true.
  Proof.
    rewrite run_spec. intros [c [I L]]. apply (M _ _ L), C, witness. exists c. now split.
  Qed.

  Theorem positive_iff f : (exists code, correct f code) <-> ordered f.
  Proof.
    split; [intros [code C]; now apply (implemented_ordered f code)|].
    intro O. exists (compile f). intro p. apply Bool.eq_true_iff_eq. split; [|apply covers].
    rewrite run_spec. intros [c [I L]]. apply (O _ _ L), witness. exists c. now split.
  Qed.

  (* Try only (source proof, proof of its view profile) pairs. The second
     component need not contain the first: that is exactly the danger. *)
  Definition pairs (f : formula A) := flat_map (fun c =>
    map (pair c) (conjunction views (profile c))) f.
  Definition failure f := find (fun cd => negb (holds (facts dec (snd cd)) f)) (pairs f).

  Lemma realizes c p : holds p (conjunction views (profile c)) = true <->
      incl (profile c) (table p).
  Proof.
    rewrite conjunction_spec, forallb_forall. split; intros H i I.
    - apply filter_In. split; [apply filter_In in I; tauto|now apply H].
    - specialize (H i I). now apply filter_In in H as [_ H].
  Qed.

  Definition separates f c d := incl (profile c) (profile d) /\
    holds (facts dec c) f = true /\ holds (facts dec d) f = false.

  Theorem failure_spec f : match failure f with
    | Some (c,d) => separates f c d
    | None => correct f (compile f)
    end.
  Proof.
    unfold failure. destruct (find _ _) as [[c d]|] eqn:E.
    - apply find_some in E as [K H]. apply in_flat_map in K as [b [I K]].
      apply in_map_iff in K as [e [P J]]. inversion P; subst b e.
      split; [apply realizes, witness; exists d; now split|].
      split; [apply witness; exists c; now split|now apply negb_true_iff].
    - intro p. apply Bool.eq_true_iff_eq. split; [|apply covers].
      rewrite run_spec. intros [c [I L]]. apply realizes in L.
      apply existsb_exists in L as [d [J H]].
      assert (K : In (c,d) (pairs f)).
      { apply in_flat_map. exists c. split; [exact I|now apply in_map]. }
      pose proof (find_none _ _ E _ K) as N. apply negb_false_iff in N.
      eapply holds_mono; [|exact N]. intros x X. apply member in X.
      now apply (proj1 (forallb_forall _ _) H).
  Qed.

  Theorem accepted f : failure f = None <-> exists code, correct f code.
  Proof.
    pose proof (failure_spec f) as H. destruct (failure f) as [[c d]|].
    - rewrite positive_iff. split; [discriminate|]. intros O. destruct H as [L [C D]].
      specialize (O _ _ L C). congruence.
    - split; [intro; now exists (compile f)|reflexivity].
  Qed.

  (* Maintaining the table means rewriting each next column over the
     OLD table. For all other inputs the column is the identity. *)
  Definition next i a := probe dec (views i) [a].
  Definition support i := nodup dec (concat (views i)).
  Definition checks := flat_map (fun i => map (pair i) (support i)) schema.
  Definition ok ia := match failure (next (fst ia) (snd ia)) with None => true | _ => false end.
  Definition maintainable := forallb ok checks.
  Definition positive_steps := forall i, In i schema -> forall a, exists code, correct (next i a) code.

  Lemma absent i a : ~ In a (support i) -> next i a = views i.
  Proof.
    unfold support, next, probe, residual. rewrite nodup_In. intro N.
    assert (K : forall c, In c (views i) ->
        filter (fun x => negb (facts dec [a] x)) c = c).
    { intros c C. assert (L : ~ In a c) by (intro J; apply N, in_concat; now exists c).
      clear C. induction c as [|x c IH]; [reflexivity|]. cbn [filter].
      destruct (facts dec [a] x) eqn:E.
      - apply member in E. destruct E as [->|[]]. exfalso. apply L. now left.
      - cbn [negb]. f_equal. apply IH. intro U. apply L. now right. }
    rewrite <- (map_id (views i)) at 2. apply map_ext_in. exact K.
  Qed.

  Lemma column i : In i schema -> correct (views i) [[i]].
  Proof.
    intros I p. apply Bool.eq_true_iff_eq. unfold run, holds at 1. cbn [existsb forallb].
    rewrite orb_false_r, andb_true_r, member. unfold table. rewrite filter_In. tauto.
  Qed.

  Theorem maintainable_iff : maintainable = true <-> positive_steps.
  Proof.
    unfold maintainable, positive_steps. rewrite forallb_forall. split.
    - intros H i I a. destruct (in_dec dec a (support i)) as [A0|A0].
      + apply accepted. assert (K : In (i,a) checks).
        { apply in_flat_map. exists i. split; [exact I|now apply in_map]. }
        specialize (H _ K). unfold ok in H. cbn [fst snd] in H.
        destruct (failure (next i a)); [discriminate|reflexivity].
      + rewrite absent by exact A0. exists [[i]]. now apply column.
    - intros H [i a] K. apply in_flat_map in K as [j [J K]].
      apply in_map_iff in K as [b [E _]]. inversion E; subst j b.
      unfold ok. cbn [fst snd]. now rewrite (proj2 (accepted _) (H i J a)).
  Qed.

  Definition refresh s a := filter (fun i => run (compile (next i a)) s) schema.

  Lemma compiled f : (exists code, correct f code) -> correct f (compile f).
  Proof.
    rewrite <- accepted. intro E. pose proof (failure_spec f) as H. now rewrite E in H.
  Qed.

  Theorem refresh_exact (H : maintainable = true) :
      fgh (insert dec) (fun _ => True) table eq refresh.
  Proof.
    apply maintainable_iff in H. intros a p s _ <-. unfold refresh, table at 1.
    apply filter_ext_in. intros i I. rewrite (compiled _ (H i I a)).
    unfold next. rewrite future. reflexivity.
  Qed.

  Lemma table_ext p q : equiv p q -> table p = table q.
  Proof.
    intro E. apply filter_ext. intro i. apply Bool.eq_true_iff_eq.
    split; apply holds_mono; intros x; now rewrite E.
  Qed.

  Definition layout (H : maintainable = true) : Layout A (list B).
  Proof.
    refine {| represents := fun p s => table p = s;
              load := fun xs => task (fun _ => table (facts dec xs));
              maintain := fun s xs => task (fun _ => fold_left refresh xs s) |}.
    - intros xs p B0. symmetry. apply table_ext. exact (batch_state dec xs p B0).
    - intros s xs p d E B0 _. transitivity (table (fold_left (insert dec) xs p)).
      + apply table_ext. intro x. rewrite inserted. unfold union. now rewrite (batch_state dec xs d B0).
      + exact (fgh_run (insert dec) (fun _ => True) (fun _ _ K => K)
          table eq refresh (refresh_exact H) xs p s I E).
  Defined.

  Definition reader H f (F : failure f = None) :
      Reader (layout H) (fun p (_ : unit) b => b = holds p f).
  Proof.
    refine {| readIndex := fun s _ => run (compile f) s |}.
    intros p s E _. change (table p = s) in E. subst s. apply compiled. now apply accepted.
  Defined.

  (* The very same test decides existence of a positive reader for a
     recursive output. Completeness of domain is needed only to identify
     the bounded computation with the least model (symbolic_least). *)
  Theorem recursive_reader {X : Type} (domain : list X) (seed : X -> formula A)
      (rules0 : X -> formula X) b :
      failure (symbolic seed rules0 (S (length domain)) b) = None <->
      exists code, forall p, run code (table p) =
        close domain (derive rules0) (initial seed p) b.
  Proof.
    rewrite accepted. unfold correct, close. split; intros [code C]; exists code; intro p;
      specialize (C p); now rewrite symbolic_spec in *.
  Qed.
End Rewriting.

Module Examples.
  Definition inputs (i : nat) : formula nat := [[i]].
  Definition join : formula nat := [[0;1]].
  Definition only_join (_ : nat) := join.
  Definition check := @failure nat nat Nat.eq_dec.
  Definition updates := @maintainable nat nat Nat.eq_dec.

  (* One table is sufficient to read the current result, but not to
     refresh it. Two input bits work together, even for a cyclic query. *)
  Example joint :
    check only_join [0] join = None /\
    updates only_join [0] = false /\
    check only_join [0] (next Nat.eq_dec only_join 0 0) = Some ([1],[]) /\
    updates inputs [0;1] = true /\
    check inputs [0;1] (symbolic seeds rules 4 2) = None /\
    compile Nat.eq_dec inputs [0;1] join = [[0;1]] /\
    fold_left (refresh Nat.eq_dec Nat.eq_dec inputs [0;1]) [1;1;7;0] [] = [0;1].
  Proof. vm_compute. repeat split. Qed.

  (* Store a, a OR b, a AND b. The vector determines b, but recovering
     b requires a negative test. The same obstruction prevents updating
     a AND b positively after inserting a. *)
  Definition mixed (i : nat) : formula nat :=
    match i with 0 => [[0]] | 1 => [[0];[1]] | _ => join end.
  Definition decode s := let bit := facts Nat.eq_dec s in bit 2 || (bit 1 && negb (bit 0)).
  Example needs_negation :
    (forall p, decode (table mixed [0;1;2] p) = p 1) /\
    check mixed [0;1;2] [[1]] = Some ([1],[0]) /\
    updates mixed [0;1;2] = false.
  Proof.
    split; [|now split]. intro p. unfold table. cbn [filter mixed join holds existsb forallb].
    destruct (p 0), (p 1); reflexivity.
  Qed.
End Examples.

Print Assumptions least_cover.
Print Assumptions positive_iff.
Print Assumptions failure_spec.
Print Assumptions accepted.
Print Assumptions maintainable_iff.
Print Assumptions refresh_exact.
Print Assumptions layout.
Print Assumptions reader.
Print Assumptions recursive_reader.
Print Assumptions Examples.joint.
Print Assumptions Examples.needs_negation.
