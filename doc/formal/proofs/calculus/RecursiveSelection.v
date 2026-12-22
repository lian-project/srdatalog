From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Catalogue.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RelationalSelection RecursiveViews ConjunctiveRound.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Definition readable p hs v := check hs (next p v).
(* The old arm matters for the test, but is implicit in the target step. *)
Definition compile p hs : program := fun i => match nth_error hs i with
  | Some v => map (candidate hs) (consequences p v) | None => [] end.

Theorem compile_correct p hs : named_program p -> Forall well_formed hs ->
    (forall v, In v hs -> readable p hs v = true) -> simulates hs p (compile p hs).
Proof.
  intros N H C D r s A i xs. unfold step at 2. unfold join_db.
  rewrite entry, <- (A i xs), entry. unfold compile. destruct (nth_error hs i) as [v|] eqn:K.
  - pose proof (nth_error_In _ _ K) as J.
    pose proof (proj1 (proj1 (Forall_forall _ _) H v J)) as V.
    pose proof (proj1 (check_exact _ _ (valid_list _ H) (next_named p v N V))
      (C v J) D r xs) as E. rewrite <- (rows_ext _ _ A). split.
    + intros [u [B X]]. injection B as <-. apply (proj2 (next_exact p v r xs V)) in X as [c [I Y]].
      destruct I as [<-|I]; [left; now exists v|].
      right. exists (candidate hs c). split; [now apply in_map|].
      apply cover; [now apply valid_list| |exact Y].
      exact (proj1 (Forall_forall _ _) (next_named p v N V) c (or_intror I)).
    + intros [[u [B X]]|[c [I X]]]; exists v; split; try reflexivity; apply (proj1 (next_exact p v r xs V)).
      * injection B as <-. exists v. split; [now left|exact X].
      * apply E. exists c. split; [now right|exact X].
  - split; [intros [v [F _]]|intros [[v [F _]]|[v [[] _]]]]; discriminate.
Qed.

(* Necessity is for all snapshots, not just the reachable ones. The
   competing UCQ program may use any number of arms per predicate. *)
Theorem compile_complete p hs : named_program p -> Forall well_formed hs ->
    ((forall v, In v hs -> readable p hs v = true) <-> exists q, simulates hs p q).
Proof.
  intros N H. split; [intro C; exists (compile p hs); now apply compile_correct|].
  intros [q M] v I. destruct (In_nth_error _ _ I) as [i K].
  pose proof (proj1 (proj1 (Forall_forall _ _) H v I)) as V.
  apply (proj2 (rewriting_iff _ _ (valid_list _ H) (next_named p v N V))).
  intros D E r s f F xs X. apply (proj1 (next_exact _ _ _ _ V)) in X.
  apply (proj2 (next_exact _ _ _ _ V)).
  assert (T : forall (U : Type) (u : db U) ys,
      answer (step p u) v ys <-> step q (catalogue hs u) i ys).
  { intros U u ys. rewrite <- (M U u _ (fun _ _ => iff_refl _) i ys), entry, K.
    split; [intro; now exists v|intros [w [B A]]; now injection B as <-]. }
  apply T. apply T in X. destruct X as [A|[c [J A]]].
  - left. now apply F.
  - right. exists c. split; [exact J|exact (transport _ _ _ F _ _ A)].
Qed.

Definition usable p ds hs v := readable p hs v && possible hs ds v.
Definition choose p ds := Catalogue.greatest (usable p ds).
Theorem choice p ds hs : named_program p -> Forall well_formed ds -> Forall well_formed hs ->
    incl (choose p ds hs) hs /\ Catalogue.closed (usable p ds) (choose p ds hs) /\
    forall us, incl us hs -> Catalogue.closed (usable p ds) us -> incl us (choose p ds hs).
Proof.
  intros N J H. apply Catalogue.greatest_spec. intros us ws L R v I.
  pose proof (subset_valid _ _ R H) as W. pose proof (subset_valid _ _ L W) as U.
  pose proof (proj1 (proj1 (Forall_forall _ _) U v I)) as V.
  unfold usable. rewrite !andb_true_iff. intros [A B]. split.
  - exact (transfer _ _ _ (valid_list _ U) (valid_list _ W) (next_named p v N V) (subcatalogue _ _ L) A).
  - exact (update_transfer _ _ _ _ _ U W J J V (subcatalogue _ _ L) (subcatalogue _ _ (incl_refl ds)) B).
Qed.
Lemma obligations p ds u : Catalogue.closed (usable p ds) u <->
    (forall v, In v u -> readable p u v = true) /\ self_maintaining u ds = true.
Proof.
  unfold Catalogue.closed, usable, self_maintaining. rewrite forallb_forall.
  split.
  - intro K. split; intros v I; specialize (K v I); now apply andb_true_iff in K as [? ?].
  - intros [R B] v I. apply andb_true_iff. auto.
Qed.

Theorem feasible p ds hs ps : named_program p -> Forall well_formed ds -> Forall well_formed hs ->
    Forall named ps -> (check (choose p ds hs) ps = true <->
      exists u q updates reader, incl u hs /\ simulates u p q /\
        Forall2 (maintains u ds) u updates /\ exact_rewriting u ps reader).
Proof.
  intros N J H P. destruct (choice p ds hs N J H) as [L [K G]]. set (w := choose p ds hs) in *.
  pose proof (subset_valid _ _ L H) as W. split.
  - intro C. apply obligations in K as [R B].
    exists w, (compile p w), (map (update w ds) w), (map (candidate w) ps).
    split; [exact L|]. split; [now apply compile_correct|]. split.
    + now apply (proj1 (proj1 (joint _ _ W J))).
    + now apply (proj1 (check_exact _ _ (valid_list _ W) P)).
  - intros [u [q [updates [reader [I [M [B A]]]]]]]. pose proof (subset_valid _ _ I H) as U.
    assert (F : incl u w).
    { apply G; [exact I|]. apply obligations. split.
      - apply (proj2 (compile_complete _ _ N U)). now exists q.
      - apply (proj2 (proj2 (joint _ _ U J))). now exists updates. }
    apply (transfer _ _ _ (valid_list _ U) (valid_list _ W) P (subcatalogue _ _ F)).
    apply (proj2 (complete _ _ (valid_list _ U) P)). now exists reader.
Qed.

Theorem selected {D} p ds hs ps (r s : db D) batches : named_program p -> Forall well_formed ds ->
    Forall well_formed hs -> Forall named ps -> let u := choose p ds hs in
    check u ps = true -> agrees (catalogue u (close p r)) s -> forall xs,
    rows (fold_left (resume u (compile p u) ds) (map (catalogue ds) batches) s)
      (map (candidate u) ps) xs <-> rows (close p (fold_left join_db batches r)) ps xs.
Proof.
  intros N J H P u C A xs. destruct (choice p ds hs N J H) as [L [K _]].
  pose proof (subset_valid _ _ L H) as U. apply obligations in K as [R B].
  pose proof (compile_correct p u N U R) as M.
  rewrite <- (rows_ext _ _ (history u p _ M ds U J B batches r s A)).
  exact (proj1 (check_exact _ _ (valid_list _ U) P) C D _ xs).
Qed.

Module Examples.
  (* R(x) :- Edge(x,w). Two calls to the same rule must not share w. *)
  Definition source := rule [atom 0 [0;1]] [0].
  Definition single := rule [atom 1 [0]] [0].
  Definition pairs := rule [atom 1 [0];atom 1 [1]] [0;1].
  Definition derive_source : program := fun i => match i with 1 => [source] | _ => [] end.
  Definition product a b := rule [atom a [0;2];atom b [1;3]] [0;1].
  Example independent :
    covered [product 0 0;rule [atom 1 [0];atom 0 [1;2]] [0;1];
             rule [atom 0 [0;2];atom 1 [1]] [0;1]] (consequences derive_source pairs) = true /\
    covered (consequences derive_source pairs) [rule [atom 0 [0;2];atom 0 [1;2]] [0;1]] = false /\
    choose derive_source [source;single] [pairs;single;source] = [pairs;single;source].
  Proof. vm_compute. repeat split. Qed.

  (* A repeated head identifies caller variables across the other read
     and the output. The unary arm cannot fill a binary call. *)
  Definition diagonal : program := fun i => match i with
    | 2 => [rule [atom 1 [8]] [8;8];source] | _ => [] end.
  Definition joined := rule [atom 2 [0;1];atom 3 [1;2]] [0;1;2].
  Definition expected := rule [atom 1 [7];atom 3 [7;2]] [7;7;2].
  Example repeated_head :
    covered (consequences diagonal joined) [expected] = true /\
    covered [expected] (consequences diagonal joined) = true /\
    readable diagonal [joined] joined = false /\
    readable diagonal [joined;expected] joined = true.
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions compile_correct.
Print Assumptions compile_complete.
Print Assumptions choice.
Print Assumptions feasible.
Print Assumptions selected.
Print Assumptions Examples.independent.
Print Assumptions Examples.repeated_head.
