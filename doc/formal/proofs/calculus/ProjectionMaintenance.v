From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import ProjectionRules CanonicalViews RelationalRewriting BatchRewriting
  RelationalSelection RecursiveViews ConjunctiveRound RecursiveSelection.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Select columns from one predicate of a given width. Use ProjectionRules'
   selection semantics (including repetition, reordering and skipping absent
   positions). No global arity discipline is needed for the database. *)
Record projection := keep { source : nat; width : nat; columns : list nat }.
Definition view v := let xs := seq 0 (width v) in
  project (columns v) (rule [atom (source v) xs] xs).
Definition schema := map view.
Lemma shape v : well_formed (view v).
Proof.
  split.
  - intros a [<-|[]]. unfold view. cbn [project body]. eauto.
  - intros x X. apply occurrence. exists (atom (source v) (seq 0 (width v))).
    split; [now left|]. apply in_map. apply in_flat_map in X as [i [_ I]].
    change (In x (match nth_error (seq 0 (width v)) i with Some y => [y] | None => [] end)) in I.
    destruct (nth_error (seq 0 (width v)) i) as [y|] eqn:E; [|contradiction].
    destruct I as [<-|[]]. exact (nth_error_In _ _ E).
Qed.
Lemma shapes vs : Forall well_formed (schema vs).
Proof. apply Forall_map, Forall_forall. intros; apply shape. Qed.

(* Flatten one round of a projected predicate, not one recursive unfolding
   per iteration. Cover the old rows too: a hidden derivation may be
   redundant in the union even if it cannot be recovered in isolation. *)
Definition matching p v := filter (fun c => length (head c) =? width v) (p (source v)).
Definition consequences p v := map (project (columns v)) (matching p v).
Definition next (p : program) v := view v :: consequences p v.
Lemma next_named p v : named_program p -> Forall named (next p v).
Proof.
  intro N. constructor; [exact (proj1 (shape v))|]. unfold consequences. rewrite Forall_map, Forall_forall.
  intros c I. apply filter_In in I as [J _]. exact (proj1 (Forall_forall _ _) (N _) c J).
Qed.

Lemma enumerate {D} (xs : list D) default :
    map (fun i => nth i xs default) (seq 0 (length xs)) = xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [length seq map nth].
  rewrite <- seq_shift, map_map. now f_equal.
Qed.
Lemma next_exact {D} p v (r : db D) xs : rows r (next p v) xs <-> answer (step p r) (view v) xs.
Proof.
  assert (E : rows r (next p v) xs <-> answer r (view v) xs \/
      rows r (map (project (columns v)) (matching p v)) xs).
  { unfold rows, next, consequences. cbn [In]. split.
    - intros [c [[<-|I] A]]; [now left|right; now exists c].
    - intros [A|[c [I A]]]; [exists (view v)|exists c]; auto. }
  rewrite E, <- select_rows. unfold view, project, answer. cbn [body head].
  setoid_rewrite Forall_cons_iff. setoid_rewrite hit_atom. split.
  - intros [[rho [[A _] B]]|[ys [[c [I A]] B]]].
    + exists rho. split; [split; [now left|constructor]|exact B].
    + apply filter_In in I as [I L]. apply Nat.eqb_eq in L.
      destruct A as [rho [A <-]]. set (ys := map rho (head c)) in *.
      assert (Y : map (fun i => nth i ys (rho 0)) (seq 0 (width v)) = ys).
      { rewrite <- L, <- (length_map rho (head c)). apply enumerate. }
      exists (fun i => nth i ys (rho 0)). rewrite <- select_map, Y.
      split; [split; [right; exists c; split; [exact I|now exists rho]|constructor]|exact B].
  - intros [rho [[[A|[c [I A]]] _] B]].
    + left. exists rho. auto.
    + right. exists (map rho (seq 0 (width v))). split; [|now rewrite select_map].
      exists c. split; [|exact A]. apply filter_In. split; [exact I|].
      destruct A as [tau [_ K]]. apply (f_equal (@length D)) in K.
      rewrite !length_map, length_seq in K. now apply Nat.eqb_eq.
Qed.

(* Specialization for a projection. Head selection avoids constructing
   fresh variables and equalities. It decides exactly the same test,
   even when the other stored views are arbitrary joins. *)
Theorem projection_test p hs v : named_program p -> valid hs ->
    (check hs (next p v) = true <-> readable p hs (view v) = true).
Proof.
  intros N H. pose proof (proj1 (shape v)) as V. unfold readable.
  rewrite (rewriting_iff _ _ H (next_named p v N)),
    (rewriting_iff _ _ H (ConjunctiveRound.next_named p _ N V)).
  unfold determines. setoid_rewrite next_exact.
  now setoid_rewrite (fun D (r : db D) xs => ConjunctiveRound.next_exact p _ r xs V).
Qed.

Module Examples.
  (* Reach(x,z) :- Reach(x,y), Edge(y,z). Origins need never be stored
     when the query asks only for reached destinations. *)
  Definition extend_path := rule [atom 1 [0;1];atom 0 [1;2]] [0;2].
  Definition paths : program := fun i => match i with 1 => [extend_path] | _ => [] end.
  Definition edges := keep 0 2 [0;1].
  Definition from_node := keep 0 2 [0].
  Definition reached := keep 1 2 [1].
  Definition pairs := keep 1 2 [0;1].
  Definition input := [view edges;view reached].
  (* The guard is hidden, but its contribution is already present. *)
  Definition guarded : program := fun i => match i with
    | 1 => [rule [atom 1 [0;1];atom 2 [0]] [0;1]] | _ => [] end.
  Example redundant :
    check [view reached] (consequences guarded reached) = false /\
    readable guarded [view reached] (view reached) = true /\
    compile guarded input 0 = [].
  Proof. vm_compute. repeat split. Qed.
  Example reachability :
    choose paths input (schema [pairs;edges;reached]) = input /\
    check input [view pairs] = false /\
    readable paths input (view reached) = true /\
    readable paths (schema [from_node;reached]) (view reached) = false /\
    choose paths input (schema [from_node;reached]) = [view from_node].
  Proof. vm_compute. repeat split. Qed.
End Examples.

Print Assumptions next_exact.
Print Assumptions projection_test.
Print Assumptions Examples.redundant.
Print Assumptions Examples.reachability.
