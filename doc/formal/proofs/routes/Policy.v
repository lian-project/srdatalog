(* A goal fixes the specification and the context of the implementation
   judgment. Neither an enumeration nor a cost model occurs in this judgment. *)
From Stdlib Require Import Bool List PeanoNat.
Import ListNotations.

Section Constraints.
  Context {G P : Type}.

  Definition admissible (implements C : G -> P -> Prop) g p :=
    implements g p /\ C g p.
  Definition intersection (C D : G -> P -> Prop) g p := C g p /\ D g p.
  Definition focus (scope : G -> bool) (C : G -> P -> Prop) g p :=
    scope g = true -> C g p.
  Definition projects {V : Type} (view : G -> P -> V) (required : V) g p :=
    view g p = required.
  Definition original {V : Type} (view : G -> P -> V) (initial : G -> V) g p :=
    projects view (initial g) g p.

  Theorem intersection_spec implements C D g p :
    admissible implements (intersection C D) g p <->
    admissible implements C g p /\ admissible implements D g p.
  Proof. unfold admissible, intersection. tauto. Qed.

  Theorem conflicting_projections {V} (view : G -> P -> V) x y g p :
    x <> y -> ~ intersection (projects view x) (projects view y) g p.
  Proof. unfold intersection, projects. intros N [X Y]. congruence. Qed.

  (* A replacement may reuse the projected equality, not the implementation
     judgment or any other obligations on the replaced plan. *)
  Theorem replace_original {V} (view : G -> P -> V) initial implements C g p q :
    admissible implements (intersection C (original view initial)) g p ->
    view g q = view g p -> implements g q -> C g q ->
    admissible implements (intersection C (original view initial)) g q.
  Proof.
    unfold admissible, intersection, original, projects.
    intros [_ [_ E]] Q H M. rewrite Q. exact (conj H (conj M E)).
  Qed.

  Theorem original_projection {V W} (view : G -> P -> V) initial (f : G -> V -> W) g p :
    original view initial g p ->
    original (fun g p => f g (view g p)) (fun g => f g (initial g)) g p.
  Proof. unfold original, projects. now intros ->. Qed.
End Constraints.

(* A finite selector. Membership and failure need no ordering laws. *)
Section Ranking.
  Context {P : Type} (le : P -> P -> bool).

  Fixpoint best (xs : list P) : option P :=
    match xs with
    | [] => None
    | x :: rest =>
        match best rest with
        | None => Some x
        | Some y => if le x y then Some x else Some y
        end
    end.

  Lemma best_none xs : best xs = None <-> xs = [].
  Proof.
    destruct xs as [|x xs]; [split; intros _; reflexivity|]. cbn [best].
    destruct (best xs) as [y|]; [destruct (le x y)|]; split; discriminate.
  Qed.

  Lemma best_member xs : forall p, best xs = Some p -> In p xs.
  Proof.
    induction xs as [|x xs IH]; intros p E; [discriminate|].
    cbn [best] in E. destruct (best xs) as [y|].
    - destruct (le x y).
      + injection E as <-. now left.
      + right. exact (IH p E).
    - injection E as <-. now left.
  Qed.

  Theorem best_minimum
      (total : forall x y, le x y = true \/ le y x = true)
      (transitive : forall x y z, le x y = true -> le y z = true -> le x z = true)
      xs : forall p, best xs = Some p -> forall q, In q xs -> le p q = true.
  Proof.
    assert (refl : forall x, le x x = true) by (intro x; destruct (total x x); assumption).
    induction xs as [|x xs IH]; intros p E q H; [discriminate|].
    cbn [best] in E. destruct (best xs) as [y|] eqn:B.
    - destruct (le x y) eqn:L.
      + injection E as <-. destruct H as [<-|H]; [apply refl|].
        exact (transitive x y q L (IH y eq_refl q H)).
      + injection E as <-. destruct H as [<-|H].
        * destruct (total x y); congruence.
        * exact (IH y eq_refl q H).
    - apply best_none in B. subst xs. injection E as <-.
      destruct H as [<-|H]; [apply refl|contradiction].
  Qed.
End Ranking.

Section Planning.
  Context {G P : Type} (implements C : G -> P -> Prop).
  Context (check matches : G -> P -> bool).
  Hypothesis check_spec : forall g p, check g p = true <-> implements g p.
  Hypothesis matches_spec : forall g p, matches g p = true <-> C g p.

  Definition validate g p := check g p && matches g p.

  Theorem validation_exact g p : validate g p = true <-> admissible implements C g p.
  Proof. unfold validate, admissible. now rewrite andb_true_iff, check_spec, matches_spec. Qed.

  Definition validated g (xs : list P) := filter (validate g) xs.

  Theorem validated_exact g xs p :
    In p (validated g xs) <-> In p xs /\ admissible implements C g p.
  Proof. unfold validated. now rewrite filter_In, validation_exact. Qed.

  Context (le : G -> P -> P -> bool).
  Definition search g xs := best (le g) (validated g xs).

  Theorem search_sound g xs p : search g xs = Some p ->
    In p xs /\ admissible implements C g p.
  Proof.
    intro E. apply (proj1 (validated_exact g xs p)).
    exact (best_member (le g) (validated g xs) p E).
  Qed.

  Theorem search_complete g xs p : In p xs -> admissible implements C g p ->
    exists winner, search g xs = Some winner.
  Proof.
    intros I A. destruct (search g xs) as [winner|] eqn:E.
    - exists winner. reflexivity.
    - unfold search in E. apply best_none in E.
      pose proof (proj2 (validated_exact g xs p) (conj I A)) as H.
      rewrite E in H. contradiction.
  Qed.

  Theorem search_failure g xs : search g xs = None <->
    forall p, In p xs -> ~ admissible implements C g p.
  Proof.
    split.
    - intros E p I A. destruct (search_complete g xs p I A) as [q H]. congruence.
    - intro N. destruct (search g xs) as [p|] eqn:E; [|reflexivity].
      destruct (search_sound g xs p E) as [I A]. exfalso. exact (N p I A).
  Qed.

  (* A manual submission receives exactly the same checks. *)
  Theorem manual_exact g p : search g [p] = Some p <-> admissible implements C g p.
  Proof.
    rewrite <- validation_exact. unfold search, validated. cbn [filter].
    destruct (validate g p); cbn [best]; split; congruence.
  Qed.

  Theorem reuse_witness g xs ys p : search g xs = Some p ->
    search g [p] = Some p /\ exists q, search g (p :: ys) = Some q.
  Proof.
    intro E. destruct (search_sound g xs p E) as [_ A]. split.
    - exact (proj2 (manual_exact g p) A).
    - apply (search_complete g (p :: ys) p); [now left|exact A].
  Qed.

  Theorem missed_plan g xs p : search g xs = None -> admissible implements C g p ->
    ~ In p xs /\ search g [p] = Some p.
  Proof.
    intros E A. split.
    - intro I. exact (proj1 (search_failure g xs) E p I A).
    - exact (proj2 (manual_exact g p) A).
  Qed.

  Theorem search_optimal g xs p
      (total : forall x y, le g x y = true \/ le g y x = true)
      (transitive : forall x y z, le g x y = true -> le g y z = true -> le g x z = true) :
    search g xs = Some p ->
    forall q, In q xs -> admissible implements C g q -> le g p q = true.
  Proof.
    intros E q I A. apply (best_minimum (le g) total transitive (validated g xs) p E q).
    exact (proj2 (validated_exact g xs q) (conj I A)).
  Qed.

  (* Lowering consumes the selected plan, not the search space or the ranking.
     A rejected lowering is distinct from the absence of a winner. *)
  Context {A : Type} (lower : G -> P -> option A).
  Definition compile g xs :=
    match search g xs with None => None | Some p => lower g p end.

  Theorem lowering_exact g xs a : compile g xs = Some a <->
    exists p, search g xs = Some p /\ lower g p = Some a.
  Proof.
    unfold compile. destruct (search g xs) as [p|].
    - split; [intro E; exists p; now split|].
      intros [q [E H]]. now injection E as <-.
    - split; [discriminate|intros [q [E _]]; discriminate].
  Qed.

  Theorem lowering_sound (realizes : G -> A -> Prop)
      (simulation : forall g p a, implements g p -> lower g p = Some a -> realizes g a)
      g xs a : compile g xs = Some a ->
    realizes g a /\ exists p, In p xs /\ admissible implements C g p /\ lower g p = Some a.
  Proof.
    intro E. destruct (proj1 (lowering_exact g xs a) E) as [p [S L]].
    destruct (search_sound g xs p S) as [I H]. split.
    - exact (simulation g p a (proj1 H) L).
    - exists p. exact (conj I (conj H L)).
  Qed.

  (* A plan constraint is not automatically a property of target syntax. *)
  Theorem lowering_projection {V} (source : G -> P -> V) (target : G -> A -> V)
      (commutes : forall g p a, implements g p -> lower g p = Some a ->
         target g a = source g p)
      g xs a required : (forall p, C g p -> projects source required g p) ->
    compile g xs = Some a -> projects target required g a.
  Proof.
    intros R E. destruct (proj1 (lowering_exact g xs a) E) as [p [S L]].
    destruct (search_sound g xs p S) as [_ [H M]]. unfold projects.
    rewrite (commutes g p a H L). exact (R p M).
  Qed.
End Planning.

(* An occurrence is resolved within its source rule. The target supplies
   the first-read observation on plans; no other plan fields are prescribed. *)
Section RuleVersions.
  Record version := { source_rule : nat; delta : option nat }.
  Definition selects_delta (i : nat) (v : version) : bool :=
    match delta v with None => false | Some j => Nat.eqb i j end.

  Theorem delta_spec i v : selects_delta i v = true <-> delta v = Some i.
  Proof.
    unfold selects_delta. destruct (delta v) as [j|].
    - rewrite Nat.eqb_eq. split; congruence.
    - split; discriminate.
  Qed.

  Context {P : Type} (first_reads : version -> P -> list nat).
  Definition join_order := @projects version P (list nat) first_reads.

  Theorem delta_focus i order v p :
    focus (selects_delta i) (join_order order) v p <->
    (delta v = Some i -> first_reads v p = order).
  Proof. unfold focus, join_order, projects. now rewrite delta_spec. Qed.

  Theorem join_order_independent order v p q : first_reads v p = first_reads v q ->
    (join_order order v p <-> join_order order v q).
  Proof. unfold join_order, projects. now intros ->. Qed.
End RuleVersions.

(* A witness about the observations alone, not a derivation of implementability. *)
Example delta_need_not_be_first :
  let v := Build_version 0 (Some 1) in
  selects_delta 1 v = true /\ join_order (fun _ xs => xs) [0;1] v [0;1].
Proof. split; reflexivity. Qed.

(* Two valuations can have the same order even at the same goal. *)
Example order_not_valuation {A : Type} (x y : A) (D : x <> y) (order : list nat) (v : version) :
  original (fun _ (p : list nat * A) => fst p) (fun _ => order) v (order,x) /\
  ~ original (fun _ p => p) (fun _ => (order,y)) v (order,x).
Proof. unfold original, projects. split; [reflexivity|congruence]. Qed.

Print Assumptions intersection_spec.
Print Assumptions conflicting_projections.
Print Assumptions replace_original.
Print Assumptions original_projection.
Print Assumptions best_none.
Print Assumptions best_member.
Print Assumptions best_minimum.
Print Assumptions validation_exact.
Print Assumptions validated_exact.
Print Assumptions search_sound.
Print Assumptions search_complete.
Print Assumptions search_failure.
Print Assumptions manual_exact.
Print Assumptions reuse_witness.
Print Assumptions missed_plan.
Print Assumptions search_optimal.
Print Assumptions lowering_exact.
Print Assumptions lowering_sound.
Print Assumptions lowering_projection.
Print Assumptions delta_spec.
Print Assumptions delta_focus.
Print Assumptions join_order_independent.
Print Assumptions delta_need_not_be_first.
Print Assumptions order_not_valuation.
