From Stdlib Require Import List Bool Relations.Relation_Operators.
From Calculus Require Import FiniteClosure Positive.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The same witnesses as Positive.delta, but observed after saturation.
   A rule is a ground implication; frozen inputs have already been tested.
   Unconditional conclusions belong to the seed. *)
Section Horn.
  Context {A : Type} (domain : list A) (eqb : A -> A -> bool).
  Hypothesis complete : forall x, In x domain.
  Hypothesis eqb_ok : forall a b, eqb a b = true <-> a = b.
  Local Notation Rules := (A -> list (@Witness A)).
  Local Notation C := (fun r => close domain (derive r)).

  Definition facts (xs : list A) : Facts A := fun x => existsb (fun a => eqb a x) xs.
  Lemma member xs x : facts xs x = true <-> In x xs.
  Proof.
    unfold facts. rewrite existsb_exists. split.
    - intros [y [I E]]. now rewrite <- (proj1 (eqb_ok _ _) E).
    - intro I. exists x. split; [exact I|now apply eqb_ok].
  Qed.

  Lemma fire (r : Rules) x w : In w (r x) -> C r (facts (reads w)) x = true.
  Proof.
    intro W. apply (saturated domain complete _ (positive r)).
    apply existsb_exists. exists w. split; [exact W|]. apply forallb_forall.
    intros y I. apply (extensive domain complete _ (positive r)). now apply member.
  Qed.

  (* One check per implication, not one comparison per initial database.
     In particular the same test detects a redundant rule after deletion. *)
  Definition entails (p q : Rules) := forallb (fun x =>
    forallb (fun w => C p (facts (reads w)) x) (q x)) domain.

  Theorem entails_exact p q : entails p q = true <-> forall seed, sub (C q seed) (C p seed).
  Proof.
    unfold entails. rewrite forallb_forall. split.
    - intros T seed. apply (proj2 (close_least domain complete _ (positive q) seed)).
      split; [apply (extensive domain complete _ (positive p))|].
      intros x H. apply existsb_exists in H as [w [W H]].
      specialize (T x (complete x)). rewrite forallb_forall in T.
      apply (absorb domain complete _ (positive p) (facts (reads w)) seed); [|exact (T w W)].
      intros a I. apply member in I. now apply (proj1 (forallb_forall _ _) H).
    - intros U x _. apply forallb_forall. intros w W. apply U. now apply fire.
  Qed.

  Theorem equivalent_exact p q : entails p q && entails q p = true <->
      forall seed, equiv (C p seed) (C q seed).
  Proof.
    rewrite andb_true_iff, !entails_exact. split.
    - intros [U V] seed x. apply Bool.eq_true_iff_eq. split; [apply V|apply U].
    - intro E. split; intros seed x; now rewrite E.
  Qed.

  Variable r : Rules.
  Local Notation closure := (close domain (derive r)).
  Definition edge a b := closure (eqb a) b = true.
  Definition additive := forall p q, equiv (closure (union p q)) (union (closure p) (closure q)).
  Definition represents (g : A -> A -> Prop) := forall seed b,
    closure seed b = true <-> exists a, seed a = true /\ clos_refl_trans A g a b.

  (* A failed check returns the head and one enabling body. Together the
     premises derive the head, but no single one of them does. *)
  Definition obstruction := find (fun pair => negb (existsb (fun a => closure (eqb a) (fst pair))
                                                         (reads (snd pair))))
    (flat_map (fun x => map (pair x) (r x)) domain).

  Theorem counterexample b w : obstruction = Some (b,w) ->
      closure (facts (reads w)) b = true /\ forall a, In a (reads w) -> closure (eqb a) b = false.
  Proof.
    unfold obstruction. intro E. apply find_some in E as [I H].
    apply in_flat_map in I as [x [_ I]]. apply in_map_iff in I as [v [P V]].
    inversion P; subst. split; [now apply fire|]. intros a J.
    apply negb_true_iff in H. apply not_true_is_false. intro X.
    apply Bool.diff_true_false. rewrite <- H at 1. symmetry. apply existsb_exists. exists a. auto.
  Qed.

  Lemma singleton_closed (seed : Facts A) a : seed a = true -> sub (closure (eqb a)) (closure seed).
  Proof.
    intro S0. apply (increasing domain complete _ (positive r)).
    intros x E. now rewrite <- (proj1 (eqb_ok _ _) E).
  Qed.

  Lemma path_sound a b : clos_refl_trans A edge a b -> edge a b.
  Proof.
    intro P. induction P as [x y H|x|x y z _ L _ R].
    - exact H.
    - unfold edge. apply (extensive domain complete _ (positive r)). now apply eqb_ok.
    - unfold edge in *. apply (absorb domain complete _ (positive r) (eqb y) (eqb x)); [|exact R].
      intros t E. now rewrite <- (proj1 (eqb_ok _ _) E).
  Qed.

  Definition image (seed : Facts A) : Facts A :=
    fun b => existsb (fun a => seed a && closure (eqb a) b) domain.
  Lemma image_iff seed b : image seed b = true <-> exists a, seed a = true /\ edge a b.
  Proof.
    unfold image, edge. rewrite existsb_exists. split.
    - intros [a [_ H]]. exists a. now apply andb_true_iff.
    - intros [a H]. exists a. split; [apply complete|now apply andb_true_iff].
  Qed.

  Theorem graph_correct : obstruction = None -> represents edge.
  Proof.
    unfold obstruction. intros T seed b. split.
    - assert (L : sub (closure seed) (image seed)).
      { apply (proj2 (close_least domain complete _ (positive r) seed)). split.
        - intros a H. apply image_iff. exists a. split; [exact H|apply path_sound, rt_refl].
        - intros x H. apply existsb_exists in H as [w [W F]].
          assert (I : In (x,w) (flat_map (fun y => map (pair y) (r y)) domain)).
          { apply in_flat_map. exists x. split; [apply complete|now apply in_map]. }
          pose proof (find_none _ _ T _ I) as N. apply negb_false_iff in N.
          apply existsb_exists in N as [a [J E]].
          specialize (proj1 (forallb_forall _ _) F a J) as Y.
          apply image_iff in Y as [s [S0 A0]]. apply image_iff. exists s. split; [exact S0|].
          apply path_sound. apply rt_trans with a; now apply rt_step. }
      intro H. specialize (L b H). apply image_iff in L as [a [S0 E]].
      exists a. split; [exact S0|now apply rt_step].
    - intros [a [S0 P]]. exact (singleton_closed seed a S0 b (path_sound _ _ P)).
  Qed.

  Lemma graph_additive g : represents g -> additive.
  Proof.
    intros G p q b. unfold represents in G. apply Bool.eq_true_iff_eq.
    unfold union at 2. rewrite orb_true_iff, !G. unfold union. split.
    - intros [a [H P]]. apply orb_true_iff in H as [H|H]; [left|right]; exists a; auto.
    - intros [[a [H P]]|[a [H P]]]; exists a; split; [|exact P| |exact P];
        apply orb_true_iff; auto.
  Qed.

  Lemma decompose : additive -> forall xs b, closure (facts xs) b = true ->
      exists a, In a xs /\ edge a b.
  Proof.
    intros D xs b. induction xs as [|a xs IH].
    - intro H. assert (Z : closed (facts []) (derive r) empty).
      { split; [intros x X; discriminate|]. intros x X. now rewrite (no_ground r x) in X. }
      pose proof (proj2 (close_least domain complete _ (positive r) _) _ Z b H). discriminate.
    - intro H. change (closure (union (eqb a) (facts xs)) b = true) in H.
      rewrite D in H. apply orb_true_iff in H as [H|H].
      + exists a. split; [now left|exact H].
      + destruct (IH H) as [y [Y E]]. exists y. split; [now right|exact E].
  Qed.

  Theorem additive_exact : obstruction = None <-> additive.
  Proof.
    split; [intro T; exact (graph_additive _ (graph_correct T))|].
    intro D. destruct obstruction as [[b w]|] eqn:E; [|reflexivity].
    destruct (counterexample _ _ E) as [H N].
    destruct (decompose D _ _ H) as [a [I Y]]. unfold edge in Y. rewrite (N a I) in Y. discriminate.
  Qed.

  Theorem graph_exact : obstruction = None <-> exists g, represents g.
  Proof.
    split; [intro T; exists edge; now apply graph_correct|].
    intros [g H]. apply additive_exact. now apply (graph_additive g).
  Qed.
End Horn.

Print Assumptions entails_exact.
Print Assumptions equivalent_exact.
Print Assumptions counterexample.
Print Assumptions graph_correct.
Print Assumptions additive_exact.
Print Assumptions graph_exact.

(* Key decomposition and graph representability are independent. A slice
   need only contain all dependencies of its heads, even for nonlinear
   witnesses. This gives equality at EVERY reference round, not just at
   convergence. Slices may overlap. *)
Section Slice.
  Context {A : Type} (r : A -> list (@Witness A)) (keep : Facts A).
  Hypothesis dependencies : forall x w, keep x = true -> In w (r x) ->
    forall y, In y (reads w) -> keep y = true.

  Definition sliced x := if keep x then r x else [].
  Definition restrict (p : Facts A) : Facts A := fun x => keep x && p x.

  Theorem slice_round seed n :
      equiv (reference (restrict seed) (derive sliced) n)
            (restrict (reference seed (derive r) n)).
  Proof.
    induction n as [|n IH]; intro x.
    - unfold restrict. now destruct (keep x).
    - change (G (restrict seed) (derive sliced) (reference (restrict seed) (derive sliced) n) x =
              restrict (G seed (derive r) (reference seed (derive r) n)) x).
      unfold G, union. rewrite IH. unfold restrict, derive, sliced.
      destruct (keep x) eqn:K; [|reflexivity]. cbn [andb].
      f_equal. f_equal. apply Bool.eq_true_iff_eq. rewrite !existsb_exists.
      split; intros [w [W H]]; exists w; split; [exact W| |exact W|];
        apply forallb_forall; intros y Y; specialize (proj1 (forallb_forall _ _) H y Y) as T.
      + rewrite IH in T. now apply andb_true_iff in T as [_ T].
      + rewrite IH. unfold restrict. now rewrite (dependencies x w K W y Y).
  Qed.
End Slice.

Print Assumptions slice_round.

Module Examples.
  Inductive vertex := a | b | c.
  Definition vertices := [a;b;c].
  Definition same x y := match x,y with a,a | b,b | c,c => true | _,_ => false end.
  Definition nonlinear (x : vertex) : list (@Witness vertex) :=
    match x with a => [] | b => [(a,[])] | c => [(a,[b])] end.
  Definition shortcut (x : vertex) : list (@Witness vertex) :=
    match x with a => [] | b | c => [(a,[])] end.
  Definition conjunction (x : vertex) : list (@Witness vertex) :=
    match x with c => [(a,[b])] | _ => [] end.

  Example same_closure_different_round :
      obstruction vertices same nonlinear = None /\
      entails vertices same nonlinear shortcut && entails vertices same shortcut nonlinear = true /\
      derive nonlinear (same a) c <> derive shortcut (same a) c.
  Proof. vm_compute. repeat split. discriminate. Qed.
  Example needs_both : obstruction vertices same conjunction = Some (c,(a,[b])).
  Proof. reflexivity. Qed.
End Examples.
Print Assumptions Examples.same_closure_different_round.
Print Assumptions Examples.needs_both.
