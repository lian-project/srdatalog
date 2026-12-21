From Stdlib Require Import List Sorting.Permutation PeanoNat.
From Calculus Require Import Symbolic.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A finite signature instance is a name and a finite response type.
   The response is bound ONCE. Its continuation is an ordinary function:
   it can use that response repeatedly, and subsequent domains can depend
   on it. Neither prices nor an ambient environment occur in the syntax. *)
Section Parameters.
  Context {K V : Type} (keyEq : forall a b : K, {a=b}+{a<>b})
    (armEq : forall a b : V, {a=b}+{a<>b}).
  Local Notation Env := (list (K * V)).
  Inductive Tree (X : Type) : Type :=
  | result (x : X)
  | failure
  | parameter (k : K) (domain : list V) (body : V -> Tree X).
  Arguments result {X} _.
  Arguments failure {X}.
  Arguments parameter {X} _ _ _.

  Fixpoint valid {X} (t : Tree X) : Prop :=
    match t with
    | parameter _ vs f => vs <> [] /\ NoDup vs /\ forall a, In a vs -> valid (f a)
    | _ => True
    end.

  Fixpoint subst {X Y} (t : Tree X) (f : X -> Tree Y) : Tree Y :=
    match t with
    | failure => failure
    | result x => f x
    | parameter k vs g => parameter k vs (fun a => subst (g a) f)
    end.

  Theorem valid_subst {X Y} (t : Tree X) (f : X -> Tree Y) :
    valid t -> (forall x, valid (f x)) -> valid (subst t f).
  Proof.
    induction t as [x| |k vs g IH]; cbn; auto.
    intros [N [U D]] H. repeat split; auto.
  Qed.

  (* Structural equality of the finite trees, not equality of functions
     on all V. Only responses in the declared domain are children. *)
  Inductive equivalent {X : Type} : Tree X -> Tree X -> Prop :=
  | same_result x : equivalent (result x) (result x)
  | same_failure : equivalent failure failure
  | same_parameter k vs f g :
      (forall v, In v vs -> equivalent (f v) (g v)) ->
      equivalent (parameter k vs f) (parameter k vs g).

  Lemma equivalent_refl {X} (t : Tree X) : equivalent t t.
  Proof. induction t; constructor; auto. Qed.

  Lemma equivalent_sym {X} (t u : Tree X) : equivalent t u -> equivalent u t.
  Proof. induction 1; constructor; auto. Qed.

  Lemma equivalent_trans {X} (t u w : Tree X) :
    equivalent t u -> equivalent u w -> equivalent t w.
  Proof.
    intro E. revert w. induction E; intros w F; inversion F; subst; constructor; eauto.
  Qed.

  Theorem subst_congruent {X Y} (t u : Tree X) (f g : X -> Tree Y) :
    equivalent t u -> (forall x, equivalent (f x) (g x)) ->
    equivalent (subst t f) (subst u g).
  Proof. intros E H. induction E; cbn [subst]; [apply H|constructor|constructor; auto]. Qed.

  Theorem subst_left {X Y} (x : X) (f : X -> Tree Y) :
    equivalent (subst (result x) f) (f x).
  Proof. apply equivalent_refl. Qed.

  Theorem subst_right {X} (t : Tree X) : equivalent (subst t result) t.
  Proof. induction t; cbn [subst]; constructor; auto. Qed.

  Theorem subst_assoc {X Y Z} (t : Tree X) (f : X -> Tree Y) (g : Y -> Tree Z) :
    equivalent (subst (subst t f) g) (subst t (fun x => subst (f x) g)).
  Proof. induction t; cbn [subst]; [apply equivalent_refl|constructor|constructor; auto]. Qed.

  (* List enumeration is a specification, not the allocation strategy of
     a streaming interpreter. A failed branch has no successful leaf. *)
  Fixpoint paths {X} (t : Tree X) : list (Env * X) :=
    match t with
    | failure => []
    | result x => [([],x)]
    | parameter k vs f => flat_map (fun a =>
        map (fun p => ((k,a)::fst p, snd p)) (paths (f a))) vs
    end.

  Fixpoint interpret {X} (t : Tree X) : @Symbolic.Term K V X :=
    match t with
    | failure => Symbolic.generate None
    | result x => Symbolic.pure x
    | parameter k vs f => Symbolic.choose keyEq armEq k
        (map (fun a => (a, interpret (f a))) vs)
    end.

  Lemma dispatch {X} (vs : list V) (f : V -> X) a :
    Symbolic.lookup armEq a (map (fun v => (v,f v)) vs) =
    if in_dec armEq a vs then Some (f a) else None.
  Proof.
    induction vs as [|v vs IH]; [reflexivity|]. cbn [map Symbolic.lookup].
    destruct (armEq a v) as [->|N].
    - destruct (in_dec armEq v (v::vs)); [reflexivity|]. exfalso. apply n. now left.
    - rewrite IH. destruct (in_dec armEq a vs), (in_dec armEq a (v::vs));
        cbn in *; intuition congruence.
  Qed.

  (* Compositionality: substitution into a decision tree implements the
     same bind as replay, including failure and order of consumed names. *)
  Theorem equivalent_replay {X} (t u : Tree X) :
    equivalent t u -> Symbolic.same (interpret t) (interpret u).
  Proof.
    induction 1 as [x| |k vs f g E IH]; intro b; try reflexivity.
    cbn [interpret Symbolic.choose Symbolic.resolve].
    destruct (Symbolic.lookup keyEq k b) as [v|]; [|reflexivity].
    rewrite !dispatch. destruct (in_dec armEq v vs) as [D|]; [|reflexivity].
    now rewrite (IH v D b).
  Qed.

  Theorem equivalent_paths {X} (t u : Tree X) :
    equivalent t u -> paths t = paths u.
  Proof.
    induction 1 as [x| |k vs f g E IH]; try reflexivity.
    cbn [paths]. clear E. induction vs as [|a vs I]; [reflexivity|].
    cbn [flat_map]. rewrite (IH a (or_introl eq_refl)).
    f_equal. apply I. intros v D. now apply IH; right.
  Qed.

  Theorem interpret_subst {X Y} (t : Tree X) (f : X -> Tree Y) :
    Symbolic.same (interpret (subst t f))
      (Symbolic.bind (interpret t) (fun x => interpret (f x))).
  Proof.
    induction t as [x| |k vs g IH]; intro b.
    - symmetry. exact (Symbolic.bind_left x (fun v => interpret (f v)) b).
    - reflexivity.
    - cbn [subst interpret Symbolic.choose Symbolic.bind Symbolic.resolve].
      destruct (Symbolic.lookup keyEq k b) as [a|]; [|reflexivity].
      rewrite !dispatch. destruct (in_dec armEq a vs); [|reflexivity].
      rewrite (IH a b). cbn [Symbolic.bind Symbolic.resolve].
      destruct (Symbolic.resolve _ (interpret (g a)) b) as [[x ks]|]; [|reflexivity].
      cbn [option_map fst snd].
      destruct (Symbolic.resolve _ (interpret (f x)) b) as [[y js]|]; reflexivity.
  Qed.

  Lemma resolve_path {X} (t : Tree X) b x ks : NoDup (map fst b) ->
    (Symbolic.resolve _ (interpret t) b = Some (x,ks) <->
      exists p, In (p,x) (paths t) /\ incl p b /\ ks = map fst p).
  Proof.
    intro N. revert ks. induction t as [y| |k vs g IH]; intro ks.
    - cbn [interpret Symbolic.pure Symbolic.generate Symbolic.resolve paths].
      split.
      + intro E. injection E as -> <-. exists []. repeat split; [now left|apply incl_nil_l].
      + intros [p [[E|[]] [_ ->]]]. now injection E as <- <-.
    - split; [discriminate|intros [p [[] _]]].
    - cbn [interpret Symbolic.choose Symbolic.resolve paths]. split.
      + destruct (Symbolic.lookup keyEq k b) as [a|] eqn:L; [|discriminate].
        rewrite dispatch. destruct (in_dec armEq a vs) as [A|]; [|discriminate].
        destruct (Symbolic.resolve _ (interpret (g a)) b) as [[y js]|] eqn:R; [|discriminate].
        intro E. injection E as -> <-. apply (IH a) in R as [p [P [I ->]]].
        exists ((k,a)::p). split.
        * apply in_flat_map. exists a. split; [exact A|].
          apply in_map_iff. exists (p,x). auto.
        * split; [apply incl_cons; [now apply (Symbolic.lookup_entry keyEq k b N a)|exact I]|reflexivity].
      + intros [p [H [I ->]]]. apply in_flat_map in H as [a [A H]].
        apply in_map_iff in H as [[q y] [E H]]. cbn in E. injection E as <- <-.
        assert (L : Symbolic.lookup keyEq k b = Some a).
        { apply (Symbolic.lookup_entry keyEq k b N a). apply I. now left. }
        rewrite L, dispatch. destruct (in_dec armEq a vs); [|contradiction].
        rewrite (proj2 (IH a (map fst q))).
        * reflexivity.
        * exists q. repeat split; auto. intros u U. apply I. now right.
  Qed.

  (* A legal receipt is a permutation of a complete successful path, not
     merely an assignment on which the user program happens to terminate. *)
  Theorem enumeration_exact {X} (t : Tree X) b x :
    Symbolic.exact (interpret t) b x <-> NoDup (map fst b) /\
       exists p, In (p,x) (paths t) /\ Permutation p b.
  Proof.
    split.
    - intros [N [ks [E M]]]. apply resolve_path in E as [p [P [I ->]]]; [|exact N].
      split; [exact N|]. exists p. split; [exact P|].
      apply NoDup_Permutation_bis.
      + eapply NoDup_map_inv. exact (Permutation_NoDup (Permutation_sym M) N).
      + apply Permutation_length in M. rewrite !length_map in M. now rewrite M.
      + exact I.
    - intros [N [p [P M]]]. split; [exact N|]. exists (map fst p).
      split; [apply (resolve_path t b x _ N)|now apply Permutation_map].
      exists p. split; [exact P|]. split; [|reflexivity]. intros u U. eapply Permutation_in; eauto.
  Qed.

  Theorem coherent {X} (t : Tree X) p q x y :
    In (p,x) (paths t) -> In (q,y) (paths t) -> NoDup (map fst p) ->
    Permutation p q -> x = y.
  Proof.
    intros H J N M.
    assert (E : Symbolic.exact (interpret t) p x) by (apply enumeration_exact; eauto).
    assert (F : Symbolic.exact (interpret t) p y).
    { apply enumeration_exact. split; [exact N|]. exists q. now split; [|symmetry]. }
    destruct E as [_ [ks [E _]]], F as [_ [js [F _]]]. congruence.
  Qed.
End Parameters.
Arguments result {K V X} _.
Arguments parameter {K V X} _ _ _.
Arguments subst {K V X Y} _ _.
Arguments paths {K V X} _.

(* Search::trie refines one parameter, not a sequence of independent
   parameters. Prefixes have no entry in the environment. At any subtree,
   pruning by the requested word commutes with flattening its leaves. *)
Module ParameterTrie.
Section PrefixSearch.
  Context {X : Type}.
  Definition word := list nat.
  Inductive domain :=
  | leaf (x : X)
  | branches (children : list (word * domain)).
  Definition matches_pin (pin : option word) (s : word) :=
    match pin with
    | None => true
    | Some w => if list_eq_dec Nat.eq_dec s w then true else false
    end.
  Fixpoint flatten (s : word) (t : domain) : list (word * X) :=
    match t with
    | leaf x => [(s,x)]
    | branches bs => flat_map (fun b => flatten (s ++ fst b) (snd b)) bs
    end.
  Fixpoint visit (pin : option word) (s : word) (t : domain) : list (word * X) :=
    if match pin with
       | None => true
       | Some w => if list_eq_dec Nat.eq_dec (firstn (length s) w) s then true else false
       end
    then match t with
         | leaf x => if matches_pin pin s then [(s,x)] else []
         | branches bs => flat_map (fun b => visit pin (s ++ fst b) (snd b)) bs
         end
    else [].

  Lemma flatten_suffix : forall t s w x, In (w,x) (flatten s t) ->
    exists r, w = s ++ r.
  Proof.
    fix IH 1. intros [y|bs] s w x.
    - cbn. intros [E|[]]. inversion E. exists []. now rewrite app_nil_r.
    - cbn. induction bs as [|[p t] bs H]; [contradiction|].
      cbn. rewrite in_app_iff. intros [K|K]; [|now apply H].
      destruct (IH t _ _ _ K) as [r ->]. exists (p ++ r). now rewrite app_assoc.
  Qed.

  Theorem visit_exact pin : forall t s,
    visit pin s t = filter (fun b => matches_pin pin (fst b)) (flatten s t).
  Proof.
    fix IH 1. intros t s.
    assert (H : match pin with
      | None => true
      | Some w => if list_eq_dec Nat.eq_dec (firstn (length s) w) s then true else false
      end = true \/ filter (fun b => matches_pin pin (fst b)) (flatten s t) = []).
    { clear IH. destruct pin as [w|]; [|now left].
      destruct (list_eq_dec Nat.eq_dec (firstn (length s) w) s) as [E|N]; [now left|right].
      destruct (filter (fun b => matches_pin (Some w) (fst b)) (flatten s t))
        as [|[u x] l] eqn:F; [reflexivity|].
      exfalso. assert (I : In (u,x) (filter (fun b => matches_pin (Some w) (fst b)) (flatten s t)))
        by (rewrite F; now left).
      apply filter_In in I as [I M]. destruct (flatten_suffix _ _ _ _ I) as [r ->].
      cbn [matches_pin fst] in M. destruct (list_eq_dec Nat.eq_dec (s ++ r) w);
        [subst w|discriminate]. apply N. now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. }
    destruct t as [x|bs]; cbn [visit flatten];
      destruct (match pin with
        | None => true
        | Some w => if list_eq_dec Nat.eq_dec (firstn (length s) w) s then true else false
        end); try (destruct H as [H|H]; [discriminate|exact (eq_sym H)]).
    - cbn. now destruct (matches_pin pin s).
    - clear H. induction bs as [|[p t] bs H]; [reflexivity|].
      cbn [flat_map]. rewrite filter_app, IH, H. reflexivity.
  Qed.
End PrefixSearch.

Print Assumptions visit_exact.
End ParameterTrie.
Print Assumptions valid_subst.
Print Assumptions equivalent_refl.
Print Assumptions equivalent_sym.
Print Assumptions equivalent_trans.
Print Assumptions subst_congruent.
Print Assumptions subst_left.
Print Assumptions subst_right.
Print Assumptions subst_assoc.
Print Assumptions equivalent_replay.
Print Assumptions equivalent_paths.
Print Assumptions interpret_subst.
Print Assumptions enumeration_exact.
Print Assumptions coherent.
