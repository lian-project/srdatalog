From Stdlib Require Import List PeanoNat.
From Calculus Require Import Pipeline Contracts Symbolic Parameters.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Each context is a product of live stages. Observing is NOT contraction:
   the extra artifact is independently justified by the observation law.
   A join is an Arrow out of a product and consumes both components. *)
Section Graph.
  Context {S : Type}.
  Definition observe {A B : Stage S} (p : Arrow A B) : Arrow A (product A B).
  Proof.
    refine (@Build_Arrow S A (product A B)
      (fun s x => option_map (fun b => (x,b)) (@run S _ _ p s x)) _).
    intros s x u X H. destruct (@run S _ _ p s x) as [b|] eqn:E; [|discriminate].
    injection H as <-. exact (conj X (@law S _ _ p s x b X E)).
  Defined.

  Theorem borrow_preserves_owner {A B : Stage S} (p : Arrow A B) s x u :
      @run S _ _ (observe p) s x = Some u -> fst u = x.
  Proof. cbn [observe run]. destruct (@run S _ _ p s x); [|discriminate]. intro H. now injection H as <-. Qed.

  (* Stock graph: let b = inspect(&x); let y = assemble(x,b); return y.
     Fusing the two bindings must preserve rejection as well as success. *)
  Theorem observe_join_fusion {A B C : Stage S} (inspect : Arrow A B)
      (assemble : Arrow (product A B) C) s x :
      @run S _ _ (@link S _ _ _ (observe inspect) assemble) s x =
      match @run S _ _ inspect s x with
      | None => None
      | Some b => @run S _ _ assemble s (x,b)
      end.
  Proof.
    cbn [link observe run]. destruct (@run S _ _ inspect s x); reflexivity.
  Qed.

  Definition diamond {A B C D : Stage S} (p : Arrow A B) (q : Arrow A C)
      (join : Arrow (product C B) D) : Arrow A D :=
    @link S _ _ _ (observe p) (@link S _ _ _ (@focus S _ _ B q) join).

  Theorem diamond_exact {A B C D : Stage S} (p : Arrow A B) (q : Arrow A C)
      (join : Arrow (product C B) D) s x y :
      @run S _ _ (diamond p q join) s x = Some y <->
      exists b c, @run S _ _ p s x = Some b /\ @run S _ _ q s x = Some c /\
        @run S _ _ join s (c,b) = Some y.
  Proof.
    cbn [diamond link observe focus run]. split.
    - destruct (@run S _ _ p s x) as [b|] eqn:P; [|discriminate]. cbn [option_map fst snd].
      destruct (@run S _ _ q s x) as [c|] eqn:Q; [|discriminate]. intro J. exists b,c. auto.
    - intros [b [c [P [Q J]]]]. rewrite P. cbn [option_map fst snd]. rewrite Q. exact J.
  Qed.

  Theorem diamond_sound {A B C D : Stage S} (p : Arrow A B) (q : Arrow A C)
      (join : Arrow (product C B) D) s x y : realizes A s x ->
      @run S _ _ (diamond p q join) s x = Some y -> realizes D s y.
  Proof. exact (@law S _ _ (diamond p q join) s x y). Qed.
End Graph.

(* A branching edge consumes the sole live owner between deterministic
   segments. A fresh local proof is required for EACH reachable input.
   No ranking function appears in this judgment. *)
Section SearchGraph.
  Context {K V S : Type}.
  Local Notation Plans := (@Symbolic.Term K V).
  Record Optimization (A B : Stage S) := {
    propose : S -> artifact A -> Plans (artifact B);
    valid : forall s x, realizes A s x ->
      Symbolic.admits (realizes B s) (propose s x)
  }.
  Arguments propose {A B} _ _ _.
  Arguments valid {A B} _ _ _ _.

  Definition sequence {A B C} (p : Optimization A B) (q : Optimization B C) :
      Optimization A C.
  Proof.
    refine {| propose := fun s x => Symbolic.bind (propose p s x) (propose q s) |}.
    intros s x H. eapply Symbolic.bind_rule; [exact (valid p s x H)|exact (valid q s)].
  Defined.

  Definition deterministic {A B} (p : @Arrow S A B) : Optimization A B.
  Proof.
    refine {| propose := fun s x => Symbolic.generate (@run S _ _ p s x) |}.
    intros s x H b y uses E. cbn [Symbolic.generate Symbolic.resolve] in E.
    destruct (@run S _ _ p s x) as [z|] eqn:R; [|discriminate].
    inversion E; subst. exact (@law S _ _ p s x y H R).
  Defined.

  Theorem segment_sound {A B C D} (before : @Arrow S A B)
      (choices : Optimization B C) (after : @Arrow S C D) s x b y :
      realizes A s x ->
      Symbolic.exact (propose (sequence (sequence (deterministic before) choices)
                                      (deterministic after)) s x) b y ->
      realizes D s y.
  Proof.
    intros H [_ [uses [E _]]].
    exact (valid (sequence (sequence (deterministic before) choices)
                           (deterministic after)) s x H b y uses E).
  Qed.
End SearchGraph.

(* The outer goal need not even have the same TYPE as the inner goal.
   Extraction determines the local specification and frame. Plugging
   discharges the obligations of that particular frame, not of all frames. *)
Section Nested.
  Context {K V S T : Type} {P : Stage S} {C : Stage T}.
  Variable project : artifact P -> option (T * artifact C).
  Variable plug : artifact P -> artifact C -> option (artifact P).
  Hypothesis extract_law : forall s p t x, realizes P s p ->
    project p = Some (t,x) -> realizes C t x.
  Hypothesis plug_law : forall s p t x y q, realizes P s p ->
    project p = Some (t,x) -> realizes C t y -> plug p y = Some q -> realizes P s q.

  Definition nested (child : @Optimization K V T C C) : @Optimization K V S P P.
  Proof.
    refine {| propose := fun _ p =>
      match project p with
      | None => Symbolic.generate None
      | Some (t,x) => Symbolic.thenDo (@propose K V T _ _ child t x) (plug p)
      end |}.
    intros s p H. destruct (project p) as [[t x]|] eqn:E.
    - eapply Symbolic.composition.
      + exact (@valid K V T _ _ child t x (extract_law s p t x H E)).
      + intros y q Y R. exact (plug_law s p t x y q H E Y R).
    - intros b q ks R. discriminate.
  Defined.

  (* No parent decision is created by opening/closing a focus. The exact
     child receipt suffices; failed reassembly is still rejection. *)
  Theorem nested_exact (child : @Optimization K V T C C) s p t x b q :
    project p = Some (t,x) ->
    (Symbolic.exact (@propose K V S _ _ (nested child) s p) b q <->
      exists y, Symbolic.exact (@propose K V T _ _ child t x) b y /\
                plug p y = Some q).
  Proof.
    intro E. cbn [nested propose]. rewrite E. unfold Symbolic.exact.
    cbn [Symbolic.thenDo Symbolic.resolve]. split.
    - intros [N [ks [R M]]].
      destruct (Symbolic.resolve _ (@propose K V T _ _ child t x) b) as [[y js]|] eqn:D; [|discriminate].
      destruct (plug p y) as [z|] eqn:F; [|discriminate].
      inversion R; subst. exists y. split; [split; [exact N|eexists; eauto]|exact F].
    - intros [y [[N [ks [R M]]] F]]. split; [exact N|].
      exists ks. rewrite R,F. auto.
  Qed.
End Nested.

(* A first-order function is a binder for its input artifact. A call
   denotes the entire finite computation, not a selected output. An
   operation is admitted at its declared ports only with a local law for
   every response. Products are the contexts of live values (observe,
   diamond above); a dependent operation owns its whole input context. *)
Section Functions.
  Context {K V S : Type}
    (ke : forall k l : K, {k=l}+{k<>l}) (ve : forall a b : V, {a=b}+{a<>b}).
  Local Notation T := (@Parameters.Tree K V).
  Local Notation interp := (Parameters.interpret ke ve).
  Inductive Body : Stage S -> Stage S -> Type :=
  | ret : forall {A}, Body A A
  | call : forall {A B} (f : S -> artifact A -> T (artifact B)),
      (forall s x, realizes A s x -> Symbolic.admits (realizes B s) (interp (f s x))) ->
      Body A B
  | letBind : forall {A I B}, Body A I -> Body I B -> Body A B
  | bindParameter : forall {A B} (k : K) (labels : list V),
      labels <> [] -> NoDup labels -> (V -> Body A B) -> Body A B.

  Fixpoint evaluate {A B} (f : Body A B) (s : S) : artifact A -> T (artifact B) :=
    match f with
    | ret => fun x => Parameters.result x
    | call op _ => op s
    | letBind p q => fun x => Parameters.subst (evaluate p s x) (evaluate q s)
    | bindParameter k vs _ _ g => fun x =>
        Parameters.parameter k vs (fun v => evaluate (g v) s x)
    end.

  Theorem body_sound {A B} (f : Body A B) s x :
    realizes A s x -> Symbolic.admits (realizes B s) (interp (evaluate f s x)).
  Proof.
    revert x. induction f as [A|A B op H|A I B p P q Q|A B k vs N U g IH]; intros x X.
    - intros b y ks E. injection E as <-. exact X.
    - exact (H s x X).
    - cbn [evaluate]. intros b y ks E.
      rewrite (Parameters.interpret_subst ke ve) in E.
      exact (Symbolic.bind_rule (realizes I s) (realizes B s)
        (interp (evaluate p s x)) (fun v => interp (evaluate q s v)) (P x X) Q b y ks E).
    - cbn [evaluate Parameters.interpret]. apply Symbolic.alternatives.
      + rewrite map_map. cbn [fst]. now rewrite map_id.
      + intros a t H. apply in_map_iff in H as [v [E _]].
        injection E as <- <-. exact (IH v x X).
  Qed.

  Definition elaborate {A B} (f : Body A B) : @Optimization K V S A B :=
    {| propose := fun s x => interp (evaluate f s x); valid := body_sound f |}.

  Theorem planned_function {A B} (f : Body A B) s x receipt y :
    realizes A s x -> NoDup (map fst receipt) ->
    In (receipt,y) (Parameters.paths (evaluate f s x)) ->
    Symbolic.exact (@propose K V S _ _ (elaborate f) s x) receipt y /\ realizes B s y.
  Proof.
    intros X N H. assert (E : Symbolic.exact (interp (evaluate f s x)) receipt y).
    { apply Parameters.enumeration_exact. split; [exact N|]. exists receipt. auto. }
    split; [exact E|]. destruct E as [_ [ks [E _]]]. exact (body_sound f s x X receipt y ks E).
  Qed.
End Functions.

(* Names are fresh slot numbers. `spent` tracks exactly the moved slots;
   a successful return consumes the last remaining owner. *)
Section Slots.
  Definition live (n : nat) (spent : list nat) (i : nat) := i < n /\ ~In i spent.
  Inductive trace : nat -> list nat -> Prop :=
  | input : trace 1 []
  | read n used i : trace n used -> live n used i -> trace (S n) used
  | move n used i : trace n used -> live n used i -> trace (S n) (i::used)
  | merge n used i j : trace n used -> live n used i -> live n (i::used) j ->
      trace (S n) (j::i::used).

  Theorem at_most_once n used : trace n used -> NoDup used.
  Proof.
    induction 1; unfold live in *; [constructor|assumption|constructor; tauto|].
    constructor; [tauto|constructor; tauto].
  Qed.

  Theorem distinct_operands n used i j : live n (i::used) j -> i <> j.
  Proof. intros [_ H] E. apply H. now left. Qed.

  Theorem closed_graph n used result : trace n used -> live n used result ->
      (forall i, live n used i -> i = result) ->
      NoDup (result::used) /\ forall i, i < n -> In i (result::used).
  Proof.
    intros T [_ N] unique. split; [constructor; [exact N|now apply (at_most_once n)]|].
    intros i R. destruct (in_dec Nat.eq_dec i used) as [H|H]; [now right|].
    left. symmetry. apply unique. now split.
  Qed.
End Slots.

Print Assumptions borrow_preserves_owner.
Print Assumptions observe_join_fusion.
Print Assumptions diamond_exact.
Print Assumptions diamond_sound.
Print Assumptions at_most_once.
Print Assumptions distinct_operands.
Print Assumptions closed_graph.
Print Assumptions sequence.
Print Assumptions deterministic.
Print Assumptions segment_sound.
Print Assumptions nested.
Print Assumptions nested_exact.
Print Assumptions body_sound.
Print Assumptions planned_function.
