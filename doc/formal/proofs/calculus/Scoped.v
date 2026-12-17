From Stdlib Require Import List Sorting.Permutation.
From Calculus Require Import Pipeline Symbolic Parameters Graph.
Import ListNotations.
Set Universe Polymorphism.

(* The receipt of a sequence is the concatenation of the two receipts,
   even when the second computation depends on the first result. *)
Section Paths.
  Context {K V : Type}.
  Lemma parameter_path {X : Type} k vs (g : V -> @Tree K V X) b x :
    In (b,x) (paths (parameter k vs g)) <->
    exists v rest, In v vs /\ b = (k,v)::rest /\ In (rest,x) (paths (g v)).
  Proof.
    cbn [paths]. rewrite in_flat_map. split.
    - intros [v [H P]]. apply in_map_iff in P as [[p y] [E P]].
      cbn in E. injection E as <- <-. exists v,p. auto.
    - intros [v [p [H [-> P]]]]. exists v. split; [exact H|].
      apply in_map_iff. exists (p,x). auto.
  Qed.

  Lemma sequence_path {X Y : Type} (t : @Tree K V X) (f : X -> @Tree K V Y) b y :
    In (b,y) (paths (Parameters.subst t f)) <->
    exists x p q, b = p ++ q /\ In (p,x) (paths t) /\ In (q,y) (paths (f x)).
  Proof.
    revert b. induction t as [x| |k vs g IH]; intro b; cbn [Parameters.subst].
    - split.
      + intro H. exists x,[],b. repeat split; [now left|exact H].
      + intros [z [p [q [-> [[E|[]] H]]]]]. now injection E as <- <-.
    - split; [contradiction|intros [x [p [q [_ [[] _]]]]]].
    - rewrite parameter_path. split.
      + intros [v [r [D [-> P]]]]. apply IH in P as [x [p [q [-> [L R]]]]].
        exists x,((k,v)::p),q. split; [reflexivity|]. split; [|exact R].
        apply parameter_path. exists v,p. auto.
      + intros [x [p [q [-> [L R]]]]]. apply parameter_path in L as [v [r [D [-> L]]]].
        exists v,(r++q). split; [exact D|]. split; [reflexivity|].
        apply IH. exists x,r,q. auto.
  Qed.
End Paths.

Section Names.
  Context {K V S : Type}
    (ke : forall k l : K, {k=l}+{k<>l}) (ve : forall a b : V, {a=b}+{a<>b}).
  Definition Scope := list (K * list V).
  Definition Valuation := list (K * V).
  (* Typed ports have already been linked. A case table is a finite list
     of labels and a family whose values outside that list are unobservable. *)
  Inductive Program : Stage S -> Stage S -> Type :=
  | linked : forall {A B}, Body ke ve A B -> Program A B
  | seq : forall {A I B}, Program A I -> Program I B -> Program A B
  | declare : forall {A B} (k : K) (vs : list V),
      vs <> [] -> NoDup vs -> Program A B -> Program A B
  | cases : forall {A B}, K -> list V -> (V -> Program A B) -> Program A B.

  Fixpoint scoped {A B} (p : Program A B) (G : Scope) : Prop :=
    match p with
    | linked _ => True
    | seq l r => scoped l G /\ scoped r G
    | declare k vs _ _ q => lookup ke k G = None /\ scoped q ((k,vs)::G)
    | cases k vs arms => exists domain, lookup ke k G = Some domain /\
        Permutation domain vs /\ forall v, In v vs -> scoped (arms v) G
    end.

  Definition conforms (G : Scope) (e : Valuation) := forall k vs,
    lookup ke k G = Some vs -> exists v, lookup ke k e = Some v /\ In v vs.

  Lemma extend G e k vs v : conforms G e -> In v vs ->
    conforms ((k,vs)::G) ((k,v)::e).
  Proof.
    intros C D j labels H. cbn [lookup] in *. destruct (ke j k).
    - injection H as <-. exists v. auto.
    - exact (C _ _ H).
  Qed.

  (* Big-step semantics: declarations extend the lexical environment and
     write one entry. Case analysis reads it and writes nothing of its own. *)
  Fixpoint runs {A B} (p : Program A B) (e : Valuation) (s : S) :
    artifact A -> Valuation -> artifact B -> Prop :=
    match p with
    | linked f => fun x b y => In (b,y) (paths (evaluate ke ve f s x))
    | seq l r => fun x b y => exists z a c,
        b = a ++ c /\ runs l e s x a z /\ runs r e s z c y
    | declare k vs _ _ q => fun x b y => exists v rest,
        In v vs /\ b = (k,v)::rest /\ runs q ((k,v)::e) s x rest y
    | cases k vs arms => fun x b y => exists v,
        lookup ke k e = Some v /\ In v vs /\ runs (arms v) e s x b y
    end.

  Definition unbound (A B : Stage S) : Body ke ve A B.
  Proof.
    refine (call ke ve (fun _ _ => failure _) _). intros s x H b y ks E. discriminate.
  Defined.

  Fixpoint lower {A B} (p : Program A B) (e : Valuation) : Body ke ve A B :=
    match p with
    | linked f => f
    | seq l r => letBind ke ve (lower l e) (lower r e)
    | declare k vs N U q => bindParameter ke ve k vs N U (fun v => lower q ((k,v)::e))
    | cases k _ arms => match lookup ke k e with
      | Some v => lower (arms v) e
      | None => unbound _ _
      end
    end.

  Theorem lower_correct {A B} (p : Program A B) G e s x b y :
    scoped p G -> conforms G e ->
    (runs p e s x b y <-> In (b,y) (paths (evaluate ke ve (lower p e) s x))).
  Proof.
    revert G e x b y. induction p as [A B f|A I B l L r R|A B k vs N U q IH|A B k vs arms IH];
      intros G e x b y H C; cbn [scoped] in H; cbn [runs lower evaluate].
    - reflexivity.
    - destruct H as [HL HR]. etransitivity; [|symmetry; apply sequence_path].
      split; intros [z [a [c [E [P Q]]]]]; exists z,a,c.
      all: split; [exact E|]; split; [now apply (L G e x a z HL C)|now apply (R G e z c y HR C)].
    - destruct H as [_ H]. etransitivity; [|symmetry; apply parameter_path].
      split; intros [v [r [D [E P]]]]; exists v,r.
      all: split; [exact D|]; split; [exact E|]; now apply (IH _ _ x r y H (extend G e k vs v C D)).
    - destruct H as [domain [H [M T]]]. destruct (C k domain H) as [v [E D]].
      pose proof (Permutation_in v M D) as A0. rewrite E.
      rewrite <- (IH v G e x b y (T v A0) C). split.
      + intros [w [F [_ P]]]. now injection F as <-.
      + intro P. exists v. auto.
  Qed.

  Theorem closed_schedule {A B} (p : Program A B) s x b y :
    scoped p [] -> realizes A s x -> NoDup (map fst b) -> runs p [] s x b y ->
    Symbolic.exact (propose A B (elaborate ke ve (lower p [])) s x) b y /\ realizes B s y.
  Proof.
    intros H X N P. apply planned_function; [exact X|exact N|].
    assert (C : conforms [] []) by (intros k vs E; discriminate).
    now apply (lower_correct p [] [] s x b y H C).
  Qed.
End Names.

Print Assumptions sequence_path.
Print Assumptions lower_correct.
Print Assumptions closed_schedule.
