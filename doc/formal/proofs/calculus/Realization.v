From Stdlib Require Import List Lia.
From Calculus Require Translation.
From Calculus Require Export Decision Publication Strategy.
Unset Implicit Arguments.
Set Universe Polymorphism.
(* A singleton input must compose with stages that package a store type. *)
Unset Universe Minimization ToSet.

(* Inputs can be specialized to a single expression without requiring a
   rewrite to be applicable to every other expression of its type. *)
Definition point {S} (A : Stage S) (x : artifact A) : Stage S :=
  {| artifact := unit; Pipeline.realizes := fun s _ => Pipeline.realizes A s x |}.

(* The representation-changing pure compiler is a generator too. Its
   specification is the original typed source term; no global IR or
   common value representation is needed. *)
Section Pure.
  Context {B C} {S : Ty B -> Ty B -> Type} {T : Ty C -> Ty C -> Type}
    (F : B -> Ty C) (M : Model S) (N : Model T)
    (R : forall b, carrier M b -> Val (carrier N) (F b) -> Prop)
    {a b : Ty B}.
  Definition original : Stage (Tm S a b) :=
    {| artifact := Tm S a b; Pipeline.realizes := eq |}.
  Definition translated : Stage (Tm S a b) :=
    {| artifact := Tm T (Translation.image F a) (Translation.image F b);
       Pipeline.realizes := Translation.implements F M N R |}.

  Definition translation (rules : @Translation.Clauses _ _ S T F)
      (H : Translation.lawful F M N R rules) :
      Pass original translated.
  Proof.
    refine (@Build_Pass _ original translated (fun t => Translation.lower F rules t) _).
    intros p q E. change (p = q) in E. subst. exact (Translation.fundamental F M N R rules H q).
  Defined.
End Pure.

(* The layout carries its construction laws. Access additionally supplies
   the observation used by this particular consumer. Different branches
   can have unrelated store types. *)
Record Access (A : Type) := {
  storage : Type;
  layout : Layout A storage;
  member : Reader layout membership
}.
Arguments storage {A} _.
Arguments layout {A} _.
Arguments member {A} _.

Definition paired {A T} (r : Access A) (extra : Layout A T) : Access A :=
  {| storage := (storage r * T)%type;
     layout := together (layout r) extra;
     member := throughLeft (layout r) extra (member r) |}.

Record Schedule (I A : Type) := {
  chunks : list (list I);
  collect : list A -> list A
}.
Arguments chunks {I A} _.
Arguments collect {I A} _.

(* Residual target: no planner, strategy, price, path or correctness proof
   is needed to run it. Both representations are existentially packaged. *)
Record Code (A : Type) := {
  base : Type;
  frontier : Type;
  init : list A -> Work unit (Image A base frontier);
  body : Image A base frontier -> Work unit (Image A base frontier);
  observe : Image A base frontier -> Facts A
}.
Arguments base {A} _.
Arguments frontier {A} _.
Arguments init {A} _ _.
Arguments body {A} _ _.
Arguments observe {A} _ _.

Lemma empty_support {A} (xs : list A) p : support xs p -> equiv p empty -> xs = nil.
Proof.
  intros H D. destruct xs as [|x rest]; [reflexivity|].
  specialize (H x). rewrite D in H. discriminate (proj1 H (or_introl eq_refl)).
Qed.

Section Physical.
  Context {A I : Type} (scan : list I).
  Local Notation Spec := (@Driver A).

  Definition access : Stage Spec :=
    {| artifact := Access A;
       Pipeline.realizes := fun _ r => forall p v, represents (layout r) p v ->
         equiv (readIndex (member r) v) p |}.
  Definition scheduling : Stage Spec :=
    {| artifact := Schedule I A;
       Pipeline.realizes := fun _ r => partitions scan (chunks r) /\ preserves_support (collect r) |}.

  Definition supply {X : Stage Spec} (r : Access A) : Pass X access.
  Proof.
    refine (@Build_Pass Spec X access (fun _ => offer r) _).
    intros d x _ p v H y. exact (reads (member r) p v H y).
  Defined.

  Definition materialize {T} (extra : Layout A T) : Pass access access.
  Proof.
    refine (@Build_Pass Spec access access (fun r => offer (paired r extra)) _).
    intros d r R p v [H _]. exact (R p (fst v) H).
  Defined.

  Definition schedule {X : Stage Spec} (r : Schedule I A)
      (P : partitions scan (chunks r)) (C : preserves_support (collect r)) : Pass X scheduling.
  Proof. refine (@Build_Pass Spec X scheduling (fun _ => offer r) _). intros. exact (conj P C). Defined.

  Definition executes (d : Spec) (c : Code A) :=
    forall seed F domain xs, monotone F -> strict F -> covers F d ->
      (forall n, Iteration.inside domain (reference seed F n)) -> batch xs seed ->
      let v := result tt (init c xs) in
      (exists k w, execution (body c) v k w /\ k <= S (length domain)) /\
      (forall k w, execution (body c) v k w ->
         exists p, least seed F p /\ equiv (observe c w) p /\ fst (snd w) = nil).
  Definition target : Stage Spec := {| artifact := Code A; Pipeline.realizes := executes |}.

  (* A deterministic evaluator for residual code. No pricing, selection,
     proof search or reference-state recomputation occurs inside the loop. *)
  Fixpoint drive (c : Code A) fuel (v : Image A (base c) (frontier c)) :=
    match fuel with
    | 0 => None
    | S n => let w := result tt (body c v) in
        match fst (snd w) with nil => Some w | _ :: _ => drive c n w end
    end.

  Lemma replay_execution (c : Code A) v k w : execution (body c) v k w ->
      forall fuel, k <= fuel -> drive c fuel v = Some w.
  Proof.
    intro E. induction E as [v n w T Z|v n w k u T N H IH]; intros [|fuel] B; try lia;
      cbn [drive]; rewrite <- (proj1 (completed _ _ _ _ T)).
    - now rewrite Z.
    - destruct (fst (snd w)); [contradiction|]. apply IH. lia.
  Qed.

  Definition execute (c : Code A) (domain xs : list A) :=
    drive c (S (length domain)) (result tt (init c xs)).

  Theorem run_correct d c (H : executes d c) seed F domain xs :
      monotone F -> strict F -> covers F d ->
      (forall n, Iteration.inside domain (reference seed F n)) -> batch xs seed ->
      exists w p, execute c domain xs = Some w /\ least seed F p /\
        equiv (observe c w) p /\ fst (snd w) = nil.
  Proof.
    intros M Z C D B. destruct (H seed F domain xs M Z C D B) as [[k [w [T L]]] Q].
    destruct (Q k w T) as [p P]. exists w, p. split; [|exact P].
    exact (replay_execution c _ _ _ T _ L).
  Qed.

  (* The open front end specifies only how a pure expression is applied
     to an occurrence and how the result contributes to a candidate bag. *)
  Context {B} {Op : Ty B -> Ty B -> Type} (M : Model Op) {a b : Ty B}
    (input : @State A -> I -> Val (carrier M) a)
    (output : I -> Val (carrier M) b -> list A).

  Definition emit (p : Tm Op a b) (s : @State A) (i : I) := output i (eval M p (input s i)).
  Definition denotes (d : Spec) (p : Tm Op a b) := forall s t : @State A,
    equiv (fst t) (fst s) -> equiv (snd t) (snd s) ->
    support (flat_map (emit p t) scan) (d (fst s) (snd s)).
  Definition source : Stage Spec := {| artifact := Tm Op a b; Pipeline.realizes := denotes |}.

  Definition rewritePass (p : Tm Op a b) {L} (H : satisfies L M) (s : Script L a b p) :
      Pass (point source p) source.
  Proof.
    refine (@Build_Pass Spec (point source p) source (fun _ => run s) _). intros d [] P.
    eapply consequence; [exact (derives_all s)|]. intros q D u v E F x.
    assert (K : flat_map (emit q v) scan = flat_map (emit p v) scan).
    { generalize scan. intro xs. induction xs as [|i xs IH]; [reflexivity|].
      cbn [flat_map]. unfold emit in *. now rewrite (Equations.sound L M H _ _ _ _ D), IH. }
    rewrite K. exact (P u v E F x).
  Defined.

  Definition design := product source (product (product access access) scheduling).
  Variable dec : forall x y : A, {x = y} + {x <> y}.

  Definition worker (p : Tm Op a b) (l r : Access A) (v : Image A (storage l) (storage r)) :=
    emit p (readIndex (member l) (fst v), readIndex (member r) (snd (snd v))).

  Definition lower (p : Tm Op a b) (l r : Access A) (s : Schedule I A) : Code A :=
    {| base := storage l; frontier := storage r;
       init := initialize (layout l) (layout r);
       body := prepare (layout l) (layout r) (worker p l r) (member l) dec (chunks s) (collect s);
       observe := fun v => readIndex (member l) (fst v) |}.

  Definition synchronize : Pass design target.
  Proof.
    refine (@Build_Pass Spec design target
      (fun z => let '(p, ((l,r),s)) := z in offer (lower p l r s)) _).
    intros d [p [[l r] s]] [P [[L R] [U V]]] seed F domain xs M0 Z C finite B0.
    assert (K : Publication.realizes (layout l) (layout r) d scan (worker p l r)).
    { intros u v [H [_ D]].
      exact (P u (readIndex (member l) (fst v), readIndex (member r) (snd (snd v)))
        (L _ _ H) (R _ _ D)). }
    destruct (from_load (layout l) (layout r) d scan (worker p l r) (member l) dec
      (chunks s) (collect s) K U V seed F M0 C domain finite Z xs B0) as [T Q].
    split; [exact T|]. intros k w E. destruct (Q k w E) as [u [[H [[_ W] _]] [N D]]].
    exists (fst u). split; [exact N|]. split; [exact (L _ _ H)|].
    exact (empty_support _ _ W D).
  Defined.
End Physical.

Print Assumptions translation.
Print Assumptions run_correct.
Print Assumptions materialize.
Print Assumptions rewritePass.
Print Assumptions synchronize.
