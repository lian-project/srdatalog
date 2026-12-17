From Stdlib Require Import List Sorting.Permutation.
From Calculus Require Import Symbolic Parameters Outcomes Optimization.
Set Universe Polymorphism.

(* Replay checks the predicate without needing a price or an ordering.
   Rejection is a checked outcome, distinct from a missing receipt. *)
Definition validate {X E : Type} (eligible : X -> bool + E) (out : X + E) : option X + E :=
  match out with
  | inr e => inr e
  | inl x => match eligible x with
    | inr e => inr e
    | inl false => inl None
    | inl true => inl (Some x)
    end
  end.

Section Assessment.
  Context {R X C E : Type} (eligible : X -> bool + E) (price : X -> C + E).

  Theorem assess_validate (b : R) out :
    Outcomes.assess eligible price b out =
    match validate eligible out with
    | inr e => inr e
    | inl None => inl None
    | inl (Some x) => match price x with
      | inr e => inr e
      | inl c => inl (Some (c,b,x))
      end
    end.
  Proof.
    destruct out as [x|]; [|reflexivity]. cbn [Outcomes.assess validate].
    now destruct (eligible x) as [[]|].
  Qed.

  Theorem assess_rejected (b : R) x : eligible x = inl false ->
    Outcomes.assess eligible price b (inl x) = inl None.
  Proof. rewrite assess_validate. cbn [validate]. now intros ->. Qed.
End Assessment.

Section Agreement.
  Context {K V X E : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b}) (t : @Tree K V (X + E))
    (eligible : X -> bool + E).

  Definition validated := Symbolic.thenDo (interpret ke ve t)
    (fun r => Some (validate eligible r)).

  Theorem validated_exact b r : Symbolic.exact (interpret ke ve t) b r ->
    forall out, Symbolic.exact validated b out <-> validate eligible r = out.
  Proof.
    intros [N [ks [H P]]] out. unfold Symbolic.exact, validated.
    cbn [Symbolic.thenDo Symbolic.resolve]. rewrite H. split.
    - intros [_ [js [D _]]]. now injection D.
    - intros <-. split; [exact N|now exists ks].
  Qed.

  Local Notation Receipt := (list (K * V)).
  Context {C : Type} (price : X -> C + E) (before : C * Receipt -> C * Receipt -> bool).

  (* Only the winning receipt needs unique keys. Domain validity alone
     does not prevent two successive parameters from using the same key. *)
  Theorem selected_agreement pins c b x :
    Outcomes.select eligible price before (Outcomes.restrict ke ve pins t) = inl (Some (c,b,x)) ->
    NoDup (map fst b) ->
    incl pins b /\ eligible x = inl true /\ price x = inl c /\
    Symbolic.exact (interpret ke ve t) b (inl x) /\
    Symbolic.exact validated b (inl (Some x)).
  Proof.
    intros W N. apply Optimization.selected_row in W as [I [A P]].
    apply Outcomes.restricted_path in I as [I B].
    assert (H : Symbolic.exact (interpret ke ve t) b (inl x)).
    { apply enumeration_exact. split; [exact N|]. exists b. now split. }
    split; [exact B|]. split; [exact A|]. split; [exact P|]. split; [exact H|].
    apply (validated_exact b _ H). cbn [validate]. now rewrite A.
  Qed.
End Agreement.

Print Assumptions assess_validate.
Print Assumptions assess_rejected.
Print Assumptions validated_exact.
Print Assumptions selected_agreement.
