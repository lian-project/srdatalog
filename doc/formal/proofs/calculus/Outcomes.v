From Stdlib Require Import List Bool Sorting.Permutation.
From Calculus Require Import Symbolic Parameters Scoped.
Import ListNotations.
Set Universe Polymorphism.

(* A broken check is a visible terminal result, not Tree.failure (no path).
   Elaboration errors, including malformed scopes, precede this semantics. *)
Section Checked.
  Context {K V E : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b}).
  Local Notation Receipt := (list (K * V)).
  Local Notation M := (fun X : Type => @Tree K V (X + E)).

  Definition bind {X Y} (t : M X) (f : X -> M Y) : M Y :=
    Parameters.subst t (fun r => match r with
      | inl x => f x | inr e => result (inr e) end).

  Theorem failed_bind {X Y} (e : E) (f : X -> M Y) :
    bind (result (inr e)) f = result (inr e).
  Proof. reflexivity. Qed.

  Definition entry_eq (x y : K * V) : {x=y}+{x<>y}.
  Proof. decide equality. Defined.
  Definition covers (pins b : Receipt) : bool :=
    forallb (fun p => if in_dec entry_eq p b then true else false) pins.
  Lemma covers_spec pins b : covers pins b = true <-> incl pins b.
  Proof.
    unfold covers, incl. rewrite forallb_forall. split; intros H x I;
      specialize (H x I); destruct (in_dec entry_eq x b); auto; discriminate.
  Qed.

  Definition restrict {X} (pins : Receipt) (t : M X) :=
    filter (fun row => covers pins (fst row)) (paths t).

  Theorem restricted_path {X} pins (t : M X) b r :
    In (b,r) (restrict pins t) <-> In (b,r) (paths t) /\ incl pins b.
  Proof. unfold restrict. rewrite filter_In. cbn [fst]. now rewrite covers_spec. Qed.

  (* In particular a rejected prefix cannot acquire a later key. A failure
     of the continuation, on the other hand, carries both receipts. *)
  Theorem checked_failure {X Y} pins (t : M X) (f : X -> M Y) b e :
    In (b,inr e) (restrict pins (bind t f)) <->
    incl pins b /\ (In (b,inr e) (paths t) \/
      exists x p q, b = p ++ q /\ In (p,inl x) (paths t) /\ In (q,inr e) (paths (f x))).
  Proof.
    rewrite restricted_path. unfold bind. rewrite sequence_path. split.
    - intros [[[x|err] [p [q [-> [P Q]]]]] I]; split; try exact I.
      + right. exists x,p,q. auto.
      + destruct Q as [H|[]]. injection H as <- <-. rewrite app_nil_r. now left.
    - intros [I [H|[x [p [q [B [P Q]]]]]]]; split; try exact I.
      + exists (inr e),b,[]. rewrite app_nil_r. split; [reflexivity|]. split; [exact H|now left].
      + exists (inl x),p,q. auto.
  Qed.

  Theorem checked_replay {X} (t : M X) b r :
    Symbolic.exact (interpret ke ve t) b r <->
    NoDup (map fst b) /\ exists p, In (p,r) (restrict b t) /\ Permutation p b.
  Proof.
    rewrite enumeration_exact. split; intros [N [p [H P]]]; split; try exact N; exists p;
      split; try exact P.
    - apply restricted_path. split; [exact H|]. intros a A. now apply (Permutation_in a (Permutation_sym P)).
    - now apply restricted_path in H as [H _].
  Qed.
End Checked.

(* Constraint rejection is not an error. Only eligible outputs are priced.
   Collect is the specification; Rust fuses this with a streaming minimum. *)
Section Ranking.
  Context {R X C E : Type} (eligible : X -> bool + E) (price : X -> C + E).
  Local Notation Candidate := (C * R * X)%type.
  Definition assess (b : R) (out : X + E) : option Candidate + E :=
    match out with
    | inr e => inr e
    | inl x => match eligible x with
      | inr e => inr e | inl false => inl None
      | inl true => match price x with
        | inr e => inr e | inl c => inl (Some (c,b,x)) end
      end
    end.
  Fixpoint collect (rows : list (R * (X + E))) : list Candidate + E :=
    match rows with
    | [] => inl []
    | (b,r)::tail => match assess b r with
      | inr e => inr e
      | inl None => collect tail
      | inl (Some a) => match collect tail with
        | inr e => inr e | inl l => inl (a::l) end
      end
    end.

  Theorem collected rows l : collect rows = inl l -> forall b r,
    In (b,r) rows -> exists o, assess b r = inl o /\ forall a, o = Some a -> In a l.
  Proof.
    revert l. induction rows as [|[k v] tail IH]; intros l L b r H; [contradiction|].
    cbn [collect] in L. destruct (assess k v) as [[a|]|e] eqn:A; try discriminate.
    - destruct (collect tail) as [rest|] eqn:D; [|discriminate]. injection L as <-.
      destruct H as [F|H].
      + injection F as <- <-. exists (Some a). split; [exact A|]. intros y Y. injection Y as <-. now left.
      + destruct (IH rest eq_refl b r H) as [o [O M]]. exists o. split; [exact O|]. intros. right. auto.
    - destruct H as [F|H].
      + injection F as <- <-. exists None. split; [exact A|discriminate].
      + exact (IH l L b r H).
  Qed.

  Variable before : C * R -> C * R -> bool.
  Hypothesis total : forall a b, before a b = false -> before b a = true.
  Hypothesis trans : forall a b c, before a b = true -> before b c = true -> before a c = true.
  Fixpoint minimum (l : list Candidate) : option Candidate :=
    match l with
    | [] => None
    | a::tail => match minimum tail with
      | Some b => if before (fst a) (fst b) then Some a else Some b
      | None => Some a end
    end.
  Definition select rows : option Candidate + E :=
    match collect rows with inl l => inl (minimum l) | inr e => inr e end.

  Theorem minimum_spec l : match minimum l with
    | None => l = []
    | Some a => In a l /\ forall b, In b l -> before (fst a) (fst b) = true end.
  Proof.
    assert (refl : forall a, before a a = true).
    { intro a. destruct (before a a) eqn:H; [reflexivity|]. exact (eq_trans (eq_sym H) (total a a H)). }
    induction l as [|a tail IH]; [reflexivity|]. cbn [minimum].
    destruct (minimum tail) as [b|].
    - destruct IH as [I M]. destruct (before (fst a) (fst b)) eqn:B.
      + split; [now left|]. intros y [<-|H]; [apply refl|eauto].
      + split; [now right|]. intros y [<-|H]; [now apply total|now apply M].
    - subst tail. split; [now left|]. intros y [<-|[]]. apply refl.
  Qed.

  Theorem selected_minimal rows c b x : select rows = inl (Some (c,b,x)) ->
    forall k y d, In (k,inl y) rows -> eligible y = inl true -> price y = inl d ->
      before (c,b) (d,k) = true.
  Proof.
    unfold select. destruct (collect rows) as [l|] eqn:L; [|discriminate].
    intro H. injection H as H. pose proof (minimum_spec l) as M. rewrite H in M.
    intros k y d I A P. destruct (collected rows l L k _ I) as [o [O D]].
    cbn [assess] in O. rewrite A,P in O. injection O as <-. exact (proj2 M _ (D _ eq_refl)).
  Qed.
End Ranking.

Print Assumptions failed_bind.
Print Assumptions checked_failure.
Print Assumptions checked_replay.
Print Assumptions collected.
Print Assumptions minimum_spec.
Print Assumptions selected_minimal.
