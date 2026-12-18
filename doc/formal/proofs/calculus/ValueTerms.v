From Stdlib Require Import List Bool NArith.
From Calculus Require Import Elaboration.
From Routes Require Policy.
Import ListNotations.
Set Universe Polymorphism.

(* None denotes the root. A qualified path always names a package. *)
Section Values.
  Context {Package Id Sort : Type} (V : Sort -> Type)
    (eq_sort : forall i j : Sort, {i = j} + {i <> j}).
  Definition Namespace := option Package.
  Inductive Reference := bare (name : Id) | qualified (package : Package) (name : Id).
  Definition qualify (scope : Namespace) (r : Reference) : Namespace * Id :=
    match r with bare n => (scope,n) | qualified p n => (Some p,n) end.

  (* Literal classes are assigned by the host, not by constructor names.
     Suffixes have already been resolved to nominal unsigned types. *)
  Inductive Literal := boolean (b : bool) | unsigned (n : N) (suffix : option Sort).
  Inductive Literals (i : Sort) :=
  | no_literals
  | booleans (inject : bool -> V i)
  | numbers (maximum : N) (inject : N -> V i).
  Arguments no_literals {i}.
  Arguments booleans {i} _.
  Arguments numbers {i} _ _.
  Context (literals : forall i, Literals i).
  Definition suffix_ok i suffix :=
    match suffix with None => true | Some j => if eq_sort j i then true else false end.
  Definition decode i l : option (V i) :=
    match literals i, l with
    | booleans inject, boolean b => Some (inject b)
    | numbers maximum inject, unsigned n suffix =>
        if suffix_ok i suffix && N.leb n maximum then Some (inject n) else None
    | _, _ => None
    end.

  Theorem unsigned_exact i maximum inject n suffix v :
    literals i = numbers maximum inject ->
    (decode i (unsigned n suffix) = Some v <->
      (suffix = None \/ suffix = Some i) /\ (n <= maximum)%N /\ inject n = v).
  Proof.
    intro L. unfold decode. rewrite L.
    assert (S : suffix_ok i suffix = true <-> suffix = None \/ suffix = Some i).
    { destruct suffix as [j|]; cbn [suffix_ok]; [destruct (eq_sort j i)|]; intuition congruence. }
    destruct (suffix_ok i suffix && N.leb n maximum) eqn:E.
    - rewrite andb_true_iff, S, N.leb_le in E. intuition congruence.
    - split; [discriminate|]. intros [A [B _]].
      apply S in A. apply N.leb_le in B. now rewrite A,B in E.
  Qed.

  (* A bare name and a nullary application are different syntax. *)
  Inductive Term :=
  | literal (l : Literal)
  | name (r : Reference)
  | call (r : Reference) (ts : Terms)
  with Terms :=
  | empty
  | argument (t : Term) (ts : Terms).
  Scheme term_induction := Induction for Term Sort Prop
    with terms_induction := Induction for Terms Sort Prop.
  Combined Scheme syntax_induction from term_induction, terms_induction.

  Fixpoint Tuple (signature : list Sort) : Type :=
    match signature with [] => unit | i :: rest => (V i * Tuple rest)%type end.
  Inductive Entry (i : Sort) :=
  | constant (x : V i)
  | constructor (signature : list Sort) (build : Tuple signature -> option (V i)).
  Arguments constant {i} _.
  Arguments constructor {i} _ _.
  Definition Library := @Environment (Namespace * Id) Sort Entry.
  Definition binding (lib : Library) scope r := lookup Entry eq_sort lib (qualify scope r).
  Definition owner scope r := fst (qualify scope r).

  (* Check result sort before dispatch. Child expectations come from the
     signature; their lexical scope comes from the resolved constructor. *)
  Fixpoint denote (lib : Library) scope t i {struct t} : option (V i) :=
    match t with
    | literal l => decode i l
    | name r => match binding lib scope r i with
      | Some (constant x) => Some x | _ => None end
    | call r ts => match binding lib scope r i with
      | Some (constructor sig build) =>
          match arguments lib (owner scope r) ts sig with
          | Some xs => build xs | None => None end
      | _ => None end
    end
  with arguments (lib : Library) scope ts sig {struct ts} : option (Tuple sig) :=
    match ts with
    | empty => match sig as s return option (Tuple s) with
      | [] => Some tt | _ => None end
    | argument t rest => match sig as s return option (Tuple s) with
      | [] => None
      | i :: tail => match denote lib scope t i, arguments lib scope rest tail with
        | Some x, Some xs => Some (x,xs) | _, _ => None end
      end
    end.

  Section Correctness.
    Context (lib : Library).

    (* Declarative judgments. The indices force each argument to have the
       corresponding domain type and each successful call its codomain. *)
    Inductive Evaluates : Namespace -> Term -> forall i, V i -> Prop :=
    | evaluates_literal : forall scope l i x, decode i l = Some x ->
        Evaluates scope (literal l) i x
    | evaluates_name : forall scope r i x, binding lib scope r i = Some (constant x) ->
        Evaluates scope (name r) i x
    | evaluates_call : forall scope r ts i sig build xs x,
        binding lib scope r i = Some (constructor sig build) ->
        Supplies (owner scope r) ts sig xs -> build xs = Some x ->
        Evaluates scope (call r ts) i x
    with Supplies : Namespace -> Terms -> forall sig, Tuple sig -> Prop :=
    | supplies_empty : forall scope, Supplies scope empty [] tt
    | supplies_argument : forall scope t ts i sig x xs,
        Evaluates scope t i x -> Supplies scope ts sig xs ->
        Supplies scope (argument t ts) (i :: sig) (x,xs).

    Scheme evaluates_induction := Induction for Evaluates Sort Prop
      with supplies_induction := Induction for Supplies Sort Prop.
    Combined Scheme derivation_induction from evaluates_induction, supplies_induction.

    Lemma sound :
      (forall t scope i x, denote lib scope t i = Some x -> Evaluates scope t i x) /\
      (forall ts scope sig xs, arguments lib scope ts sig = Some xs -> Supplies scope ts sig xs).
    Proof.
      apply syntax_induction; cbn [denote arguments].
      - intros. now constructor.
      - intros r scope i x. destruct (binding lib scope r i) as [[v|]|] eqn:E;
          try discriminate. injection 1 as <-. now constructor.
      - intros r ts IH scope i x. destruct (binding lib scope r i) as [[|sig build]|] eqn:E;
          try discriminate. destruct (arguments lib (owner scope r) ts sig) as [xs|] eqn:A;
          [|discriminate]. intro B. eapply evaluates_call; [exact E|exact (IH _ _ _ A)|exact B].
      - intros scope [|i sig] xs; [|discriminate]. injection 1 as <-. constructor.
      - intros t T ts TS scope [|i sig] xs; [discriminate|].
        destruct (denote lib scope t i) as [x|] eqn:E; [|discriminate].
        destruct (arguments lib scope ts sig) as [vs|] eqn:A; [|discriminate].
        injection 1 as <-. constructor; auto.
    Qed.

    Lemma complete :
      (forall scope t i x, Evaluates scope t i x -> denote lib scope t i = Some x) /\
      (forall scope ts sig xs, Supplies scope ts sig xs -> arguments lib scope ts sig = Some xs).
    Proof.
      apply derivation_induction; cbn [denote arguments].
      - auto.
      - intros * ->. reflexivity.
      - intros * -> _ ->. trivial.
      - reflexivity.
      - intros * _ -> _ ->. reflexivity.
    Qed.

    Theorem evaluation_exact scope t i x :
      denote lib scope t i = Some x <-> Evaluates scope t i x.
    Proof. split; [apply sound|apply complete]. Qed.

    (* Static typing does not require the partial builder to succeed. *)
    Fixpoint typed scope t i {struct t} : Prop :=
      match t with
      | literal l => exists x, decode i l = Some x
      | name r => exists x, binding lib scope r i = Some (constant x)
      | call r ts => exists sig build,
          binding lib scope r i = Some (constructor sig build) /\
          typed_args (owner scope r) ts sig
      end
    with typed_args scope ts sig {struct ts} : Prop :=
      match ts, sig with
      | empty, [] => True
      | argument t rest, i :: tail => typed scope t i /\ typed_args scope rest tail
      | _, _ => False
      end.

    Theorem type_sound :
      (forall scope t i x, Evaluates scope t i x -> typed scope t i) /\
      (forall scope ts sig xs, Supplies scope ts sig xs -> typed_args scope ts sig).
    Proof. apply derivation_induction; cbn [typed typed_args]; eauto. Qed.

    Theorem ill_typed scope t i :
      ~ typed scope t i -> denote lib scope t i = None.
    Proof.
      intro N. destruct (denote lib scope t i) as [v|] eqn:E; [|reflexivity].
      exfalso. apply N. apply evaluation_exact in E. exact (proj1 type_sound _ _ _ _ E).
    Qed.

    Theorem wrong_sort scope r i j (e : Entry j) :
      lib (qualify scope r) = Some (existT Entry j e) -> j <> i ->
      denote lib scope (name r) i = None /\ forall ts, denote lib scope (call r ts) i = None.
    Proof.
      intros E N. cbn [denote]. unfold binding, lookup. rewrite E.
      destruct (eq_sort j i); [contradiction|auto].
    Qed.

    Theorem wrong_form scope r i :
      (forall v ts, binding lib scope r i = Some (constant v) ->
        denote lib scope (call r ts) i = None) /\
      (forall sig build, binding lib scope r i = Some (constructor sig build) ->
        denote lib scope (name r) i = None).
    Proof. cbn [denote]. split; intros * ->; reflexivity. Qed.

    Fixpoint arity ts := match ts with empty => 0 | argument _ rest => S (arity rest) end.
    Theorem wrong_arity scope r i sig build ts :
      binding lib scope r i = Some (constructor sig build) ->
      arity ts <> length sig -> denote lib scope (call r ts) i = None.
    Proof.
      intro B. cbn [denote]. rewrite B.
      assert (A : forall s scope, arity ts <> length s -> arguments lib scope ts s = None).
      { induction ts as [|t rest IH]; intros [|j tail] ns N;
          cbn [arity length] in N; try contradiction; try reflexivity.
        cbn [arguments]. rewrite IH by congruence. now destruct (denote lib ns t j). }
      intro N. now rewrite A.
    Qed.
  End Correctness.

  (* Relocation traverses the entire syntax, including nested qualifiers.
     Bindings include the typed builder itself, not a parser to transport. *)
  Context (rename : Package -> Package).
  Definition move r :=
    match r with bare n => bare n | qualified p n => qualified (rename p) n end.
  Fixpoint relocate t :=
    match t with
    | literal l => literal l
    | name r => name (move r)
    | call r ts => call (move r) (relocate_args ts)
    end
  with relocate_args ts :=
    match ts with
    | empty => empty
    | argument t rest => argument (relocate t) (relocate_args rest)
    end.

  Context (lib lib' : Library).
  Hypothesis bindings : forall scope n,
    lib' (option_map rename scope,n) = lib (scope,n).
  Lemma binding_relinked scope r i :
    binding lib' (option_map rename scope) (move r) i = binding lib scope r i.
  Proof.
    unfold binding, lookup. destruct r as [n|p n]; cbn [qualify move].
    - now rewrite bindings.
    - pose proof (bindings (Some p) n) as E. cbn [option_map] in E. now rewrite E.
  Qed.

  Lemma relinked :
    (forall t scope i,
      denote lib' (option_map rename scope) (relocate t) i = denote lib scope t i) /\
    (forall ts scope sig,
      arguments lib' (option_map rename scope) (relocate_args ts) sig = arguments lib scope ts sig).
  Proof.
    apply syntax_induction; cbn [relocate relocate_args denote arguments].
    - reflexivity.
    - intros. now rewrite binding_relinked.
    - intros r ts IH scope i. rewrite binding_relinked.
      destruct (binding lib scope r i) as [[|sig build]|]; try reflexivity.
      replace (owner (option_map rename scope) (move r)) with
        (option_map rename (owner scope r)) by (destruct r; reflexivity).
      now rewrite IH.
    - reflexivity.
    - intros t T ts TS scope [|i sig]; [reflexivity|]. now rewrite T,TS.
  Qed.

  Theorem denote_relinked scope t i :
    denote lib' (option_map rename scope) (relocate t) i = denote lib scope t i.
  Proof. apply relinked. Qed.

  (* Focus on one argument in a nonempty coordinate. Other assertions have
     already been elaborated. The operation may reject even a well-typed
     value; only the resulting restriction enters the existing solver. *)
  Context {D : Type} (i : Sort) (consume : V i -> option D) (meet : D -> D -> option D).
  Definition decide (env : Library) scope t (before after : list D) :=
    match denote env scope t i with
    | None => None
    | Some x => match consume x with
      | None => None
      | Some d => match before with
        | [] => solve meet d after
        | first :: rest => solve meet first (rest ++ d :: after)
        end
      end
    end.

  Theorem substitute_argument scope t u before after :
    denote lib scope t i = denote lib scope u i ->
    decide lib scope t before after = decide lib scope u before after.
  Proof. unfold decide. now intros ->. Qed.

  Theorem decision_relinked scope t before after :
    decide lib' (option_map rename scope) (relocate t) before after =
    decide lib scope t before after.
  Proof. unfold decide. now rewrite denote_relinked. Qed.

  Context {X : Type} (allows : D -> X -> Prop).
  Hypothesis intersection : forall a b x,
    accepts allows (meet a b) x <-> allows a x /\ allows b x.

  Theorem decision_exact scope t before after x :
    accepts allows (decide lib scope t before after) x <->
    exists v d, denote lib scope t i = Some v /\ consume v = Some d /\
      Forall (fun a => allows a x) (before ++ d :: after).
  Proof.
    unfold decide. destruct (denote lib scope t i) as [v|].
    - destruct (consume v) as [d|] eqn:E.
      + transitivity (Forall (fun a => allows a x) (before ++ d :: after)).
        * destruct before; cbn [app]; rewrite (solve_exact allows meet intersection),
            Forall_cons_iff; reflexivity.
        * split; [intro H; now exists v,d|intros [u [b [F [G H]]]]].
          injection F as <-. rewrite E in G. now injection G as <-.
      + split; [contradiction|intros [u [d [F [G _]]]]]. injection F as <-. congruence.
    - split; [contradiction|intros [u [d [F _]]]; discriminate].
  Qed.

  (* Each resolved property instance (including any subject such as R)
     chooses its own sort. Equality is needed here, not for arbitrary
     constructor inputs. Selectors have already produced the scope. *)
  Section Requirements.
    Context {Variant Plan Subject : Type}.
    Record Property (j : Sort) := {
      equal : forall a b : V j, {a = b} + {a <> b};
      observe : Variant -> Plan -> option (V j)
    }.
    Arguments equal {j} _ _ _.
    Arguments observe {j} _ _ _.
    Context (properties : @Environment (Namespace * Id * Subject) Sort Property).
    Record Requirement := {
      selected : list Variant;
      property : Reference;
      subject : Subject;
      rhs : Term
    }.

    Definition agrees {j} (p : Property j) v plan variant :=
      match observe p variant plan with
      | None => false
      | Some actual => if equal p actual v then true else false
      end.
    Definition check (r : Requirement) : option (Plan -> bool) :=
      match properties (qualify None (property r), subject r) with
      | None => None
      | Some (existT _ j p) =>
          match denote lib (owner None (property r)) (rhs r) j with
          | None => None
          | Some v => Some (fun plan => forallb (agrees p v plan) (selected r))
          end
      end.

    Definition satisfies (r : Requirement) plan :=
      match properties (qualify None (property r), subject r) with
      | None => False
      | Some (existT _ j p) => exists v,
          Evaluates lib (owner None (property r)) (rhs r) j v /\
          forall variant, In variant (selected r) -> observe p variant plan = Some v
      end.

    Theorem check_exact r plan :
      accepts (fun f p => f p = true) (check r) plan <-> satisfies r plan.
    Proof.
      unfold check, satisfies. destruct (properties _) as [[j p]|]; [|reflexivity].
      split.
      - destruct (denote lib _ _ j) as [v|] eqn:E; [|contradiction].
        cbn [accepts]. rewrite forallb_forall. intro H. exists v.
        split; [now apply evaluation_exact|]. intros variant I. specialize (H variant I).
        unfold agrees in H. destruct (observe p variant plan) as [a|]; [|discriminate].
        destruct (equal p a v); congruence.
      - intros [v [E H]]. apply evaluation_exact in E. rewrite E. cbn [accepts].
        apply forallb_forall. intros variant I. unfold agrees. rewrite (H variant I).
        destruct (equal p v v); congruence.
    Qed.

    Theorem wrong_rhs r j (p : Property j) :
      properties (qualify None (property r), subject r) = Some (existT _ j p) ->
      ~ typed lib (owner None (property r)) (rhs r) j -> check r = None.
    Proof.
      intros P T. unfold check. now rewrite P, (ill_typed lib _ _ _ T).
    Qed.

    (* A malformed clause prevents binding. It is not a filter rejecting
       arbitrary proposals, nor can a later conjunct override it. *)
    Fixpoint bind (rs : list Requirement) : option (Plan -> bool) :=
      match rs with
      | [] => Some (fun _ => true)
      | r :: rest => match check r, bind rest with
        | Some f, Some g => Some (fun plan => f plan && g plan)
        | _, _ => None end
      end.

    Theorem conjunction rs plan :
      accepts (fun f p => f p = true) (bind rs) plan <->
      Forall (fun r => satisfies r plan) rs.
    Proof.
      induction rs as [|r rs IH]; cbn [bind].
      - split; [constructor|reflexivity].
      - rewrite Forall_cons_iff, <- check_exact, <- IH.
        destruct (check r), (bind rs); cbn [accepts]; try tauto. apply andb_true_iff.
    Qed.

    Theorem rejected_clause rs r : In r rs -> check r = None -> bind rs = None.
    Proof.
      induction rs as [|a rs IH]; [contradiction|]. intros [<-|I] E; cbn [bind].
      - now rewrite E.
      - rewrite (IH I E). now destruct (check a).
    Qed.

    Definition applies rs r j (p : Property j) variant :=
      In r rs /\
      properties (qualify None (property r), subject r) = Some (existT _ j p) /\
      In variant (selected r).

    Lemma observed rs f plan r j p variant :
      bind rs = Some f -> f plan = true -> applies rs r j p variant ->
      exists v, denote lib (owner None (property r)) (rhs r) j = Some v /\
        observe p variant plan = Some v.
    Proof.
      intros B H [I [E S]]. pose proof (conjunction rs plan) as C. rewrite B in C.
      apply C in H. rewrite Forall_forall in H. specialize (H r I).
      unfold satisfies in H. rewrite E in H. destruct H as [v [Vrhs A]].
      exists v. split; [now apply evaluation_exact|now apply A].
    Qed.

    Theorem missing_observation rs f plan r j p variant :
      bind rs = Some f -> applies rs r j p variant ->
      observe p variant plan = None -> f plan <> true.
    Proof.
      intros B A M H. destruct (observed _ _ _ _ _ _ _ B H A) as [v [_ E]]. congruence.
    Qed.

    Theorem scoped_conflict rs f r s j p variant :
      bind rs = Some f -> applies rs r j p variant -> applies rs s j p variant ->
      denote lib (owner None (property r)) (rhs r) j <>
      denote lib (owner None (property s)) (rhs s) j ->
      forall plan, f plan <> true.
    Proof.
      intros B R S N plan H.
      destruct (observed _ _ _ _ _ _ _ B H R) as [v [Vrhs E]].
      destruct (observed _ _ _ _ _ _ _ B H S) as [w [F G]]. congruence.
    Qed.

    (* A requirement may guide construction of new candidates. The
       implementation check and the bound predicate apply to both sources. *)
    Context (implements : Plan -> Prop) (legal : Plan -> bool)
      (law : forall p, legal p = true <-> implements p).
    Theorem candidates_exact rs f (automatic : list Plan) (guided : list Requirement -> list Plan) plan :
      bind rs = Some f ->
      (In plan (Policy.validated (fun _ => legal) (fun _ => f) tt (automatic ++ guided rs)) <->
        (In plan automatic \/ In plan (guided rs)) /\ implements plan /\
        Forall (fun r => satisfies r plan) rs).
    Proof.
      intro B. pose proof (conjunction rs) as C. rewrite B in C.
      rewrite (Policy.validated_exact (fun _ => implements)
        (fun _ p => Forall (fun r => satisfies r p) rs)
        (fun _ => legal) (fun _ => f) (fun _ => law) (fun _ => C)), in_app_iff.
      reflexivity.
    Qed.
  End Requirements.
End Values.

(* Names.table, after successful typed evaluation. Keys are denotations,
   so aliases cannot fill two slots. The finite domain belongs to the caller. *)
Section Tables.
  Context {K A : Type}.
  Definition total_table (domain : list K) (entries : list (K * A)) :=
    length entries = length domain /\
    NoDup (map fst entries) /\ incl (map fst entries) domain.

  Lemma unique_entry (entries : list (K * A)) k :
    NoDup (map fst entries) -> In k (map fst entries) ->
    exists! v, In (k, v) entries.
  Proof.
    induction entries as [|[x a] xs IH]; simpl; [tauto|].
    intros H D. inversion H as [|? ? F N]; subst.
    destruct D as [E|D].
    - subst x. exists a. split; [now left|].
      intros v [E|I]; [now injection E|].
      exfalso. apply F. apply in_map_iff. now exists (k,v).
    - destruct (IH N D) as [v [I U]]. exists v. split; [now right|].
      intros w [E|J]; [injection E as E _; subst x; contradiction|now apply U].
  Qed.

  Theorem table_total domain entries :
    total_table domain entries ->
    forall k, In k domain -> exists! v, In (k,v) entries.
  Proof.
    intros [L [N I]] k H. apply unique_entry; [assumption|].
    assert (B : length domain <= length (map fst entries)).
    { rewrite length_map, L. constructor. }
    exact (NoDup_length_incl N B I k H).
  Qed.
End Tables.

Print Assumptions table_total.
Print Assumptions unsigned_exact.
Print Assumptions evaluation_exact.
Print Assumptions type_sound.
Print Assumptions ill_typed.
Print Assumptions wrong_sort.
Print Assumptions wrong_form.
Print Assumptions wrong_arity.
Print Assumptions check_exact.
Print Assumptions wrong_rhs.
Print Assumptions conjunction.
Print Assumptions rejected_clause.
Print Assumptions missing_observation.
Print Assumptions scoped_conflict.
Print Assumptions candidates_exact.
Print Assumptions denote_relinked.
Print Assumptions substitute_argument.
Print Assumptions decision_relinked.
Print Assumptions decision_exact.
