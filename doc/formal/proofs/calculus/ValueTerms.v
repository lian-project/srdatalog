From Stdlib Require Import List.
From Calculus Require Import Elaboration.
Import ListNotations.
Set Universe Polymorphism.

(* Parsed heads, not a grammar for the tokens inside parentheses. None as
   a namespace denotes the root; a qualified path always names a package. *)
Section Values.
  Context {Package Id Tokens Sort : Type} (V C : Sort -> Type)
    (eq_sort : forall i j : Sort, {i = j} + {i <> j}).
  Definition Namespace := option Package.
  Inductive Reference := bare (name : Id) | qualified (package : Package) (name : Id).
  Definition qualify (scope : Namespace) (r : Reference) : Namespace * Id :=
    match r with bare n => (scope,n) | qualified p n => (Some p,n) end.
  Record Term := term { head : Reference; arguments : option Tokens }.

  (* A single binding has one nominal sort and one form. C indexes trusted
     deterministic callbacks; invoke closes over the linked library and
     current parameters. Nested parsing/lookup inside a callback is opaque. *)
  Inductive Entry (i : Sort) := constant (x : V i) | constructor (c : C i).
  Arguments constant {i} _.
  Arguments constructor {i} _.
  Definition Library := @Environment (Namespace * Id) Sort Entry.
  Definition Invoke := forall i, C i -> Namespace -> Tokens -> option (V i).

  Definition denote (lib : Library) (invoke : Invoke) (scope : Namespace) (t : Term) i :=
    let path := qualify scope (head t) in
    match lookup Entry eq_sort lib path i, arguments t with
    | Some (constant x), None => Some x
    | Some (constructor c), Some args => invoke i c (fst path) args
    | _, _ => None
    end.

  Theorem wrong_sort lib invoke scope t i j (e : Entry j) :
    lib (qualify scope (head t)) = Some (existT Entry j e) -> j <> i ->
    denote lib invoke scope t i = None.
  Proof.
    intros E N. unfold denote, lookup. rewrite E.
    destruct (eq_sort j i); [contradiction|reflexivity].
  Qed.

  (* Move the enclosing operation's scope and every explicit qualifier.
     There is no generic way to rename opaque tokens: the package supplies
     their transport and must justify the corresponding callback law. *)
  Context (rename : Package -> Package) (rewrite_args : Tokens -> Tokens).
  Definition relocate (t : Term) := term
    (match head t with bare n => bare n | qualified p n => qualified (rename p) n end)
    (option_map rewrite_args (arguments t)).

  Context (lib lib' : Library) (invoke invoke' : Invoke).
  Hypothesis bindings : forall scope n,
    lib' (option_map rename scope,n) = lib (scope,n).
  Hypothesis callbacks : forall i c scope args,
    invoke' i c (option_map rename scope) (rewrite_args args) = invoke i c scope args.

  Theorem denote_relinked scope t i :
    denote lib' invoke' (option_map rename scope) (relocate t) i = denote lib invoke scope t i.
  Proof.
    assert (Q : qualify (option_map rename scope) (head (relocate t)) =
      (option_map rename (fst (qualify scope (head t))), snd (qualify scope (head t)))).
    { destruct t as [[n|p n] args]; reflexivity. }
    unfold denote. rewrite Q. destruct (qualify scope (head t)) as [ns n].
    assert (L : lookup Entry eq_sort lib' (option_map rename ns,n) i =
                lookup Entry eq_sort lib (ns,n) i).
    { unfold lookup. now rewrite bindings. }
    cbn [fst snd relocate arguments]. rewrite L.
    destruct (lookup Entry eq_sort lib (ns,n) i) as [[x|c]|], (arguments t) as [args|];
      try reflexivity. apply callbacks.
  Qed.

  (* Focus on one argument in a nonempty coordinate. Other assertions have
     already been elaborated. The operation may reject even a well-typed
     value; only the resulting restriction enters the existing solver. *)
  Context {D : Type} (i : Sort) (consume : V i -> option D) (meet : D -> D -> option D).
  Definition decide (env : Library) (call : Invoke) scope t (before after : list D) :=
    match denote env call scope t i with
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
    denote lib invoke scope t i = denote lib invoke scope u i ->
    decide lib invoke scope t before after = decide lib invoke scope u before after.
  Proof. unfold decide. now intros ->. Qed.

  Theorem decision_relinked scope t before after :
    decide lib' invoke' (option_map rename scope) (relocate t) before after =
    decide lib invoke scope t before after.
  Proof. unfold decide. now rewrite denote_relinked. Qed.

  Context {X : Type} (allows : D -> X -> Prop).
  Hypothesis intersection : forall a b x,
    accepts allows (meet a b) x <-> allows a x /\ allows b x.

  Theorem decision_exact scope t before after x :
    accepts allows (decide lib invoke scope t before after) x <->
    exists v d, denote lib invoke scope t i = Some v /\ consume v = Some d /\
      Forall (fun a => allows a x) (before ++ d :: after).
  Proof.
    unfold decide. destruct (denote lib invoke scope t i) as [v|].
    - destruct (consume v) as [d|] eqn:E.
      + transitivity (Forall (fun a => allows a x) (before ++ d :: after)).
        * destruct before; cbn [app]; rewrite (solve_exact allows meet intersection),
            Forall_cons_iff; reflexivity.
        * split; [intro H; now exists v,d|intros [u [b [F [G H]]]]].
          injection F as <-. rewrite E in G. now injection G as <-.
      + split; [contradiction|intros [u [d [F [G _]]]]]. injection F as <-. congruence.
    - split; [contradiction|intros [u [d [F _]]]; discriminate].
  Qed.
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
Print Assumptions wrong_sort.
Print Assumptions denote_relinked.
Print Assumptions substitute_argument.
Print Assumptions decision_relinked.
Print Assumptions decision_exact.
