From Stdlib Require Import List Bool Lia.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Characteristic functions, with pointwise comparison throughout. Facts
   may be tagged by relation, so one state can represent a whole SCC. *)
Definition Facts (A : Type) := A -> bool.
Section Sets.
  Context {A : Type}.
  Definition sub (p q : Facts A) := forall x, p x = true -> q x = true.
  Definition equiv (p q : Facts A) := forall x, p x = q x.
  Definition empty : Facts A := fun _ => false.
  Definition union (p q : Facts A) : Facts A := fun x => p x || q x.
  Definition minus (p q : Facts A) : Facts A := fun x => p x && negb (q x).
  Definition State := (Facts A * Facts A)%type.
  Definition start (seed : Facts A) : State := (seed, seed).
  Definition Driver := Facts A -> Facts A -> Facts A.
  Definition advance (d : Driver) (s : State) : State :=
    let new := minus (d (fst s) (snd s)) (fst s) in (union (fst s) new, new).

  Variable seed : Facts A.
  Variable F : Facts A -> Facts A.
  Definition monotone := forall p q, sub p q -> sub (F p) (F q).
  Definition strict := equiv (F empty) empty.
  Definition G (p : Facts A) := union p (union seed (F p)).
  Fixpoint reference (n : nat) : Facts A :=
    match n with 0 => empty | S k => G (reference k) end.
  Definition closed (p : Facts A) := sub seed p /\ sub (F p) p.
  Definition least (p : Facts A) := closed p /\ forall q, closed q -> sub p q.

  (* A driver need not emit the same candidates as recomputation. Old
     derivations and overlap between variants are unobservable at union. *)
  Definition covers (d : Driver) := forall old now delta,
    equiv now (union old delta) -> equiv (F now) (union (F old) (d now delta)).

  Record invariant (n : nat) (s : State) : Prop := {
    agrees : equiv (fst s) (reference (S n));
    seeded : sub seed (fst s);
    history : exists old, equiv (fst s) (union old (snd s)) /\ sub (F old) (fst s);
    fresh : forall x, snd s x = true -> reference n x = false
  }.

  Theorem initial (Z : strict) : invariant 0 (start seed).
  Proof.
    constructor.
    - intro x. change (seed x = seed x || F empty x). rewrite Z. now destruct (seed x).
    - intros x E. exact E.
    - exists empty. split; [intro; reflexivity|]. intros x H. rewrite Z in H. discriminate.
    - intros; reflexivity.
  Qed.

  Lemma respect (M : monotone) {p q} (E : equiv p q) : equiv (F p) (F q).
  Proof.
    assert (U : sub p q) by (intros x; rewrite E; auto).
    assert (V : sub q p) by (intros x; rewrite E; auto).
    intro x. specialize (M p q U x) as L. pose proof (M q p V x) as R.
    destruct (F p x), (F q x); intuition congruence.
  Qed.

  Theorem round (M : monotone) (d : Driver) (C : covers d) n s :
      invariant n s -> invariant (S n) (advance d s).
  Proof.
    intros [E S0 [old [J O]] _].
    assert (step : equiv (fst (advance d s)) (G (fst s))).
    { intro x. pose proof (C old _ _ J x) as H. specialize (S0 x). specialize (O x).
      unfold advance, G, union, minus in *. cbn [fst] in *. rewrite H.
      destruct (fst s x), (seed x), (F old x), (d (fst s) (snd s) x); intuition congruence. }
    constructor.
    - intro x. rewrite step. change (G (fst s) x = G (reference (S n)) x).
      unfold G, union. now rewrite (respect M E x), E.
    - intros x H. rewrite step. unfold G, union. now rewrite (S0 x H).
    - exists (fst s). split; [intro; reflexivity|]. intros x H. rewrite step.
      unfold G, union. now rewrite H, !orb_true_r.
    - intros x H. rewrite <- E. apply andb_true_iff in H. now apply negb_true_iff, H.
  Qed.

  Lemma bounded (M : monotone) n q : closed q -> sub (reference n) q.
  Proof.
    intros [S0 C]. induction n as [|n IH]; [intros x H; discriminate|].
    intros x H. change (G (reference n) x = true) in H. unfold G, union in H.
    rewrite !orb_true_iff in H. destruct H as [H|[H|H]]; [auto|auto|].
    exact (C x (M _ _ IH x H)).
  Qed.

  Theorem quiescent (M : monotone) (d : Driver) (C : covers d) n s :
      invariant n s -> equiv (snd (advance d s)) empty -> least (fst (advance d s)).
  Proof.
    intros I Q. destruct (round M d C n s I) as [E S0 [old [J O]] _].
    split.
    - split; [exact S0|]. assert (K : equiv (fst (advance d s)) old).
      { intro x. rewrite J. unfold union. rewrite Q. apply orb_false_r. }
      intros x H. rewrite (respect M K x) in H. exact (O x H).
    - intros q H x X. rewrite E in X. exact (bounded M _ q H x X).
  Qed.

  Theorem least_fixed p : least p -> equiv (G p) p /\ forall q, equiv (G q) q -> sub p q.
  Proof.
    intros [[L R] N]. split.
    - intro x. specialize (L x). specialize (R x). unfold G, union.
      destruct (p x), (seed x), (F p x); intuition congruence.
    - intros q E. apply N. split; intros x H; rewrite <- E; unfold G, union;
        now rewrite H, ?orb_true_r.
  Qed.
End Sets.

Section Finite.
  Context {A : Type}.
  (* No completeness assumption on the ambient type, no decidable equality
     and no NoDup requirement on the finite envelope. *)
  Definition inside (domain : list A) (p : Facts A) := forall x, p x = true -> In x domain.
  Definition remaining (domain : list A) (p : Facts A) := length (filter (fun x => negb (p x)) domain).
  Definition done (domain : list A) (s : @State A) := negb (existsb (snd s) domain).

  Lemma decreases p q (U : @sub A p q) xs : remaining xs q <= remaining xs p /\
      ((exists x, In x xs /\ p x = false /\ q x = true) -> remaining xs q < remaining xs p).
  Proof.
    unfold remaining. induction xs as [|x xs [L R]].
    - cbn. split; [lia|]. intros [y [F _]]. contradiction.
    - cbn. specialize (U x).
      assert (T : (exists y, (x = y \/ In y xs) /\ p y = false /\ q y = true) ->
        (p x = false /\ q x = true) \/
        length (filter (fun y => negb (q y)) xs) < length (filter (fun y => negb (p y)) xs)).
      { intros [y [[<-|E] H]]; [auto|]. right. apply R. now exists y. }
      destruct (p x), (q x); cbn; try (specialize (U eq_refl); discriminate).
      all: split; [lia|intro E; destruct (T E) as [[D G]|D]; congruence || lia].
  Qed.

  Lemma progress domain (d : @Driver A) s :
    done domain (advance d s) = false ->
    remaining domain (fst (advance d s)) < remaining domain (fst s).
  Proof.
    unfold done. rewrite negb_false_iff, existsb_exists. intros [x [X H]].
    assert (U : sub (fst s) (fst (advance d s))).
    { intros y Y. change (union (fst s) (snd (advance d s)) y = true). unfold union. now rewrite Y. }
    apply (proj2 (decreases _ _ U domain)). exists x. split; [exact X|]. split.
    - apply andb_true_iff in H. now apply negb_true_iff, H.
    - change (union (fst s) (snd (advance d s)) x = true). unfold union. now rewrite H, orb_true_r.
  Qed.

  Lemma stopped domain (s : @State A) : inside domain (fst s) -> sub (snd s) (fst s) ->
      done domain s = true -> equiv (snd s) empty.
  Proof.
    intros B U Q x. unfold done in Q. unfold empty. destruct (snd s x) eqn:E; [|reflexivity].
    assert (existsb (snd s) domain = true) by (apply existsb_exists; exists x; auto).
    rewrite H in Q. discriminate.
  Qed.
End Finite.

Print Assumptions initial.
Print Assumptions round.
Print Assumptions quiescent.
Print Assumptions least_fixed.
Print Assumptions progress.
Print Assumptions stopped.
