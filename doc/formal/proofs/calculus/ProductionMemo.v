From Stdlib Require Import List.
From Calculus Require Import Symbolic Parameters Outcomes BoundedSelection Preparation.
Set Universe Polymorphism.

(* One fixed validated recording. Q may carry all of the caller's context;
   key forgets everything except the complete production directives. Only
   the compiler answer is reused. The continuation can reject that very
   same answer, charge different resources, or request another compilation. *)
Section Memo.
  Context {Q D A E : Type} (key : Q -> D) (eqd : forall x y : D, {x=y}+{x<>y})
    (compile : Q -> A + E).
  Local Notation Slot := (option (D * A)).
  Definition valid (s : Slot) := match s with
    | None => True
    | Some (d,a) => exists q, key q = d /\ compile q = inl a
    end.
  Definition lookup (q : Q) (s : Slot) := match s with
    | Some (d,a) => if eqd (key q) d then Some a else None
    | None => None
    end.
  Definition replace (q : Q) (r : A + E) : Slot := match r with
    | inl a => Some (key q,a)
    | inr _ => None
    end.
  Definition answer q s := match lookup q s with
    | Some a => inl a
    | None => compile q
    end.
  Definition sufficient := forall x y a, key x = key y -> compile x = inl a -> compile y = inl a.

  Theorem factorization (build : D -> A + E) :
      (forall q, compile q = build (key q)) -> sufficient.
  Proof. intros B x y a K C. now rewrite B, <- K, <- B. Qed.

  (* Necessary too: even a success/error collision is observable. *)
  Theorem criterion : sufficient <-> forall s q, valid s -> answer q s = compile q.
  Proof.
    split.
    - intros H [[d a]|] q V; [|reflexivity]. destruct V as [x [K C]].
      unfold answer, lookup. destruct (eqd (key q) d) as [L|]; [|reflexivity].
      symmetry. exact (H x q a (eq_trans K (eq_sym L)) C).
    - intros H x y a K C. specialize (H (Some (key x,a)) y).
      assert (V : valid (Some (key x,a))) by (exists x; auto).
      specialize (H V). unfold answer, lookup in H.
      destruct (eqd (key y) (key x)); congruence.
  Qed.

  Theorem consecutive x y r : lookup y (replace x r) =
      match r with inl a => if eqd (key y) (key x) then Some a else None | inr _ => None end.
  Proof. now destruct r. Qed.

  Fixpoint run {X} (p : @program Q (A + E) X) (s : Slot) : X :=
    match p with
    | done _ x => x
    | ask _ q k => let r := answer q s in run (k r) (replace q r)
    end.

  Theorem substitution {X} (p : @program Q (A + E) X) s : sufficient -> valid s ->
      run p s = fresh compile p.
  Proof.
    intros H. revert s. induction p as [x|q k IH]; intros s V; [reflexivity|].
    cbn [run fresh]. rewrite (proj1 criterion H s q V). apply IH.
    destruct (compile q) as [a|e] eqn:C; [exists q; auto|exact I].
  Qed.

  Section Search.
    Context {K V X C F : Type} (ke : forall a b : K, {a=b}+{a<>b})
      (ve : forall a b : V, {a=b}+{a<>b})
      (eligible : X -> bool + F) (price : X -> C + F)
      (before : C * list (K * V) -> C * list (K * V) -> bool).
    Variable p : @program Q (A + E) (@Tree K V (X + F)).

    Theorem replay : sufficient -> Symbolic.same
        (interpret ke ve (run p None)) (interpret ke ve (fresh compile p)).
    Proof. intro H. rewrite (substitution p None H I). intro b. reflexivity. Qed.

    Theorem selection pins limit : sufficient ->
      let rows (t : @Tree K V (X + F)) := Outcomes.restrict ke ve pins t in
      bounded eligible price before limit (rows (run p None)) =
        bounded eligible price before limit (rows (fresh compile p)) /\
      prefix eligible price before limit (rows (run p None)) None =
        prefix eligible price before limit (rows (fresh compile p)) None.
    Proof. intro H. rewrite (substitution p None H I). split; reflexivity. Qed.
  End Search.
End Memo.

Print Assumptions factorization.
Print Assumptions criterion.
Print Assumptions consecutive.
Print Assumptions substitution.
Print Assumptions replay.
Print Assumptions selection.
