From Calculus Require Import Pipeline Symbolic.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* A deterministic partial arrow at an explicit specification. Rejection
   is not a certificate: only successful executions yield an artifact. *)
Section Packages.
  Context {S : Type}.
  Record Arrow (A B : Stage S) := {
    run : S -> artifact A -> option (artifact B);
    law : forall s x y, realizes A s x -> run s x = Some y -> realizes B s y
  }.
  Arguments run {A B} _ _ _.
  Arguments law {A B} _ _ _ _ _ _.

  Section LocalCheck.
    Context {A B : Stage S} {W : Type}
      (prepare : S -> artifact A -> option W)
      (transform : artifact A -> W -> option (artifact B))
      (validate : S -> W -> artifact B -> bool).

    Definition attempt s x :=
      match prepare s x with
      | None => None
      | Some w => match transform x w with
        | None => None
        | Some y => if validate s w y then Some y else None
        end
      end.

    Theorem acceptance s x y : attempt s x = Some y <->
        exists w, prepare s x = Some w /\ transform x w = Some y /\ validate s w y = true.
    Proof.
      split.
      - unfold attempt. destruct (prepare s x) as [w|]; [|discriminate].
        destruct (transform x w) as [z|] eqn:E; [|discriminate].
        destruct (validate s w z) eqn:H; [|discriminate].
        intros F. injection F as <-. exists w. auto.
      - intros [w [P [T V]]]. unfold attempt. now rewrite P,T,V.
    Qed.

    (* The author must prove this implication for their own representation
       relation. Mere success of the executable checks is insufficient. *)
    Definition checked (local_law : forall s x w y, realizes A s x ->
        prepare s x = Some w -> transform x w = Some y -> validate s w y = true ->
        realizes B s y) : Arrow A B.
    Proof.
      refine {| run := attempt |}. intros s x y X H.
      apply acceptance in H as [w [P [T V]]]. exact (local_law s x w y X P T V).
    Defined.
  End LocalCheck.

  Definition link {A B C} (p : Arrow A B) (q : Arrow B C) : Arrow A C.
  Proof.
    refine {| run := fun s x => match run p s x with
                                | Some y => run q s y | None => None end |}.
    intros s x z X H. destruct (run p s x) as [y|] eqn:P; [|discriminate].
    exact (law q s y z (law p s x y X P) H).
  Defined.

  Theorem link_exact {A B C} (p : Arrow A B) (q : Arrow B C) s x z :
      run (link p q) s x = Some z <-> exists y, run p s x = Some y /\ run q s y = Some z.
  Proof.
    cbn [link run]. split.
    - destruct (run p s x) as [y|]; [|discriminate]. intro Q. now exists y.
    - intros [y [P Q]]. now rewrite P.
  Qed.

  (* A result constraint is independent of the implementation. *)
  Definition guard {B : Stage S} (test : S -> artifact B -> bool) : Arrow B B.
  Proof.
    refine {| run := fun s x => if test s x then Some x else None |}.
    intros s x y X H. destruct (test s x); [now injection H as <-|discriminate].
  Defined.

  Theorem guard_exact {A B} (p : Arrow A B) test s x y :
      run (link p (guard test)) s x = Some y <->
      run p s x = Some y /\ test s y = true.
  Proof.
    rewrite link_exact. cbn [guard run]. split.
    - intros [z [P G]]. destruct (test s z) eqn:T; [|discriminate].
      injection G as <-. now split.
    - intros [P T]. exists y. now rewrite P,T.
  Qed.

  (* Two private representations need not even be comparable. Once both
     reach the same interface, every observation determined by its spec
     must agree. Emitted code is NOT generally such an observation. *)
  Theorem alternative_observation {A I B : Stage S} {O : Type}
      (direct : Arrow A B) (enter : Arrow A I) (leave : Arrow I B)
      (obs : artifact B -> O)
      (functional : forall s u v, realizes B s u -> realizes B s v -> obs u = obs v)
      s x y z : realizes A s x -> run direct s x = Some y ->
      run (link enter leave) s x = Some z -> obs y = obs z.
  Proof.
    intros X D V. exact (functional s y z (law direct s x y X D)
      (law (link enter leave) s x z X V)).
  Qed.

  (* Stronger condition for a code-neutral refactoring: the complete
     residuals agree, including rejection, before the shared emitter. *)
  Theorem identical_emission {A I B : Stage S} {Code : Type}
      (direct : Arrow A B) (enter : Arrow A I) (leave : Arrow I B)
      (emit : artifact B -> Code) s x :
      run direct s x = run (link enter leave) s x ->
      option_map emit (run direct s x) = option_map emit (run (link enter leave) s x).
  Proof. now intros ->. Qed.

  Theorem reassociate {A B C D} (p : Arrow A B) (q : Arrow B C) (r : Arrow C D) s x :
      run (link (link p q) r) s x = run (link p (link q r)) s x.
  Proof. cbn [link run]. now destruct (run p s x). Qed.

  (* Isolate the edited component. The frame is literally unchanged,
     rather than just observationally equivalent. *)
  Definition focus {A B} (F : Stage S) (p : Arrow A B) : Arrow (product A F) (product B F).
  Proof.
    refine (@Build_Arrow (product A F) (product B F)
      (fun s t => option_map (fun y => (y, snd t)) (run p s (fst t))) _).
    intros s [x f] z [X R] H. cbn in H. destruct (run p s x) as [y|] eqn:P; [|discriminate].
    injection H as <-. exact (conj (law p s x y X P) R).
  Defined.

  Theorem confinement {A B} (F : Stage S) (p : Arrow A B) s t u :
      run (focus F p) s t = Some u -> snd t = snd u.
  Proof.
    cbn [focus run]. destruct (run p s (fst t)); [|discriminate]. intro H. now injection H as <-.
  Qed.

  Theorem scoped_link {A B C} (F : Stage S) (p : Arrow A B) (q : Arrow B C) s t :
      run (focus F (link p q)) s t = run (link (focus F p) (focus F q)) s t.
  Proof. cbn [focus run link]. now destruct (run p s (fst t)). Qed.

  Theorem selected {K V : Type} {A B} (p : Arrow A B) s
      (t : @Symbolic.Term K V (artifact A)) :
      Symbolic.admits (realizes A s) t ->
      Symbolic.admits (realizes B s) (Symbolic.thenDo t (run p s)).
  Proof. intro H. eapply Symbolic.composition; [exact H|exact (law p s)]. Qed.
End Packages.

Print Assumptions acceptance.
Print Assumptions checked.
Print Assumptions link.
Print Assumptions link_exact.
Print Assumptions guard_exact.
Print Assumptions alternative_observation.
Print Assumptions identical_emission.
Print Assumptions reassociate.
Print Assumptions confinement.
Print Assumptions scoped_link.
Print Assumptions selected.
