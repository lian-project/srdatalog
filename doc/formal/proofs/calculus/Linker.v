From Stdlib Require Import List PeanoNat Bool.
From Calculus Require Import Pipeline Symbolic Parameters Graph.
Import ListNotations.
Set Universe Polymorphism.

(* Names have been numbered in definition order. The same access function
   operates on abstract ports and concrete owners. A hole is a spent owner,
   not a value that can be read again. *)
Definition Slots (T : Type) := list (option T).
Inductive Mode := Borrow | Move.
Fixpoint access {T} (i : nat) (m : Mode) (xs : Slots T) : option (T * Slots T) :=
  match i, xs with
  | 0, Some x :: tail => Some (x, match m with Borrow => xs | Move => None :: tail end)
  | S j, h :: tail => option_map (fun r => (fst r, h :: snd r)) (access j m tail)
  | _, _ => None
  end.
Fixpoint empty {T} (xs : Slots T) : bool :=
  match xs with [] => true | None :: tail => empty tail | _ => false end.

Record Operand (P : Type) := operand { slot : nat; mode : Mode; port : P }.
Arguments operand {P} _ _ _.
Arguments slot {P} _.
Arguments mode {P} _.
Arguments port {P} _.
Record Instruction (P : Type) := instruction {
  inputs : list (Operand P); output : P; exclusive : bool
}.
Arguments instruction {P} _ _ _.
Arguments inputs {P} _.
Arguments output {P} _.
Arguments exclusive {P} _.

Section Link.
  Context {P : Type} (eqP : forall a b : P, {a=b}+{a<>b}).
  Fixpoint check (args : list (Operand P)) (xs : Slots P) : option (Slots P) :=
    match args with
    | [] => Some xs
    | a :: tail => match access (slot a) (mode a) xs with
      | Some (p,rest) => if eqP p (port a) then check tail rest else None
      | None => None
      end
    end.

  Fixpoint accepts (code : list (Instruction P)) (xs : Slots P) (i : nat) (target : P) :=
    match code with
    | [] => match check [operand i Move target] xs with
      | Some rest => empty rest | None => false end
    | op :: tail => match check (inputs op) xs with
      | None => false
      | Some rest => (negb (exclusive op) || empty rest) &&
          accepts tail (rest ++ [Some (output op)]) i target
      end
    end.
End Link.

(* No dynamic port tests here. Safety must follow from linking, not a
   second type checker that can fail during execution. *)
Fixpoint fetch {P T} (args : list (Operand P)) (xs : Slots T) : option (list T * Slots T) :=
  match args with
  | [] => Some ([],xs)
  | a :: tail => match access (slot a) (mode a) xs with
    | None => None
    | Some (x,rest) => option_map (fun r => (x :: fst r, snd r)) (fetch tail rest)
    end
  end.

Section Safety.
  Context {P T : Type} (eqP : forall a b : P, {a=b}+{a<>b}) (R : P -> T -> Prop).
  Inductive Cell : option P -> option T -> Prop :=
  | spent : Cell None None
  | owner p x : R p x -> Cell (Some p) (Some x).
  Definition represents := Forall2 Cell.

  Lemma access_sound i m types store p rest : represents types store ->
    access i m types = Some (p,rest) ->
    exists x tail, access i m store = Some (x,tail) /\ R p x /\ represents rest tail.
  Proof.
    intros C. revert i rest. induction C as [|a b l r H C IH]; intros [|i] rest E; try discriminate.
    - destruct H; [discriminate|]. cbn [access] in E. injection E as <- <-.
      destruct m; eexists; eexists; split; [reflexivity| |reflexivity|].
      + split; [assumption|constructor; [now constructor|exact C]].
      + split; [assumption|constructor; [constructor|exact C]].
    - cbn [access] in E. destruct (access i m l) as [[q u]|] eqn:F; [|discriminate].
      injection E as -> <-. destruct (IH i u F) as [x [v [A [B D]]]].
      exists x,(b::v). split; [cbn [access]; now rewrite A|]. split; [exact B|now constructor].
  Qed.

  Theorem check_sound args types store rest : represents types store ->
    check eqP args types = Some rest ->
    exists vs tail, fetch args store = Some (vs,tail) /\
      Forall2 R (map port args) vs /\ represents rest tail.
  Proof.
    revert types store. induction args as [|a args IH]; intros types store C E.
    - injection E as ->. exists [],store. split; [reflexivity|]. split; [constructor|exact C].
    - cbn [check] in E. destruct (access (slot a) (mode a) types) as [[p u]|] eqn:F; [|discriminate].
      destruct (eqP p (port a)) as [->|]; [|discriminate].
      destruct (access_sound _ _ _ _ _ _ C F) as [v [w [H [V W]]]].
      destruct (IH u w W E) as [vs [tail [A [B D]]]].
      exists (v::vs),tail. split; [cbn [fetch]; now rewrite H,A|]. split; [now constructor|exact D].
  Qed.

  Lemma same_empty types store : represents types store -> empty types = empty store.
  Proof. induction 1; [reflexivity|]. destruct H; [assumption|reflexivity]. Qed.

  (* A transfer is safe for ALL outputs satisfying the registered port's
     predicate, not just one successful test execution of the pass. *)
  Fixpoint ready (code : list (Instruction P)) (store : Slots T) (i : nat) (target : P) : Prop :=
    match code with
    | [] => exists v tail, access i Move store = Some (v,tail) /\ empty tail = true /\ R target v
    | op :: more => exists vs tail, fetch (inputs op) store = Some (vs,tail) /\
        Forall2 R (map port (inputs op)) vs /\ (exclusive op = true -> empty tail = true) /\
        forall v, R (output op) v -> ready more (tail ++ [Some v]) i target
    end.

  Theorem accepts_ready code types store i target : represents types store ->
    accepts eqP code types i target = true -> ready code store i target.
  Proof.
    revert types store. induction code as [|op more IH]; intros types store C H.
    - cbn [accepts check slot mode port] in H.
      destruct (access i Move types) as [[p u]|] eqn:F; [|discriminate].
      destruct (eqP p target) as [->|]; [|discriminate].
      destruct (access_sound _ _ _ _ _ _ C F) as [v [tail [A [B D]]]].
      exists v,tail. rewrite <- (same_empty _ _ D). auto.
    - cbn [accepts] in H. destruct (check eqP (inputs op) types) as [u|] eqn:F; [|discriminate].
      apply andb_true_iff in H as [X H].
      destruct (check_sound _ _ _ _ C F) as [vs [tail [A [B D]]]].
      exists vs,tail. split; [exact A|]. split; [exact B|]. split.
      + intro E. rewrite E in X. now rewrite <- (same_empty _ _ D).
      + intros v V. eapply IH; [|exact H]. apply Forall2_app; [exact D|].
        constructor; [now constructor|constructor].
  Qed.
End Safety.

Section Segments.
  Context {T : Type}.
  Lemma cleared (xs : Slots T) : empty xs = true -> xs = repeat None (length xs).
  Proof.
    induction xs as [|[x|] tail IH]; [reflexivity|discriminate|]. intro H.
    cbn [length repeat]. now f_equal; apply IH.
  Qed.

  (* An optimization may start a new segment with just its output. No
     successful operand can refer into the discarded prefix. *)
  Theorem rebase n i m (xs : Slots T) x rest :
    access i m (repeat None n ++ xs) = Some (x,rest) ->
    n <= i /\ exists tail, access (i-n) m xs = Some (x,tail) /\ rest = repeat None n ++ tail.
  Proof.
    revert i rest. induction n as [|n IH]; intros i rest H.
    - split; [apply Nat.le_0_l|]. exists rest. now rewrite Nat.sub_0_r.
    - destruct i as [|i]; [discriminate|]. cbn [repeat app access] in H.
      destruct (access i m (repeat None n ++ xs)) as [[v u]|] eqn:E; [|discriminate].
      injection H as -> <-. destruct (IH i u E) as [L [tail [A ->]]].
      split; [now apply le_n_S|]. exists tail. auto.
  Qed.

  Lemma last_live (xs : Slots T) v : empty (xs ++ [Some v]) = false.
  Proof. induction xs as [|[a|] xs IH]; [reflexivity|reflexivity|exact IH]. Qed.

  (* The executor pops rather than looking up the explicit return name. *)
  Theorem pop_result (xs : Slots T) v i x tail :
    access i Move (xs ++ [Some v]) = Some (x,tail) -> empty tail = true ->
    i = length xs /\ x = v.
  Proof.
    revert i tail. induction xs as [|a xs IH]; intros [|i] tail H E.
    - injection H as <- <-. auto.
    - destruct i; discriminate.
    - destruct a; [|discriminate]. injection H as <- <-.
      cbn [empty] in E. rewrite last_live in E. discriminate.
    - cbn [app access] in H. destruct (access i Move (xs ++ [Some v])) as [[y u]|] eqn:F; [|discriminate].
      injection H as -> <-. destruct a; [discriminate|].
      destruct (IH i u F E) as [-> ->]. auto.
  Qed.
End Segments.

(* Each instruction may have an arbitrary implementation, including a
   dependent search. The local law is required only on valid operands. *)
Section Execution.
  Context {P T Op K V S : Type}
    (eqP : forall a b : P, {a=b}+{a<>b})
    (ke : forall a b : K, {a=b}+{a<>b}) (ve : forall a b : V, {a=b}+{a<>b})
    (layout : Op -> Instruction P) (realize : S -> P -> T -> Prop)
    (invoke : Op -> S -> list T -> @Tree K V T).
  Hypothesis lawful : forall op s vs,
    Forall2 (realize s) (map port (inputs (layout op))) vs ->
    admits (realize s (output (layout op))) (interpret ke ve (invoke op s vs)).

  Fixpoint execute (code : list Op) (store : Slots T) (i : nat) (s : S) : @Tree K V T :=
    match code with
    | [] => match access i Move store with
      | Some (x,_) => result x | None => failure T end
    | op :: more => match fetch (inputs (layout op)) store with
      | None => failure T
      | Some (vs,tail) => Parameters.subst (invoke op s vs)
          (fun v => execute more (tail ++ [Some v]) i s)
      end
    end.

  Theorem execute_sound code store i target s :
    ready (realize s) (map layout code) store i target ->
    admits (realize s target) (interpret ke ve (execute code store i s)).
  Proof.
    revert store. induction code as [|op more IH]; intros store H b y ks E.
    - destruct H as [v [tail [A [_ R]]]]. cbn [execute] in E. rewrite A in E.
      injection E as <-. exact R.
    - destruct H as [vs [tail [A [B [_ D]]]]]. cbn [execute] in E. rewrite A in E.
      rewrite (interpret_subst ke ve) in E.
      refine (bind_rule (realize s (output (layout op))) (realize s target)
        (interpret ke ve (invoke op s vs))
        (fun v => interpret ke ve (execute more (tail ++ [Some v]) i s))
        (lawful op s vs B) _ b y ks E).
      intros v R. now apply IH, D.
  Qed.

  Definition stage (p : P) : Stage S := {| artifact := T; realizes := fun s => realize s p |}.
  Definition link (code : list Op) (source target : P) (i : nat)
      (H : accepts eqP (map layout code) [Some source] i target = true) :
      Body ke ve (stage source) (stage target).
  Proof.
    refine (@call K V S ke ve (stage source) (stage target)
      (fun s x => execute code [Some x] i s) _).
    intros s x X. apply (execute_sound code [Some x] i target s).
    eapply accepts_ready; [|exact H]. constructor; [now constructor|constructor].
  Defined.
End Execution.

Print Assumptions check_sound.
Print Assumptions accepts_ready.
Print Assumptions rebase.
Print Assumptions pop_result.
Print Assumptions execute_sound.
Print Assumptions link.
