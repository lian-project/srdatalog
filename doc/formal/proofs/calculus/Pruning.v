From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Import Planning WorkDominance Determinacy.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Only an earlier survivor may suppress an offer. The original first
   completion is the incumbent, even if it has no price. No reordering. *)
Section Prefix.
  Context {A B : Type} (better : A -> A -> bool).
  Fixpoint prune (seen xs : list A) :=
    match xs with
    | [] => []
    | x::rest => if existsb (fun a => better a x) seen then prune seen rest
                 else x :: prune (x::seen) rest
    end.

  Context (expand : A -> list B) (cost : B -> option nat).
  Local Notation run := (scan Nat.ltb cost).
  Definition protects (held : B) (xs : list B) := forall x n m,
    In x xs -> cost held = Some n -> cost x = Some m -> n <= m.

  Lemma unchanged held xs : protects held xs -> run held xs = held.
  Proof.
    induction xs as [|x xs IH]; [reflexivity|]. intro H.
    assert (E : step Nat.ltb cost held x = held).
    { unfold step, cheaper. destruct (cost x) as [m|] eqn:X; [|reflexivity].
      destruct (cost held) as [n|] eqn:N; [|reflexivity].
      rewrite (proj2 (Nat.ltb_ge m n) (H x n m (or_introl eq_refl) N X)). reflexivity. }
    change (run (step Nat.ltb cost held x) xs = held). rewrite E. apply IH.
    intros a n m I. apply H. now right.
  Qed.

  Lemma advance held prior xs : protects held prior -> protects (run held xs) (xs ++ prior).
  Proof.
    revert held prior. induction xs as [|x xs IH]; [auto|]. intros held prior H.
    assert (P : protects (step Nat.ltb cost held x) (x::prior)).
    { intros a n m [<-|I] N M; unfold step, cheaper in N.
      - rewrite M in N. destruct (cost held) as [i|] eqn:F; [|rewrite F in N; discriminate].
        destruct (m <? i) eqn:L; [rewrite M in N|apply Nat.ltb_ge in L; rewrite F in N]; injection N; lia.
      - destruct (cost held) as [i|] eqn:F.
        + specialize (H _ _ _ I F M). destruct (cost x) as [j|] eqn:J.
          * destruct (j <? i) eqn:L; [apply Nat.ltb_lt in L; rewrite J in N|rewrite F in N]; injection N; lia.
          * rewrite F in N. injection N; lia.
        + destruct (cost x); rewrite F in N; discriminate. }
    intros a n m I. apply (IH _ _ P a n m).
    cbn in I. rewrite in_app_iff in I |- *. cbn. tauto.
  Qed.

  (* Equal observations must license all the same legal continuations.
     For the local scan it suffices to cover each priced completion. *)
  Hypothesis covers : forall a b, better a b = true -> forall y m,
    In y (expand b) -> cost y = Some m ->
    exists x n, In x (expand a) /\ cost x = Some n /\ n <= m.

  Theorem pruned_scan xs seen held : protects held (flat_map expand seen) ->
    run held (flat_map expand (prune seen xs)) = run held (flat_map expand xs).
  Proof.
    revert seen held. induction xs as [|x xs IH]; [reflexivity|].
    intros seen held H. cbn [prune flat_map].
    destruct (existsb (fun a => better a x) seen) eqn:D.
    - apply existsb_exists in D. destruct D as [a [I Bx]].
      assert (P : protects held (expand x)).
      { intros y n m Y N M. destruct (covers a x Bx y m Y M) as [z [j [Z [J L]]]].
        assert (V : In z (flat_map expand seen)) by (apply in_flat_map; now exists a).
        exact (Nat.le_trans _ _ _ (H z n j V N J) L). }
      rewrite (IH seen held H). unfold scan. rewrite fold_left_app.
      pose proof (unchanged held _ P) as U. unfold scan in U. now rewrite U.
    - cbn [flat_map]. unfold scan. rewrite !fold_left_app. apply IH. now apply advance.
  Qed.
End Prefix.

Section Resources.
  Context {A P K : Type} (dec : forall x y : K, {x=y}+{x<>y})
    (fee : K -> nat) (known : K -> bool) (limit : nat)
    (eqp : forall x y : P, {x=y}+{x<>y}) (view : A -> P) (work : A -> Work K).

  (* A true test requires prices only for the replacement's extra keys.
     Unknown common fees cancel. In Rust an overflowing sum stops the test:
     it cannot be strictly below the representable right-hand side. *)
  Definition test (a b : A) :=
    if eqp (view a) (view b) then
      (fst (work a) <=? limit) && (fst (work b) <=? limit) &&
      forallb (fun k => if in_dec dec k (snd (work b)) then true else known k) (snd (work a)) &&
      strictly_dominates dec fee (work a) (work b)
    else false.

  Definition priced (w : Work K) :=
    if forallb known (snd w) then bounded limit (total dec fee w) else None.

  Lemma cheaper_completion a b w m : test a b = true ->
    priced (combine (work b) w) = Some m ->
    exists n, priced (combine (work a) w) = Some n /\ n < m.
  Proof.
    unfold test, priced. destruct (eqp (view a) (view b)); [|discriminate].
    rewrite !andb_true_iff. intros [[[_ _] Kb] D].
    destruct (forallb known (snd (combine (work b) w))) eqn:B; [|discriminate].
    rewrite forallb_forall in B, Kb.
    assert (F : forallb known (snd (combine (work a) w)) = true).
    { apply forallb_forall. intros k I. apply combine_union in I. destruct I as [I|I].
      - specialize (Kb k I). destruct (in_dec dec k (snd (work b))) as [J|J]; [|exact Kb].
        apply B, combine_union. now left.
      - apply B, combine_union. now right. }
    rewrite F. rewrite strictly_dominates_exact in D. specialize (D w).
    unfold bounded. destruct (total dec fee (combine (work b) w) <=? limit) eqn:L; [|discriminate].
    apply Nat.leb_le in L. injection 1 as <-. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ D) L)).
    eexists. split; [reflexivity|exact D].
  Qed.

  (* One fixed interpretation of the consumer interface, not a requirement
     that every implementation have the same continuations. Keep the
     original artifact in the result so equality includes tied witnesses. *)
  Context {U : Type} (suffix : P -> list U) (extra : U -> Work K).
  Definition completions a := map (fun w => (a,w)) (suffix (view a)).
  Definition amount (p : A * U) := priced (combine (work (fst p)) (extra (snd p))).

  Theorem winner first w ws xs : suffix (view first) = w :: ws ->
    scan Nat.ltb amount (first,w)
      (map (fun s => (first,s)) ws ++ flat_map completions (prune test [first] xs)) =
    scan Nat.ltb amount (first,w)
      (map (fun s => (first,s)) ws ++ flat_map completions xs).
  Proof.
    intro S. unfold scan. rewrite !fold_left_app. apply pruned_scan.
    - intros a b D y m Y M. unfold completions in *. apply in_map_iff in Y.
      destruct Y as [s [<- I]]. destruct (cheaper_completion a b (extra s) m D M) as [n [N L]].
      exists (a,s), n. split; [|split; [exact N|lia]].
      apply in_map_iff. exists s. split; [reflexivity|]. unfold test in D.
      destruct (eqp (view a) (view b)) as [E|E]; [now rewrite E|discriminate].
    - cbn [flat_map]. unfold completions. rewrite S, app_nil_r. cbn [map].
      pose proof (advance amount (first,w) [(first,w)] (map (fun s => (first,s)) ws)) as H.
      assert (I : protects amount (first,w) [(first,w)]).
      { intros z n m [<-|[]] N M. rewrite N in M; injection M; lia. }
      intros y n m Y. apply (H I y n m). rewrite in_app_iff. cbn [In] in Y |- *. tauto.
  Qed.

  (* A provider may start with a consumer of the entire artifact. The
     implementation obligation is only on reachable offers, and includes
     order and work, not just the set of successful answers. *)
  Theorem through_view (reachable : A -> Prop) (full : A -> list U)
    (factor : implements reachable view eq full eq suffix) first w ws xs :
    Forall reachable (first :: xs) -> full first = w :: ws ->
    scan Nat.ltb amount (first,w)
      (map (fun s => (first,s)) ws ++ flat_map completions (prune test [first] xs)) =
    scan Nat.ltb amount (first,w)
      (map (fun s => (first,s)) ws ++
       flat_map (fun a => map (fun s => (a,s)) (full a)) xs).
  Proof.
    intros R F. inversion_clear R as [|? ? H T].
    assert (S : suffix (view first) = w :: ws).
    { now rewrite <- (factor first _ H eq_refl). }
    rewrite (winner first w ws xs S).
    assert (M : flat_map completions xs =
                flat_map (fun a => map (fun s => (a,s)) (full a)) xs).
    { clear F S. induction T as [|a rest Ra _ IH]; [reflexivity|].
      cbn [flat_map]. unfold completions at 1. now rewrite (factor a _ Ra eq_refl), IH. }
    now rewrite M.
  Qed.
End Resources.

Print Assumptions pruned_scan.
Print Assumptions cheaper_completion.
Print Assumptions winner.
Print Assumptions through_view.
