(* A budget counts cache misses, not stack depth. Reserve BEFORE visiting
   children. No partially solved entry is returned on exhaustion. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Policy.
From Calculus Require Descending Memoized.
Import ListNotations.
Unset Implicit Arguments.
Module D := Descending.
Module M := Memoized.

Section Search.
  Context {G A K : Type} (P : D.system G A) (charge : G -> A -> nat)
    (key : G -> K) (eqK : forall x y : K, {x=y}+{x<>y}).
  Local Notation row := (list A * nat)%type.
  Local Notation table := (list (K * option row)).
  Local Notation answer := (option row * table)%type.

  Fixpoint branches (rec : G -> table -> nat -> option (answer * nat)) g actions (m : table) b
      : option ((list row * table) * nat) := match actions with
    | [] => Some (([],m),b)
    | a :: more => match rec (D.after P g a) m b with
      | None => None
      | Some ((v,m1),b1) => match branches rec g more m1 b1 with
        | None => None
        | Some ((rs,m2),b2) => Some ((M.extend charge g a v ++ rs,m2),b2) end end
    end.
  Fixpoint visit (n : nat) g (m : table) b : option (answer * nat) :=
    match M.lookup eqK (key g) m with
    | Some v => Some ((v,m),b)
    | None => match b with
      | 0 => None
      | S available => match match n with
        | 0 => Some (([],m),available)
        | S k => branches (visit k) g (D.moves P g) m available end with
        | None => None
        | Some ((rs,m1),b1) => let v := M.finish P g rs in Some ((v,(key g,v) :: m1),b1)
        end end
    end.

  (* Compare with the unbounded algorithm on the same initial table. *)
  Definition refines {X : Type} (m : table) b (u : X * table) (z : option ((X * table) * nat)) :=
    length m <= length (snd u) /\ match z with
      | None => length m + b < length (snd u)
      | Some (v,unused) => v = u /\ length m + b = length (snd u) + unused end.
  Lemma siblings (rec : G -> table -> nat -> option (answer * nat)) (full : G -> table -> answer) g actions :
      (forall h m b, refines m b (full h m) (rec h m b)) ->
      forall m b, refines m b (M.branches P charge full g actions m) (branches rec g actions m b).
  Proof.
    intro R. induction actions as [|a more IH]; intros m b.
    - unfold refines. cbn. auto.
    - cbn [M.branches branches]. specialize (R (D.after P g a) m b).
      destruct (full (D.after P g a) m) as [v m1].
      destruct (rec (D.after P g a) m b) as [[[w cache] left]|].
      + destruct R as [L [E B]]. injection E as -> ->. specialize (IH m1 left).
        destruct (M.branches P charge full g more m1) as [rs m2].
        destruct (branches rec g more m1 left) as [[[ys m3] unused]|].
        * destruct IH as [U [F T]]. injection F as -> ->. unfold refines. cbn in *. intuition lia.
        * unfold refines in *. cbn in *. lia.
      + specialize (IH m1 0). destruct (M.branches P charge full g more m1) as [rs m2].
        unfold refines in *. cbn in *. lia.
  Qed.
  Theorem refinement n g m b : refines m b (M.visit P charge key eqK n g m) (visit n g m b).
  Proof.
    revert g m b. induction n as [|n IH]; intros g m b; cbn [M.visit visit];
      destruct (M.lookup eqK (key g) m); try solve [unfold refines; cbn; auto].
    - destruct b; unfold refines; cbn; intuition lia.
    - destruct b as [|b].
      + pose proof (siblings _ _ g (D.moves P g) IH m 0) as Q.
        destruct (M.branches P charge (M.visit P charge key eqK n) g (D.moves P g) m) as [rs m1].
        unfold refines in *. cbn in *. lia.
      + pose proof (siblings _ _ g (D.moves P g) IH m b) as Q.
        destruct (M.branches P charge (M.visit P charge key eqK n) g (D.moves P g) m) as [rs m1].
        destruct (branches (visit n) g (D.moves P g) m b) as [[[ys m2] unused]|].
        * destruct Q as [U [E T]]. injection E as -> ->. unfold refines. cbn in *. intuition lia.
        * unfold refines in *. cbn in *. lia.
  Qed.

  (* No optimality assumption about a completion policy is required. *)
  Definition smaller g a b := charge g a <=? charge g b.
  Fixpoint greedy n g : option (list A) :=
    if D.done P g then Some [] else match n with
    | 0 => None
    | S k => match Policy.best (smaller g) (D.moves P g) with
      | None => None
      | Some a => option_map (cons a) (greedy k (D.after P g a)) end end.
  Lemma greedy_sound n g xs : greedy n g = Some xs -> D.path P g xs.
  Proof.
    revert g xs. induction n as [|n IH]; intros g xs H; cbn [greedy] in H;
      destruct (D.done P g) eqn:F; try (injection H as <-; now constructor); try discriminate.
    destruct (Policy.best _ _) as [a|] eqn:B; [|discriminate].
    destruct (greedy n (D.after P g a)) as [ys|] eqn:E; [|discriminate].
    injection H as <-. constructor; [now apply Policy.best_member in B|now apply IH].
  Qed.
  Inductive outcome :=
    | complete (result : option row)
    | heuristic (result : row)
    | unknown.
  Definition solve g b := let n := D.height P g in match visit n g [] b with
    | Some ((v,_),_) => complete v
    | None => match greedy n g with
      | Some xs => heuristic (xs,M.cost P charge g xs)
      | None => unknown end end.
  Definition needed g := length (snd (M.visit P charge key eqK (D.height P g) g [])).
  Theorem cutoff g b : (exists v, solve g b = complete v) <-> needed g <= b.
  Proof.
    pose proof (refinement (D.height P g) g [] b) as R. unfold solve,needed.
    destruct (visit (D.height P g) g [] b) as [[[v m] left]|].
    - unfold refines in R. cbn [length] in R. split; [intros; lia|intros; now exists v].
    - unfold refines in R. cbn [length] in R. split; [intros [v E]; destruct (greedy _ _); discriminate|lia].
  Qed.
  Theorem fallback g b r : solve g b = heuristic r -> M.attained P charge g r.
  Proof.
    unfold solve. destruct (visit _ _ _ _) as [[[v m] left]|]; [discriminate|].
    destruct (greedy _ _) as [xs|] eqn:E; [|discriminate]. intro W. injection W as <-.
    split; [exact (greedy_sound _ _ _ E)|reflexivity].
  Qed.
  Theorem exact g b v : M.congruent P charge key -> solve g b = complete v -> M.correct P charge g v.
  Proof.
    intros C W. pose proof (refinement (D.height P g) g [] b) as R. unfold solve in W.
    destruct (visit _ _ _ _) as [[[w m] left]|]; [|destruct (greedy _ _); discriminate].
    injection W as <-. destruct R as [_ [E _]].
    pose proof (M.exact_search P charge key eqK C g) as H. unfold M.solve in H. now rewrite <- E in H.
  Qed.
End Search.

(* State 2 offers a cheap dead end (1) and a more expensive success (0).
   The greedy policy can therefore fail in a feasible space. *)
Module Example.
  Definition moves (n : nat) := match n with 2 => [1;0] | 3 => [0] | _ => [] end.
  Lemma decreases n a : In a (moves n) -> a < n.
  Proof. destruct n as [|[|[|[|n]]]]; cbn; intuition lia. Qed.
  Definition graph : D.system nat nat := {| D.done := Nat.eqb 0; D.moves := moves;
    D.after := fun _ a => a; D.height := fun n => n; D.decreases := decreases |}.
  Definition run := solve graph (fun _ a => 2-a) (fun g => g) Nat.eq_dec.
  Example missed : run 2 2 = @unknown nat /\ run 2 3 = complete (Some ([0],2)).
  Proof. split; reflexivity. Qed.
  Example feasible : run 3 0 = heuristic ([0],2).
  Proof. reflexivity. Qed.
  Example empty : run 1 0 = @unknown nat /\ run 1 1 = complete None.
  Proof. split; reflexivity. Qed.
End Example.

Print Assumptions refinement.
Print Assumptions cutoff.
Print Assumptions greedy_sound.
Print Assumptions fallback.
Print Assumptions exact.
Print Assumptions Example.missed.
Print Assumptions Example.feasible.
Print Assumptions Example.empty.
