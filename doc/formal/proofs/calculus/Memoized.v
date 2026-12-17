(* Top-down search with a threaded cache. None is a proved dead end;
   it is distinct from an absent entry. No cache entry is produced on a
   depth cutoff in any search started at [height]. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Policy.
From Calculus Require Descending.
Import ListNotations.
Unset Implicit Arguments.
Module D := Descending.

Section Search.
  Context {G A K : Type} (P : D.system G A) (charge : G -> A -> nat)
    (key : G -> K) (eqK : forall x y : K, {x=y}+{x<>y}).
  Local Notation row := (list A * nat)%type.
  Local Notation table := (list (K * option row)).
  Local Notation path := (D.path P).
  Fixpoint cost g xs := match xs with
    | [] => 0 | a :: rest => charge g a + cost (D.after P g a) rest end.
  (* A sufficient local right congruence. Neither height nor accumulated
     prefix price must agree. Only continuations are stored. *)
  Record congruent : Prop := {
    stop_same : forall g h, key g = key h -> D.done P g = D.done P h;
    choices_same : forall g h, key g = key h -> forall a, In a (D.moves P g) <-> In a (D.moves P h);
    edge_same : forall g h, key g = key h -> forall a, In a (D.moves P g) ->
      charge g a = charge h a /\ key (D.after P g a) = key (D.after P h a)
  }.
  Hypothesis C : congruent.
  Theorem transport g h xs : key g = key h -> path g xs -> path h xs /\ cost g xs = cost h xs.
  Proof.
    intros E T. revert h E. induction T as [g F|g a xs I T IH]; intros h E.
    - split; [constructor; now rewrite <- (stop_same C g h E)|reflexivity].
    - destruct (edge_same C g h E a I) as [L B]. destruct (IH _ B) as [U V].
      split; [constructor; [now apply (choices_same C g h E a)|exact U]|].
      cbn [cost]. now rewrite L, V.
  Qed.
  Definition attained g (r : row) := path g (fst r) /\ snd r = cost g (fst r).
  Definition correct g (ans : option row) :=
    (forall r, ans = Some r -> attained g r) /\
    forall xs, path g xs -> exists r, ans = Some r /\ snd r <= cost g xs.
  Lemma reuse g h ans : key g = key h -> correct g ans -> correct h ans.
  Proof.
    intros E [S B]. split.
    - intros r W. destruct (S r W) as [T V]. destruct (transport g h _ E T) as [U L].
      split; [exact U|now rewrite V].
    - intros xs T. destruct (transport h g _ (eq_sym E) T) as [U L]. rewrite L. now apply B.
  Qed.
  Definition valid (m : table) := forall k v, In (k,v) m -> forall g, key g = k -> correct g v.
  Fixpoint lookup k (m : table) := match m with
    | [] => None | (j,v) :: rest => if eqK k j then Some v else lookup k rest end.
  Lemma hit k m v : lookup k m = Some v -> In (k,v) m.
  Proof.
    induction m as [|[j w] m IH]; [discriminate|]. cbn [lookup]. destruct (eqK k j) as [->|N].
    - intro E. injection E as ->. now left.
    - intro E. right. auto.
  Qed.
  Definition extend g a (v : option row) : list row := match v with
    | None => [] | Some (xs,w) => [(a :: xs,charge g a + w)] end.
  (* Each sibling receives the table returned by the previous sibling. *)
  Fixpoint branches (rec : G -> table -> option row * table) g actions (m : table)
      : list row * table := match actions with
    | [] => ([],m)
    | a :: rest => let '(ans,m1) := rec (D.after P g a) m in
        let '(rs,m2) := branches rec g rest m1 in (extend g a ans ++ rs,m2) end.
  Definition before (r t : row) := snd r <=? snd t.
  Definition finish g (rs : list row) := Policy.best before
    ((if D.done P g then [([],0)] else []) ++ rs).
  Fixpoint visit (fuel : nat) g (m : table) : option row * table :=
    match lookup (key g) m with
    | Some ans => (ans,m)
    | None => let '(rs,m1) := match fuel with
      | 0 => ([],m)
      | S n => branches (visit n) g (D.moves P g) m end in
      let ans := finish g rs in (ans,(key g,ans) :: m1)
    end.
  Definition covers g actions (rs : list row) :=
    (forall r, In r rs -> attained g r) /\
    forall a, In a actions -> forall xs, path (D.after P g a) xs ->
      exists r, In r rs /\ snd r <= cost g (a::xs).
  Lemma siblings rec g actions m rs m' :
      (forall a, In a (D.moves P g) -> forall cache, valid cache ->
         correct (D.after P g a) (fst (rec (D.after P g a) cache)) /\ valid (snd (rec (D.after P g a) cache))) ->
      incl actions (D.moves P g) -> valid m -> branches rec g actions m = (rs,m') ->
      covers g actions rs /\ valid m'.
  Proof.
    intro F. revert m rs m'. induction actions as [|a rest IH]; intros m rs m' I V E.
    - injection E as <- <-. split; [split; intros; contradiction|exact V].
    - cbn [branches] in E. assert (J : In a (D.moves P g)) by (apply I; now left).
      pose proof (F a J m V) as R. destruct (rec (D.after P g a) m) as [u m1].
      destruct R as [[S B] V1]. cbn [fst snd] in S,B,V1.
      destruct (branches rec g rest m1) as [ys m2] eqn:Y. injection E as <- <-.
      destruct (IH _ _ _ (fun i H => I i (or_intror H)) V1 Y) as [[L U] V2].
      split; [split|exact V2].
      + intros r M. apply in_app_iff in M as [M|M]; [|now apply L].
        destruct u as [[xs w]|]; [|contradiction]. destruct M as [<-|[]].
        destruct (S (xs,w) eq_refl) as [T Q]. cbn [fst snd] in T,Q.
        split; [now constructor|cbn [snd fst cost]; now rewrite Q].
      + intros i [<-|H] xs T.
        * destruct (B xs T) as [[zs w] [-> Q]]. exists (a::zs,charge g a + w).
          split; [apply in_or_app; left; now left|cbn [snd cost]; now apply Nat.add_le_mono_l].
        * destruct (U i H xs T) as [r [M Q]]. exists r. split; [apply in_or_app; now right|exact Q].
  Qed.
  Lemma finish_correct g rs : covers g (D.moves P g) rs -> correct g (finish g rs).
  Proof.
    intros [L U]. unfold finish. set (all := (if D.done P g then [(@nil A,0)] else []) ++ rs).
    split.
    - intros r W. apply Policy.best_member in W. apply in_app_iff in W as [Z|H]; [|now apply L].
      destruct (D.done P g) eqn:F; [|contradiction]. destruct Z as [<-|[]].
      split; [now constructor|reflexivity].
    - intros xs T. assert (Q : exists r, In r all /\ snd r <= cost g xs).
      { inversion T as [s F|s a ys I H]; subst.
        - exists ([],0). split; [unfold all; rewrite F; now left|reflexivity].
        - destruct (U a I ys H) as [r [M V]]. exists r. split; [apply in_or_app; now right|exact V]. }
      destruct Q as [t [M V]]. destruct (Policy.best before all) as [r|] eqn:W.
      + exists r. split; [reflexivity|]. eapply Nat.le_trans; [|exact V]. apply Nat.leb_le.
        change (before r t = true). eapply Policy.best_minimum; [| |exact W|exact M].
        * intros x y. unfold before. rewrite !Nat.leb_le. lia.
        * intros x y z. unfold before. rewrite !Nat.leb_le. lia.
      + apply Policy.best_none in W. rewrite W in M. contradiction.
  Qed.
  Theorem invariant n g m : D.height P g <= n -> valid m ->
      correct g (fst (visit n g m)) /\ valid (snd (visit n g m)).
  Proof.
    revert g m. induction n as [|n IH]; intros g m B V; cbn [visit];
      destruct (lookup (key g) m) as [v|] eqn:E;
      try (split; [exact (V _ _ (hit _ _ _ E) g eq_refl)|exact V]).
    - assert (F : correct g (finish g [])).
      { apply finish_correct. split; [intros; contradiction|].
        intros a J. pose proof (D.decreases P g a J). lia. }
      split; [exact F|]. intros k v [H|I] h K0; [injection H as <- <-; exact (reuse _ _ _ (eq_sym K0) F)|eauto].
    - destruct (branches (visit n) g (D.moves P g) m) as [rs m1] eqn:R.
      assert (Q : covers g (D.moves P g) rs /\ valid m1).
      { eapply siblings; [|apply incl_refl|exact V|exact R].
        intros a J cache H. apply IH; [pose proof (D.decreases P g a J); lia|exact H]. }
      destruct Q as [U V1]. pose proof (finish_correct g rs U) as F.
      split; [exact F|]. intros k v [H|I] h K0; [injection H as <- <-; exact (reuse _ _ _ (eq_sym K0) F)|eauto].
  Qed.
  Definition solve g := fst (visit (D.height P g) g []).
  Theorem exact_search g : correct g (solve g).
  Proof. exact (proj1 (invariant _ g [] (Nat.le_refl _) (fun k v H => False_rect _ H))). Qed.
  Theorem oracle g : option_map (@snd _ _) (solve g) =
      option_map (cost g) (D.solve P (fun _ => true) (cost g) g).
  Proof.
    destruct (exact_search g) as [S B]. destruct (solve g) as [[xs w]|] eqn:X;
      destruct (D.solve P (fun _ => true) (cost g) g) as [ys|] eqn:Y.
    - destruct (S _ eq_refl) as [T Q]. cbn [fst snd] in T,Q.
      destruct (B ys (proj1 (D.sound _ _ _ _ _ Y))) as [r [E V]]. injection E as <-.
      pose proof (D.optimal _ _ _ _ _ Y xs T eq_refl) as H. cbn [option_map snd] in *. f_equal. lia.
    - rewrite D.impossible in Y. exfalso. exact (Y xs (proj1 (S _ eq_refl)) eq_refl).
    - destruct (B ys (proj1 (D.sound _ _ _ _ _ Y))) as [r [E _]]. discriminate.
    - reflexivity.
  Qed.
End Search.
Print Assumptions transport.
Print Assumptions reuse.
Print Assumptions invariant.
Print Assumptions exact_search.
Print Assumptions oracle.
