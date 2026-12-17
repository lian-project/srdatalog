(* Two consumers of the same index version. One scan costs 6; one probe
   costs 1 plus an 8-unit build shared across the complete plan. Copies
   add one unit at arbitrary depth. Thus the concrete search is infinite. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Import Schedule.
From Calculus Require Planning.
From Calculus Require Import Deduction PlanSearch.
Import ListNotations.
Unset Implicit Arguments.

Inductive Goal := Read | Both | Unseeded.
Inductive Rule := Scan | Probe | Pair | Copy.
Definition Cost := Planning.Work nat.
Definition scan : Cost := (6, []).
Definition probe : Cost := (1, [7]).
Definition price : Cost -> nat := Planning.total Nat.eq_dec S.
Definition earlier (x y : Cost) := price x <=? price y.
Definition needs (g : Goal) (r : Rule) :=
  match g,r with
  | Read,Scan | Read,Probe => Some []
  | Both,Pair => Some [Read;Read]
  | _,Copy => Some [g]
  | _,_ => None
  end.
Definition build (_ : Goal) (r : Rule) (xs : list Cost) : option Cost :=
  match r,xs with
  | Scan,[] => Some scan
  | Probe,[] => Some probe
  | Pair,[x;y] => Some (Planning.combine x y)
  | Copy,[x] => Some (S (fst x),snd x)
  | _,_ => None
  end.
Definition T : theory Goal Rule Cost := {| premises := needs; conclude := build |}.
Definition rules (_ : Goal) := [Scan; Probe; Pair; Copy].
Lemma exhaustive g r gs : premises T g r = Some gs -> In r (rules g).
Proof. destruct r; cbn; auto. Qed.

Definition s := node Scan [].
Definition p := node Probe [].
Definition pair x y := node Pair [x;y].
Definition greedy g := match g with Read => [s] | Both => [pair s s] | Unseeded => [] end.
Definition all (_ : Cost) := true.
Definition scalar (_ : Goal) := earlier.

(* Even a successful local saturation test is insufficient with the wrong
   preorder. One sibling already pays for the index, reversing the order. *)
Example false_certificate g : check T greedy rules scalar g = true.
Proof. destruct g; reflexivity. Qed.
Example lost_optimum :
  winner T greedy Both all earlier = Some (pair s s,(12,[])) /\
  price scan < price probe /\ price (Planning.combine probe probe) < price (Planning.combine scan scan).
Proof. repeat split; cbv; lia. Qed.
Theorem scalar_not_compatible : ~ compatible T (improves scalar).
Proof.
  intro H.
  assert (L : replaces (improves scalar) [Read;Read] [scan;probe] [probe;probe]).
  { constructor; [reflexivity|constructor; [reflexivity|constructor]]. }
  destruct (H Both Pair _ _ _ (Planning.combine probe probe) eq_refl L eq_refl) as [a [E B]].
  cbn in E. injection E as <-. discriminate B.
Qed.

(* Retain distinct build requirements. Equality of lists is a conservative
   sufficient test here: it need not recognize every set equivalence. *)
Definition dominates (_ : Goal) (x y : Cost) :=
  if list_eq_dec Nat.eq_dec (snd x) (snd y) then fst x <=? fst y else false.
Lemma characterization g x y : improves dominates g x y <->
    snd x = snd y /\ fst x <= fst y.
Proof.
  unfold improves, dominates. destruct (list_eq_dec Nat.eq_dec (snd x) (snd y));
    [rewrite Nat.leb_le; tauto|intuition discriminate].
Qed.
Lemma trans : transitive (improves dominates).
Proof. intros g x y z. rewrite !characterization. intros [U V] [M N]. split; [congruence|lia]. Qed.
Lemma composition : compatible T (improves dominates).
Proof.
  intros g r gs xs ys b P L E. destruct r.
  - destruct g; try discriminate. injection P as <-. inversion L; subst.
    injection E as <-. exists scan. split; reflexivity.
  - destruct g; try discriminate. injection P as <-. inversion L; subst.
    injection E as <-. exists probe. split; reflexivity.
  - destruct g; try discriminate. injection P as <-.
    inversion L as [|? x y ? ? ? X M]; subst.
    inversion M as [|? u v ? ? ? Y N]; subst. inversion N; subst.
    cbn in E. injection E as <-. exists (Planning.combine x u). split; [reflexivity|].
    apply characterization in X as [U V]. apply characterization in Y as [W Z].
    apply characterization. cbn. split; [now rewrite U,W|lia].
  - assert (C : premises T g Copy = Some [g]) by (destruct g; reflexivity).
    rewrite C in P. injection P as <-. inversion L as [|? x y ? ? ? X M]; subst.
    inversion M; subst. cbn in E. injection E as <-. exists (S (fst x),snd x).
    split; [reflexivity|]. apply characterization in X as [U V].
    apply characterization. cbn. split; [exact U|lia].
Qed.

(* The mixed orders have the same observations. Neither the other order
   nor ANY depth of Copy needs its own memo entry. *)
Definition memo g := match g with
  | Read => [s;p]
  | Both => [pair s s; pair p s; pair p p]
  | Unseeded => []
  end.
Lemma closed g : check T memo rules dominates g = true.
Proof. destruct g; reflexivity. Qed.
Example detects_omission : check T greedy rules dominates Read = false.
Proof. reflexivity. Qed.
Example selected : winner T memo Both all earlier = Some (pair p p,(2,[7;7])).
Proof. reflexivity. Qed.
Definition no_build (x : Cost) := match snd x with [] => true | _ => false end.
Example manual : winner T memo Both no_build earlier = Some (pair s s,(12,[])).
Proof. reflexivity. Qed.

Lemma minimum (pin : Cost -> bool)
    (stable : forall a b, snd a = snd b -> pin b = true -> pin a = true) d a :
    winner T memo Both pin earlier = Some (d,a) ->
    forall b, collect T Both b -> pin b = true -> price a <= price b.
Proof.
  intros W b H E. apply Nat.leb_le.
  eapply (optimal T memo rules dominates exhaustive composition trans closed Both pin earlier);
    [| | | |exact W|exact H|exact E].
  - intros x y D. apply characterization in D. apply stable. exact (proj1 D).
  - intros x y. unfold earlier. rewrite !Nat.leb_le. lia.
  - intros x y z. unfold earlier. rewrite !Nat.leb_le. lia.
  - intros x y D _. apply characterization in D as [K L].
    unfold earlier,price,Planning.total. apply Nat.leb_le. rewrite K. lia.
Qed.
Theorem shared_minimum b : collect T Both b -> 10 <= price b.
Proof. intro H. exact (minimum all (fun _ _ _ E => E) _ _ selected b H eq_refl). Qed.
Theorem manual_minimum b : collect T Both b -> no_build b = true -> 12 <= price b.
Proof.
  intros H E. assert (stable : forall x y : Cost, snd x = snd y -> no_build y = true -> no_build x = true).
  { intros x y K. unfold no_build. now rewrite K. }
  exact (minimum no_build stable _ _ manual b H E).
Qed.
Theorem no_circular_witness b : ~ collect T Unseeded b.
Proof.
  intro H. pose proof (proj1 (no_plan T memo rules dominates exhaustive composition trans closed
    Unseeded all earlier (fun _ _ _ E => E)) eq_refl b H) as N. exact (N eq_refl).
Qed.

Print Assumptions false_certificate.
Print Assumptions lost_optimum.
Print Assumptions scalar_not_compatible.
Print Assumptions composition.
Print Assumptions closed.
Print Assumptions detects_omission.
Print Assumptions selected.
Print Assumptions manual.
Print Assumptions shared_minimum.
Print Assumptions manual_minimum.
Print Assumptions no_circular_witness.
