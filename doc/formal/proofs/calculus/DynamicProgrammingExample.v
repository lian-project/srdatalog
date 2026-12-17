(* Solve the very same infinite grammar as PlanSearchExample. No table
   is supplied here. The one bit visible to parents is whether this
   implementation needs the single shared index. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Routes Require Import Schedule.
From Calculus Require Planning PlanSearchExample.
From Calculus Require Import Deduction PlanSearch FiniteMemo DynamicProgramming PlanComplexity.
Import ListNotations.
Unset Implicit Arguments.
Module E := PlanSearchExample.

Definition goals_eq (x y : E.Goal) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition catalog : signature E.Goal E.Rule E.Cost bool :=
  {| goals := [E.Read; E.Both; E.Unseeded]; keys := [true;false]; rules := E.rules;
     key := fun _ => E.no_build; rank := fst; goal_eq := goals_eq; key_eq := Bool.bool_dec |}.

Lemma appended x y : E.no_build (Planning.combine x y) = E.no_build x && E.no_build y.
Proof. unfold E.no_build, Planning.combine. cbn. now destruct (snd x). Qed.
Lemma summary g x y : improves (better catalog) g x y <->
    E.no_build x = E.no_build y /\ fst x <= fst y.
Proof. apply order. Qed.
Lemma congruent : compatible E.T (improves (better catalog)).
Proof.
  intros g r gs xs ys b P L C. destruct r.
  - destruct g; try discriminate. injection P as <-. inversion L; subst.
    injection C as <-. exists E.scan. split; [reflexivity|apply identity].
  - destruct g; try discriminate. injection P as <-. inversion L; subst.
    injection C as <-. exists E.probe. split; [reflexivity|apply identity].
  - destruct g; try discriminate. injection P as <-.
    inversion L as [|? x y ? ? ? X M]; subst.
    inversion M as [|? u v ? ? ? Y N]; subst. inversion N; subst.
    change (Some (Planning.combine y v) = Some b) in C. injection C as <-.
    exists (Planning.combine x u). split; [reflexivity|].
    apply summary in X as [U V]. apply summary in Y as [W Z].
    apply summary. rewrite !appended, U, W. split; [reflexivity|cbn; lia].
  - assert (Q : premises E.T g E.Copy = Some [g]) by (destruct g; reflexivity).
    rewrite Q in P. injection P as <-. inversion L as [|? x y ? ? ? X M]; subst.
    inversion M; subst. cbn in C. injection C as <-. exists (S (fst x),snd x).
    split; [reflexivity|]. apply summary in X as [U V]. apply summary.
    split; [exact U|cbn; lia].
Qed.
Lemma lawful : laws catalog E.T.
Proof.
  constructor.
  - intros []; cbn; auto.
  - intros g a. change (In (E.no_build a) [true;false]). destruct (E.no_build a); cbn; auto.
  - exact E.exhaustive.
  - exact congruent.
  - intros g r gs xs a P C x I. change (fst x <= fst a).
    destruct r; destruct xs as [|u [|v [|w tail]]]; try contradiction; try discriminate;
      cbn in C; injection C as <-; cbn in I; intuition subst; cbn; lia.
Qed.

(* A rule and its sibling may share a build. The final charge is not the
   rank minimized inside each interface. The grammar emits only the key 7. *)
Definition charge (x : E.Cost) := fst x + if E.no_build x then 0 else 8.
Definition before x y := charge x <=? charge y.
Definition answer := solve catalog E.T E.Both.
Example automatic : answer E.all before = Some (E.pair E.p E.p,(2,[7;7])).
Proof. vm_compute. reflexivity. Qed.
Example pinned : answer E.no_build before = Some (E.pair E.s E.s,(12,[])).
Proof. vm_compute. reflexivity. Qed.
Example unseeded : solve catalog E.T E.Unseeded E.all before = None.
Proof. vm_compute. reflexivity. Qed.
Example impossible : answer (fun x => fst x <=? 1) before = None.
Proof. vm_compute. reflexivity. Qed.
Theorem impossible_exact b : collect E.T E.Both b -> (fst b <=? 1) <> true.
Proof.
  assert (A0 : forall x y, improves (better catalog) E.Both x y ->
      (fst y <=? 1) = true -> (fst x <=? 1) = true).
  { intros x y D. apply summary in D. rewrite !Nat.leb_le. lia. }
  exact (proj1 (infeasible catalog E.T lawful E.Both (fun x => fst x <=? 1) before A0) impossible b).
Qed.

Theorem optimal_for (pin : E.Cost -> bool)
    (stable : forall x y, E.no_build x = E.no_build y -> pin y = true -> pin x = true) d a :
    answer pin before = Some (d,a) -> forall b, collect E.T E.Both b -> pin b = true ->
    charge a <= charge b.
Proof.
  intros W b H P. apply Nat.leb_le.
  eapply (exact_solution catalog E.T lawful E.Both pin before); [| | | |exact W|exact H|exact P].
  - intros x y D. apply summary in D. exact (stable x y (proj1 D)).
  - intros x y. unfold before. rewrite !Nat.leb_le. lia.
  - intros x y z. unfold before. rewrite !Nat.leb_le. lia.
  - intros x y D _. apply summary in D as [U V]. unfold before,charge.
    apply Nat.leb_le. rewrite U. lia.
Qed.
Theorem best_shared b : collect E.T E.Both b -> 10 <= charge b.
Proof. intro H. exact (optimal_for E.all (fun _ _ _ F => F) _ _ automatic b H eq_refl). Qed.
Theorem best_pinned b : collect E.T E.Both b -> E.no_build b = true -> 12 <= charge b.
Proof.
  intros H P. exact (optimal_for E.no_build (fun _ _ U V => eq_trans U V) _ _ pinned b H P).
Qed.

(* Countermodel: just ONE interface and monotone rules. The successor
   improves rank; |states| rounds are insufficient. This is not a claim
   that this grammar is undecidable: its minimum is reached at depth 3. *)
Module Discount.
  Definition T : theory unit bool nat :=
    {| premises := fun _ (r : bool) => Some (if r then [tt] else []);
       conclude := fun _ r xs => match r,xs with
         | false,[] => Some 2 | true,[n] => Some (Nat.pred n) | _,_ => None end |}.
  Definition same (x y : unit) : {x = y} + {x <> y}.
  Proof. decide equality. Defined.
  Definition one : signature unit bool nat unit :=
    {| goals := [tt]; keys := [tt]; rules := fun _ => [false;true];
       key := fun _ _ => tt; rank := fun n => n;
       goal_eq := same; key_eq := same |}.
  Lemma monotone_rules : compatible T (improves (better one)).
  Proof.
    intros g [] gs xs ys b P L C; injection P as <-.
    - inversion L as [|? x y ? ? ? X M]; subst. inversion M; subst.
      injection C as <-. exists (Nat.pred x). split; [reflexivity|].
      apply order in X. apply order. cbn in *. split; [reflexivity|lia].
    - inversion L; subst. injection C as <-. exists 2. split; [reflexivity|apply identity].
  Qed.
  Example rejected : ~ laws one T.
  Proof.
    intro H. pose proof (superior H tt true [tt] [2] 1 eq_refl eq_refl 2 (or_introl eq_refl)) as E.
    cbn in E. lia.
  Qed.
  Definition base := node false [].
  Example too_early : solve one T tt (fun _ => true) Nat.leb = Some (base,2) /\
      replay T (node true [node true [base]]) tt = Some 0.
  Proof. split; reflexivity. Qed.
End Discount.

Print Assumptions lawful.
Print Assumptions automatic.
Print Assumptions pinned.
Print Assumptions unseeded.
Print Assumptions impossible_exact.
Print Assumptions best_shared.
Print Assumptions best_pinned.
Print Assumptions Discount.monotone_rules.
Print Assumptions Discount.rejected.
Print Assumptions Discount.too_early.
