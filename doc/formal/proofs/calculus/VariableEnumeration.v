(* Variable permutations and their physical image are different languages.
   A prefix determines which variables may be selected and their visit
   order. No budget, failed statistics lookup, or cost pruning here. *)
From Stdlib Require Import List PeanoNat Bool Lia Sorting.Permutation.
From Calculus Require Descending AtomOrder.
Import ListNotations.
Unset Implicit Arguments.
Module D := Descending.

Definition order := list nat.
Definition state := (order * order)%type.
Definition drop x xs := remove Nat.eq_dec x xs.
Lemma decreases x xs : In x xs -> length (drop x xs) < length xs.
Proof.
  unfold drop. induction xs as [|y ys IH]; [contradiction|].
  cbn. destruct (Nat.eq_dec x y) as [->|N].
  - intros _. destruct (in_dec Nat.eq_dec y ys) as [I|I]; [specialize (IH I); lia|].
    rewrite notin_remove; [lia|assumption].
  - intros [E|I]; [congruence|]. specialize (IH I). cbn. lia.
Qed.
Lemma split_one x xs : NoDup xs -> In x xs -> Permutation xs (x :: drop x xs).
Proof.
  intro N. induction N as [|y ys F U IH]; [contradiction|].
  unfold drop in *. cbn. destruct (Nat.eq_dec x y) as [->|E].
  - intros _. now rewrite notin_remove.
  - intros [H|H]; [congruence|]. eapply Permutation_trans; [apply perm_skip, IH; exact H|apply perm_swap].
Qed.

Section Enumeration.
  Variable enabled : order -> nat -> bool.
  Variable accept : order -> bool.
  Variable schedule : order -> order -> order.
  Hypothesis rearranges : forall p xs, Permutation (schedule p xs) xs.

  (* Declarative: a permutation, permitted at each prefix, accepted at
     the end. This definition mentions neither search depth nor sorting. *)
  Fixpoint allowed (p xs : order) : Prop := match xs with
    | [] => accept p = true
    | x :: rest => enabled p x = true /\ allowed (p ++ [x]) rest end.
  Definition legal root free full := exists xs, full = root ++ xs /\ Permutation free xs /\ allowed root xs.
  Definition moves (s : state) := filter (enabled (fst s)) (schedule (fst s) (snd s)).
  Lemma move p xs x : In x (moves (p,xs)) <-> In x xs /\ enabled p x = true.
  Proof.
    unfold moves. rewrite filter_In. cbn [fst snd]. split; intros [I E]; split; auto.
    - exact (Permutation_in x (rearranges p xs) I).
    - exact (Permutation_in x (Permutation_sym (rearranges p xs)) I).
  Qed.
  Definition after (s : state) x := (fst s ++ [x], drop x (snd s)).
  Definition finished (s : state) := match snd s with [] => accept (fst s) | _ => false end.
  Lemma smaller s x : In x (moves s) -> length (snd (after s x)) < length (snd s).
  Proof. destruct s as [p xs]. intro I. apply move in I. apply decreases, I. Qed.
  Definition system : D.system state nat := {| D.done := finished; D.moves := moves;
    D.after := after; D.height := fun s => length (snd s); D.decreases := smaller |}.
  Lemma characterization suffix p xs : NoDup xs ->
      (D.path system (p,xs) suffix <-> Permutation xs suffix /\ allowed p suffix).
  Proof.
    revert p xs. induction suffix as [|x rest IH]; intros p xs U.
    - split.
      + intro H. inversion H as [s E|]; subst. change (finished (p,xs) = true) in E.
        destruct xs; [split; [reflexivity|exact E]|discriminate].
      + intros [P E]. apply Permutation_sym, Permutation_nil in P. subst xs. constructor. exact E.
    - split.
      + intro H. inversion H as [|s a ys I T]; subst. apply move in I as [I E].
        pose proof (split_one x xs U I) as P.
        pose proof (Permutation_NoDup P U) as N. inversion N as [|? ? _ R]; subst.
        apply (proj1 (IH (p ++ [x]) (drop x xs) R)) in T as [F L].
        split; [eapply Permutation_trans; [exact P|now apply perm_skip]|now split].
      + intros [P [E L]]. assert (I : In x xs) by (eapply Permutation_in; [exact (Permutation_sym P)|now left]).
        pose proof (split_one x xs U I) as Q.
        pose proof (Permutation_NoDup Q U) as N. inversion N as [|? ? _ R]; subst.
        constructor; [apply move; auto|]. apply (proj2 (IH (p ++ [x]) (drop x xs) R)).
        split; [eapply Permutation_cons_inv; exact (Permutation_trans (Permutation_sym Q) P)|assumption].
  Qed.
  Definition orders root free := map (app root) (D.paths system (root,free)).
  Theorem coverage root free full : NoDup free ->
      (In full (orders root free) <-> legal root free full).
  Proof.
    intro N. unfold orders,legal. rewrite in_map_iff. split.
    - intros [xs [<- I]]. exists xs. split; [reflexivity|].
      now rewrite D.exact_paths, (characterization xs root free N) in I.
    - intros [xs [-> H]]. exists xs. split; [reflexivity|].
      now rewrite D.exact_paths, (characterization xs root free N).
  Qed.
  (* A lowering can emit zero, one or many physical alternatives. *)
  Theorem image {Plan : Type} (lower : order -> list Plan) root free plan : NoDup free ->
      (In plan (flat_map lower (orders root free)) <->
       exists xs, legal root free xs /\ In plan (lower xs)).
  Proof.
    intro N. rewrite in_flat_map. split; intros [xs [I H]]; exists xs; split; auto;
      now apply (coverage root free xs N).
  Qed.
End Enumeration.

Definition written (_ xs : order) := xs.
Lemma written_perm p xs : Permutation (written p xs) xs.
Proof. reflexivity. Qed.
Definition any (_ : order) := true.
Definition unrestricted (_ : order) (_ : nat) := true.
Module Examples.
  (* R(x) is pinned. S(x,y), T(y,w), U(z), V(x,a). With unit degrees
     and S before T on ties, w waits for y; z waits for the component. *)
  Definition connected (p : order) (x : nat) := match x with
    | 2 => AtomOrder.contains p 1
    | 3 => forallb (AtomOrder.contains p) [1;2;4]
    | _ => true end.
  Definition pinned := orders connected any written written_perm [0] [1;2;3;4].
  Example component : pinned = [[0;1;2;4;3];[0;1;4;2;3];[0;4;1;2;3]].
  Proof. vm_compute. reflexivity. Qed.
  (* R(x), S(x). One variable order, two legal first scans. A canonical
     choice of R as the smaller root cannot generate the other scan. *)
  Definition physical := AtomOrder.orders [[0];[0]] AtomOrder.free (fun _ _ _ => 1).
  Definition canonical := flat_map (fun _ : order => [[0;1]])
    (orders unrestricted any written written_perm [] [0]).
  Example omitted_scan : In [1;0] physical /\ ~ In [1;0] canonical.
  Proof. vm_compute. intuition congruence. Qed.
End Examples.

Print Assumptions characterization.
Print Assumptions coverage.
Print Assumptions image.
Print Assumptions Examples.component.
Print Assumptions Examples.omitted_scan.
