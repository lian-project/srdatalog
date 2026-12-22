(* One fixed logical group. A key determines both its successors and its
   complete alternatives. Only exact key equality permits skipping work. *)
From Stdlib Require Import List PeanoNat Lia.
From Calculus Require PhysicalCost.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

Section Worklist.
  Context {K : Type} (eqK : forall x y : K, {x = y} + {x <> y})
    (children : K -> list K) (roots : list K).

  Inductive reachable : K -> Prop :=
    | seed k : In k roots -> reachable k
    | step k x : reachable k -> In x (children k) -> reachable x.

  (* Hits spend no budget, even when the last expansion used the last unit. *)
  Fixpoint trim (seen todo : list K) : list K := match todo with
    | [] => []
    | k :: rest => if in_dec eqK k seen then trim seen rest else todo
    end.

  (* The reverse expansion trace is the visited set. The internal trace on
     exhaustion is useful for accounting, but never submitted to selection. *)
  Fixpoint walk (fuel : nat) (seen todo : list K) {struct fuel} : list K * bool :=
    match trim seen todo with
    | [] => (seen,true)
    | k :: rest => match fuel with
      | 0 => (seen,false)
      | S n => walk n (k :: seen) (children k ++ rest)
      end
    end.
  Definition explore fuel := let '(ks,done) := walk fuel [] roots in
    if done then Some ks else None.

  Record frontier (seen todo : list K) : Prop := {
    visited : forall k, In k seen -> reachable k;
    queued : forall k, In k todo -> reachable k;
    started : forall k, In k roots -> In k seen \/ In k todo;
    scheduled : forall k x, In k seen -> In x (children k) -> In x seen \/ In x todo
  }.

  Lemma trim_spec seen todo : frontier seen todo ->
      frontier seen (trim seen todo) /\
      match trim seen todo with [] => True | k :: _ => ~ In k seen end.
  Proof.
    induction todo as [|k rest IH]; intro F; [now split|].
    cbn [trim]. destruct (in_dec eqK k seen) as [H|H]; [|now split].
    destruct F as [V Q R S]. apply IH. constructor; [exact V| | |].
    - intros x I. apply Q. now right.
    - intros x I. destruct (R x I) as [J|[<-|J]]; auto.
    - intros y x I J. destruct (S y x I J) as [L|[<-|L]]; auto.
  Qed.

  Lemma enqueue seen k rest : frontier seen (k :: rest) ->
      frontier (k :: seen) (children k ++ rest).
  Proof.
    intros [V Q R S]. assert (H : reachable k) by (apply Q; now left).
    constructor.
    - intros x [<-|I]; auto.
    - intros x I. apply in_app_or in I as [I|I]; [exact (step k x H I)|apply Q; now right].
    - intros x I. rewrite in_app_iff. cbn [In]. specialize (R x I). cbn [In] in R. tauto.
    - intros y x [<-|I] J; rewrite in_app_iff; cbn [In]; [tauto|].
      specialize (S y x I J). cbn [In] in S. tauto.
  Qed.

  Lemma closed seen : frontier seen [] -> forall k, reachable k -> In k seen.
  Proof.
    intros [_ _ R S] k H. induction H as [k I|k x H IH I].
    - now destruct (R k I).
    - now destruct (S k x IH I).
  Qed.

  Definition trace_spec budget (r : list K * bool) := let '(ks,done) := r in
    NoDup ks /\ (forall k, In k ks -> reachable k) /\
    if done then length ks <= budget /\ (forall k, reachable k -> In k ks)
    else length ks = budget /\ exists k, reachable k /\ ~ In k ks.

  Lemma walk_spec fuel seen todo : frontier seen todo -> NoDup seen ->
      trace_spec (fuel + length seen) (walk fuel seen todo).
  Proof.
    revert seen todo. induction fuel as [|n IH]; intros seen todo F N;
      destruct (trim_spec _ _ F) as [T U]; cbn [walk];
      destruct (trim seen todo) as [|k rest];
      try solve [split; [exact N|]; split; [exact (visited _ _ T)|];
                 split; [lia|exact (closed _ T)]].
    - split; [exact N|]. split; [exact (visited _ _ T)|]. split; [reflexivity|].
      exists k. split; [apply (queued _ _ T); now left|exact U].
    - replace (S n + length seen) with (n + length (k :: seen)) by (cbn; lia).
      apply IH; [now apply enqueue|now constructor].
  Qed.

  Theorem expansion_trace fuel : trace_spec fuel (walk fuel [] roots).
  Proof.
    assert (F : frontier [] roots) by
      (constructor; [contradiction|apply seed|auto|contradiction]).
    pose proof (walk_spec fuel [] roots F (NoDup_nil K)) as T.
    now rewrite Nat.add_0_r in T.
  Qed.

  Theorem coverage fuel ks : explore fuel = Some ks ->
      NoDup ks /\ length ks <= fuel /\ (forall k, In k ks <-> reachable k).
  Proof.
    pose proof (expansion_trace fuel) as T. unfold explore.
    destruct (walk fuel [] roots) as [xs []]; [|discriminate]. injection 1 as <-.
    destruct T as [N [V [L C]]]. repeat split; auto.
  Qed.

  Theorem exhaustion fuel : explore fuel = None ->
      exists ks, NoDup ks /\ (forall k, In k ks -> reachable k) /\ fuel < length ks.
  Proof.
    pose proof (expansion_trace fuel) as T. unfold explore.
    destruct (walk fuel [] roots) as [xs []]; [discriminate|]. intro _E.
    destruct T as [N [V [L [k [H U]]]]]. exists (k :: xs).
    split; [now constructor|]. split; [intros x [<-|I]; auto|cbn; lia].
  Qed.

  (* Only the reachable part must be finite. A cover need not be duplicate
     free, closed under children, or even supplied to the algorithm. *)
  Theorem cutoff fuel : (exists ks, explore fuel = Some ks) <->
      exists domain, length domain <= fuel /\ (forall k, reachable k -> In k domain).
  Proof.
    split.
    - intros [ks E]. destruct (coverage _ _ E) as [_ [L C]].
      exists ks. split; [exact L|intros k H; now apply C].
    - intros [domain [L C]]. destruct (explore fuel) as [ks|] eqn:E; [now exists ks|].
      destruct (exhaustion fuel E) as [xs [N [V B]]].
      assert (I : incl xs domain) by (intros x H; now apply C, V).
      pose proof (NoDup_incl_length N I). lia.
  Qed.
End Worklist.

Section Ranking.
  Context {A : Type} (eligible : A -> bool) (price : A -> nat).

  Definition choose (xs : list A) :=
    PhysicalCost.scan price (fun _ _ => false) None (filter eligible xs).
  Definition optimal (offers : A -> Prop) (answer : option A) := match answer with
    | None => forall x, offers x -> eligible x <> true
    | Some x => offers x /\ eligible x = true /\
        forall y, offers y -> eligible y = true -> price x <= price y
    end.

  Lemma choose_spec xs offers : (forall x, In x xs <-> offers x) ->
      optimal offers (choose xs).
  Proof.
    intro C. pose proof (PhysicalCost.scan_spec price (fun _ _ => false) (filter eligible xs)) as H.
    unfold choose. destruct (PhysicalCost.scan _ _ _ _) as [x|].
    - destruct H as [I M]. apply filter_In in I as [I E].
      split; [now apply C|]. split; [exact E|]. intros y J F.
      apply M, filter_In. split; [now apply C|exact F].
    - intros x I E. assert (J : In x (filter eligible xs)).
      { apply filter_In. split; [now apply C|exact E]. }
      now rewrite H in J.
  Qed.

  Lemma same_price offers a b : optimal offers a -> optimal offers b ->
      option_map price a = option_map price b.
  Proof.
    destruct a as [x|], b as [y|]; cbn [optimal option_map].
    - intros [I [E M]] [J [F N]]. f_equal. apply Nat.le_antisymm; auto.
    - intros [I [E _]] N. contradiction (N x I).
    - intros N [J [F _]]. contradiction (N y J).
    - reflexivity.
  Qed.
End Ranking.

Section Group.
  Context {K A : Type} (eqK : forall x y : K, {x = y} + {x <> y})
    (children : K -> list K) (roots : list K) (alternatives : K -> list A)
    (eligible : A -> bool) (price : A -> nat).

  Definition offered a := exists k, reachable children roots k /\ In a (alternatives k).
  Definition select fuel := option_map
    (fun ks => choose eligible price (flat_map alternatives ks))
    (explore eqK children roots fuel).

  Theorem no_partial fuel : select fuel = None <-> explore eqK children roots fuel = None.
  Proof. unfold select. destruct (explore _ _ _ _); cbn [option_map]; split; congruence. Qed.

  Lemma all_minimum ks : (forall k, In k ks <-> reachable children roots k) ->
      optimal eligible price offered (choose eligible price (flat_map alternatives ks)).
  Proof.
    intro C. apply choose_spec. intro a. rewrite in_flat_map. unfold offered.
    split; intros [k [I J]]; exists k; split; [now apply C|exact J|now apply C|exact J].
  Qed.

  Theorem minimum fuel answer : select fuel = Some answer -> optimal eligible price offered answer.
  Proof.
    unfold select. destruct (explore _ _ _ _) as [ks|] eqn:E; [|discriminate].
    injection 1 as <-. apply all_minimum. exact (proj2 (proj2 (coverage _ _ _ _ _ E))).
  Qed.

  (* A reference enumeration may visit the same key along many paths.
     Tie choices can differ but neither existence nor minimum price can. *)
  Theorem price_preserved fuel answer all : select fuel = Some answer ->
      (forall k, In k all <-> reachable children roots k) ->
      option_map price answer = option_map price (choose eligible price (flat_map alternatives all)).
  Proof.
    intros E C. exact (same_price eligible price offered _ _ (minimum _ _ E) (all_minimum _ C)).
  Qed.
End Group.

(* Each alternative has its own implementation type and finite enumeration.
   The scorer sees only complete plans; finish can also be [existT P] to
   retain the entire dependent witness. No alternative is locally ranked. *)
Section Physical.
  Context {K A B : Type} {P : A -> Type} (eqK : forall x y : K, {x = y} + {x <> y})
    (children : K -> list K) (roots : list K) (alternatives : K -> list A)
    (variants : forall a, list (P a)) (finish : forall a, P a -> B)
    (eligible : B -> bool) (price : B -> nat).

  Definition implementations k := flat_map (fun a => map (finish a) (variants a)) (alternatives k).
  Definition realizable x := exists a, offered children roots alternatives a /\
    exists p, In p (variants a) /\ finish a p = x.

  Lemma composition x : offered children roots implementations x <-> realizable x.
  Proof.
    split.
    - intros [k [R I]]. apply in_flat_map in I as [a [J L]]. apply in_map_iff in L as [p [E H]].
      exists a. split; [now exists k|now exists p].
    - intros [a [[k [R I]] [p [J <-]]]]. exists k. split; [exact R|].
      apply in_flat_map. exists a. split; [exact I|now apply in_map].
  Qed.

  Theorem physical_minimum fuel answer :
      select eqK children roots implementations eligible price fuel = Some answer ->
      optimal eligible price realizable answer.
  Proof.
    intro E. pose proof (minimum _ _ _ _ _ _ _ _ E) as M.
    destruct answer as [x|].
    - destruct M as [I [H L]]. split; [now apply composition|]. split; [exact H|].
      intros y J. apply L. now apply composition.
    - intros y J. apply M. now apply composition.
  Qed.
End Physical.

Print Assumptions expansion_trace.
Print Assumptions coverage.
Print Assumptions exhaustion.
Print Assumptions cutoff.
Print Assumptions no_partial.
Print Assumptions minimum.
Print Assumptions price_preserved.
Print Assumptions composition.
Print Assumptions physical_minimum.
