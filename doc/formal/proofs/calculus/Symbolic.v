From Stdlib Require Import List Sorting.Permutation.
From Calculus Require Import Realization.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Finite dictionaries with checked key uniqueness. No order on labels,
   equality on artifacts, or function extensionality is needed. *)
Section Lookup.
  Context {K V : Type} (dec : forall a b : K, {a = b} + {a <> b}).
  Fixpoint lookup (key : K) (xs : list (K * V)) : option V :=
    match xs with
    | [] => None
    | (k,v)::tail => if dec key k then Some v else lookup key tail
    end.

  Lemma lookup_entry key xs (unique : NoDup (map fst xs)) v :
      lookup key xs = Some v <-> In (key,v) xs.
  Proof.
    induction xs as [|[k a] tail IH]; cbn in *; [intuition discriminate|].
    inversion unique as [|? ? N D]; subst. specialize (IH D).
    destruct (dec key k) as [->|NE].
    - assert (~In (k,v) tail) by (intro H; apply N; exact (in_map fst _ _ H)).
      intuition congruence.
    - rewrite IH. intuition congruence.
  Qed.

  Theorem reorder key xs ys : NoDup (map fst xs) -> Permutation xs ys ->
      lookup key xs = lookup key ys.
  Proof.
    intros N P. assert (M : NoDup (map fst ys)) by (eapply Permutation_NoDup; [apply Permutation_map; exact P|exact N]).
    destruct (lookup key xs) as [v|] eqn:X.
    - symmetry. apply (lookup_entry key ys M). eapply Permutation_in; [exact P|].
      now apply (lookup_entry key xs N).
    - destruct (lookup key ys) as [v|] eqn:Y; [|reflexivity].
      assert (lookup key xs = Some v).
      { apply (lookup_entry key xs N). eapply Permutation_in; [exact (Permutation_sym P)|].
        now apply (lookup_entry key ys M). }
      congruence.
  Qed.
End Lookup.

Section Names.
  Context {K V : Type} (keyEq : forall a b : K, {a = b} + {a <> b})
    (armEq : forall a b : V, {a = b} + {a <> b}).
  Local Notation Env := (list (K * V)).

  (* A term reports exactly the sites it consumed, not all sites in the
     program. The environment is hidden from individual generators. *)
  Record Term (X : Type) := {
    resolve : Env -> option (X * list K);
    stable : forall b c, NoDup (map fst b) -> Permutation b c -> resolve b = resolve c
  }.
  Arguments resolve {X} _ _.
  Arguments stable {X} _ _ _ _ _.

  Definition generate {X} (v : option X) : Term X.
  Proof. refine {| resolve := fun _ => option_map (fun x => (x,[])) v |}. reflexivity. Defined.

  Definition thenDo {X Y} (t : Term X) (f : X -> option Y) : Term Y.
  Proof.
    refine {| resolve := fun b => match resolve t b with
      | Some (x,ks) => option_map (fun y => (y,ks)) (f x) | None => None end |}.
    intros b c N P. now rewrite (stable t b c N P).
  Defined.

  Definition pair {X Y} (l : Term X) (r : Term Y) : Term (X * Y).
  Proof.
    refine {| resolve := fun b => match resolve l b, resolve r b with
      | Some (x,ks), Some (y,js) => Some ((x,y),ks ++ js) | _,_ => None end |}.
    intros b c N P. now rewrite (stable l b c N P), (stable r b c N P).
  Defined.

  Definition choose {X} (k : K) (arms : list (V * Term X)) : Term X.
  Proof.
    refine {| resolve := fun b => match lookup keyEq k b with
      | None => None
      | Some a => match lookup armEq a arms with
        | None => None
        | Some t => option_map (fun out => (fst out,k :: snd out)) (resolve t b)
        end end |}.
    intros b c N P. rewrite (reorder keyEq k b c N P).
    destruct (lookup keyEq k c) as [a|]; [|reflexivity].
    destruct (lookup armEq a arms) as [t|]; [|reflexivity]. now rewrite (stable t b c N P).
  Defined.

  Definition same {X} (p q : Term X) := forall b, resolve p b = resolve q b.

  (* A continuation may introduce choices depending on the checked prefix.
     The reader is shared, failure propagates, the writer records each use.
     Freshness is checked by exact, not by quotienting traces into sets. *)
  Definition pure {X} (x : X) : Term X := generate (Some x).
  Definition bind {X Y} (p : Term X) (k : X -> Term Y) : Term Y.
  Proof.
    refine {| resolve := fun b => match resolve p b with
      | Some (x,ks) => match resolve (k x) b with
        | Some (y,js) => Some (y,ks ++ js)
        | None => None end
      | None => None end |}.
    intros b c N P. rewrite (stable p b c N P).
    destruct (resolve p c) as [[x ks]|]; [now rewrite (stable (k x) b c N P)|reflexivity].
  Defined.

  Theorem bind_left {X Y} x (k : X -> Term Y) :
      same (bind (pure x) k) (k x).
  Proof. intro b. cbn [bind pure generate resolve option_map].
    now destruct (resolve (k x) b) as [[y js]|]. Qed.
  Theorem bind_right {X} (p : Term X) : same (bind p pure) p.
  Proof. intro b. cbn [bind pure generate resolve option_map].
    destruct (resolve p b) as [[x ks]|]; [now rewrite app_nil_r|reflexivity]. Qed.
  Theorem bind_assoc {X Y Z} (p : Term X) (k : X -> Term Y) (h : Y -> Term Z) :
      same (bind (bind p k) h) (bind p (fun x => bind (k x) h)).
  Proof.
    intro b. cbn [bind resolve]. destruct (resolve p b) as [[x ks]|]; [|reflexivity].
    destruct (resolve (k x) b) as [[y js]|]; [|reflexivity].
    destruct (resolve (h y) b) as [[z is']|]; [now rewrite app_assoc|reflexivity].
  Qed.
  Theorem bind_then {X Y} (p : Term X) (f : X -> option Y) :
      same (bind p (fun x => generate (f x))) (thenDo p f).
  Proof.
    intro b. cbn [bind generate thenDo resolve].
    destruct (resolve p b) as [[x ks]|]; [|reflexivity].
    destruct (f x); cbn; [now rewrite app_nil_r|reflexivity].
  Qed.
  Theorem reorder_arms {X} k (l r : list (V * Term X)) :
      NoDup (map fst l) -> Permutation l r -> same (choose k l) (choose k r).
  Proof.
    intros N P b. cbn [choose resolve]. destruct (lookup keyEq k b) as [a|]; [|reflexivity].
    now rewrite (reorder armEq a l r N P).
  Qed.
  Theorem congruence {X Y} (p q : Term X) (f : X -> option Y) :
      same p q -> same (thenDo p f) (thenDo q f).
  Proof. intros H b. cbn [thenDo resolve]. now rewrite H. Qed.

  Theorem parallel_congruence {X Y} (p q : Term X) (r s : Term Y) :
      same p q -> same r s -> same (pair p r) (pair q s).
  Proof. intros L R b. cbn [pair resolve]. now rewrite L, R. Qed.

  (* A local reordering can be lifted through a surrounding choice, even
     when the changed subprogram belongs to an unselected arm. *)
  Theorem nested_congruence {X} k (arms other : list (V * Term X)) :
      Forall2 (fun l r => fst l = fst r /\ same (snd l) (snd r)) arms other ->
      same (choose k arms) (choose k other).
  Proof.
    intros E b. cbn [choose resolve]. destruct (lookup keyEq k b) as [a|]; [|reflexivity].
    induction E as [|[v p] [w q] l r [N H] R IH]; [reflexivity|].
    cbn in N, H. subst w. cbn [lookup]. destruct (armEq a v); [now rewrite H|exact IH].
  Qed.

  Definition exact {X} (p : Term X) (b : Env) (x : X) :=
    NoDup (map fst b) /\ exists ks, resolve p b = Some (x,ks) /\ Permutation ks (map fst b).
  Theorem exact_bind {X Y} (p : Term X) (k : X -> Term Y) b y :
      exact (bind p k) b y <->
      NoDup (map fst b) /\ exists x ks js,
        resolve p b = Some (x,ks) /\ resolve (k x) b = Some (y,js) /\
        Permutation (ks ++ js) (map fst b).
  Proof.
    unfold exact. cbn [bind resolve]. split.
    - intros [N [uses [R H]]]. split; [exact N|].
      destruct (resolve p b) as [[x ks]|] eqn:L; [|discriminate].
      destruct (resolve (k x) b) as [[v js]|] eqn:G; [|discriminate].
      inversion R; subst. exists x, ks, js. auto.
    - intros [N [x [ks [js [L [G H]]]]]]. split; [exact N|].
      exists (ks ++ js). now rewrite L, G.
  Qed.
  Theorem reorder_receipt {X} (p : Term X) b c x : exact p b x -> Permutation b c -> exact p c x.
  Proof.
    intros [N [ks [H M]]] P. pose proof (Permutation_map fst P) as Q.
    split; [exact (Permutation_NoDup Q N)|]. exists ks. rewrite <- (stable p b c N P).
    split; [exact H|exact (Permutation_trans M Q)].
  Qed.

  (* Every successful proposal goes through the same residual boundary.
     Selection need not be exhaustive or even deterministic. *)
  Definition admits {X} (P : X -> Prop) (p : Term X) :=
    forall b x ks, resolve p b = Some (x,ks) -> P x.
  Theorem constant {X} (P : X -> Prop) x : P x -> admits P (generate (Some x)).
  Proof. intros H b y ks E. inversion E; subst; exact H. Qed.

  Theorem bind_rule {X Y} (P : X -> Prop) (Q : Y -> Prop) (p : Term X) (k : X -> Term Y) :
      admits P p -> (forall x, P x -> admits Q (k x)) -> admits Q (bind p k).
  Proof.
    intros L R b y uses H. cbn [bind resolve] in H.
    destruct (resolve p b) as [[x ks]|] eqn:A; [|discriminate].
    destruct (resolve (k x) b) as [[v js]|] eqn:B; inversion H; subst.
    exact (R x (L _ _ _ A) b _ _ B).
  Qed.

  Theorem product_rule {X Y} (P : X -> Prop) (Q : Y -> Prop) (l : Term X) (r : Term Y) :
      admits P l -> admits Q r -> admits (fun z => P (fst z) /\ Q (snd z)) (pair l r).
  Proof.
    intros L R b z ks E. cbn [pair resolve] in E.
    destruct (resolve l b) as [[x js]|] eqn:A; [|discriminate].
    destruct (resolve r b) as [[y is']|] eqn:B; inversion E; subst.
    exact (conj (L _ _ _ A) (R _ _ _ B)).
  Qed.

  Theorem composition {X Y} (P : X -> Prop) (Q : Y -> Prop) (p : Term X) (f : X -> option Y) :
    admits P p -> (forall x y, P x -> f x = Some y -> Q y) -> admits Q (thenDo p f).
  Proof.
    intros H F b y ks E. cbn [thenDo resolve] in E.
    destruct (resolve p b) as [[x js]|] eqn:R; [|discriminate].
    destruct (f x) as [z|] eqn:D; inversion E; subst. exact (F x _ (H _ _ _ R) D).
  Qed.
  Theorem alternatives {X} (P : X -> Prop) k (arms : list (V * Term X)) :
    NoDup (map fst arms) -> (forall a t, In (a,t) arms -> admits P t) -> admits P (choose k arms).
  Proof.
    intros N H b x ks E. cbn [choose resolve] in E.
    destruct (lookup keyEq k b) as [a|]; [|discriminate].
    destruct (lookup armEq a arms) as [t|] eqn:L; [|discriminate].
    destruct (resolve t b) as [[y js]|] eqn:R; inversion E; subst.
    exact (H a t (proj1 (lookup_entry armEq a arms N t) L) b _ _ R).
  Qed.

  Theorem residual {X Y Z} (p q : Term X) (project : X -> Y) (emit : Y -> Z) b c x y :
    same p q -> Permutation b c -> exact p b x -> exact q c y ->
    x = y /\ emit (project x) = emit (project y).
  Proof.
    intros H P A [_ [js [E _]]]. destruct (reorder_receipt p b c x A P) as [_ [ks [D _]]].
    rewrite H in D. split; congruence.
  Qed.

  Theorem checked_execution {A} (d : @Driver A) (t : Term (Code A))
      (H : admits (executes d) t) b c : exact t b c -> forall seed F domain xs,
      monotone F -> strict F -> covers F d ->
      (forall n, Iteration.inside domain (reference seed F n)) -> batch xs seed ->
      exists w p, execute c domain xs = Some w /\ least seed F p /\
        equiv (observe c w) p /\ fst (snd w) = nil.
  Proof. intros [_ [ks [E _]]]. exact (run_correct d c (H b c ks E)). Qed.
End Names.

Print Assumptions bind_left.
Print Assumptions bind_right.
Print Assumptions bind_assoc.
Print Assumptions bind_then.
Print Assumptions exact_bind.
Print Assumptions bind_rule.
Print Assumptions reorder_arms.
Print Assumptions congruence.
Print Assumptions parallel_congruence.
Print Assumptions nested_congruence.
Print Assumptions constant.
Print Assumptions product_rule.
Print Assumptions reorder_receipt.
Print Assumptions composition.
Print Assumptions alternatives.
Print Assumptions residual.
Print Assumptions checked_execution.
