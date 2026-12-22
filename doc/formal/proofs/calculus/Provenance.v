From Stdlib Require Import List Bool PeanoNat.
From Calculus Require Import FiniteClosure Determinacy Unfolding Materialization.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Positive Boolean provenance, one observed output at a time. A clause
   is a finite sufficient set of input facts, not a derivation count.
   Input facts may be tagged by relation. No enumeration of inputs. *)
Definition formula (A : Type) := list (list A).
Definition same {A} (f g : formula A) := forall p, holds p f = holds p g.
Definition residual {A} (p : Facts A) (f : formula A) :=
  map (filter (fun x => negb (p x))) f.

Lemma holds_app {A} (p : Facts A) f g :
    holds p (f ++ g) = (holds p f || holds p g).
Proof. apply existsb_app. Qed.

Lemma residual_spec {A} (p q : Facts A) f :
    holds q (residual p f) = holds (union p q) f.
Proof.
  assert (C : forall c, forallb q (filter (fun x => negb (p x)) c) = forallb (union p q) c).
  { induction c as [|x c IH]; [reflexivity|]. cbn. unfold union in *.
    destruct (p x); cbn; now rewrite IH. }
  unfold residual, holds. induction f as [|c f IH]; [reflexivity|]. cbn. now rewrite C, IH.
Qed.

(* Materializing a factored expression or distributing it gives the same
   residual. Multiplication here is the very product used by unfolding. *)
Theorem residual_product {A} (p : Facts A) f g :
    same (residual p (product f g)) (product (residual p f) (residual p g)).
Proof. intro q. now rewrite residual_spec, !holds_product, !residual_spec. Qed.

Section FiniteTests.
  Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
  Definition facts (xs : list A) : Facts A := fun x => if in_dec dec x xs then true else false.
  Lemma member xs x : facts xs x = true <-> In x xs.
  Proof. unfold facts. destruct (in_dec dec x xs); intuition discriminate. Qed.

  Lemma witness (c : list A) f : holds (facts c) f = true <-> exists d, In d f /\ incl d c.
  Proof.
    unfold holds. rewrite existsb_exists. split; intros [d [D H]]; exists d; split; try assumption.
    - rewrite forallb_forall in H. intros x X. now apply member, H.
    - apply forallb_forall. intros x X. now apply member, H.
  Qed.

  (* A failed implication returns an actual distinguishing batch. It
     suffices to try witnesses of the antecedent, not all possible worlds. *)
  Definition refute (f g : formula A) := find (fun c => negb (holds (facts c) g)) f.
  Theorem refute_spec f g : match refute f g with
    | Some c => In c f /\ holds (facts c) f = true /\ holds (facts c) g = false
    | None => forall p, holds p f = true -> holds p g = true
    end.
  Proof.
    unfold refute. destruct (find _ f) as [c|] eqn:E.
    - apply find_some in E as [I H]. split; [exact I|]. split.
      + apply witness. exists c. now split.
      + now apply negb_true_iff.
    - intros p H. apply existsb_exists in H as [c [I C]].
      pose proof (find_none _ _ E c I) as N. apply negb_false_iff in N.
      eapply holds_mono; [|exact N]. intros x X. apply member in X. now apply (proj1 (forallb_forall _ _) C).
  Qed.

  Definition distinguish f g := match refute f g with
    | Some c => Some c | None => refute g f end.
  Theorem distinguish_spec f g : match distinguish f g with
    | Some c => (In c f \/ In c g) /\ holds (facts c) f <> holds (facts c) g
    | None => same f g
    end.
  Proof.
    unfold distinguish. pose proof (refute_spec f g) as H. destruct (refute f g).
    - destruct H as [I [F G]]. split; [auto|congruence].
    - pose proof (refute_spec g f) as K. destruct (refute g f).
      + destruct K as [I [G F]]. split; [auto|congruence].
      + intro p. apply Bool.eq_true_iff_eq. split; [apply H|apply K].
  Qed.

  (* Absorption x OR (x AND y) = x. If c is redundant, leave the old
     antichain alone; otherwise evict all its supersets before inserting. *)
  Definition contains (c d : list A) := forallb (facts d) c.
  Lemma contains_spec c d : contains c d = true <-> incl c d.
  Proof.
    unfold contains, incl. rewrite forallb_forall. split; intros H x X; specialize (H x X);
      [now apply member in H|now apply member].
  Qed.
  Definition absorb (c : list A) (f : formula A) :=
    if holds (facts c) f then f else c :: filter (fun d => negb (contains c d)) f.
  Definition minimize (f : formula A) := fold_right absorb [] f.
  Definition antichain (f : formula A) := NoDup f /\
    forall c d, In c f -> In d f -> incl c d -> c = d.

  Lemma absorb_correct c f p : holds p (absorb c f) = holds p (c :: f).
  Proof.
    unfold absorb. destruct (holds (facts c) f) eqn:H.
    - change (holds p f = forallb p c || holds p f). destruct (forallb p c) eqn:C; [|reflexivity].
      assert (T : sub (facts c) p).
      { intros x X. apply member in X. now apply (proj1 (forallb_forall _ _) C). }
      now rewrite (holds_mono _ _ _ T H).
    - apply Bool.eq_true_iff_eq. unfold holds. rewrite !existsb_exists. split.
      + intros [d [[->|I] D]]; [exists d; split; [now left|exact D]|].
        apply filter_In in I. exists d. cbn. tauto.
      + intros [d [[->|I] D]]; [exists d; split; [now left|exact D]|].
        destruct (contains c d) eqn:E.
        * apply contains_spec in E. exists c. split; [now left|].
          apply forallb_forall. intros x X. apply (proj1 (forallb_forall _ _) D). now apply E.
        * exists d. split; [right; apply filter_In; split; [exact I|now rewrite E]|exact D].
  Qed.

  Theorem minimize_correct f : same (minimize f) f.
  Proof.
    intro p. induction f as [|c f IH]; [reflexivity|].
    change (holds p (absorb c (minimize f)) = holds p (c :: f)).
    rewrite absorb_correct. unfold holds in *. cbn [existsb]. now rewrite IH.
  Qed.

  Theorem minimize_antichain f : antichain (minimize f).
  Proof.
    induction f as [|c f IH]; [split; [constructor|intros x y H; contradiction]|].
    change (antichain (absorb c (minimize f))). unfold absorb.
    destruct (holds (facts c) (minimize f)) eqn:H; [exact IH|]. destruct IH as [N M].
    assert (K : forall d, In d (minimize f) -> ~ incl d c).
    { intros d I D. assert (holds (facts c) (minimize f) = true) by (apply witness; now exists d).
      congruence. }
    split.
    - constructor; [|now apply NoDup_filter]. rewrite filter_In. intros [I _]. now apply (K c I).
    - intros x y [<-|X] [<-|Y] D; try reflexivity.
      + apply filter_In in Y as [_ Y]. apply contains_spec in D. now rewrite D in Y.
      + apply filter_In in X as [X _]. contradiction (K x X D).
      + apply filter_In in X, Y. apply M; tauto.
  Qed.

  Definition insert (p : Facts A) (a : A) := union p (facts [a]).
  Lemma inserted p w : equiv (fold_left insert w p) (union p (facts w)).
  Proof.
    revert p. induction w as [|a w IH]; intros p x.
    - unfold union. cbn. now rewrite orb_false_r.
    - cbn [fold_left]. rewrite IH. unfold insert, union.
      apply Bool.eq_true_iff_eq. rewrite !orb_true_iff, !member. cbn. tauto.
  Qed.
  Lemma after_word p w f : holds (fold_left insert w p) f = holds (facts w) (residual p f).
  Proof.
    rewrite residual_spec. pose proof (inserted p w) as E.
    apply Bool.eq_true_iff_eq. split; apply holds_mono; intros x; now rewrite E.
  Qed.

  Variable f : formula A.
  Definition observe (p : Facts A) := holds p f.
  Definition state p := minimize (residual p f).
  Definition update s a := minimize (residual (facts [a]) s).
  Theorem update_correct : fgh insert (fun _ => True) state same update.
  Proof.
    intros a p s _ H q. unfold update. rewrite minimize_correct, residual_spec, <- H.
    unfold state. rewrite !minimize_correct, !residual_spec. unfold insert.
    assert (E : equiv (union (union p (facts [a])) q) (union p (union (facts [a]) q))).
    { intro x. unfold union. now rewrite orb_assoc. }
    apply Bool.eq_true_iff_eq. split; apply holds_mono; intros x; now rewrite E.
  Qed.

  (* Exact kernel, not merely a sufficient representation. The returned
     word needs no freshness assumption and is a residual proof of one side. *)
  Theorem future_test p q : match distinguish (state p) (state q) with
    | Some w => (In w (state p) \/ In w (state q)) /\
        observe (fold_left insert w p) <> observe (fold_left insert w q)
    | None => behavioral insert observe eq p q
    end.
  Proof.
    pose proof (distinguish_spec (state p) (state q)) as H.
    destruct (distinguish (state p) (state q)) as [w|].
    - destruct H as [I N]. split; [exact I|]. unfold observe. rewrite !after_word.
      unfold state in N. now rewrite !minimize_correct in N.
    - intro w. unfold observe. rewrite !after_word. specialize (H (facts w)).
      unfold state in H. now rewrite !minimize_correct in H.
  Qed.

  Theorem state_exact p q : same (state p) (state q) <-> behavioral insert observe eq p q.
  Proof.
    pose proof (future_test p q) as H. pose proof (distinguish_spec (state p) (state q)) as D.
    destruct (distinguish (state p) (state q)) as [w|]; [|tauto].
    split; intro E; [exact (False_rect _ (proj2 D (E (facts w))))|exact (False_rect _ (proj2 H (E w)))].
  Qed.

  (* Any representation that can update itself and answer the query
     must distinguish every pair separated by our finite test. *)
  Theorem necessary {V : Type} (G : Facts A -> V) (rel : V -> V -> Prop)
      (C : compatible insert (fun _ => True) G rel)
      (D : determines (fun _ => True) G rel observe eq) p q :
      rel (G p) (G q) -> same (state p) (state q).
  Proof.
    intro E. apply state_exact.
    exact (compatible_refines_behavior insert (fun _ => True) (fun _ _ H => H)
      G rel observe eq C D p q I I E).
  Qed.

  Lemma state_ext p q : equiv p q -> same (state p) (state q).
  Proof.
    intros E r. unfold state. rewrite !minimize_correct, !residual_spec.
    apply Bool.eq_true_iff_eq. split; apply holds_mono; intros x; unfold union; now rewrite E.
  Qed.

  Lemma batch_state xs p : batch xs p -> equiv (facts xs) p.
  Proof. intros [_ B] x. apply Bool.eq_true_iff_eq. now rewrite member, B. Qed.

  Definition stored : Layout A (formula A).
  Proof.
    refine {| represents := fun p s => same (state p) s;
              load := fun xs => task (fun _ => state (facts xs));
              maintain := fun s xs => task (fun _ => fold_left update xs s) |}.
    - intros xs p B. apply state_ext. intro x. symmetry. exact (batch_state xs p B x).
    - intros s xs p d H B _ r. cbn [ForkJoin.result].
      transitivity (holds r (state (fold_left insert xs p))).
      + apply state_ext. intro x. rewrite inserted. unfold union. now rewrite (batch_state xs d B).
      + exact (fgh_run insert (fun _ => True) (fun _ _ K => K)
          state same update update_correct xs p s I H r).
  Defined.

  Definition answer : Reader stored (fun p (_ : unit) b => b = observe p).
  Proof.
    refine {| readIndex := fun s _ => holds empty s |}.
    intros p s H _. change (same (state p) s) in H. rewrite <- H.
    unfold state, observe. rewrite minimize_correct, residual_spec.
    apply Bool.eq_true_iff_eq. split; apply holds_mono; intros x; unfold union, empty; now rewrite orb_false_r.
  Defined.
End FiniteTests.

(* Compile a finite ground recursive program to positive Boolean formulas.
   Seed formulas separate input facts A from the recursive carrier B.
   Only B needs to be enumerated. The fuel bound is shared by all inputs. *)
Section Recursion.
  Context {A B : Type} (seed : B -> formula A) (rules : B -> formula B).
  Definition derive (s : Facts B) : Facts B := fun b => holds s (rules b).
  Definition initial (p : Facts A) : Facts B := fun b => holds p (seed b).
  Definition conjunction (s : B -> formula A) (c : list B) :=
    fold_right (fun b g => product (s b) g) [[]] c.
  Fixpoint symbolic (n : nat) : B -> formula A :=
    match n with
    | 0 => fun _ => []
    | S k => let s := symbolic k in
      fun b => s b ++ seed b ++ flat_map (conjunction s) (rules b)
    end.

  Lemma conjunction_spec p s c :
      holds p (conjunction s c) = forallb (fun b => holds p (s b)) c.
  Proof.
    induction c as [|b c IH]; [reflexivity|].
    change (holds p (product (s b) (conjunction s c)) =
            (holds p (s b) && forallb (fun x => holds p (s x)) c)).
    now rewrite holds_product, IH.
  Qed.

  Lemma symbolic_spec n p b : holds p (symbolic n b) = reference (initial p) derive n b.
  Proof.
    revert b. induction n as [|n IH]; intro b; [reflexivity|].
    cbn [symbolic reference]. unfold G, union, derive, initial. rewrite !holds_app, IH.
    f_equal. f_equal. induction (rules b) as [|c cs K]; [reflexivity|].
    cbn [flat_map]. rewrite holds_app, K, conjunction_spec.
    change ((forallb (fun x => holds p (symbolic n x)) c || holds (reference (initial p) derive n) cs) =
      (forallb (reference (initial p) derive n) c || holds (reference (initial p) derive n) cs)).
    f_equal. induction c as [|x c L]; [reflexivity|].
    cbn [forallb]. now rewrite IH, L.
  Qed.

  Theorem symbolic_least domain (complete : forall b : B, In b domain) p :
      least (initial p) derive (fun b => holds p (symbolic (S (length domain)) b)).
  Proof.
    assert (M : monotone derive) by (intros s t E b; apply holds_mono, E).
    destruct (close_least domain complete derive M (initial p)) as [[S0 F] L].
    split.
    - split.
      + intros b H. rewrite symbolic_spec. exact (S0 b H).
      + intros b H. rewrite symbolic_spec. apply F. eapply M; [|exact H].
        intros x X. rewrite symbolic_spec in X. exact X.
    - intros q H b X. rewrite symbolic_spec in X. exact (L q H b X).
  Qed.

  Theorem recursive_test (dec : forall x y : A, {x = y} + {x <> y}) domain b p q :
    let f := symbolic (S (length (domain : list B))) b in
    let query := fun db => close domain derive (initial db) b in
    match distinguish dec (state dec f p) (state dec f q) with
    | Some w => query (fold_left (insert dec) w p) <> query (fold_left (insert dec) w q)
    | None => behavioral (insert dec) query eq p q
    end.
  Proof.
    intros f query. pose proof (future_test dec f p q) as H.
    destruct (distinguish dec (state dec f p) (state dec f q)).
    - destruct H as [_ N]. unfold observe, f in N. now rewrite !symbolic_spec in N.
    - intro w. specialize (H w). unfold observe, f in H. now rewrite !symbolic_spec in H.
  Qed.
End Recursion.

(* A two-edge path: the empty database and a single left edge both
   answer false, but the right edge separates them. After a proof is
   complete even unrelated surviving alternatives can be discarded. *)
Definition path : formula nat := [[0;1]; [2;3]].
Example hidden_join :
  observe path empty = observe path (facts Nat.eq_dec [0]) /\
  distinguish Nat.eq_dec (state Nat.eq_dec path empty)
    (state Nat.eq_dec path (facts Nat.eq_dec [0])) = Some [1] /\
  state Nat.eq_dec path (facts Nat.eq_dec [0;1;2]) = [[]] /\
  minimize Nat.eq_dec [[0;1];[1;0];[0];[2;2]] = [[0];[2;2]].
Proof. repeat split; reflexivity. Qed.

Print Assumptions residual_spec.
Print Assumptions residual_product.
Print Assumptions distinguish_spec.
Print Assumptions minimize_correct.
Print Assumptions minimize_antichain.
Print Assumptions update_correct.
Print Assumptions future_test.
Print Assumptions state_exact.
Print Assumptions necessary.
Print Assumptions stored.
Print Assumptions answer.
Print Assumptions symbolic_spec.
Print Assumptions symbolic_least.
Print Assumptions recursive_test.
Print Assumptions hidden_join.
