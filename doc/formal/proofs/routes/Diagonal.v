(* The private binary relation is specified by the two positive rules.
   Paths have at least one edge; reflexivity is added only for SCCs. *)
From Stdlib Require Import PeanoNat Lia.

Section Diagonal.
  Context {V : Type}.
  Variable edge : V -> V -> Prop.
  Definition relation := V -> V -> Prop.
  Definition closed (p : relation) :=
    (forall x y, edge x y -> p x y) /\
    (forall x y z, p x y -> edge y z -> p x z).
  Definition least (p : relation) := closed p /\
    forall q, closed q -> forall x y, p x y -> q x y.

  Inductive path : relation :=
  | single x y : edge x y -> path x y
  | extend x y z : path x y -> edge y z -> path x z.

  Theorem path_least : least path.
  Proof.
    split; [split; [exact single|exact extend]|].
    intros q [Seed Step] x y P. induction P; eauto.
  Qed.

  Theorem least_iff_path p (L : least p) x y : p x y <-> path x y.
  Proof.
    split; [apply (proj2 L path (proj1 path_least))|
            apply (proj2 path_least p (proj1 L))].
  Qed.

  Lemma concatenate x y z : path x y -> path y z -> path x z.
  Proof.
    intros P Q. induction Q; eauto using extend.
  Qed.

  Definition reaches x y := x = y \/ path x y.
  Definition same_scc x y := reaches x y /\ reaches y x.
  Definition nontrivial x := exists y, x <> y /\ same_scc x y.

  Lemma reaches_trans x y z : reaches x y -> reaches y z -> reaches x z.
  Proof.
    intros [->|P] Q; [exact Q|]. destruct Q as [<-|Q]; right; eauto using concatenate.
  Qed.

  Hypothesis eq_dec : forall x y : V, {x = y} + {x <> y}.

  Theorem diagonal_iff x : path x x <-> nontrivial x \/ edge x x.
  Proof.
    split.
    - intro P. inversion P as [a b E|a b c Q E]; subst; [auto|].
      destruct (eq_dec x b) as [->|N]; [auto|].
      left. exists b. unfold same_scc, reaches. auto using single.
    - intros [[y [N [[H|P] [K|Q]]]]|E]; subst; try contradiction;
        eauto using concatenate, single.
  Qed.

  (* A partition is represented by a total label function. Only roots
     of inhabited blocks matter. Cross edges strictly increase rank. *)
  Context {Block : Type}.
  Variables (block : V -> Block) (root : Block -> V) (rank : Block -> nat).
  Record certificate : Prop := {
    rooted : forall x, same_scc x (root (block x));
    ordered : forall x y, edge x y ->
      block x = block y \/ rank (block x) < rank (block y)
  }.
  Variable cert : certificate.

  Lemma path_order x y : path x y ->
      block x = block y \/ rank (block x) < rank (block y).
  Proof.
    intro P. induction P as [x y E|x y z P IH E].
    - exact (ordered cert x y E).
    - destruct (ordered cert y z E) as [<-|R]; [exact IH|].
      destruct IH as [->|L]; right; lia.
  Qed.

  Theorem block_iff x y : block x = block y <-> same_scc x y.
  Proof.
    split.
    - intro H. destruct (rooted cert x) as [A B], (rooted cert y) as [C D].
      rewrite H in A, B. split; eauto using reaches_trans.
    - intros [[->|P] Q]; [reflexivity|]. destruct Q as [->|Q]; [reflexivity|].
      destruct (path_order x y P), (path_order y x Q); congruence || lia.
  Qed.

  Definition member x := (exists y, x <> y /\ block x = block y) \/ edge x x.
  Definition published (x y : V) := x = y /\ member x.

  Lemma member_iff x : member x <-> path x x.
  Proof.
    rewrite diagonal_iff. unfold member, nontrivial. split;
      intros [[y [N H]]|E]; [left|auto|left|auto]; exists y; split; auto;
      apply block_iff; assumption.
  Qed.

  (* The only observation of the private relation is its unary diagonal.
     A downstream context may use that unary set in any extensional way. *)
  Definition diagonal (p : relation) x := p x x.
  Theorem diagonal_preserved p (L : least p) x :
      diagonal p x <-> diagonal published x.
  Proof.
    unfold diagonal, published. rewrite (least_iff_path p L), member_iff. tauto.
  Qed.

  Theorem consumer_preserved {A : Type} (observe : (V -> Prop) -> A -> Prop)
      (respect : forall s t, (forall x, s x <-> t x) ->
        forall a, observe s a <-> observe t a) p (L : least p) a :
      observe (diagonal p) a <-> observe (diagonal published) a.
  Proof. apply respect, diagonal_preserved, L. Qed.
End Diagonal.

Print Assumptions path_least.
Print Assumptions least_iff_path.
Print Assumptions diagonal_iff.
Print Assumptions block_iff.
Print Assumptions member_iff.
Print Assumptions diagonal_preserved.
Print Assumptions consumer_preserved.

(* One device phase. F and B name the vertices attaining the two
   extremal labels, not just upper bounds. All reads use the old graph. *)
Section Phase.
  Context {V : Type}.
  Variables (e : V -> V -> Prop) (label : V -> nat) (F B : V -> V).
  Hypothesis unique : forall x y, label x = label y -> x = y.
  Hypotheses (F_in : forall x, reaches e (F x) x)
             (B_in : forall x, reaches e x (B x))
             (F_max : forall p x, reaches e p x -> label p <= label (F x))
             (B_max : forall x p, reaches e x p -> label p <= label (B x)).

  Definition marked x := exists u v,
    e u v /\ F u = B v /\ (x = u \/ x = v).
  Definition retained u v :=
    e u v /\ F u <> B v /\ F u = F v /\ B u = B v.

  Lemma close_edge u v : e u v -> reaches e v u -> path e u u /\ path e v v.
  Proof.
    intros E [->|P].
    - split; apply single; assumption.
    - split; eauto using concatenate, extend, single.
  Qed.

  Theorem marking_sound x : marked x -> path e x x.
  Proof.
    intros [u [v [E [H D]]]]. pose proof (F_in u) as A. rewrite H in A.
    destruct (close_edge u v E (reaches_trans e _ _ _ (B_in v) A)).
    destruct D; subst; assumption.
  Qed.

  Lemma labels_constant u v : same_scc e u v -> F u = F v /\ B u = B v.
  Proof.
    intros [P Q]. split; apply unique, Nat.le_antisymm.
    - apply F_max. exact (reaches_trans e _ _ _ (F_in u) P).
    - apply F_max. exact (reaches_trans e _ _ _ (F_in v) Q).
    - apply B_max. exact (reaches_trans e _ _ _ Q (B_in u)).
    - apply B_max. exact (reaches_trans e _ _ _ P (B_in v)).
  Qed.

  Lemma undecided x : path e x x -> ~ marked x -> F x <> B x.
  Proof.
    intros P N H. apply N. inversion P as [a b E|a b c Q E]; subst.
    - exists x, x. auto.
    - destruct (labels_constant x b) as [A _].
      + split; right; auto using single.
      + exists b, x. rewrite <- A. auto.
  Qed.

  Lemma retain_edge x u v : F x <> B x ->
      reaches e x u -> e u v -> reaches e v x -> retained u v.
  Proof.
    intros N P E Q. assert (R : reaches e u v) by (right; now apply single).
    destruct (labels_constant x u (conj P (reaches_trans e _ _ _ R Q))) as [A C].
    destruct (labels_constant x v (conj (reaches_trans e _ _ _ P R) Q)) as [D G].
    unfold retained. repeat split; congruence.
  Qed.

  Lemma retain_path x u v : F x <> B x ->
      path e u v -> reaches e x u -> reaches e v x -> path retained u v.
  Proof.
    intros N P. induction P as [u v E|u w v P IH E]; intros A C.
    - apply single. exact (retain_edge x u v N A E C).
    - apply extend with w.
      + apply IH; [exact A|]. eapply reaches_trans; [right; apply single, E|exact C].
      + apply (retain_edge x w v N); eauto using reaches_trans.
        eapply reaches_trans; [exact A|right; exact P].
  Qed.

  Theorem unmarked_retained x : path e x x -> ~ marked x -> path retained x x.
  Proof.
    intros P N. apply (retain_path x x x (undecided x P N) P); now left.
  Qed.

  Definition active (g : V -> V -> Prop) x := exists y, g x y \/ g y x.

  Lemma active_ends u v : path e u v -> active e u /\ active e v.
  Proof.
    intro P. induction P as [u v E|u w v P [A C]].
    - split; [exists v|exists u]; auto.
    - split; [exact A|exists w; auto].
  Qed.

  Theorem phase_progress m (maximal : forall v, active e v -> label v <= label m) :
      ~ active retained m.
  Proof.
    assert (A : F m = m).
    { apply unique, Nat.le_antisymm.
      - destruct (F_in m) as [H|P]; [rewrite H; lia|].
        apply maximal. exact (proj1 (active_ends _ _ P)).
      - apply F_max. now left. }
    assert (C : B m = m).
    { apply unique, Nat.le_antisymm.
      - destruct (B_in m) as [H|P]; [rewrite <- H; lia|].
        apply maximal. exact (proj2 (active_ends _ _ P)).
      - apply B_max. now left. }
    intros [v [[_ [N [D G]]]|[_ [N [D G]]]]]; congruence.
  Qed.
End Phase.

Print Assumptions marking_sound.
Print Assumptions labels_constant.
Print Assumptions unmarked_retained.
Print Assumptions phase_progress.
