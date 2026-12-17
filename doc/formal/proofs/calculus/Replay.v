(* Full positive atoms, all selectable. A schedule suggests introducing
   reads; the checker inserts ready checks, skips consumed suggestions and
   rejects a missing introduction. Pending occurrences are in check priority
   order, NOT necessarily in normalized or source order. *)
From Stdlib Require Import List PeanoNat Bool Lia Sorting.Permutation.
From Calculus Require AtomOrder Lowering.
Import ListNotations.
Unset Implicit Arguments.
Module A := AtomOrder.

Fixpoint erase (i : nat) (p : list nat) := match p with
  | [] => [] | j :: js => if Nat.eq_dec i j then js else j :: erase i js end.
Lemma removed i p : In i p -> Permutation p (i :: erase i p).
Proof.
  induction p as [|j js IH]; cbn; [tauto|]. destruct (Nat.eq_dec i j) as [->|N]; [reflexivity|].
  intros [E|I]; [congruence|]. eapply Permutation_trans; [apply perm_skip, IH; exact I|apply perm_swap].
Qed.
Fixpoint pull (p hints : list nat) := match hints with
  | [] => None
  | i :: rest => if in_dec Nat.eq_dec i p then Some (i,rest) else pull p rest end.
Lemma pulled p hints i rest : pull p hints = Some (i,rest) -> In i p.
Proof.
  induction hints as [|j js IH]; cbn; [discriminate|].
  destruct (in_dec Nat.eq_dec j p); [intro E; now inversion E; subst|exact IH].
Qed.

Section Admission.
  Variables q required : A.query.
  Definition ready b i := forallb (A.contains b) (A.vars required i).
  Definition check b i := ready b i && forallb (A.contains b) (A.vars q i).
  Definition linked b i := existsb (A.contains b) (A.vars q i).
  Definition eligible b p i := ready b i && (linked b i ||
    negb (existsb (fun j => ready b j && linked b j) p)).

  Definition shares b i := exists x, In x (A.vars q i) /\ In x b.
  Definition allowed b p i := incl (A.vars required i) b /\
    (forall j, In j p -> incl (A.vars required j) b -> shares b j -> shares b i).
  Lemma member b x : A.contains b x = true <-> In x b.
  Proof. unfold A.contains. destruct (in_dec Nat.eq_dec x b); intuition discriminate. Qed.
  Lemma subset b vs : forallb (A.contains b) vs = true <-> incl vs b.
  Proof. rewrite forallb_forall. unfold incl. setoid_rewrite member. reflexivity. Qed.
  Lemma linked_spec b i : linked b i = true <-> shares b i.
  Proof. unfold linked, shares. rewrite existsb_exists. setoid_rewrite member. reflexivity. Qed.
  Lemma eligible_spec b p i : eligible b p i = true <-> allowed b p i.
  Proof.
    unfold eligible, allowed, ready. rewrite andb_true_iff, subset, orb_true_iff, linked_spec, negb_true_iff.
    set (any := existsb _ p).
    assert (E : any = true <-> exists j, In j p /\ incl (A.vars required j) b /\ shares b j).
    { unfold any. rewrite existsb_exists. setoid_rewrite andb_true_iff.
      setoid_rewrite subset. setoid_rewrite linked_spec. reflexivity. }
    split.
    - intros [R [H|H]]; split; auto. intros j J K L.
      assert (any = true) by (apply E; now exists j). congruence.
    - intros [R H]. split; [exact R|]. destruct any; [left|now right].
      destruct (proj1 E eq_refl) as [j [J [K L]]]. exact (H j J K L).
  Qed.
  Lemma forced b p i : find (check b) p = Some i ->
      In i p /\ incl (A.vars required i) b /\ incl (A.vars q i) b.
  Proof.
    intro F. apply find_some in F as [I C]. unfold check, ready in C.
    rewrite andb_true_iff, !subset in C. auto.
  Qed.
  Lemma introduces b p i : find (check b) p = None -> In i p -> allowed b p i ->
      exists x, In x (A.vars q i) /\ ~ In x b.
  Proof.
    intros F I [R _]. pose proof (find_none _ _ F i I) as N.
    unfold check, ready in N. rewrite (proj2 (subset _ _) R), andb_true_l in N.
    apply Bool.not_true_iff_false in N. rewrite forallb_forall in N.
    destruct (Exists_dec (fun x => ~ In x b) (A.vars q i)) as [H|H].
    - intro x. destruct (in_dec Nat.eq_dec x b); [right|left]; auto.
    - now apply Exists_exists in H.
    - exfalso. apply N. intros x X. apply member. destruct (in_dec Nat.eq_dec x b); auto.
      exfalso. apply H, Exists_exists. now exists x.
  Qed.

  (* Declarative legality does not mention the proposed introducing reads. *)
  Inductive legal : list nat -> list nat -> list nat -> Prop :=
    | done b : legal b [] []
    | drain b p i xs : find (check b) p = Some i -> legal b (erase i p) xs -> legal b p (i :: xs)
    | place b p i xs : find (check b) p = None -> In i p -> allowed b p i ->
        legal (A.vars q i ++ b) (erase i p) xs -> legal b p (i :: xs).

  (* A forced check consumes no hint. When choosing an introduction, ignore
     only already consumed occurrences. At completion no pending hints remain. *)
  Fixpoint follows b p hints xs : Prop := match xs with
    | [] => True
    | i :: rest => match find (check b) p with
      | Some _ => follows b (erase i p) hints rest
      | None => exists tail, pull p hints = Some (i,tail) /\
          follows (A.vars q i ++ b) (erase i p) tail rest end end.

  (* One unit per physical read, including forced checks. No search cutoff. *)
  Fixpoint replay fuel b p hints : option (list nat) := match fuel with
    | 0 => match p with [] => Some [] | _ => None end
    | S k => match find (check b) p with
      | Some i => option_map (cons i) (replay k b (erase i p) hints)
      | None => match pull p hints with
        | Some (i,rest) => if eligible b p i then
            option_map (cons i) (replay k (A.vars q i ++ b) (erase i p) rest) else None
        | None => None end end end.
  Definition admit priority hints := replay (length priority) [] priority hints.

  Lemma sound k b p hints xs : replay k b p hints = Some xs -> legal b p xs /\ follows b p hints xs.
  Proof.
    revert b p hints xs. induction k as [|k IH]; intros b p hints xs; cbn [replay].
    - destruct p; [intro E; inversion E; subst; split; constructor|discriminate].
    - destruct (find _ p) as [i|] eqn:F.
      + destruct (replay _ _ _ _) as [ys|] eqn:E; [|discriminate]. injection 1 as <-.
        destruct (IH _ _ _ _ E) as [L H]. split; [now apply drain|cbn [follows]; now rewrite F].
      + destruct (pull p hints) as [[i tail]|] eqn:P; [|discriminate].
        destruct (eligible b p i) eqn:C; [|discriminate].
        destruct (replay _ _ _ _) as [ys|] eqn:E; [|discriminate]. injection 1 as <-.
        destruct (IH _ _ _ _ E) as [L H]. split.
        * apply place; [exact F|exact (pulled _ _ _ _ P)|now apply eligible_spec|exact L].
        * cbn [follows]. rewrite F. now exists tail.
  Qed.
  Lemma complete b p xs : legal b p xs -> forall hints, follows b p hints xs ->
      replay (length p) b p hints = Some xs.
  Proof.
    induction 1 as [b|b p i xs F L IH|b p i xs F I C L IH]; intros hints H; [reflexivity| |];
      cbn [follows] in H; rewrite F in H.
    - rewrite (Permutation_length (removed i p (proj1 (forced _ _ _ F)))).
      cbn [length replay]. now rewrite F, IH.
    - destruct H as [tail [P H]]. rewrite (Permutation_length (removed i p I)).
      cbn [length replay]. now rewrite F, P, (proj2 (eligible_spec _ _ _) C), IH.
  Qed.
  Theorem exact_replay priority hints xs : admit priority hints = Some xs <->
      legal [] priority xs /\ follows [] priority hints xs.
  Proof. split; [apply sound|intros [L H]; now apply complete]. Qed.
  Lemma permutation b p xs : legal b p xs -> Permutation p xs.
  Proof.
    induction 1 as [b|b p i xs F L IH|b p i xs F I C L IH]; [reflexivity| |].
    - eapply Permutation_trans; [exact (removed i p (proj1 (forced _ _ _ F)))|now apply perm_skip].
    - eapply Permutation_trans; [exact (removed i p I)|now apply perm_skip].
  Qed.
  Local Notation initial := (seq 0 (length q)).
  Theorem answers priority hints xs db env : Permutation initial priority -> admit priority hints = Some xs ->
      (A.execute q db env (A.full (length q)) xs <-> Forall (A.holds q db env) initial).
  Proof.
    intros P E. apply exact_replay in E as [L _]. rewrite A.access.
    pose proof (Permutation_trans P (permutation _ _ _ L)) as T.
    split; [apply (Permutation_Forall (Permutation_sym T))|apply (Permutation_Forall T)].
  Qed.

  (* The converse: remove checks from any legal execution. Every remaining
     read witnesses a fresh variable of the query, so Lowering.reverse_coverage
     supplies an order. No hypothesis about estimates or search heuristics. *)
  Definition domain := nodup Nat.eq_dec (concat q).
  Definition covers b p := forall x, In x domain -> In x b \/ exists i, In i p /\ In x (A.vars q i).
  Lemma advance b p i next : covers b p -> In i p -> incl b next -> incl (A.vars q i) next ->
      covers next (erase i p).
  Proof.
    intros D I B V x X. destruct (D x X) as [H|[j [J H]]]; [left; auto|].
    apply (Permutation_in j (removed i p I)) in J as [<-|J]; [left; auto|right; now exists j].
  Qed.
  Lemma extract b p xs : legal b p xs -> incl p initial -> covers b p ->
      exists hints, follows b p hints xs /\ Lowering.introducing q domain b hints.
  Proof.
    induction 1 as [b|b p i xs F L IH|b p i xs F I C L IH]; intros W D.
    - exists []. split; [exact I|]. constructor. intros x X.
      destruct (D x X) as [H|[j [[] _]]]. exact H.
    - destruct (forced _ _ _ F) as [I [_ V]].
      assert (W' : incl (erase i p) initial).
      { intros j J. apply W, (Permutation_in j (Permutation_sym (removed i p I))). now right. }
      destruct (IH W' (advance _ _ _ _ D I (incl_refl _) V)) as [h [P T]].
      exists h. cbn [follows]. now rewrite F.
    - assert (W' : incl (erase i p) initial).
      { intros j J. apply W, (Permutation_in j (Permutation_sym (removed i p I))). now right. }
      assert (D' : covers (A.vars q i ++ b) (erase i p)).
      { apply (advance _ _ _ _ D I); [apply incl_appr|apply incl_appl]; apply incl_refl. }
      destruct (IH W' D') as [h [P T]].
      exists (i :: h). split.
      + cbn [follows pull]. rewrite F. exists h. destruct (in_dec Nat.eq_dec i p); tauto.
      + destruct (introduces _ _ _ F I C) as [x [X N]].
        assert (V : nth_error q i = Some (A.vars q i)).
        { apply nth_error_nth'. specialize (W i I). apply in_seq in W. lia. }
        eapply Lowering.fresh; [exact V|exact X| |exact N|exact T].
        unfold domain. rewrite nodup_In. apply in_concat. exists (A.vars q i).
        split; [now apply nth_error_In in V|exact X].
  Qed.
  Theorem coverage priority xs : Permutation initial priority ->
      (legal [] priority xs <-> exists variables hints, Permutation domain variables /\
        In hints (Lowering.lower q [] variables) /\ admit priority hints = Some xs).
  Proof.
    intro P. split.
    - intro L. assert (D : covers [] priority).
      { intros x X. unfold domain in X. rewrite nodup_In in X. apply in_concat in X as [vs [V X]].
        apply In_nth_error in V as [i V]. right. exists i. split.
        - apply (Permutation_in i P), in_seq.
          assert (i < length q) by (apply nth_error_Some; congruence). lia.
        - assert (Y : nth i q [] = vs) by (eapply nth_error_nth; exact V).
          unfold A.vars. now rewrite Y. }
      destruct (extract _ _ _ L (fun j => Permutation_in j (Permutation_sym P)) D) as [h [F T]].
      apply Lowering.reverse_coverage in T as [vs [Q H]]. exists vs,h. split; [exact Q|].
      split; [exact H|apply exact_replay; auto].
    - intros [vs [h [_ [_ E]]]]. now apply exact_replay in E as [L _].
  Qed.
End Admission.

Print Assumptions eligible_spec.
Print Assumptions forced.
Print Assumptions introduces.
Print Assumptions exact_replay.
Print Assumptions permutation.
Print Assumptions answers.
Print Assumptions coverage.
