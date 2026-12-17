(* The variable-order search shortlists distinct feasible lowerings.
   Its objective is prefix work, NOT the eventual target-specific score. *)
From Stdlib Require Import List PeanoNat Lia Bool Sorting.Sorted.
Import ListNotations.
Unset Implicit Arguments.

(* A continuation need not increase the number of bindings: a join can
   reduce it to zero. Only accumulated work must be nondecreasing. *)
Section Prefix.
  Context {Degree : Type} (expand : nat -> Degree -> nat).
  Fixpoint cost (bindings total : nat) (ds : list Degree) := match ds with
    | [] => total
    | d :: rest => let next := expand bindings d in cost next (total + next) rest end.
  Theorem lower_bound ds bindings total : total <= cost bindings total ds.
  Proof.
    revert bindings total. induction ds as [|d ds IH]; intros b t; cbn; [lia|].
    specialize (IH (expand b d) (t + expand b d)). lia.
  Qed.
End Prefix.

(* IDs stand for equal lowerings, prices for nonnegative numerical ranks.
   The tie policy retains earlier witnesses. A missing witness is not a row. *)
Definition row := (nat * nat)%type.
Definition price (x : row) := snd x.
Definition same (x y : row) := Nat.eqb (fst x) (fst y).
Definition before (x y : row) := price x <= price y.
Fixpoint insert (x : row) (ys : list row) := match ys with
  | [] => [x]
  | y :: rest => if price x <? price y then x :: ys else y :: insert x rest end.
Definition offer (k : nat) (ys : list row) (candidate : option row) := match candidate with
  | None => ys
  | Some x => if existsb (fun y => same x y && (price y <=? price x)) ys then ys
      else firstn k (insert x (filter (fun y => negb (same x y)) ys)) end.
Definition collect k ys stream := fold_left (offer k) stream ys.

Lemma insert_all (P : row -> Prop) x ys : P x -> Forall P ys -> Forall P (insert x ys).
Proof.
  intros X Y. induction Y as [|y ys H T IH]; cbn [insert].
  - constructor; [exact X|constructor].
  - destruct (price x <? price y).
    + constructor; [exact X|now constructor].
    + constructor; assumption.
Qed.
Lemma insert_sorted x ys : StronglySorted before ys -> StronglySorted before (insert x ys).
Proof.
  induction 1 as [|y ys S IH H]; cbn [insert]; [repeat constructor|].
  destruct (price x <? price y) eqn:E.
  - apply Nat.ltb_lt in E. constructor; [now constructor|]. constructor; [unfold before; lia|].
    eapply Forall_impl; [|exact H]. unfold before. intros; lia.
  - apply Nat.ltb_ge in E. constructor; [assumption|]. now apply insert_all.
Qed.
Lemma filter_sorted f ys : StronglySorted before ys -> StronglySorted before (filter f ys).
Proof.
  induction 1 as [|y ys S IH H]; cbn; [constructor|].
  destruct (f y); [|assumption]. constructor; [assumption|].
  rewrite Forall_forall in *. intros z Z. apply filter_In in Z. exact (H z (proj1 Z)).
Qed.
Lemma take_sorted k ys : StronglySorted before ys -> StronglySorted before (firstn k ys).
Proof.
  intro S. revert k. induction S as [|y ys S IH H]; intros [|k]; cbn [firstn]; try constructor; auto.
  rewrite Forall_forall in *. intros z Z. apply H. rewrite <- (firstn_skipn k ys). now apply in_or_app; left.
Qed.
Lemma offer_sorted k ys x : StronglySorted before ys -> StronglySorted before (offer k ys x).
Proof.
  intro H. destruct x; cbn [offer]; [|assumption]. destruct (existsb _ _); [assumption|].
  now apply take_sorted, insert_sorted, filter_sorted.
Qed.
Theorem sorted k stream ys : StronglySorted before ys -> StronglySorted before (collect k ys stream).
Proof.
  revert ys. induction stream; intros ys H; [exact H|]. now apply IHstream, offer_sorted.
Qed.

(* No speculative pruning in this definition. Compare the skipped branch
   to processing every completion, including repeats of an existing ID. *)
Lemma after_all x ys : Forall (fun y => before y x) ys -> insert x ys = ys ++ [x].
Proof.
  induction 1 as [|y ys H T IH]; cbn [insert app]; [reflexivity|]. unfold before in H.
  rewrite (proj2 (Nat.ltb_ge _ _) H), IH. reflexivity.
Qed.
Lemma no_replacement k ys x : length ys = k -> Forall (fun y => before y x) ys ->
    offer k ys (Some x) = ys.
Proof.
  intros <- H. unfold offer. destruct (existsb _ _) eqn:E; [reflexivity|].
  assert (F : filter (fun y => negb (same x y)) ys = ys).
  { induction H as [|y ys L T IH]; [reflexivity|]. cbn [existsb] in E. unfold before in L.
    rewrite (proj2 (Nat.leb_le _ _) L), Bool.andb_true_r in E.
    apply Bool.orb_false_iff in E as [N R]. cbn [filter]. now rewrite N, (IH R). }
  rewrite F, (after_all _ _ H), firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity.
Qed.
Lemma worst prefix last : StronglySorted before (prefix ++ [last]) ->
    Forall (fun y => before y last) (prefix ++ [last]).
Proof.
  induction prefix as [|y ys IH]; cbn.
  - intro. constructor; [unfold before; lia|constructor].
  - intro H. inversion H as [|? ? S F]; subst. constructor; [|now apply IH].
    rewrite Forall_forall in F. apply F, in_or_app. right. now left.
Qed.
Theorem skip_branch k prefix last bound stream :
    let ys := prefix ++ [last] in
    StronglySorted before ys -> length ys = k -> price last <= bound ->
    (forall x, In (Some x) stream -> bound <= price x) -> collect k ys stream = ys.
Proof.
  intros ys S K B. induction stream as [|[x|] rest IH]; intro L; [reflexivity| |].
  - unfold collect. cbn [fold_left]. rewrite no_replacement; [apply IH; intros; apply L; now right|assumption|].
    specialize (L x (or_introl eq_refl)). eapply Forall_impl; [|exact (worst _ _ S)]. unfold before; intros; lia.
  - apply IH. intros; apply L; now right.
Qed.

(* Filtering after truncation loses feasible candidates. *)
Definition feasible (x : row) := negb (Nat.eqb (fst x) 0).
Example validate_first :
    filter feasible (collect 1 [] [Some (0,1); Some (1,2)]) = [] /\
    collect 1 [] [None; Some (1,2)] = [(1,2)].
Proof. split; reflexivity. Qed.
(* Adding a target charge can reverse a prefix-work ranking. *)
Example different_objective :
    collect 1 [] [Some (0,1); Some (1,2)] = [(0,1)] /\
    collect 1 [] [Some (0,1+2); Some (1,2+0)] = [(1,2)].
Proof. split; reflexivity. Qed.

Print Assumptions lower_bound.
Print Assumptions sorted.
Print Assumptions no_replacement.
Print Assumptions skip_branch.
Print Assumptions validate_first.
Print Assumptions different_objective.
