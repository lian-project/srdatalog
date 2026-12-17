(* A search strategy can submit a finite table of trees, never guessed
   artifacts. Check saturation against the linked signature independently
   of how the table was discovered. This is a reference checker, not a
   requirement that an optimizer materialize the Cartesian products. *)
From Stdlib Require Import List Bool.
From Routes Require Import Schedule.
From Routes Require Policy.
From Calculus Require Import Deduction.
Import ListNotations.
Unset Implicit Arguments.

Section Tables.
  Context {G R A : Type} (T : theory G R A) (memo : G -> list (derivation R)).

  Definition entries g := flat_map (fun d =>
    match replay T d g with Some a => [(d,a)] | None => [] end) (memo g).
  Definition retained g a := exists d, In (d,a) (entries g).

  Lemma entry g d a : In (d,a) (entries g) <-> In d (memo g) /\ replay T d g = Some a.
  Proof.
    unfold entries. rewrite in_flat_map. split.
    - intros [p [H E]]. destruct (replay T p g) as [x|] eqn:F; [|contradiction].
      destruct E as [E|E]; [|contradiction]. injection E as -> ->. auto.
    - intros [H E]. exists d. rewrite E. split; [exact H|now left].
  Qed.

  Theorem provenance : subset retained (collect T).
  Proof. intros g a [d E]. apply entry in E. exists d. apply E. Qed.

  (* Premises are ordered, including repeated uses of the same goal.
     A nullary rule has one tuple of arguments, not zero choices. *)
  Fixpoint tuples (gs : list G) : list (list A) :=
    match gs with
    | [] => [[]]
    | g :: rest => let tail := tuples rest in
        flat_map (fun row => map (cons (snd row)) tail) (entries g)
    end.

  Lemma tuples_exact gs args : In args (tuples gs) <-> Forall2 retained gs args.
  Proof.
    revert args. induction gs as [|g gs IH]; intro args.
    - cbn. split; [intros [<-|H]; [constructor|contradiction]|intro H; inversion H; auto].
    - cbn [tuples]. rewrite in_flat_map. split.
      + intros [[d a] [E F]]. apply in_map_iff in F as [xs [<- L]]. constructor.
        * now exists d.
        * now apply IH.
      + intro H. inversion H as [|h a hs xs [d E] L]; subst.
        exists (d,a). split; [exact E|]. apply in_map_iff. exists xs. split; [reflexivity|now apply IH].
  Qed.

  Context (rules : G -> list R) (dominates : G -> A -> A -> bool).
  Definition improves g a b := dominates g a b = true.
  Definition check_rule g r :=
    match premises T g r with
    | None => true
    | Some gs => forallb (fun args =>
        match conclude T g r args with
        | None => true
        | Some b => existsb (fun row => dominates g (snd row) b) (entries g)
        end) (tuples gs)
    end.
  Definition check g := forallb (check_rule g) (rules g).

  Hypothesis all_rules : forall g r gs, premises T g r = Some gs -> In r (rules g).

  Theorem check_exact g : check g = true <->
      forall b, step T retained g b -> up improves retained g b.
  Proof.
    unfold check. rewrite forallb_forall. split.
    - intros H b [r [gs [args [P [F C]]]]]. specialize (H r (all_rules g r gs P)).
      unfold check_rule in H. rewrite P, forallb_forall in H.
      specialize (H args (proj2 (tuples_exact gs args) F)). rewrite C in H.
      apply existsb_exists in H as [[d a] [E B]]. exists a. split; [now exists d|exact B].
    - intros H r _. unfold check_rule. destruct (premises T g r) as [gs|] eqn:P; [|reflexivity].
      apply forallb_forall. intros args F. destruct (conclude T g r args) as [b|] eqn:C; [|reflexivity].
      apply tuples_exact in F. destruct (H b) as [a [[d E] B]].
      + exists r,gs,args. auto.
      + apply existsb_exists. now exists (d,a).
  Qed.

  Hypothesis compatible_rules : compatible T improves.
  Hypothesis trans : transitive improves.
  Hypothesis saturated : forall g, check g = true.

  Theorem covers_all : subset (collect T) (up improves retained).
  Proof.
    apply (coverage T improves trans compatible_rules).
    intros g b H. exact (proj1 (check_exact g) (saturated g) b H).
  Qed.

  Theorem same_abstraction g a : up improves retained g a <-> up improves (collect T) g a.
  Proof.
    split; intro H.
    - exact (up_monotone improves _ _ provenance g a H).
    - apply (flatten improves trans). exact (up_monotone improves _ _ covers_all g a H).
  Qed.

  (* Manual constraints and cost comparisons apply only at the requested
     root. A new observation can invalidate an old pruning certificate. *)
  Context (root : G) (eligible : A -> bool) (before : A -> A -> bool).
  Definition candidates := filter (fun row => eligible (snd row)) (entries root).
  Definition compare_rows (p q : derivation R * A) := before (snd p) (snd q).
  Definition winner := Policy.best compare_rows candidates.

  Lemma candidate d a : In (d,a) candidates <->
      (In d (memo root) /\ replay T d root = Some a) /\ eligible a = true.
  Proof. unfold candidates. now rewrite filter_In, entry. Qed.

  Theorem witness d a : winner = Some (d,a) ->
      (In d (memo root) /\ replay T d root = Some a) /\ eligible a = true.
  Proof. intro W. apply candidate. exact (Policy.best_member _ _ _ W). Qed.

  Theorem sound valid (local : forall r, rule_sound T valid r) d a :
      winner = Some (d,a) -> valid root a.
  Proof. intro W. exact (replay_sound T valid local d root a (proj2 (proj1 (witness d a W)))). Qed.

  Hypothesis allows : forall a b, improves root a b -> eligible b = true -> eligible a = true.

  Theorem no_plan : winner = None <-> forall b, collect T root b -> eligible b <> true.
  Proof.
    unfold winner. rewrite Policy.best_none. split.
    - intros N b H E. destruct (covers_all root b H) as [a [[d I] B]].
      assert (F : In (d,a) candidates).
      { apply filter_In. split; [exact I|exact (allows a b B E)]. }
      rewrite N in F. contradiction.
    - intro H. destruct candidates as [|[d a] xs] eqn:L; [reflexivity|].
      exfalso. assert (F : In (d,a) candidates) by (rewrite L; now left).
      apply candidate in F as [[_ V] E]. apply (H a); [now exists d|exact E].
  Qed.

  Hypothesis total : forall a b, before a b = true \/ before b a = true.
  Hypothesis chain : forall a b c, before a b = true -> before b c = true -> before a c = true.
  Hypothesis cheaper : forall a b, improves root a b -> eligible b = true -> before a b = true.

  (* Quantification is over ALL finite derivations, not just the list
     searched by Policy.best. The order may include a deterministic tie key. *)
  Theorem optimal d a : winner = Some (d,a) ->
      forall b, collect T root b -> eligible b = true -> before a b = true.
  Proof.
    intros W b H E. destruct (covers_all root b H) as [x [[p I] D]].
    apply (chain a x b); [|exact (cheaper x b D E)].
    assert (F : In (p,x) candidates).
    { apply filter_In. split; [exact I|exact (allows x b D E)]. }
    exact (Policy.best_minimum compare_rows (fun u v => total (snd u) (snd v))
      (fun u v w => chain (snd u) (snd v) (snd w)) candidates (d,a) W (p,x) F).
  Qed.
End Tables.

Print Assumptions provenance.
Print Assumptions tuples_exact.
Print Assumptions check_exact.
Print Assumptions covers_all.
Print Assumptions same_abstraction.
Print Assumptions witness.
Print Assumptions sound.
Print Assumptions no_plan.
Print Assumptions optimal.
