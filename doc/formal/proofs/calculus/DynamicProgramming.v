(* Synchronous bottom-up relaxation. Each row contains its finite proof.
   Rule evaluation uses the cached artifact, not replay of its subtree.
   Only the final root candidates cross the independent replay boundary. *)
From Stdlib Require Import List PeanoNat Lia.
From Routes Require Import Schedule.
From Routes Require Policy.
From Calculus Require Import Deduction PlanSearch FiniteMemo.
Import ListNotations.
Unset Implicit Arguments.

Section Solver.
  Context {G R A K : Type} (s : signature G R A K) (T : theory G R A).
  Local Notation Row := (derivation R * A)%type.
  Local Notation Table := (G -> list Row).
  Local Notation D := (improves (better s)).
  Definition present (m : Table) g a := exists d, In (d,a) (m g).
  Definition verified (m : Table) := forall g d a, In (d,a) (m g) -> replay T d g = Some a.

  (* The empty product is a singleton. A missing child blocks only the
     current rule. Distinct positions with the same goal choose independently. *)
  Fixpoint products (m : Table) (gs : list G) : list (list Row) :=
    match gs with
    | [] => [[]]
    | g :: rest => let tail := products m rest in
        flat_map (fun p => map (cons p) tail) (m g)
    end.

  Lemma product_rows m gs ps : In ps (products m gs) ->
      Forall2 (present m) gs (map snd ps).
  Proof.
    revert ps. induction gs as [|g gs IH]; intros ps H.
    - destruct H as [<-|H]; [constructor|contradiction].
    - cbn [products] in H. apply in_flat_map in H as [[d a] [I M]].
      apply in_map_iff in M as [xs [<- L]]. constructor; [now exists d|now apply IH].
  Qed.

  Lemma product_replay m (V : verified m) gs ps : In ps (products m gs) ->
      children (replay T) (map fst ps) gs = Some (map snd ps).
  Proof.
    revert ps. induction gs as [|g gs IH]; intros ps H.
    - destruct H as [<-|H]; [reflexivity|contradiction].
    - cbn [products] in H. apply in_flat_map in H as [[d a] [I M]].
      apply in_map_iff in M as [xs [<- L]]. cbn. now rewrite (V g d a I), (IH xs L).
  Qed.

  Lemma product_complete m gs xs : Forall2 (present m) gs xs ->
      exists ps, In ps (products m gs) /\ map snd ps = xs.
  Proof.
    intro H. induction H as [|g a gs xs [d I] _ [ps [P E]]].
    - exists []. split; [now left|reflexivity].
    - exists ((d,a)::ps). split; [|cbn; now rewrite E].
      apply in_flat_map. exists (d,a). split; [exact I|now apply in_map].
  Qed.

  Definition jobs (m : Table) g r :=
    match premises T g r with Some gs => products m gs | None => [] end.
  Definition expand (m : Table) g : list Row := flat_map (fun r => flat_map (fun ps =>
    match conclude T g r (map snd ps) with
    | Some a => [(node r (map fst ps),a)]
    | None => []
    end) (jobs m g r)) (rules s g).

  Lemma expansion m g d a : In (d,a) (expand m g) ->
      step T (present m) g a /\ (verified m -> replay T d g = Some a).
  Proof.
    unfold expand. rewrite in_flat_map. intros [r [_ H]].
    apply in_flat_map in H as [ps [J E]]. unfold jobs in J.
    destruct (premises T g r) as [gs|] eqn:P; [|contradiction].
    destruct (conclude T g r (map snd ps)) as [b|] eqn:C; [|contradiction].
    destruct E as [E|E]; [|contradiction]. injection E as <- <-. split.
    - exists r,gs,(map snd ps). split; [exact P|]. split; [now apply product_rows|exact C].
    - intro V. cbn [replay]. now rewrite P, (product_replay m V gs ps J).
  Qed.

  Lemma generate (H : laws s T) m : subset (step T (present m)) (present (expand m)).
  Proof.
    intros g a [r [gs [xs [P [F C]]]]]. destruct (product_complete m gs xs F) as [ps [I <-]].
    exists (node r (map fst ps)). unfold expand. apply in_flat_map. exists r.
    split; [exact (all_rules H g r gs P)|]. apply in_flat_map. exists ps.
    split; [unfold jobs; now rewrite P|rewrite C; now left].
  Qed.

  Definition bucket g (xs : list Row) k :=
    filter (fun p => if key_eq s (key s g (snd p)) k then true else false) xs.
  Definition cheaper (x y : Row) := rank s (snd x) <=? rank s (snd y).
  Definition keep g xs k :=
    match Policy.best cheaper (bucket g xs k) with None => [] | Some p => [p] end.
  Definition prune g xs := flat_map (keep g xs) (keys s).

  Lemma kept g xs p : In p (prune g xs) -> In p xs.
  Proof.
    unfold prune. rewrite in_flat_map. intros [k [_ F]]. unfold keep in F.
    destruct (Policy.best cheaper (bucket g xs k)) as [q|] eqn:E; [|contradiction].
    destruct F as [<-|F]; [|contradiction]. apply Policy.best_member in E.
    apply filter_In in E. exact (proj1 E).
  Qed.

  Lemma representative (H : laws s T) g xs d a : In (d,a) xs ->
      exists p b, In (p,b) (prune g xs) /\ D g b a.
  Proof.
    intro I. set (k := key s g a).
    assert (F : In (d,a) (bucket g xs k)).
    { apply filter_In. split; [exact I|]. cbn. unfold k. destruct (key_eq s _ _); congruence. }
    destruct (Policy.best cheaper (bucket g xs k)) as [[p b]|] eqn:E.
    - exists p,b. split.
      + apply in_flat_map. exists k. split; [apply (all_keys H)|]. unfold keep. rewrite E. now left.
      + apply order. split.
        * apply Policy.best_member in E. apply filter_In in E as [_ B]. cbn in B.
          destruct (key_eq s (key s g b) k); [assumption|discriminate].
        * apply Nat.leb_le. change (cheaper (p,b) (d,a) = true).
          eapply Policy.best_minimum; [| |exact E|exact F]; unfold cheaper;
            intros; rewrite !Nat.leb_le in *; lia.
    - apply Policy.best_none in E. rewrite E in F. contradiction.
  Qed.

  (* Build a layer once for all goals. No recursive call is hidden under
     the lookup lambda. Duplicate catalog entries can only enlarge bounds. *)
  Fixpoint lookup (rows : list (G * list Row)) g :=
    match rows with
    | [] => []
    | (h,xs)::rest => if goal_eq s g h then xs else lookup rest g
    end.
  Definition materialize (f : Table) := lookup (map (fun g => (g,f g)) (goals s)).
  Lemma stored f g : In g (goals s) -> materialize f g = f g.
  Proof.
    unfold materialize. generalize (goals s). intro gs. induction gs as [|h gs IH];
      intro I; [contradiction|]. cbn. destruct (goal_eq s g h) as [->|N]; [reflexivity|].
    apply IH. destruct I; congruence || assumption.
  Qed.

  Fixpoint table n : Table :=
    match n with
    | 0 => fun _ => []
    | S i => let prev := table i in materialize (fun g => prune g (expand prev g))
    end.
  Definition memo n g := map fst (table n g).

  Context (H : laws s T).
  Lemma layer n g : table (S n) g = prune g (expand (table n) g).
  Proof. cbn [table]. now rewrite stored by apply (all_goals H). Qed.

  Theorem cached n : verified (table n).
  Proof.
    induction n as [|n IH]; intros g d a I; [contradiction|].
    rewrite layer in I. apply kept in I. exact (proj2 (expansion _ _ _ _ I) IH).
  Qed.
  Lemma replayed n g a : retained T (memo n) g a <-> present (table n) g a.
  Proof.
    split; intros [d E].
    - apply entry in E as [I F]. apply in_map_iff in I as [[p b] [L M]]. cbn in L. subst p.
      rewrite (cached n g d b M) in F. injection F as <-. now exists d.
    - exists d. apply entry. split; [|exact (cached n g d a E)].
      apply in_map_iff. now exists (d,a).
  Qed.

  (* One representative per key suffices at every depth, not only at
     convergence. The converse inclusion is coverage, not set equality. *)
  Theorem precise n : subset (present (table n)) (iterate T n).
  Proof.
    induction n as [|n IH]; intros g a [d I]; [contradiction|].
    rewrite layer in I. apply kept in I.
    exact (monotone T _ _ IH g a (proj1 (expansion _ _ _ _ I))).
  Qed.
  Theorem sufficient n : subset (iterate T n) (up D (present (table n))).
  Proof.
    induction n as [|n IH]; intros g a E; [contradiction|].
    pose proof (monotone T _ _ IH g a E) as L.
    destruct (simulate T _ (substitution H) _ g a L) as [b [B Q]].
    destruct (generate H _ g b B) as [d F].
    destruct (representative H g _ d b F) as [p [c [I V]]].
    exists c. split; [exists p; now rewrite layer|exact (compose s g c b a V Q)].
  Qed.

  Theorem saturated g : check T (memo (rounds s)) (rules s) (better s) g = true.
  Proof.
    apply (proj2 (check_exact T (memo (rounds s)) (rules s) (better s) (all_rules H) g)).
    intros a E.
    assert (J : subset (retained T (memo (rounds s))) (iterate T (rounds s))).
    { intros h b I. apply precise. now apply replayed. }
    destruct (depth_bound s T H g a (monotone T _ _ J g a E)) as [x [X U]].
    destruct (sufficient _ g x X) as [b [B V]]. exists b.
    split; [now apply replayed|exact (compose s g b x a V U)].
  Qed.

  Context (root : G) (eligible : A -> bool) (before : A -> A -> bool).
  Definition solve := winner T (memo (rounds s)) root eligible before.

  (* No saturation or cost assumptions are needed for semantic safety.
     The result is independently replayed even for an incomplete catalog. *)
  Theorem sound_solution valid (local : forall r, rule_sound T valid r) d a :
      solve = Some (d,a) -> replay T d root = Some a /\ valid root a /\ eligible a = true.
  Proof.
    intro W. destruct (witness T _ root eligible before d a W) as [[_ E] F].
    exact (conj E (conj (replay_sound T valid local d root a E) F)).
  Qed.

  Hypothesis allowed : forall a b, D root a b -> eligible b = true -> eligible a = true.
  Theorem infeasible : solve = None <-> forall a, collect T root a -> eligible a <> true.
  Proof.
    exact (no_plan T _ _ _ (all_rules H) (substitution H) (compose s) saturated root eligible before allowed).
  Qed.
  Hypothesis total : forall a b, before a b = true \/ before b a = true.
  Hypothesis chain : forall a b c, before a b = true -> before b c = true -> before a c = true.
  Hypothesis respects : forall a b, D root a b -> eligible b = true -> before a b = true.
  Theorem exact_solution d a : solve = Some (d,a) ->
      forall b, collect T root b -> eligible b = true -> before a b = true.
  Proof.
    exact (optimal T _ _ _ (all_rules H) (substitution H) (compose s) saturated root eligible before
      allowed total chain respects d a).
  Qed.
End Solver.

Print Assumptions expansion.
Print Assumptions generate.
Print Assumptions representative.
Print Assumptions cached.
Print Assumptions replayed.
Print Assumptions precise.
Print Assumptions sufficient.
Print Assumptions saturated.
Print Assumptions sound_solution.
Print Assumptions infeasible.
Print Assumptions exact_solution.
