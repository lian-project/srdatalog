From Stdlib Require Import List Bool.
From Routes Require Diagonal.
From Calculus Require Import FiniteClosure Propagation.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Fix all lower strata and parameters before comparing states. Their values
   may occur in either seed and in either rule body. Only the changing facts
   are ordered; in particular no monotonicity in frozen inputs is required.
   The eliminated component has no self-dependency. *)
Section Elimination.
  Context {X Y : Type}.
  Variables (sx : Facts X) (sy : Facts Y).
  Variables (A : Facts X -> Facts Y) (B : Facts X -> Facts Y -> Facts X).
  Hypothesis MA : forall p q, sub p q -> sub (A p) (A q).
  Hypothesis MB : forall p q u v, sub p q -> sub u v -> sub (B p u) (B q v).

  Definition reconstruct x := union sy (A x).
  Definition reduced x := B x (reconstruct x).
  Definition simultaneous_closed x y :=
    sub sx x /\ sub (B x y) x /\ sub (reconstruct x) y.
  Definition simultaneous_least x y := simultaneous_closed x y /\
    forall p q, simultaneous_closed p q -> sub x p /\ sub y q.

  Lemma reconstruct_monotone p q : sub p q -> sub (reconstruct p) (reconstruct q).
  Proof.
    intros U b H. unfold reconstruct, union in *. rewrite orb_true_iff in *.
    destruct H as [H|H]; [now left|right; exact (MA p q U b H)].
  Qed.

  Lemma reduced_monotone : monotone reduced.
  Proof. intros p q U. apply MB; [exact U|now apply reconstruct_monotone]. Qed.

  Lemma project_closed x y : simultaneous_closed x y -> closed sx reduced x.
  Proof.
    intros [S [C R]]. split; [exact S|]. intros b H. apply C.
    exact (MB x x _ y (fun _ h => h) R b H).
  Qed.

  Lemma reconstruct_closed x : closed sx reduced x -> simultaneous_closed x (reconstruct x).
  Proof. intros [S C]. split; [exact S|]. split; [exact C|intros b H; exact H]. Qed.

  (* At arbitrary closed pairs y may be too large. At the least pair it
     agrees pointwise with reconstruction, even when Y is infinite. *)
  Theorem elimination_iff x y : simultaneous_least x y <->
      least sx reduced x /\ equiv y (reconstruct x).
  Proof.
    split.
    - intros [C L]. pose proof (project_closed x y C) as P. split.
      + split; [exact P|]. intros q Q. exact (proj1 (L _ _ (reconstruct_closed q Q))).
      + intro b. apply Bool.eq_true_iff_eq. split.
        * exact (proj2 (L _ _ (reconstruct_closed x P)) b).
        * exact (proj2 (proj2 C) b).
    - intros [[[S C] L] E]. split.
      + split; [exact S|]. split.
        * intros b H. apply C. apply (MB x x y (reconstruct x) (fun _ h => h));
            [intros a; rewrite E; auto|exact H].
        * intros b H. now rewrite E.
      + intros p q Q. pose proof (L p (project_closed p q Q)) as U.
        split; [exact U|]. intros b H. rewrite E in H.
        exact (proj2 (proj2 Q) b (reconstruct_monotone x p U b H)).
  Qed.

  (* Only the retained iteration needs a finite envelope. *)
  Theorem finite_reconstruction (domain : list X)
      (envelope : forall n, inside domain (reference sx reduced n)) :
      let x := close domain reduced sx in simultaneous_least x (reconstruct x).
  Proof.
    cbn zeta. apply elimination_iff. split; [|intro; reflexivity].
    exact (finite_least domain reduced reduced_monotone sx envelope).
  Qed.

  Definition simultaneous_round (s : Facts X * Facts Y) :=
    let (x, y) := s in (union x (union sx (B x y)), union y (reconstruct x)).
End Elimination.

(* A frozen binary relation is oriented from a known fact to its new point.
   Apply the destination mask separately: the unmasked image is observable. *)
Section Images.
  Context {V : Type} (domain : list V).
  Hypothesis complete : forall b, In b domain.
  Variable edge : V -> V -> bool.
  Definition image (p : Facts V) : Facts V := fun b =>
    existsb (fun a => p a && edge a b) domain.
  Definition gate (allow p : Facts V) : Facts V := fun b => allow b && p b.

  Lemma image_iff p b : image p b = true <-> exists a, p a = true /\ edge a b = true.
  Proof.
    unfold image. rewrite existsb_exists. split.
    - intros [a [_ H]]. exists a. now apply andb_true_iff.
    - intros [a H]. exists a. split; [apply complete|now apply andb_true_iff].
  Qed.

  Lemma image_monotone : monotone image.
  Proof.
    intros p q U b H. apply image_iff in H as [a [P E]]. apply image_iff.
    exists a. auto.
  Qed.

  Variable allow : Facts V.
  Lemma gate_monotone : monotone (gate allow).
  Proof.
    intros p q U b H. unfold gate in *. apply andb_true_iff in H as [G P].
    now rewrite G, (U b P).
  Qed.

  Local Notation F := (step domain edge allow).
  Lemma step_union p q : equiv (F (union p q)) (union (F p) (F q)).
  Proof.
    intro b. apply Bool.eq_true_iff_eq. unfold union. rewrite orb_true_iff.
    rewrite !(step_iff domain complete). split.
    - intros [a [H E]]. apply orb_true_iff in H as [H|H]; [left|right]; now exists a.
    - intros [[a [H E]]|[a [H E]]]; exists a; rewrite orb_true_iff; auto.
  Qed.

  (* Pull a frozen contribution through the guarded image. This is not a
     general law of monotone functions: it uses distribution over union. *)
  Lemma frontier_seed writes p :
      least empty (fun q => F (union writes q)) p <-> least (F writes) F p.
  Proof.
    assert (C : forall q, closed empty (fun r => F (union writes r)) q <->
                          closed (F writes) F q).
    { intro q. split.
      - intros [_ U]. split; intros b H; apply U; rewrite step_union;
          unfold union; now rewrite H, ?orb_true_r.
      - intros [S U]. split; [intros b H; discriminate|].
        intros b H. rewrite step_union in H. apply orb_true_iff in H as [H|H]; auto. }
    unfold least. now setoid_rewrite C.
  Qed.

  Theorem guarded_least_iff seed p : least seed F p <->
      forall b, p b = true <-> exists a, seed a = true /\ Diagonal.reaches (enabled edge allow) a b.
  Proof.
    pose proof (step_monotone domain complete edge allow) as M.
    destruct (close_least domain complete F M seed) as [C L].
    split.
    - intros [P U] b. rewrite <- (guarded_paths domain complete).
      split; [exact (U _ C b)|exact (L _ P b)].
    - intro H. assert (E : equiv p (close domain F seed)).
      { intro b. apply Bool.eq_true_iff_eq. rewrite H. symmetry. apply guarded_paths, complete. }
      split.
      + split; intros b P; rewrite E; [exact (proj1 C b P)|].
        apply (proj2 C). rewrite <- (respect F M E b). exact P.
      + intros q Q b P. rewrite E in P. exact (L q Q b P).
  Qed.
End Images.

(* CodeQL SSA, program.rs:175-177. Fix v. Enumerate the ranks of the
   frozen Fr and LvReadR inputs; Pred(s,bb) points backwards in the CFG. *)
Section Liveness.
  Context {V Rank : Type} (domain : list V) (ranks : list Rank).
  Hypothesis complete : forall b, In b domain.
  Variables (fr lvReadR : V -> Rank -> bool) (pred : V -> V -> bool).
  Definition read_seed : Facts V := fun b => existsb (fun r => fr b r && lvReadR b r) ranks.
  Definition no_first : Facts V := fun b => negb (existsb (fr b) ranks).
  Definition liveness_least := simultaneous_least read_seed empty
    (image domain pred) (fun _ => gate no_first).

  Theorem liveness_elimination entry exit : liveness_least entry exit <->
      least read_seed (step domain pred no_first) entry /\ equiv exit (image domain pred entry).
  Proof.
    apply elimination_iff.
    - exact (image_monotone domain complete pred).
    - intros p q u v _ U. exact (gate_monotone no_first u v U).
  Qed.

  Theorem liveness_solution :
      let entry := propagate domain pred no_first read_seed in
      liveness_least entry (image domain pred entry).
  Proof.
    cbn zeta. apply liveness_elimination. split; [|intro; reflexivity].
    apply close_least; [exact complete|now apply step_monotone].
  Qed.

  Theorem liveness_paths entry exit : liveness_least entry exit <->
      (forall b, entry b = true <-> exists a, read_seed a = true /\
        Diagonal.reaches (enabled pred no_first) a b) /\
      (forall b, exit b = true <-> exists s, entry s = true /\ pred s b = true).
  Proof.
    rewrite liveness_elimination, (guarded_least_iff domain complete).
    split; intros [P E]; split; [exact P| |exact P|]; intro b.
    - rewrite E. apply image_iff, complete.
    - apply Bool.eq_true_iff_eq. rewrite E. symmetry. apply image_iff, complete.
  Qed.

  (* Every read seed actually FAILS the destination guard. Filtering the
     initial frontier by no_first would discard every such fact. *)
  Theorem read_seed_survives entry exit b : liveness_least entry exit ->
      read_seed b = true -> no_first b = false /\ entry b = true.
  Proof.
    intros [[S _] _] H. split; [|exact (S b H)].
    unfold read_seed in H. apply existsb_exists in H as [r [I H]].
    apply andb_true_iff in H as [F _]. unfold no_first.
    apply negb_false_iff, existsb_exists. now exists r.
  Qed.
End Liveness.

(* CodeQL SSA, program.rs:190-193. Fix v. Writes is the projection of
   WriteKey(v,bb,_) and live is now frozen LiveEntry(bb,v). Keep only
   PhiKey in the closure, reconstruct DefBlock and then InDefDF. *)
Section PhiPlacement.
  Context {V : Type} (domain : list V).
  Hypothesis complete : forall b, In b domain.
  Variables (writes live : Facts V) (df : V -> V -> bool).
  Local Notation D := (image domain df).
  Local Notation F := (step domain df live).
  Definition phi_closed phi blocks frontier :=
    sub (gate live frontier) phi /\ sub (union writes phi) blocks /\ sub (D blocks) frontier.
  Definition phi_least phi blocks frontier := phi_closed phi blocks frontier /\
    forall p d i, phi_closed p d i -> sub phi p /\ sub blocks d /\ sub frontier i.

  Local Notation pair_closed := (simultaneous_closed empty writes (fun p => p) (fun _ => F)).
  Local Notation pair_least := (simultaneous_least empty writes (fun p => p) (fun _ => F)).

  Lemma phi_project p d i : phi_closed p d i -> pair_closed p d.
  Proof.
    intros [P [B I]]. split; [intros b H; discriminate|]. split; [|exact B].
    intros b H. exact (P b (gate_monotone live _ _ I b H)).
  Qed.

  Lemma phi_lift p d : pair_closed p d -> phi_closed p d (D d).
  Proof. intros [_ [P B]]. split; [exact P|]. split; [exact B|intros b H; exact H]. Qed.

  Lemma frontier_elimination phi blocks frontier : phi_least phi blocks frontier <->
      pair_least phi blocks /\ equiv frontier (D blocks).
  Proof.
    split.
    - intros [C L]. pose proof (phi_project _ _ _ C) as Q. split.
      + split; [exact Q|]. intros p d H. destruct (L _ _ _ (phi_lift p d H)) as [P [B _]]. auto.
      + intro b. apply Bool.eq_true_iff_eq. split.
        * exact (proj2 (proj2 (L _ _ _ (phi_lift _ _ Q))) b).
        * exact (proj2 (proj2 C) b).
    - intros [[[_ [P B]] L] E]. split.
      + split; [|split; [exact B|intros b H; now rewrite E]].
        intros b H. apply P. unfold gate in H. now rewrite E in H.
      + intros p d i C. destruct (L _ _ (phi_project _ _ _ C)) as [U Vd].
        split; [exact U|]. split; [exact Vd|]. intros b H. rewrite E in H.
        exact (proj2 (proj2 C) b (image_monotone domain complete df _ _ Vd b H)).
  Qed.

  Theorem phi_elimination phi blocks frontier : phi_least phi blocks frontier <->
      least (F writes) F phi /\ equiv blocks (union writes phi) /\ equiv frontier (D blocks).
  Proof.
    rewrite frontier_elimination, <- (frontier_seed domain complete df live).
    rewrite elimination_iff.
    - unfold reduced, reconstruct. tauto.
    - intros p q U. exact U.
    - intros p q u v _ U. exact (step_monotone domain complete df live u v U).
  Qed.

  Theorem phi_solution :
      let phi := propagate domain df live (F writes) in
      let blocks := union writes phi in phi_least phi blocks (D blocks).
  Proof.
    cbn zeta. apply phi_elimination. split; [|split; intro; reflexivity].
    apply close_least; [exact complete|now apply step_monotone].
  Qed.

  Theorem phi_paths phi blocks frontier : phi_least phi blocks frontier <->
      (forall b, phi b = true <-> exists a, F writes a = true /\
        Diagonal.reaches (enabled df live) a b) /\
      equiv blocks (union writes phi) /\
      (forall b, frontier b = true <-> exists d, blocks d = true /\ df d b = true).
  Proof.
    rewrite phi_elimination, (guarded_least_iff domain complete).
    split; intros [P [B E]]; split; [exact P| |exact P|]; split; [exact B| |exact B|]; intro b.
    - rewrite E. apply image_iff, complete.
    - apply Bool.eq_true_iff_eq. rewrite E. symmetry. apply image_iff, complete.
  Qed.

  (* Unlike liveness, the initial phi frontier already traverses one edge
     and checks the destination. InDefDF itself has no liveness guard. *)
  Theorem phi_seed_iff b : F writes b = true <->
      live b = true /\ exists d, writes d = true /\ df d b = true.
  Proof.
    change (F writes b) with (live b && D writes b).
    rewrite andb_true_iff, (image_iff domain complete). reflexivity.
  Qed.
End PhiPlacement.

(* Two blocks, one backwards edge true -> false, one read at true. The
   synchronous pair needs a separate exit round before the predecessor
   enters. The reduced system reaches it on the second round already. *)
Example not_lockstep :
    let domain := true :: false :: nil in
    let pred := fun s b => s && negb b in
    let next := simultaneous_round (fun b => b) empty (image domain pred) (fun _ => gate negb) in
    let two := next (next (empty, empty)) in
    fst two false = false /\ reference (fun b => b) (step domain pred negb) 2 false = true /\
    fst (next two) false = true.
Proof. repeat split; reflexivity. Qed.

Print Assumptions reduced_monotone.
Print Assumptions elimination_iff.
Print Assumptions finite_reconstruction.
Print Assumptions step_union.
Print Assumptions frontier_seed.
Print Assumptions guarded_least_iff.
Print Assumptions liveness_elimination.
Print Assumptions liveness_solution.
Print Assumptions liveness_paths.
Print Assumptions read_seed_survives.
Print Assumptions frontier_elimination.
Print Assumptions phi_elimination.
Print Assumptions phi_solution.
Print Assumptions phi_paths.
Print Assumptions phi_seed_iff.
Print Assumptions not_lockstep.
