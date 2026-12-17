(* The generator owns the legal executions. A strategy orders a finite
   subfamily in blocks (e.g. prefix subtrees); it supplies neither prices
   nor certificates. No assumption that a heuristic predicts actual work. *)
From Stdlib Require Import List PeanoNat.
From Calculus Require EstimateOrder PhysicalCost.
Import ListNotations.
Unset Implicit Arguments.
Module P := PhysicalCost.

(* None is an error, including a rejected callback value. Some None is a
   successful analysis with no estimate. As in EstimateOrder, numbers are
   ordinals of admitted nonnegative values; checked addition may overflow. *)
Definition answer (X : Type) := option (option X).
Definition bind {X Y : Type} (v : answer X) (f : X -> answer Y) : answer Y :=
  match v with None => None | Some None => Some None | Some (Some x) => f x end.
Lemma bind_assoc {X Y Z} (v : answer X) (f : X -> answer Y) (g : Y -> answer Z) :
    bind (bind v f) g = bind v (fun x => bind (f x) g).
Proof. destruct v as [[x|]|]; reflexivity. Qed.
Lemma bind_error {X Y} (v : answer X) (f : X -> answer Y) (bad : X -> Prop) :
    (forall x, f x = None <-> bad x) ->
    (bind v f = None <-> v = None \/ exists x, v = Some (Some x) /\ bad x).
Proof.
  intro H. destruct v as [[x|]|]; cbn [bind].
  - rewrite H. split; [intro B; right; now exists x|].
    intros [E|[y [E B]]]; [discriminate|now injection E as ->].
  - split; [discriminate|intros [E|[x [E _]]]; discriminate].
  - split; auto.
Qed.
Record analysis (A : Type) := {
  cardinality : list A -> A -> answer nat;
  price : list A -> A -> nat -> answer nat;
  plus : nat -> nat -> option nat
}.
Arguments cardinality {A}.
Arguments price {A}.
Arguments plus {A}.

Section Valuation.
  Context {A : Type} (m : analysis A).
  (* Ordered history, not a set of placed occurrences. Fixed facts,
     resource state and the interpretation of a step are parameters of m. *)
  Definition charge p a := bind (cardinality m p a) (price m p a).
  Fixpoint value (p xs : list A) : answer nat := match xs with
    | [] => Some (Some 0)
    | a :: rest => bind (charge p a) (fun c =>
        bind (value (p ++ [a]) rest) (fun v => Some (plus m c v))) end.

  (* Only known preceding steps reach the next callback. An unknown
     cardinality never calls the price interpreter. *)
  Fixpoint fault (p xs : list A) : Prop := match xs with
    | [] => False
    | a :: rest => cardinality m p a = None \/
        exists n, cardinality m p a = Some (Some n) /\
          (price m p a n = None \/
           exists c, price m p a n = Some (Some c) /\ fault (p ++ [a]) rest) end.
  Theorem value_error p xs : value p xs = None <-> fault p xs.
  Proof.
    revert p. induction xs as [|a xs IH]; intro p; [split; [discriminate|contradiction]|].
    cbn [value fault]. unfold charge. rewrite bind_assoc.
    apply bind_error. intro n. apply bind_error. intro c. rewrite <- IH.
    destruct (value (p ++ [a]) xs) as [[v|]|]; cbn [bind]; intuition discriminate.
  Qed.
  Lemma unknown p a xs : cardinality m p a = Some None \/
      (exists n, cardinality m p a = Some (Some n) /\ price m p a n = Some None) ->
      value p (a :: xs) = Some None.
  Proof.
    cbn [value]. unfold charge. intros [E|[n [E F]]]; rewrite E; [|cbn [bind]; rewrite F]; reflexivity.
  Qed.

  (* Right-associated application of the same charges to suffix 0 is a
     lower bound on each known extension. No reassociation or subtraction. *)
  Theorem prefix_bound (ordered : EstimateOrder.monotone (plus m)) p xs ys v :
      value p (xs ++ ys) = Some (Some v) ->
      exists u, value p xs = Some (Some u) /\ u <= v.
  Proof.
    revert p v. induction xs as [|a xs IH]; intros p v E; [exists 0; split; [reflexivity|apply Nat.le_0_l]|].
    cbn [app value] in *. destruct (charge p a) as [[c|]|]; cbn [bind] in *; try discriminate.
    destruct (value (p ++ [a]) (xs ++ ys)) as [[t|]|] eqn:T; try discriminate.
    injection E as E. destruct (IH _ _ T) as [s [S L]]. rewrite S.
    destruct (ordered c s t v L E) as [u [U B]]. exists u. cbn [bind]. now rewrite U.
  Qed.
End Valuation.

Definition row (A : Type) := (list A * nat)%type.
Definition block (A : Type) := (option nat * list (list A))%type.
Definition family {A : Type} (bs : list (block A)) := flat_map (@snd _ _) bs.

Section Strategy.
  Context {A : Type} (m : analysis A) (tie : list A -> list A -> bool).
  Local Notation cost := (@snd (list A) nat).
  Definition prefer (x y : row A) := tie (fst x) (fst y).
  (* A reference projection, NOT an evaluator: it also describes known
     completions in blocks skipped without invoking their analyses. *)
  Definition known xs : list (row A) := flat_map (fun x => match value m [] x with
    | Some (Some c) => [(x,c)] | _ => [] end) xs.
  Lemma member xs x c : In (x,c) (known xs) <-> In x xs /\ value m [] x = Some (Some c).
  Proof.
    unfold known. rewrite in_flat_map. split.
    - intros [y [I H]]. destruct (value m [] y) as [[v|]|] eqn:E; try contradiction.
      destruct H as [H|[]]. injection H as <- <-. auto.
    - intros [I E]. exists x. rewrite E. split; [exact I|now left].
  Qed.
  Definition project (b : block A) := (fst b, known (snd b)).
  Definition valid (b : block A) := P.valid cost (project b).
  Theorem prefix_valid (ordered : EstimateOrder.monotone (plus m)) p low xs :
      value m [] p = Some (Some low) -> (forall x, In x xs -> exists ys, x = p ++ ys) ->
      valid (Some low,xs).
  Proof.
    intros E F [x c] I. apply member in I as [I V]. destruct (F _ I) as [ys ->].
    destruct (prefix_bound m ordered [] p ys c V) as [u [U B]]. rewrite E in U. now injection U as <-.
  Qed.

  Fixpoint scan (h : option (row A)) xs : answer (row A) := match xs with
    | [] => Some h
    | x :: rest => match value m [] x with
      | None => None
      | Some None => scan h rest
      | Some (Some c) => scan (P.choose cost prefer h (x,c)) rest end end.
  Definition open_block (h : option (row A)) (b : block A) := match h, fst b with
    | Some y, Some low => if cost y <? low then [] else snd b
    | _, _ => snd b end.
  Fixpoint run (h : option (row A)) bs : answer (row A) := match bs with
    | [] => Some h
    | b :: rest => match scan h (open_block h b) with
      | None => None | Some w => run w rest end end.
  (* Unpruned blocks through the first failing one, if any. *)
  Fixpoint visited (h : option (row A)) bs := match bs with
    | [] => []
    | b :: rest => open_block h b ++ match scan h (open_block h b) with
      | None => [] | Some w => visited w rest end end.

  Lemma scan_error h xs : scan h xs = None <-> exists x, In x xs /\ fault m [] x.
  Proof.
    revert h. induction xs as [|x xs IH]; intro h.
    - split; [discriminate|intros [y [[] _]]].
    - assert (D : (exists y, In y (x :: xs) /\ fault m [] y) <->
          value m [] x = None \/ exists y, In y xs /\ fault m [] y).
      { rewrite value_error. split.
        - intros [y [[<-|I] F]]; [now left|right; now exists y].
        - intros [F|[y [I F]]]; [exists x|exists y]; split; auto using in_eq, in_cons. }
      rewrite D. cbn [scan]. destruct (value m [] x) as [[c|]|]; try rewrite IH; intuition discriminate.
  Qed.
  Theorem run_error h bs : run h bs = None <-> exists x, In x (visited h bs) /\ fault m [] x.
  Proof.
    revert h. induction bs as [|b bs IH]; intro h.
    - split; [discriminate|intros [x [[] _]]].
    - cbn [run visited]. destruct (scan h (open_block h b)) as [w|] eqn:E.
      + rewrite IH. split.
        * intros [x [I F]]. exists x. split; [apply in_or_app; now right|exact F].
        * intros [x [I F]]. apply in_app_or in I as [I|I]; [|now exists x].
          assert (H : scan h (open_block h b) = None) by (apply scan_error; now exists x). congruence.
      + rewrite app_nil_r, <- scan_error, E. reflexivity.
  Qed.

  Lemma scan_ok h xs w : scan h xs = Some w -> w = P.scan cost prefer h (known xs).
  Proof.
    revert h. induction xs as [|x xs IH]; intro h; [now injection 1|].
    unfold known, P.scan in *. cbn [scan flat_map].
    destruct (value m [] x) as [[c|]|]; [apply IH|apply IH|discriminate].
  Qed.
  Lemma visit h b : P.scan cost prefer h (known (open_block h b)) = P.visit cost prefer h (project b).
  Proof.
    destruct h as [y|], b as [[low|] xs]; try reflexivity.
    cbn [P.visit project open_block fst snd]. destruct (cost y <? low); reflexivity.
  Qed.
  Lemma execution h bs w : run h bs = Some w ->
      w = P.scan cost prefer h (known (visited h bs)) /\
      w = fold_left (P.visit cost prefer) (map project bs) h /\ incl (visited h bs) (family bs).
  Proof.
    revert h. induction bs as [|b bs IH]; intro h.
    - injection 1 as <-. split; [reflexivity|split; [reflexivity|apply incl_refl]].
    - cbn [run visited map fold_left]. destruct (scan h (open_block h b)) as [v|] eqn:E; [|discriminate].
      intro W. destruct (IH v W) as [L [R I]]. apply scan_ok in E. split.
      + unfold known, P.scan in E |- *. rewrite flat_map_app, fold_left_app, <- E. exact L.
      + split; [now rewrite <- visit, <- E|]. unfold family. cbn [flat_map]. apply incl_app_app; [|exact I].
        unfold open_block. destruct h as [y|], (fst b) as [low|]; try apply incl_refl.
        destruct (cost y <? low); [apply incl_nil_l|apply incl_refl].
  Qed.

  (* Safety and a minimum among actually visited known plans require no
     completeness, no admissibility of bounds and no assumption on ties. *)
  Theorem selected (legal : list (list A)) bs x c : incl (family bs) legal ->
      run None bs = Some (Some (x,c)) -> In x legal /\ value m [] x = Some (Some c) /\
        forall y d, In y (visited None bs) -> value m [] y = Some (Some d) -> c <= d.
  Proof.
    intros L W. destruct (execution _ _ _ W) as [E [_ I]].
    assert (S : P.wins cost (known (visited None bs)) (Some (x,c))) by (rewrite E; apply P.scan_spec).
    destruct S as [H B]. apply member in H as [H V]. split; [now apply L, I|].
    split; [exact V|]. intros y d J D. apply (B (y,d)), member. auto.
  Qed.
  (* Valid pruning preserves even which equal-price candidate wins for
     this traversal and tie rule. It does not force callbacks in a cut. *)
  Theorem pruning bs w : Forall valid bs -> run None bs = Some w ->
      w = P.scan cost prefer None (known (family bs)).
  Proof.
    intros V W. destruct (execution _ _ _ W) as [_ [E _]].
    assert (H : Forall (P.valid cost) (map project bs)) by (rewrite Forall_map; exact V).
    rewrite (P.equivalent _ _ _ _ H) in E. rewrite E. f_equal.
    clear E H W V. induction bs as [|b bs IH]; [reflexivity|].
    unfold family, known in *. cbn [map flat_map project snd]. now rewrite flat_map_app, IH.
  Qed.
  (* Coverage is relative to this analysis and declared legal family.
     No winner does not imply that there is no legal execution. *)
  Theorem complete (legal : list (list A)) bs w : incl (family bs) legal ->
      (forall x c, In x legal -> value m [] x = Some (Some c) -> In x (family bs)) ->
      Forall valid bs -> run None bs = Some w -> P.wins cost (known legal) w.
  Proof.
    intros L C V W. assert (S : P.wins cost (known (family bs)) w).
    { rewrite (pruning bs w V W). apply P.scan_spec. }
    assert (I : incl (known legal) (known (family bs))).
    { intros [x c] J. apply member in J as [J E]. apply member. split; [now apply (C x c)|exact E]. }
    destruct w as [[x c]|].
    - destruct S as [J B]. split; [|intros y Y; now apply B, I].
      apply member in J as [J E]. apply member. split; [now apply L|exact E].
    - cbn [P.wins] in *. rewrite S in I. destruct (known legal) as [|r rs]; [reflexivity|].
      exact (False_rect _ (I r (or_introl eq_refl))).
  Qed.
End Strategy.

(* Publication replays the selected execution, not its estimate. A replay
   failure is an error, not a missing price. *)
Section Certificate.
  Context {A C : Type} (replay : list A -> option C).
  Definition publish (result : answer (row A)) : answer (list A * C) :=
    bind result (fun r => option_map (fun cert => Some (fst r,cert)) (replay (fst r))).
  Lemma issued result x cert : publish result = Some (Some (x,cert)) -> replay x = Some cert.
  Proof.
    destruct result as [[[y c]|]|]; try discriminate. cbn [publish bind fst].
    destruct (replay y) eqn:E; [now injection 1 as <- <-|discriminate].
  Qed.
  Theorem same_certificate (m n : analysis A) t u bs ds x c d :
      publish (run m t None bs) = Some (Some (x,c)) ->
      publish (run n u None ds) = Some (Some (x,d)) -> c = d.
  Proof. intros H J. apply issued in H. apply issued in J. congruence. Qed.
End Certificate.

(* Ground comparison: a table indexed by the entire nonempty prefix.
   Missing entry = invalid request; present None = unavailable charge. *)
Definition fixture (traces : list (list nat)) (charges : list (list nat * option nat))
    : option (option (list nat * nat)) :=
  let m := {| cardinality := fun p a => Some (Some 1);
              price := fun p a _ => option_map (@snd _ _) (find (fun e =>
                if list_eq_dec Nat.eq_dec (fst e) (p ++ [a]) then true else false) charges);
              plus := fun c v => Some (c + v) |} in
  run m (fun _ _ => false) None [(None,traces)].
Example incomplete :
    let cs := [([0],Some 7);([1],Some 2)] in
    fixture [[0]] cs = Some (Some ([0],7)) /\ fixture [[0];[1]] cs = Some (Some ([1],2)).
Proof. split; reflexivity. Qed.
Example partial :
    let cs := [([0],Some 2);([1],None);([0;1],Some 3)] in
    fixture [[1;0]] cs = Some None /\ fixture [[1];[0;1]] cs = Some (Some ([0;1],5)) /\
    fixture [[0];[0;2]] cs = None.
Proof. repeat split. Qed.

Print Assumptions value_error.
Print Assumptions unknown.
Print Assumptions prefix_valid.
Print Assumptions run_error.
Print Assumptions selected.
Print Assumptions pruning.
Print Assumptions complete.
Print Assumptions same_certificate.
Print Assumptions incomplete.
Print Assumptions partial.
