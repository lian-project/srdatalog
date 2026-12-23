From Stdlib Require Import List PeanoNat Lia.
From Calculus Require Import ProjectionRules ColumnDemand.
From Calculus Require ViewExtension LiveCounts.
Import ListNotations.
Unset Implicit Arguments.

(* Search reads and their arguments from left to right. Anonymous columns
   occupy an index but cannot supply a binding. *)
Fixpoint first_column (x : nat) (args : list (option nat)) : option nat :=
  match args with
  | [] => None
  | Some y :: rest => if Nat.eq_dec x y then Some 0 else option_map S (first_column x rest)
  | None :: rest => option_map S (first_column x rest)
  end.

Fixpoint first_read (x : nat) (bs : list read) : option coordinate :=
  match bs with
  | [] => None
  | (i,args) :: rest =>
      match first_column x args with
      | Some j => Some (i,Some j)
      | None => first_read x rest
      end
  end.

Definition binding (q : clause) (x : nat) : option coordinate := first_read x (body q).

Local Definition names (args : list (option nat)) :=
  flat_map (fun a => match a with Some y => [y] | None => [] end) args.

Lemma column_sound x args j : first_column x args = Some j ->
    nth_error args j = Some (Some x).
Proof.
  revert j. induction args as [|[y|] args IH]; intro j; cbn [first_column]; [discriminate| |].
  - destruct (Nat.eq_dec x y) as [->|]; [intro E; now injection E as <-|].
    destruct (first_column x args); [intro E; injection E as <-; now apply IH|discriminate].
  - destruct (first_column x args); [intro E; injection E as <-; now apply IH|discriminate].
Qed.

(* An occurrence after the first already contributes to a join. *)
Local Lemma column_hit x args j : nth_error args j = Some (Some x) ->
    0 < LiveCounts.uses (names args) x /\ exists k, first_column x args = Some k /\
      k <= j /\ (k = j \/ 1 < LiveCounts.uses (names args) x).
Proof.
  revert j. induction args as [|a args IH]; intros [|j] H; try discriminate.
  - injection H as ->. cbn [first_column names flat_map app].
    destruct (Nat.eq_dec x x); [|contradiction]. rewrite LiveCounts.uses_here.
    split; [lia|]. exists 0. auto.
  - destruct (IH j H) as [P [k [K [L R]]]].
    destruct a as [y|]; cbn [first_column]; rewrite K.
    + change (names (Some y :: args)) with (y :: names args).
      destruct (Nat.eq_dec x y) as [->|N].
      * rewrite LiveCounts.uses_here. split; [lia|]. exists 0. split; [reflexivity|lia].
      * rewrite LiveCounts.uses_other by exact N. split; [exact P|].
        exists (S k). split; [reflexivity|lia].
    + split; [exact P|]. exists (S k). split; [reflexivity|].
      change (names (None :: args)) with (names args). lia.
Qed.

Lemma binding_sound q x t : binding q x = Some t ->
    exists i args j, t = (i,Some j) /\ In (i,args) (body q) /\ nth_error args j = Some (Some x).
Proof.
  unfold binding. induction (body q) as [|[i args] bs IH]; cbn [first_read]; [discriminate|].
  destruct (first_column x args) as [j|] eqn:C.
  - intro E. injection E as <-. exists i, args, j. split; [reflexivity|].
    split; [now left|now apply column_sound].
  - intro E. destruct (IH E) as [r [ys [k [T [I H]]]]]. exists r, ys, k. auto using in_cons.
Qed.

Local Lemma read_hit x bs i args j : In (i,args) bs -> nth_error args j = Some (Some x) ->
    0 < LiveCounts.uses (LiveCounts.positions bs) x /\ exists t, first_read x bs = Some t /\
      (t = (i,Some j) \/ 1 < LiveCounts.uses (LiveCounts.positions bs) x).
Proof.
  induction bs as [|[r ys] bs IH]; intros I H; [contradiction|].
  change (LiveCounts.positions ((r,ys) :: bs)) with (names ys ++ LiveCounts.positions bs).
  unfold LiveCounts.uses in *. rewrite count_occ_app. cbn [first_read].
  destruct I as [E|I].
  - injection E as -> ->. destruct (column_hit _ _ _ H) as [P [k [K [_ R]]]].
    unfold LiveCounts.uses in *. rewrite K. split; [lia|]. exists (i,Some k).
    split; [reflexivity|]. destruct R as [->|]; [now left|right; lia].
  - destruct (IH I H) as [P [t [T R]]]. split; [lia|].
    destruct (first_column x ys) as [k|] eqn:C.
    + destruct (column_hit _ _ _ (column_sound _ _ _ C)) as [Y _].
      unfold LiveCounts.uses in Y. exists (r,Some k). split; [reflexivity|right; lia].
    + exists t. split; [exact T|]. destruct R; [now left|right; lia].
Qed.

Theorem binding_none q x : binding q x = None <-> ~ In x (ViewExtension.vars q).
Proof.
  unfold ViewExtension.vars. rewrite in_flat_map. split.
  - intros E [[i args] [I X]]. apply in_flat_map in X as [[y|] [Y Z]]; [|contradiction].
    destruct Z as [->|[]]. apply In_nth_error in Y as [j H].
    destruct (read_hit _ _ _ _ _ I H) as [_ [t [T _]]]. unfold binding in E. congruence.
  - intro N. destruct (binding q x) as [t|] eqn:E; [|reflexivity].
    destruct (binding_sound _ _ _ E) as [i [args [j [_ [I H]]]]].
    exfalso. apply N. exists (i,args). split; [exact I|]. apply in_flat_map.
    exists (Some x). split; [eapply nth_error_In; exact H|now left].
Qed.

(* In the first read containing x, the chosen index is no greater than
   any witness, even when several columns name x. *)
Theorem binding_first q x prefix i args suffix j :
    body q = prefix ++ (i,args) :: suffix ->
    ~ In x (LiveCounts.positions prefix) ->
    nth_error args j = Some (Some x) ->
    exists k, binding q x = Some (i,Some k) /\ nth_error args k = Some (Some x) /\ k <= j.
Proof.
  intros B N H. apply (binding_none (rule prefix []) x) in N.
  change (first_read x prefix = None) in N.
  destruct (column_hit _ _ _ H) as [_ [k [K [L _]]]].
  exists k. split; [|split; [now apply column_sound|exact L]].
  unfold binding. rewrite B. clear B. induction prefix as [|[r ys] prefix IH].
  - cbn [app first_read]. now rewrite K.
  - cbn [app first_read] in N |- *. destruct (first_column x ys); [discriminate|now apply IH].
Qed.

(* Presence and every repeated position are unconditional. Only private
   outputs need a new edge, so one binding per output variable suffices. *)
Theorem split_needs q os t : needs q os t <->
    needs q [] t \/ exists x, In x os /\ binding q x = Some t.
Proof.
  destruct t as [i [j|]]; unfold needs; cbn [fst snd].
  - split.
    + intros [args [I [x [H [R|O]]]]].
      * left. exists args. split; [exact I|]. exists x. auto.
      * destruct (read_hit _ _ _ _ _ I H) as [_ [t [T [->|R]]]].
        -- right. now exists x.
        -- left. exists args. split; [exact I|]. exists x. auto.
    + intros [[args [I [x [H [R|[]]]]]]|[x [O B]]].
      * exists args. split; [exact I|]. exists x. auto.
      * destruct (binding_sound _ _ _ B) as [r [args [k [E [I H]]]]].
        injection E as <- <-. exists args. split; [exact I|]. exists x. auto.
  - split; [now left|]. intros [N|[x [_ B]]]; [exact N|].
    destruct (binding_sound _ _ _ B) as [r [args [k [E _]]]]. discriminate.
Qed.

Print Assumptions binding_sound.
Print Assumptions binding_none.
Print Assumptions binding_first.
Print Assumptions split_needs.
