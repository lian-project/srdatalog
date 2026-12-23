From Stdlib Require Import List Bool PeanoNat Lia.
From Calculus Require Import ProjectionRules ColumnDemand.
From Calculus Require GroupMemo DependencyClosure BindingEdges.
Import ListNotations.
Unset Implicit Arguments.

(* Factor the whole-round specification into two unary closures. Demanding
   any output of a predicate already implies demanding its presence. Thus
   no later column discovery can expose another defining arm. *)
Section Stages.
Variable widths : list nat.
Variable p : nat -> list clause.
Variable qs : list clause.
Local Notation need := (required widths p qs).
Definition predicates := seq 0 (length widths).
Definition reads (arms : list clause) := filter (fun i =>
  existsb (fun q => needsb q [] (i,None)) arms) predicates.
Definition sources i := reads (p i).
Definition reached := DependencyClosure.closure Nat.eq_dec predicates sources (reads qs).

Lemma reads_spec arms i : In i (reads arms) <-> valid widths (i,None) /\
    exists q, In q arms /\ needs q [] (i,None).
Proof.
  unfold reads, predicates, valid. cbn [fst snd]. rewrite filter_In, in_seq, existsb_exists.
  split.
  - intros [[_ B] [q [Q N]]]. split; [split; [lia|exact I]|]. exists q. now rewrite <- needs_spec.
  - intros [[B _] [q [Q N]]]. split; [lia|]. exists q. now rewrite needs_spec.
Qed.
Lemma presence q os i : needs q os (i,None) <-> needs q [] (i,None).
Proof. reflexivity. Qed.
Lemma reached_spec i : In i reached <-> need (i,None).
Proof.
  assert (H : forall k, GroupMemo.reachable sources (reads qs) k -> need (k,None)).
  { intros k R. induction R as [k K|j k _ J K].
    - apply reads_spec in K as [V [q [Q N]]]. apply required_closed; [exact V|].
      left. exists q. now rewrite presence.
    - apply reads_spec in K as [V [q [Q N]]]. apply required_closed; [exact V|].
      right. exists j, None, q. auto. }
  unfold reached. rewrite DependencyClosure.closure_exact.
  - split; [apply H|]. intro R.
    apply (R (fun t => GroupMemo.reachable sources (reads qs) (fst t))).
    intros [k c] [B _] T. cbn [fst] in *.
    destruct T as [[q [Q [args [A _]]]]|[j [d [q [J [Q [args [A _]]]]]]]].
    + apply GroupMemo.seed, reads_spec. split; [now split|]. exists q. split; [exact Q|]. exists args. now split.
    + apply (GroupMemo.step _ _ j k J). apply reads_spec. split; [now split|].
      exists q. split; [exact Q|]. exists args. now split.
  - intros k K. apply H, required_valid in K as [B _]. unfold predicates. apply in_seq. cbn in B. lia.
Qed.

(* First bindings only. Other positions of the variable are seeded by the
   equality test. Missing bindings add no edge. The universe filters model
   the checked schema, not a scan performed by the Rust implementation. *)
Definition binds q os t := exists x, In x os /\ BindingEdges.binding q x = Some t.
Definition boundb q os t := existsb (fun x => match BindingEdges.binding q x with
  | Some u => if coord_dec u t then true else false | None => false end) os.
Lemma bound_spec q os t : boundb q os t = true <-> binds q os t.
Proof.
  unfold boundb, binds. rewrite existsb_exists. split; intros [x [X E]]; exists x; split; [exact X| |exact X|].
  - destruct (BindingEdges.binding q x) as [u|]; [|discriminate].
    destruct (coord_dec u t); [now subst|discriminate].
  - rewrite E. destruct (coord_dec t t); congruence.
Qed.
Definition column t := valid widths t /\ snd t <> None.
Definition columns f := filter (fun t => match snd t with
    | None => false | Some _ => f t end) (universe widths).
Lemma columns_spec f t : In t (columns f) <-> column t /\ f t = true.
Proof.
  unfold columns, column. rewrite filter_In, universe_spec.
  destruct (snd t); intuition congruence.
Qed.
Definition seeds := columns (fun t =>
  existsb (fun q => needsb q [] t || boundb q (head q) t) qs ||
  existsb (fun i => existsb (fun q => needsb q [] t) (p i)) reached).
Definition edges (s : coordinate) := columns (fun t =>
  existsb (fun q => boundb q (requested q (snd s)) t) (p (fst s))).
Definition live := DependencyClosure.closure coord_dec (universe widths) edges seeds.
Lemma seeds_spec t : In t seeds <-> column t /\
    ((exists q, In q qs /\ needs q (head q) t) \/
     (exists i q, In i reached /\ In q (p i) /\ needs q [] t)).
Proof.
  unfold seeds. rewrite columns_spec, orb_true_iff, !existsb_exists.
  apply and_iff_compat_l. split.
  - intros [[q [Q N]]|[i [R E]]].
    + left. exists q. split; [exact Q|]. apply BindingEdges.split_needs.
      now rewrite orb_true_iff, needs_spec, bound_spec in N.
    + right. apply existsb_exists in E as [q [Q N]].
      exists i, q. rewrite <- needs_spec. auto.
  - intros [[q [Q N]]|[i [q [R [Q N]]]]].
    + left. exists q. split; [exact Q|]. rewrite orb_true_iff, needs_spec, bound_spec.
      now apply BindingEdges.split_needs in N.
    + right. exists i. split; [exact R|]. apply existsb_exists.
      exists q. now rewrite needs_spec.
Qed.
Lemma edges_spec s t : In t (edges s) <-> column t /\
    exists q, In q (p (fst s)) /\ binds q (requested q (snd s)) t.
Proof.
  unfold edges. rewrite columns_spec, existsb_exists. apply and_iff_compat_l.
  split; intros [q [Q E]]; exists q; split; [exact Q|now apply bound_spec|exact Q|now apply bound_spec].
Qed.
Lemma live_spec t : In t live <-> GroupMemo.reachable edges seeds t.
Proof.
  apply DependencyClosure.closure_exact. intros k R. apply universe_spec.
  destruct R as [k I|s k _ I].
  - now apply seeds_spec in I as [[V _] _].
  - now apply edges_spec in I as [[V _] _].
Qed.
Definition staged (t : coordinate) := match snd t with
  | None => In (fst t) reached | Some _ => In t live end.
Lemma sound t : staged t -> need t.
Proof.
  destruct t as [i [j|]]; [|apply reached_spec]. intro S. apply live_spec in S.
  induction S as [t I|[k c] t _ IH I].
  - apply seeds_spec in I as [[V _] [Q|[k [q [R N]]]]].
    + apply required_closed; [exact V|now left].
    + apply required_closed; [exact V|]. right. exists k, None, q. split; [now apply reached_spec|exact N].
  - apply edges_spec in I as [[V _] [q [Q N]]]. apply required_closed; [exact V|].
    right. exists k, c, q. split; [exact IH|]. split; [exact Q|].
    apply BindingEdges.split_needs. now right.
Qed.
Theorem staged_exact t : staged t <-> need t.
Proof.
  split; [apply sound|]. intro H. apply H. intros [i [j|]] V T.
  - apply live_spec. assert (C : column (i,Some j)) by (split; [exact V|discriminate]).
    destruct T as [Q|[k [c [q [S [Q N]]]]]].
    + apply GroupMemo.seed, seeds_spec. auto.
    + apply BindingEdges.split_needs in N as [N|N].
      * apply GroupMemo.seed, seeds_spec. split; [exact C|]. right. exists k, q.
        split; [|auto]. apply reached_spec. apply required_presence with c. now apply sound.
      * destruct c as [d|].
        -- apply (GroupMemo.step _ _ (k,Some d)); [now apply live_spec|].
           apply edges_spec. split; [exact C|]. exists q. now split.
        -- destruct N as [x [X _]]. contradiction.
  - apply reached_spec. apply required_closed; [exact V|].
    eapply trigger_mono; [apply sound|exact T].
Qed.
Theorem agreement t : staged t <-> stores (infer widths p qs) t.
Proof. rewrite staged_exact. symmetry. apply infer_exact. Qed.
End Stages.

(* Compute two consumers separately or start the same solver with both.
   This is equality of requirements, not independent matching of rows. *)
Theorem consumers widths p qs rs t :
    staged widths p (qs ++ rs) t <-> staged widths p qs t \/ staged widths p rs t.
Proof.
  rewrite !staged_exact. split.
  - intro H. apply (H (fun k => required widths p qs k \/ required widths p rs k)).
    intros k V [[q [Q N]]|[i [c [q [[L|L] [Q N]]]]]].
    + apply in_app_iff in Q as [Q|Q].
      * left. apply required_closed; [exact V|left; now exists q].
      * right. apply required_closed; [exact V|left; now exists q].
    + left. apply required_closed; [exact V|right; exists i,c,q; auto].
    + right. apply required_closed; [exact V|right; exists i,c,q; auto].
  - intros [H|H] D C; apply H; intros k V T; apply C; [exact V| |exact V|];
      destruct T as [[q [Q N]]|T]; [left|now right|left|now right];
      exists q; rewrite in_app_iff; auto.
Qed.
Print Assumptions consumers.
Print Assumptions reached_spec.
Print Assumptions staged_exact.
Print Assumptions agreement.
