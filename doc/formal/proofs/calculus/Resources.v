From Calculus Require Import Language.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Effects have a different composition law from Tm. Success on a fragment
   must extend to success with exactly the same result and untouched frame.
   Failure on a fragment need not persist when ownership is added. *)
Section Locality.
  Context {H : Type} (split : H -> H -> H -> Prop).
  Definition local {X Y} (f : X -> H -> option (Y * H)) :=
    forall x h y h' r w, f x h = Some (y, h') -> split h r w ->
      exists w', f x w = Some (y, w') /\ split h' r w'.

  Record Command (X Y : Type) := {
    exec : X -> H -> option (Y * H);
    locality : local exec
  }.
  Arguments exec {X Y} _ _ _.
  Arguments locality {X Y} _.

  Definition liftPure {B} {Op : Ty B -> Ty B -> Type} (M : Model Op)
      {a b} (t : Tm Op a b) : Command (Val (carrier M) a) (Val (carrier M) b).
  Proof.
    refine {| exec := fun x h => Some (eval M t x, h) |}.
    intros x h y h' r w E J. inversion E; subst. now exists w.
  Defined.

  Definition sequence {X Y Z} (p : Command X Y) (q : Command Y Z) : Command X Z.
  Proof.
    refine {| exec := fun x h => match exec p x h with
      | Some (y, m) => exec q y m | None => None end |}.
    intros x h z h' r w E J. destruct (exec p x h) as [[y m]|] eqn:P; [|discriminate].
    destruct (locality p _ _ _ _ _ _ P J) as [u [U V]].
    rewrite U. exact (locality q _ _ _ _ _ _ E V).
  Defined.

  (* A body returns true on the last iteration. Running out of fuel is
     not convergence. Each iteration receives the previous output store. *)
  Fixpoint iterate (body : Command unit bool) (fuel : nat) (h : H) : option (unit * H) :=
    match fuel with
    | O => None
    | S n => match exec body tt h with
      | None => None
      | Some (true, m) => Some (tt, m)
      | Some (false, m) => iterate body n m
      end
    end.

  Definition loop (body : Command unit bool) (fuel : nat) : Command unit unit.
  Proof.
    refine {| exec := fun _ => iterate body fuel |}.
    unfold local. induction fuel as [|n IH]; intros [] h [] h' r w E J; cbn in E |- *;
      [discriminate|].
    destruct (exec body tt h) as [[b m]|] eqn:P; [|discriminate].
    destruct (locality body _ _ _ _ _ _ P J) as [u [U V]]. rewrite U.
    destruct b; [inversion E; subst; now exists u|]. exact (IH tt m tt h' r u E V).
  Defined.

  Definition triple {X Y} (P : X -> H -> Prop) (c : Command X Y) (Q : Y -> H -> Prop) :=
    forall x h, P x h -> exists y h', exec c x h = Some (y, h') /\ Q y h'.
  Definition separate {X} (P : X -> H -> Prop) (R : H -> Prop) x w :=
    exists h r, split h r w /\ P x h /\ R r.

  Theorem frame {X Y} (P : X -> H -> Prop) (c : Command X Y) (Q : Y -> H -> Prop) R :
      triple P c Q -> triple (separate P R) c (separate Q R).
  Proof.
    intros T x w [h [r [J [A B]]]]. destruct (T x h A) as [y [h' [E D]]].
    destruct (locality c _ _ _ _ _ _ E J) as [w' [F K]].
    exists y, w'. split; [exact F|]. exists h', r. auto.
  Qed.

  Theorem compose_triples {X Y Z} P (p : Command X Y) Q (q : Command Y Z) R :
      triple P p Q -> triple Q q R -> triple P (sequence p q) R.
  Proof.
    intros A B x h Hx. destruct (A x h Hx) as [y [m [E D]]].
    cbn. rewrite E. exact (B y m D).
  Qed.
End Locality.
Arguments exec {H split X Y} _ _ _.
Arguments locality {H split X Y} _.
Arguments sequence {H split X Y Z} _ _.
Arguments iterate {H split} _ _ _.
Arguments loop {H split} _ _.
Arguments triple {H split X Y} _ _ _.

(* One instance: an exclusive store. No decidable equality on values or
   extensional equality of heaps is needed. *)
Section Store.
  Context {K V : Type}.
  Definition Heap := K -> option V.
  Definition slot (a b c : option V) := match a with
    | None => c = b
    | Some v => b = None /\ c = Some v
    end.
  Definition disjointUnion (h r w : Heap) := forall k, slot (h k) (r k) (w k).
  Definition owns (k : K) (v : V) (h : Heap) := h k = Some v.

  Theorem exchange h r w : disjointUnion h r w -> disjointUnion r h w.
  Proof.
    intros J k. specialize (J k). destruct (h k), (r k); cbn in *; intuition congruence.
  Qed.

  Theorem reassociate h r m u w : disjointUnion h r m -> disjointUnion m u w ->
    exists v, disjointUnion r u v /\ disjointUnion h v w.
  Proof.
    intros A B. exists (fun k => match r k with None => u k | Some x => Some x end).
    split; intro k; specialize (A k); specialize (B k);
      destruct (h k), (r k), (m k); cbn in *; intuition congruence.
  Qed.

  Theorem exclusive h r w k x y : disjointUnion h r w -> owns k x h -> owns k y r -> False.
  Proof. intros J A B. specialize (J k). unfold owns in *. rewrite A, B in J. destruct J. discriminate. Qed.

  Lemma determined h r u v : disjointUnion h r u -> disjointUnion h r v ->
      forall k, u k = v k.
  Proof.
    intros A B k. specialize (A k). specialize (B k). destruct (h k); cbn in *; intuition congruence.
  Qed.

  (* Independence is a proof of two successful runs on disjoint fragments,
     not merely different names. Both serializations preserve both answers.
     Compare stores pointwise, without assuming functional extensionality. *)
  Theorem commute {X Y Z W} (p : Command disjointUnion X Y) (q : Command disjointUnion Z W)
      x y z t h h' r r' w :
    disjointUnion h r w -> exec p x h = Some (y, h') -> exec q z r = Some (t, r') ->
    exists a b u v,
      exec p x w = Some (y, a) /\ exec q z a = Some (t, u) /\
      exec q z w = Some (t, b) /\ exec p x b = Some (y, v) /\
      disjointUnion h' r' u /\ disjointUnion h' r' v /\ forall k, u k = v k.
  Proof.
    intros J P Q.
    destruct (locality p _ _ _ _ _ _ P J) as [a [A Ja]].
    destruct (locality q _ _ _ _ _ _ Q (exchange _ _ _ Ja)) as [u [U Ju]].
    destruct (locality q _ _ _ _ _ _ Q (exchange _ _ _ J)) as [b [B Jb]].
    destruct (locality p _ _ _ _ _ _ P (exchange _ _ _ Jb)) as [v [D Jv]].
    apply exchange in Ju. exists a, b, u, v. repeat split; try assumption.
    exact (determined _ _ _ _ Ju Jv).
  Qed.

  Variable dec : forall i j : K, {i = j} + {i <> j}.
  Definition put (h : Heap) (k : K) (v : V) : Heap := fun i => if dec i k then Some v else h i.
  Lemma written h k v : owns k v (put h k v).
  Proof. unfold owns, put. destruct (dec k k); congruence. Qed.

  (* f observes one immutable snapshot and returns the replacement and
     an unrestricted result. An absent cell cannot be written. *)
  Definition update {X Y} (k : K) (f : X -> V -> Y * V) : Command disjointUnion X Y.
  Proof.
    refine {| exec := fun x h => match h k with
      | None => None
      | Some v => let '(y, v') := f x v in Some (y, put h k v') end |}.
    intros x h y h' r w E J. destruct (h k) as [v|] eqn:A; [|discriminate].
    pose proof (J k) as C. rewrite A in C. destruct C as [R W]. rewrite W.
    destruct (f x v) as [z v']. inversion E; subst.
    exists (put w k v'). split; [reflexivity|]. intro i. unfold put.
    destruct (dec i k) as [->|N]; [now split|apply J].
  Defined.
End Store.

Print Assumptions frame.
Print Assumptions compose_triples.
Print Assumptions loop.
Print Assumptions exchange.
Print Assumptions reassociate.
Print Assumptions exclusive.
Print Assumptions commute.
Print Assumptions update.
