From Stdlib Require Import List PeanoNat.
From Calculus Require Import Translation.
From Calculus Require Indexed Logical.
Import ListNotations.
Module L := Logical.
Module I := Indexed.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Only the composition imports both dialects. A table is represented by
   two independently consumable resources. Each occurrence chooses a port. *)
Definition layout (s : L.Sort) : Ty I.Sort :=
  match s with L.stream => I.batch | L.relation => I.array ** I.bits end.
Definition encode (xs : list nat) := (xs, I.build xs).

Section Compiler.
  Context {A : Type}.
  Local Notation src := (@L.Op A nat).
  Local Notation dst := (@I.Op A).
  Local Notation M := (@L.model A nat Nat.eqb).
  Local Notation N := (@I.model A).

  Definition rep (s : L.Sort) : carrier M s -> Val (carrier N) (layout s) -> Prop :=
    match s with
    | L.stream => eq
    | L.relation => fun xs v => xs = fst v /\ forall k, existsb (Nat.eqb k) xs = I.lookup k (snd v)
    end.

  Lemma encoded xs : rep L.relation xs (encode xs).
  Proof. split; [reflexivity|]. intro k. symmetry. apply I.lookup_build. Qed.

  Definition nested (key : A -> nat) : Tm dst (I.batch ** (I.array ** I.bits)) I.batch :=
    fan first (second ;; first) ;; prim (I.scan key).
  Definition indexed (key : A -> nat) : Tm dst (I.batch ** (I.array ** I.bits)) I.batch :=
    fan first (second ;; second) ;; prim (I.probe key).

  Definition clauses : @Clauses _ _ src dst layout := fun a b o =>
    match o in L.Op i j return Choices (Tm dst (image layout i) (image layout j)) with
    | L.restrict p => offer (prim (I.keep p))
    | L.semi key => either (offer (nested key)) (offer (indexed key))
    end.

  Theorem admissible : lawful layout M N rep clauses.
  Proof.
    intros a b o. destruct o as [p|key].
    - intros xs ys E. change (xs = ys) in E. now subst.
    - split; intros [xs ks] [ys [zs bs]] [E [F G]];
        change (xs = ys) in E; change (ks = zs) in F; subst ys zs.
      + reflexivity.
      + change (filter (fun x => existsb (Nat.eqb (key x)) ks) xs =
                filter (fun x => I.lookup (key x) bs) xs).
        change (forall k, existsb (Nat.eqb k) ks = I.lookup k bs) in G.
        induction xs as [|x xs IH]; [reflexivity|]. cbn [filter]. now rewrite G, IH.
  Qed.

  (* Push a predicate below the INNER of two semijoins, not at the root. *)
  Variable p : A -> bool.
  Variables k h : A -> nat.
  Definition input := (L.rows ** L.table) ** L.table.
  Definition outer : @ContextOf _ src (L.rows ** L.table) L.rows input L.rows :=
    after (leftOf (before first hole) second) (prim (L.semi h)).
  Definition query := plug outer (L.above p k).
  Definition strategy : Script (@L.equations A nat) input L.rows query :=
    within outer (branch (stay (L.above p k))
      (rewriteBy (useLaw _ _ _ _ _ (L.push p k)))).
  Definition space := compile layout clauses strategy.

  Theorem candidates : every (implements layout M N rep query) space.
  Proof.
    exact (plans layout M N rep clauses admissible query _ (@L.valid A nat Nat.eqb) strategy).
  Qed.

  Theorem manual path q : follow space path = Some q -> implements layout M N rep query q.
  Proof. exact (follow_preserves _ _ candidates path q). Qed.

  Theorem automatic price : implements layout M N rep query (best price space).
  Proof. exact (best_preserves price _ _ candidates). Qed.

  Theorem results price xs ys zs :
    eval M query ((xs, ys), zs) = eval N (best price space) ((xs, encode ys), encode zs).
  Proof. apply automatic. exact (conj (conj eq_refl (encoded ys)) (encoded zs)). Qed.

  (* A second interpretation estimates work, not answers. Block values are
     (cardinality, work); each right port carries its own cost per left row.
     This example assumes 50% selectivity and non-filtering semijoins. *)
  Definition stats (s : I.Sort) : Type :=
    match s with I.block => (nat * nat)%type | _ => nat end.
  Definition charge (v : (nat * nat) * nat) :=
    (fst (fst v), snd (fst v) + fst (fst v) * snd v).
  Definition estimate {a b} (o : dst a b) : Val stats a -> Val stats b :=
    match o with
    | I.keep _ => fun v => (Nat.div2 (fst v), snd v + fst v)
    | I.scan _ => charge
    | I.probe _ => charge
    end.
  Definition costs : Model dst := {| carrier := stats; denote := @estimate |}.
  Definition priceFor (e : Val stats (image layout input))
      (q : Tm dst (image layout input) I.batch) := snd (eval costs q e).

  Example mixed : follow space [takeRight; takeRight; takeLeft] =
      Some (best (priceFor (((8, 0), (9, 2)), (1, 4))) space).
  Proof. reflexivity. Qed.
  Example reversed : follow space [takeRight; takeLeft; takeRight] =
      Some (best (priceFor (((8, 0), (2, 9)), (4, 1))) space).
  Proof. reflexivity. Qed.
  Example reject_short : follow space [takeLeft; takeRight] = None.
  Proof. reflexivity. Qed.
  Example reject_long : follow space [takeRight; takeRight; takeLeft; takeLeft] = None.
  Proof. reflexivity. Qed.
End Compiler.

Example duplicate_rows :
  eval (@I.model nat) (best (fun _ => 0) (space Nat.even (fun n => n) (fun n => n)))
    (([3; 2; 2; 4; 6], encode [6; 2; 2; 3]), encode [2; 3; 6]) = [2; 2; 6].
Proof. reflexivity. Qed.

Print Assumptions admissible.
Print Assumptions candidates.
Print Assumptions manual.
Print Assumptions automatic.
Print Assumptions results.
Print Assumptions mixed.
Print Assumptions reversed.
Print Assumptions duplicate_rows.
