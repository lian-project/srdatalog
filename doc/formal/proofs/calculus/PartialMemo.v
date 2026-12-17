From Stdlib Require Import List PeanoNat Bool.
From Calculus Require AtomOrder PartialReads PartialExample Descending Memoized.
Import ListNotations.
Unset Implicit Arguments.
Module A := AtomOrder.
Module P := PartialReads.
Module D := Descending.
Module M := Memoized.

Definition state_eq q (x y : P.state q) : {x=y}+{x<>y}.
Proof.
  decide equality; try apply A.mask_eq; try (apply list_eq_dec; apply Nat.eq_dec);
    decide equality; apply Nat.eq_dec.
Defined.
Definition charge q (s : P.state q) (a : P.action) := match snd a, P.key q s (fst a) with
  | P.expand,[] => 9 | _,_ => 1 end.
Section Instance.
  Context (q : A.query) (distinct : bool) (cap : nat).
  Local Notation space := (P.space q distinct cap).
  Definition plan := M.solve space (charge q) (fun s => s) (state_eq q) (P.root q).
  Lemma sufficient : M.congruent space (charge q) (fun s => s).
  Proof. constructor; intros g h E; subst h; intros; [reflexivity|reflexivity|split; reflexivity]. Qed.
  Theorem prices s xs : M.cost space (charge q) s xs = PartialExample.work q s xs.
  Proof.
    revert s. induction xs as [|[i m] xs IH]; [reflexivity|]. intro s.
    cbn [M.cost PartialExample.work]. now rewrite IH.
  Qed.
  Theorem exact : M.correct space (charge q) (P.root q) plan.
  Proof. exact (M.exact_search space (charge q) (fun s => s) (state_eq q) sufficient (P.root q)). Qed.
  Theorem answers xs w db env : plan = Some (xs,w) ->
      (P.execute q db env (P.root q) xs <-> Forall (A.holds q db env) (seq 0 (length q))).
  Proof.
    intro E. destruct (proj1 exact _ E) as [T _]. change (D.path space (P.root q) xs) in T.
    rewrite (P.semantics q distinct cap db env _ _ T). unfold P.pending.
    change (P.remaining q (P.root q)) with (A.full (length q)). now rewrite A.initial.
  Qed.
End Instance.

(* The first binding of a predicate variable remains observable through
   arbitrarily many later bindings. A projection indexed by the variables
   the estimator consults is sufficient; a set of bound names alone is not. *)
Definition origin := (nat * nat)%type.
Definition read := (nat * origin)%type.
Fixpoint first (v : nat) (p : list read) : option origin := match p with
  | [] => None | (x,o)::rest => if Nat.eqb v x then Some o else first v rest end.
Definition sources vs p := map (fun v => first v p) vs.
Lemma first_app v p t : first v (p ++ t) = match first v p with
    | None => first v t | Some o => Some o end.
Proof. induction p as [|[x o] p IH]; [reflexivity|]. cbn. now destruct (v =? x). Qed.
Theorem preserved vs p r t : sources vs p = sources vs r -> sources vs (p ++ t) = sources vs (r ++ t).
Proof.
  unfold sources. induction vs as [|v vs IH]; [reflexivity|]. cbn [map].
  intro E. injection E as H L. now rewrite !first_app,H,(IH L).
Qed.

Module Star.
  Definition q : A.query := [[0;1];[0;2];[0;3];[0;4]].
  Definition prefix a b := [(a,P.expand);(b,P.expand);(2,P.expand)].
  Definition state a b := fold_left (P.advance q) (prefix a b) (P.root q).
  Example merge : state 0 1 = state 1 0.
  Proof. reflexivity. Qed.
  Definition bindings a b : list read := [(0,(a,0));(a+1,(a,1));(0,(b,0));(b+1,(b,1));(0,(2,0));(3,(2,1))].
  Example distinguish : sources [0] (bindings 0 1) <> sources [0] (bindings 1 0).
  Proof. discriminate. Qed.
  Definition visit := M.visit (P.space q true 1) (charge q) (fun s => s) (state_eq q).
  Example cached : let first := visit 10 (state 0 1) [] in
    visit 0 (state 1 0) (snd first) = (Some ([(3,P.expand)],1),snd first).
  Proof. vm_compute. reflexivity. Qed.
End Star.

Print Assumptions prices.
Print Assumptions exact.
Print Assumptions answers.
Print Assumptions preserved.
Print Assumptions Star.merge.
Print Assumptions Star.distinguish.
Print Assumptions Star.cached.
