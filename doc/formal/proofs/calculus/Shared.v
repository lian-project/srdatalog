(* Lift a residual problem through the finite set of paid resources.
   The implementation charges online. The specification instead quotes
   the union of the entire trace once, using Planning.total. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Calculus Require Residual AtomOrder Planning.
Import ListNotations.
Unset Implicit Arguments.
Module R := Residual.
Module M := AtomOrder.

Section Sharing.
  Context {K : Type} (dec : forall x y : K, {x=y}+{x<>y}) (quote : K -> nat).
  Definition bill (ks : list K) := Planning.total dec quote (0,ks).
  Definition fee (paid : list K) k := if in_dec dec k paid then 0 else quote k.
  Lemma acquire paid k : bill (k :: paid) = bill paid + fee paid k.
  Proof. exact (Planning.charge_once dec quote k 0 (0,paid)). Qed.
  Lemma same_bill xs ys : (forall k, In k xs <-> In k ys) -> bill xs = bill ys.
  Proof. intro H. apply Planning.total_extensional; [reflexivity|exact H]. Qed.
  Lemma extension ds paid : bill paid <= bill (ds ++ paid).
  Proof. induction ds; [reflexivity|]. cbn [app]. rewrite acquire. lia. Qed.

  (* A bit denotes an identity in the supplied catalog. Duplicated catalog
     positions are harmless: activation sets every matching bit. *)
  Fixpoint empty (n : nat) : M.mask n := match n with
    | 0 => tt | S m => (false,empty m) end.
  Fixpoint selected (ks : list K) : M.mask (length ks) -> list K :=
    match ks with
    | [] => fun _ => []
    | k :: tail => fun b => let rest := selected tail (snd b) in
        if fst b then k :: rest else rest
    end.
  Fixpoint activate (ks : list K) (k : K) : M.mask (length ks) -> M.mask (length ks) :=
    match ks with
    | [] => fun _ => tt
    | h :: tail => fun b => (if dec k h then true else fst b,activate tail k (snd b))
    end.
  Lemma blank ks : selected ks (empty (length ks)) = [].
  Proof. induction ks; [reflexivity|exact IHks]. Qed.
  Lemma marked ks k b x : In x (selected ks (activate ks k b)) <->
      (k = x /\ In k ks) \/ In x (selected ks b).
  Proof.
    induction ks as [|h ks IH]; [cbn; tauto|]. destruct b as [bit rest].
    specialize (IH rest). cbn [activate selected fst snd In].
    destruct (dec k h) as [<-|N]; destruct bit; cbn [In]; rewrite IH; intuition congruence.
  Qed.

  Context {G : Type} (P : R.graph G) (need : G -> nat -> option K).
  Context (catalog prepaid : list K).
  Local Notation bits := (M.mask (length catalog)).
  Definition paid (b : bits) := prepaid ++ selected catalog b.
  Definition record_use b (r : option K) := match r with
    | None => b | Some k => activate catalog k b end.
  Definition admitted (k : K) := if in_dec dec k catalog then true else false.
  Definition allowed (r : option K) := match r with Some k => admitted k | None => true end.
  Definition marginal b (r : option K) := match r with Some k => fee (paid b) k | None => 0 end.
  Definition demand (r : option K) (ds : list K) := match r with Some k => k :: ds | None => ds end.
  Definition remaining paid0 ds := bill (ds ++ paid0) - bill paid0.

  Lemma first_use b r ds : allowed r = true ->
      remaining (paid b) (demand r ds) = marginal b r + remaining (paid (record_use b r)) ds.
  Proof.
    destruct r as [k|]; [|reflexivity]. unfold allowed,admitted.
    destruct (in_dec dec k catalog) as [I|]; [intros _|discriminate].
    set (next := paid (record_use b (Some k))).
    assert (H : forall x, In x next <-> k = x \/ In x (paid b)).
    { intro x. unfold next,paid,record_use. rewrite !in_app_iff, marked. tauto. }
    assert (A : bill next = bill (k :: paid b)) by (apply same_bill; exact H).
    assert (B : bill ((k :: ds) ++ paid b) = bill (ds ++ next)).
    { apply same_bill. intro x. rewrite !in_app_iff, H. cbn [In]. tauto. }
    unfold remaining. cbn [demand marginal]. rewrite B. rewrite acquire in A.
    pose proof (extension ds next). lia.
  Qed.

  Definition pair_eq (x y : G * bits) : {x=y}+{x<>y}.
  Proof. decide equality; [apply M.mask_eq|apply (R.equal P)]. Defined.
  Definition lifted : R.graph (G * bits) :=
    {| R.states := list_prod (R.states P) (M.masks (length catalog));
       R.equal := pair_eq;
       R.final := fun s => R.final P (fst s);
       R.moves := fun s => filter (fun i => allowed (need (fst s) i)) (R.moves P (fst s));
       R.advance := fun s i => (R.advance P (fst s) i,record_use (snd s) (need (fst s) i));
       R.charge := fun s i => R.charge P (fst s) i + marginal (snd s) (need (fst s) i) |}.
  Theorem state_count : length (R.states lifted) = length (R.states P) * 2 ^ length catalog.
  Proof.
    change (R.states lifted) with (list_prod (R.states P) (M.masks (length catalog))).
    induction (R.states P) as [|g gs IH]; [reflexivity|].
    cbn [list_prod]. rewrite length_app, length_map, M.state_count, IH. reflexivity.
  Qed.
  Definition start (g : G) := (g,empty (length catalog)).
  Definition solve g := R.plan lifted (start g).
  Fixpoint requests g xs := match xs with
    | [] => []
    | i :: rest => demand (need g i) (requests (R.advance P g i) rest)
    end.
  (* A missing catalog entry excludes the path, even if prepaid. No
     build can silently become free by dropping an unrepresented key. *)
  Definition price g xs paid0 :=
    let ds := requests g xs in
    if forallb admitted ds then option_map (fun w => w + remaining paid0 ds) (R.run P g xs)
    else None.
  Lemma accepted g b i : In i (R.moves lifted (g,b)) <->
      In i (R.moves P g) /\ allowed (need g i) = true.
  Proof. apply filter_In. Qed.
  Lemma all_admitted r ds : forallb admitted (demand r ds) = allowed r && forallb admitted ds.
  Proof. now destruct r. Qed.
  Theorem account g b xs : R.run lifted (g,b) xs = price g xs (paid b).
  Proof.
    unfold price. revert g b. induction xs as [|i xs IH]; intros g b.
    - cbn [R.run requests forallb]. change (R.final lifted (g,b)) with (R.final P g).
      destruct (R.final P g); [cbn [option_map]; unfold remaining; cbn [app]; now rewrite Nat.sub_diag|reflexivity].
    - cbn [R.run requests]. rewrite all_admitted.
      destruct (in_dec Nat.eq_dec i (R.moves lifted (g,b))) as [L|L].
      + apply accepted in L as [I A]. rewrite A. cbn [andb].
        destruct (in_dec Nat.eq_dec i (R.moves P g)); [|contradiction].
        change (R.advance lifted (g,b) i) with (R.advance P g i,record_use b (need g i)).
        change (R.charge lifted (g,b) i) with (R.charge P g i + marginal b (need g i)).
        rewrite IH, (first_use b _ _ A).
        destruct (forallb admitted (requests (R.advance P g i) xs)); [|reflexivity].
        destruct (R.run P (R.advance P g i) xs); [cbn [option_map]; f_equal; lia|reflexivity].
      + rewrite accepted in L. destruct (allowed (need g i)); [|reflexivity].
        destruct (in_dec Nat.eq_dec i (R.moves P g)); [tauto|].
        now destruct (forallb admitted (requests (R.advance P g i) xs)).
  Qed.
  Theorem quotation g xs : R.run lifted (start g) xs = price g xs prepaid.
  Proof. unfold start. rewrite account. unfold paid. now rewrite blank, app_nil_r. Qed.
  Theorem sound g d xs w : solve g = Some (d,(xs,w)) -> price g xs prepaid = Some w.
  Proof. intro E. rewrite <- quotation. exact (R.sound lifted (start g) d (xs,w) E). Qed.
  Hypothesis finite : forall g, In g (R.states P).
  Lemma exhaustive : forall s, In s (R.states lifted).
  Proof. intros [g b]. apply in_prod; [apply finite|apply M.complete]. Qed.
  Theorem minimum g d xs w : solve g = Some (d,(xs,w)) ->
      forall ys v, price g ys prepaid = Some v -> w <= v.
  Proof.
    intros W ys v V. rewrite <- quotation in V.
    exact (R.optimal lifted exhaustive (start g) d (xs,w) W ys v V).
  Qed.
  Theorem infeasible g : solve g = None <-> forall xs w, price g xs prepaid <> Some w.
  Proof.
    unfold solve. rewrite (R.impossible lifted exhaustive). split; intros H xs w;
      specialize (H xs w); [now rewrite quotation in H|now rewrite quotation].
  Qed.
End Sharing.

Print Assumptions marked.
Print Assumptions first_use.
Print Assumptions state_count.
Print Assumptions account.
Print Assumptions quotation.
Print Assumptions sound.
Print Assumptions minimum.
Print Assumptions infeasible.
