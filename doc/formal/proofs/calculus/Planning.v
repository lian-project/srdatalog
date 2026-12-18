From Stdlib Require Import List PeanoNat Lia Sorting.Permutation.
From Calculus Require Import Alternatives Symbolic Parameters Outcomes Requests.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The list presents a finite set by membership. Concatenate presentations
   during composition and visit each distinct identity only at quotation.
   Local work, in contrast, is incurred at every occurrence. *)
Definition Work (K : Type) := (nat * list K)%type.
Definition zero {K} : Work K := (0, []).
Definition combine {K} (x y : Work K) : Work K :=
  (fst x + fst y, snd x ++ snd y).

Theorem combine_assoc {K} (x y z : Work K) :
  combine (combine x y) z = combine x (combine y z).
Proof. unfold combine. cbn. now rewrite app_assoc, Nat.add_assoc. Qed.

Theorem combine_identity {K} (x : Work K) : combine zero x = x /\ combine x zero = x.
Proof. destruct x. unfold combine, zero. cbn. now rewrite app_nil_r, Nat.add_0_r. Qed.

Theorem combine_union {K} (x y : Work K) k :
  In k (snd (combine x y)) <-> In k (snd x) \/ In k (snd y).
Proof. apply in_app_iff. Qed.

Section Quotation.
  Context {K : Type} (dec : forall x y : K, {x=y}+{x<>y}) (quote : K -> nat).
  Definition total (w : Work K) :=
    fst w + list_sum (map quote (nodup dec (snd w))).

  Theorem total_extensional (x y : Work K) : fst x = fst y ->
    (forall k, In k (snd x) <-> In k (snd y)) -> total x = total y.
  Proof.
    intros L U. unfold total. rewrite L. f_equal.
    assert (P : Permutation (nodup dec (snd x)) (nodup dec (snd y))).
    { apply NoDup_Permutation; try apply NoDup_nodup. intro k. now rewrite !nodup_In. }
    pose proof (Permutation_map quote P) as Q. clear P L U.
    unfold list_sum. induction Q; cbn [fold_right]; lia.
  Qed.

  (* This marginal law includes both a fresh charge and a repeated use.
     In particular, repeated local work is not deduplicated with the key. *)
  Theorem charge_once k n (w : Work K) :
    total (combine (n,[k]) w) = n + total w +
      (if in_dec dec k (snd w) then 0 else quote k).
  Proof.
    unfold total, combine, list_sum. cbn [fst snd app nodup].
    destruct (in_dec dec k (snd w)); cbn [map fold_right]; lia.
  Qed.
End Quotation.

(* The mathematical algebra never wraps. A bounded quote that cannot be
   represented supplies no price, not a cheap candidate. *)
Definition bounded (limit n : nat) := if n <=? limit then Some n else None.
Theorem bounded_exact limit n :
  (n <= limit -> bounded limit n = Some n) /\ (limit < n -> bounded limit n = None).
Proof.
  unfold bounded. destruct (n <=? limit) eqn:H;
    [apply Nat.leb_le in H|apply Nat.leb_gt in H]; split; intros; try reflexivity; lia.
Qed.

(* Alternatives.flatMap is dependent sequencing: every continuation can
   offer its own nonempty space. Only the ordered leaves are observable to
   the policy. They specify the iterator, not a required allocation. *)
Fixpoint leaves {A} (s : Choices A) : list A :=
  match s with offer x => [x] | either l r => leaves l ++ leaves r end.
Fixpoint first {A} (s : Choices A) : A :=
  match s with offer x => x | either l _ => first l end.
Lemma nonempty {A} (s : Choices A) : leaves s = first s :: tl (leaves s).
Proof. induction s; cbn; [reflexivity|]. rewrite IHs1. reflexivity. Qed.

Theorem bind_order {A B} (s : Choices A) (f : A -> Choices B) :
  leaves (flatMap s f) = flat_map (fun x => leaves (f x)) (leaves s).
Proof. induction s; cbn; [now rewrite app_nil_r|now rewrite IHs1, IHs2, flat_map_app]. Qed.

Theorem bind_laws {A B C} (s : Choices A) (x : A) (f : A -> Choices B) (g : B -> Choices C) :
  flatMap (offer x) f = f x /\ flatMap s offer = s /\
  flatMap (flatMap s f) g = flatMap s (fun a => flatMap (f a) g).
Proof.
  split; [reflexivity|]. induction s as [a|l [L F] r [R G]]; cbn; [now split|].
  now rewrite L, R, F, G.
Qed.

(* A checked pin replaces the entire offered domain, not just its head.
   The policy does not decide whether a supplied value is legal. *)
Definition pin {A} (p : option A) (s : Choices A) :=
  match p with None => s | Some x => offer x end.

(* Expose a local family without first selecting a winner. The implementation
   chooses a canonical domain order and removes duplicates. Only membership,
   uniqueness of labels and decoding on that finite domain are required. *)
Section Named.
  Context {A K V : Type} (site : K) (label : A -> V) (decode : V -> A).
  Definition named (domain : list A) : @Tree K V A :=
    match domain with
    | [x] => result x
    | _ => parameter site (map label domain) (fun v => result (decode v))
    end.
  Definition address (domain : list A) x :=
    match domain with [y] => [] | _ => [(site,label x)] end.

  Context (s : Choices A) (domain : list A)
    (members : forall x, In x domain <-> In x (leaves s))
    (unique : NoDup (map label domain))
    (inverse : forall x, In x domain -> decode (label x) = x).

  Lemma named_nonempty : domain <> [].
  Proof.
    intro D. pose proof (members (first s)) as H.
    rewrite D, (nonempty s) in H. simpl in H. tauto.
  Qed.

  Theorem named_valid : valid (named domain).
  Proof.
    pose proof named_nonempty as H.
    destruct domain as [|x [|y ys]]; [contradiction|exact I|].
    split; [discriminate|]. split; [exact unique|]. intros; exact I.
  Qed.

  Theorem named_exact r x : In (r,x) (paths (named domain)) <->
      In x (leaves s) /\ r = address domain x.
  Proof.
    rewrite <- members. unfold named, address.
    pose proof named_nonempty as H.
    destruct domain as [|a [|b xs]]; [contradiction| |].
    - cbn. split.
      + intros [D|[]]. injection D as <- <-. auto.
      + intros [[->|[]] ->]. auto.
    - cbn [paths]. rewrite in_flat_map. split.
      + intros [v [V' D]]. apply in_map_iff in V' as [y [<- Y]].
        cbn in D. destruct D as [D|[]]. rewrite (inverse y Y) in D.
        injection D as <- <-. auto.
      + intros [X ->]. exists (label x). split; [now apply in_map|].
        cbn. rewrite (inverse x X). auto.
  Qed.
End Named.

(* A local policy is NOT Outcomes.minimum: a missing estimate cannot be
   ordered against a known one. Fold left over the entire enumeration;
   independently ranking the two children would hide known alternatives
   behind an unknown first offer in the right child. *)
Section Ranking.
  Context {A C : Type} (less : C -> C -> bool) (price : A -> option C).
  Definition cheaper (y x : A) :=
    match price y, price x with Some b, Some a => less b a | _, _ => false end.
  Definition step (x y : A) := if cheaper y x then y else x.
  Definition scan (x : A) (xs : list A) := fold_left step xs x.
  Definition rank (s : Choices A) := scan (first s) (tl (leaves s)).

  Theorem pinned x (s : Choices A) : rank (pin (Some x) s) = x.
  Proof. reflexivity. Qed.

  Theorem unknown_incumbent x xs : price x = None -> scan x xs = x.
  Proof.
    intro P. unfold scan. induction xs as [|y ys IH]; [reflexivity|].
    assert (E : step x y = x).
    { unfold step, cheaper. rewrite P. now destruct (price y). }
    cbn [fold_left]. now rewrite E.
  Qed.

  Theorem unknown_alternative x ys z zs : price z = None ->
    scan x (ys ++ z :: zs) = scan x (ys ++ zs).
  Proof.
    intro P. unfold scan. rewrite !fold_left_app. cbn [fold_left].
    unfold step, cheaper. now rewrite P.
  Qed.

  Lemma scan_member x xs : In (scan x xs) (x::xs).
  Proof.
    unfold scan. revert x. induction xs as [|y ys IH]; intro x; [now left|].
    cbn [fold_left]. specialize (IH (step x y)). destruct IH as [E|H]; [|now right; right].
    rewrite <- E. unfold step. destruct (cheaper y x); [now right; left|now left].
  Qed.

  Theorem rank_member s : In (rank s) (leaves s).
  Proof. rewrite nonempty. apply scan_member. Qed.

  Theorem ranked_bind {B} (s : Choices B) (f : B -> Choices A) :
    exists b, In b (leaves s) /\ In (rank (flatMap s f)) (leaves (f b)).
  Proof. pose proof (rank_member (flatMap s f)) as H. rewrite bind_order, in_flat_map in H. exact H. Qed.

  Hypothesis trans : forall a b c, less a b = true -> less b c = true -> less a c = true.
  Lemma cheaper_trans x y z : cheaper x y = true -> cheaper y z = true -> cheaper x z = true.
  Proof.
    unfold cheaper. destruct (price x), (price y), (price z); try discriminate; eauto.
  Qed.

  (* A strict improvement over x is distinct in price from every earlier
     rejected offer. No total-order hypothesis is needed, even for ties. *)
  Definition passed (w y : A) := cheaper y w = false /\ price y <> price w.
  Lemma rejected x y w : cheaper y x = false -> cheaper w x = true -> passed w y.
  Proof.
    intros Y W. split.
    - destruct (cheaper y w) eqn:E; [|reflexivity]. now rewrite (cheaper_trans y w x E W) in Y.
    - intro E. unfold cheaper in Y, W. now rewrite E, W in Y.
  Qed.

  Hypothesis strict : forall a, less a a = false.
  Lemma self x : cheaper x x = false.
  Proof. unfold cheaper. destruct (price x); [apply strict|reflexivity]. Qed.
  Theorem stable_scan x xs : let w := scan x xs in
    (w = x /\ Forall (fun y => cheaper y w = false) xs) \/
    (cheaper w x = true /\ exists p q, xs = p ++ w :: q /\
      Forall (passed w) p /\ Forall (fun y => cheaper y w = false) q).
  Proof.
    unfold scan. revert x. induction xs as [|y ys IH]; intro x; [left; split; constructor|].
    cbn [fold_left]. change (step x y) with (if cheaper y x then y else x).
    destruct (cheaper y x) eqn:Y.
    - destruct (IH y) as [[E F]|[W [p [q [D [P Q]]]]]].
      + right. rewrite E in F |- *. split; [exact Y|]. exists [],ys. now repeat split; try constructor.
      + right. split; [eapply cheaper_trans; eauto|]. exists (y::p),q.
        split; [now rewrite D at 1|]. split; [|exact Q]. constructor; [|exact P].
        apply (rejected y y); [apply self|exact W].
    - destruct (IH x) as [[E F]|[W [p [q [D [P Q]]]]]].
      + left. rewrite E in F |- *. split; [reflexivity|now constructor].
      + right. split; [exact W|]. exists (y::p),q. split; [now rewrite D at 1|].
        split; [|exact Q]. constructor; [now apply (rejected x)|exact P].
  Qed.

  Theorem stable_rank s : let w := rank s in
    (w = first s \/ cheaper w (first s) = true) /\
    exists p q, leaves s = p ++ w :: q /\
      Forall (passed w) p /\ Forall (fun y => cheaper y w = false) q.
  Proof.
    pose proof (stable_scan (first s) (tl (leaves s))) as H. fold (rank s) in H.
    destruct H as [[E F]|[W [p [q [D [P Q]]]]]].
    - split; [now left|]. exists [], (tl (leaves s)).
      split; [cbn [app]; rewrite E; apply nonempty|split; [constructor|exact F]].
    - split; [now right|]. exists (first s :: p),q.
      split; [rewrite (nonempty s) at 1; now rewrite D|].
      split; [|exact Q]. constructor; [apply (rejected (first s)); [apply self|exact W]|exact P].
  Qed.
End Ranking.

Definition select {A} (price : A -> option nat) (s : Choices A) := rank Nat.ltb price s.

(* For natural quotes a known incumbent yields the first priced minimum.
   Unpriced entries can occur on either side but cannot be the witness. *)
Theorem first_minimum {A} (price : A -> option nat) (s : Choices A) n :
  price (first s) = Some n -> let w := select price s in
  exists m p q, price w = Some m /\ leaves s = p ++ w :: q /\
    Forall (fun y => forall k, price y = Some k -> m < k) p /\
    Forall (fun y => forall k, price y = Some k -> m <= k) q.
Proof.
  intro H.
  assert (T : forall a b c, (a <? b) = true -> (b <? c) = true -> (a <? c) = true).
  { intros a b c. rewrite !Nat.ltb_lt. lia. }
  destruct (stable_rank Nat.ltb price T Nat.ltb_irrefl s) as [W [p [q [D [P Q]]]]].
  unfold select. set (w := rank Nat.ltb price s) in *.
  assert (M : exists m, price w = Some m).
  { destruct W as [->|W]; [now exists n|]. unfold cheaper in W.
    destruct (price w); [eauto|discriminate]. }
  destruct M as [m M]. exists m,p,q. split; [exact M|]. split; [exact D|].
  rewrite Forall_forall in P, Q. split; apply Forall_forall; intros y I k K.
  - destruct (P y I) as [L N]. unfold cheaper in L. rewrite K, M in L.
    apply Nat.ltb_ge in L. assert (k <> m) by congruence. lia.
  - specialize (Q y I). unfold cheaper in Q. rewrite K, M in Q. now apply Nat.ltb_ge.
Qed.

(* A checked search has a different contract from a local comparison. It
   propagates errors, drops ineligible rows, and uses the full cost/receipt
   ordering. Establish provenance in the reverse direction to collected. *)
Section Provenance.
  Context {R X C E : Type} (eligible : X -> bool + E) (price : X -> C + E)
          (before : C * R -> C * R -> bool).
  Lemma assessed (b : R) r c k x :
    Outcomes.assess eligible price b r = inl (Some (c,k,x)) ->
    (b,r) = (k,inl x) /\ eligible x = inl true /\ price x = inl c.
  Proof.
    destruct r as [y|]; [|discriminate]. cbn [Outcomes.assess].
    destruct (eligible y) as [[|]|] eqn:H; try discriminate.
    destruct (price y) eqn:P; [|discriminate]. intro D. injection D as <- <- <-. auto.
  Qed.

  Lemma origin rows l c (b : R) x : Outcomes.collect eligible price rows = inl l ->
    In (c,b,x) l -> In (b,inl x) rows /\ eligible x = inl true /\ price x = inl c.
  Proof.
    revert l. induction rows as [|[k r] rows IH]; intros l D H; cbn [Outcomes.collect] in D.
    - injection D as <-. contradiction.
    - destruct (Outcomes.assess eligible price k r) as [[a|]|] eqn:A; try discriminate.
      + destruct (Outcomes.collect eligible price rows) as [tail|] eqn:T; [|discriminate].
        injection D as <-. destruct H as [->|H].
        * destruct (assessed k r c b x A) as [B L]. split; [now left|exact L].
        * destruct (IH tail eq_refl H). split; [now right|assumption].
      + destruct (IH l D H). split; [now right|assumption].
  Qed.

  Lemma minimum_member (l : list (C * R * X)) a :
    Outcomes.minimum before l = Some a -> In a l.
  Proof.
    induction l as [|y l IH]; [discriminate|]. cbn [Outcomes.minimum].
    destruct (Outcomes.minimum before l) as [z|]; [destruct (before (fst y) (fst z))|];
      intro D; injection D as <-; [now left|right; now apply IH|now left].
  Qed.

  Theorem selection_origin rows c b x : Outcomes.select eligible price before rows = inl (Some (c,b,x)) ->
    In (b,inl x) rows /\ eligible x = inl true /\ price x = inl c.
  Proof.
    unfold Outcomes.select. destruct (Outcomes.collect eligible price rows) eqn:L; [|discriminate].
    intro D. injection D as D. eapply origin; [exact L|now apply minimum_member].
  Qed.
End Provenance.

(* Neither the receipt nor the price escapes into the emitter. The outer
   option distinguishes no match from a matching but unlowerable plan;
   a checked failure remains a failure rather than triggering a fallback. *)
Section Residual.
  Context {X Data A : Type} (project : X -> Data) (emit : Data -> option A).
  Definition residualize {C R E : Type} (picked : option (C * R * X) + E) : option (option A) + E :=
    match picked with
    | inr e => inr e | inl None => inl None
    | inl (Some (_,_,x)) => inl (Some (emit (project x))) end.

  Theorem residual_failures {C R E} (picked : option (C * R * X) + E) :
    (residualize picked = inl None <-> picked = inl None) /\
    (forall e, residualize picked = inr e <-> picked = inr e).
  Proof. destruct picked as [[[[c b] x]|]|]; cbn [residualize]; intuition congruence. Qed.
  Theorem emit_exact {C R E} (picked : option (C * R * X) + E) out :
    residualize picked = inl (Some out) <->
    exists c b x, picked = inl (Some (c,b,x)) /\ emit (project x) = out.
  Proof.
    split.
    - destruct picked as [[[[c b] x]|]|]; try discriminate.
      intro H. injection H as <-. now exists c,b,x.
    - intros [c [b [x [-> <-]]]]. reflexivity.
  Qed.

  Theorem residual_identity {C R E} (c d : C) (b r : R) (x y : X) :
    project x = project y ->
    residualize (E:=E) (inl (Some (c,b,x))) = residualize (inl (Some (d,r,y))).
  Proof. intro H. cbn [residualize]. now rewrite H. Qed.

  Context {K V E : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b}) (t : @Tree K V (X + E)).
  Local Notation Receipt := (list (K * V)).
  Definition emit_outcome (r : X + E) : option A + E :=
    match r with inl x => inl (emit (project x)) | inr e => inr e end.
  Definition replay := Symbolic.thenDo (interpret ke ve t) (fun r => Some (emit_outcome r)).

  Theorem replay_exact b out : Symbolic.exact replay b out <->
    exists r, Symbolic.exact (interpret ke ve t) b r /\ emit_outcome r = out.
  Proof.
    unfold Symbolic.exact, replay. cbn [Symbolic.thenDo Symbolic.resolve]. split.
    - intros [N [ks [H P]]]. destruct (Symbolic.resolve _ (interpret ke ve t) b) as [[r js]|] eqn:D;
        [|discriminate]. injection H as <- <-. exists r. split; [split; [exact N|now exists js]|reflexivity].
    - intros [r [[N [ks [H P]]] <-]]. split; [exact N|]. exists ks. now rewrite H.
  Qed.

  Context {C : Type} (eligible : X -> bool + E) (price : X -> C + E)
    (before : C * Receipt -> C * Receipt -> bool).
  Definition choose_checked pins := Outcomes.select eligible price before (Outcomes.restrict ke ve pins t).

  (* Unique keys are checked separately. Any serialization order of that
     receipt replays the selected artifact, even when its emission fails. *)
  Theorem selected_replay pins c b x : choose_checked pins = inl (Some (c,b,x)) ->
    NoDup (map fst b) -> incl pins b /\ eligible x = inl true /\ price x = inl c /\
    forall b', Permutation b b' -> Symbolic.exact (interpret ke ve t) b' (inl x) /\
      forall out, Symbolic.exact replay b' out <-> out = inl (emit (project x)).
  Proof.
    intros H N. destruct (selection_origin eligible price before _ c b x H) as [I [L P]].
    apply Outcomes.restricted_path in I as [I B].
    split; [exact B|]. split; [exact L|]. split; [exact P|]. intros b' M.
    assert (T : Symbolic.exact (interpret ke ve t) b' (inl x)).
    { apply Parameters.enumeration_exact. split; [exact (Permutation_NoDup (Permutation_map fst M) N)|].
      now exists b. }
    split; [exact T|]. intro out. rewrite replay_exact. split.
    - intros [r [[_ [ks [F _]]] <-]]. destruct T as [_ [js [G _]]].
      rewrite G in F. injection F as <- _. reflexivity.
    - intro D. exists (inl x). now split; [exact T|symmetry].
  Qed.

  Theorem published_replay pins out :
    (forall b r, In (b,r) (paths t) -> NoDup (map fst b)) ->
    residualize (choose_checked pins) = inl (Some out) ->
    exists c b x, incl pins b /\ eligible x = inl true /\ price x = inl c /\
      Symbolic.exact (interpret ke ve t) b (inl x) /\ Symbolic.exact replay b (inl out).
  Proof.
    intros U H. apply emit_exact in H as [c [b [x [W F]]]].
    destruct (selection_origin eligible price before _ c b x W) as [I _].
    apply Outcomes.restricted_path in I as [I _].
    destruct (selected_replay pins c b x W (U _ _ I)) as [B [L [P R]]].
    destruct (R b (Permutation_refl b)) as [T O].
    exists c,b,x. split; [exact B|]. split; [exact L|]. split; [exact P|].
    split; [exact T|]. apply O. now rewrite F.
  Qed.

  (* A wire codec need not be trusted: interpret the exact path again, test
     eligibility again, and compare both observations of the new residual.
     Equality here is equality of observations, not injectivity of a digest. *)
  Context {I O : Type} (identify : A -> I * O).
  Definition verify_receipt b i o a :=
    exists x, Symbolic.exact (interpret ke ve t) b (inl x) /\
      eligible x = inl true /\ emit (project x) = Some a /\ identify a = (i,o).

  Theorem receipt_exact pins c b x b' i o a :
    choose_checked pins = inl (Some (c,b,x)) -> NoDup (map fst b) ->
    Permutation b b' ->
    (verify_receipt b' i o a <-> emit (project x) = Some a /\ identify a = (i,o)).
  Proof.
    intros W N P.
    destruct (selected_replay pins c b x W N) as [_ [L [_ R]]].
    destruct (R b' P) as [T H]. split.
    - intros [y [Y [_ [M D]]]]. split; [|exact D].
      assert (F : Symbolic.exact replay b' (inl (Some a))).
      { apply replay_exact. exists (inl y). split; [exact Y|]. cbn [emit_outcome]. now rewrite M. }
      apply H in F. congruence.
    - intros [M D]. exists x. auto.
  Qed.
End Residual.

(* Small executable instances for the independent Rust comparison. *)
Definition bill (xs : list (nat * list nat)) := total Nat.eq_dec S (fold_right combine zero xs).
Fixpoint offers {A} (x : A) (xs : list A) :=
  match xs with [] => offer x | y::ys => either (offer x) (offers y ys) end.
Definition winner (x : nat * option nat) (xs : list (nat * option nat)) :=
  fst (select snd (offers x xs)).
Definition dependent := leaves (flatMap (either (offer 1) (offer 2))
  (fun n => either (offer (10*n)) (offer (10*n+1)))).
Definition publish (pins : list (nat * nat)) : option (option nat) + unit :=
  residualize (fun n => n) (fun n => if n =? 32 then Some (2*n) else None) (Requests.best pins).

Print Assumptions combine_assoc.
Print Assumptions combine_identity.
Print Assumptions combine_union.
Print Assumptions total_extensional.
Print Assumptions charge_once.
Print Assumptions bounded_exact.
Print Assumptions nonempty.
Print Assumptions bind_order.
Print Assumptions bind_laws.
Print Assumptions named_valid.
Print Assumptions named_exact.
Print Assumptions pinned.
Print Assumptions unknown_incumbent.
Print Assumptions unknown_alternative.
Print Assumptions scan_member.
Print Assumptions rank_member.
Print Assumptions ranked_bind.
Print Assumptions cheaper_trans.
Print Assumptions rejected.
Print Assumptions self.
Print Assumptions stable_scan.
Print Assumptions stable_rank.
Print Assumptions first_minimum.
Print Assumptions assessed.
Print Assumptions origin.
Print Assumptions minimum_member.
Print Assumptions selection_origin.
Print Assumptions residual_failures.
Print Assumptions emit_exact.
Print Assumptions residual_identity.
Print Assumptions replay_exact.
Print Assumptions selected_replay.
Print Assumptions published_replay.
Print Assumptions receipt_exact.
