From Stdlib Require Import List PeanoNat Lia Sorting.Permutation Sorting.Sorted.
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

(* One row per iterator occurrence, including the result of that call to
   FnMut. A function A -> V as input would assume away inconsistent labels.
   The same lookup supplies the two directions of the checked table. *)
Section Lookup.
  Context {T X : Type} (key : T -> X) (eq : forall a b : X, {a=b}+{a<>b}).
  Definition consistent (xs : list T) :=
    forall p q, In p xs -> In q xs -> key p = key q -> p = q.
  Definition lookup_row x (xs : list T) :=
    find (fun p => if eq (key p) x then true else false) xs.
  Lemma lookup_hit x xs p : lookup_row x xs = Some p -> In p xs /\ key p = x.
  Proof.
    unfold lookup_row. intro H. apply find_some in H as [I H].
    destruct (eq (key p) x); [now split|discriminate].
  Qed.
  Lemma lookup_miss x xs : lookup_row x xs = None -> ~ In x (map key xs).
  Proof.
    unfold lookup_row. intros H I. apply in_map_iff in I as [p [<- I]].
    apply (find_none _ _ H) in I. destruct (eq (key p) (key p)); congruence.
  Qed.
  Lemma lookup_exact xs : NoDup (map key xs) ->
    forall p, In p xs -> lookup_row (key p) xs = Some p.
  Proof.
    unfold lookup_row. induction xs as [|q xs IH]; [intros _ p []|].
    intros N p I. inversion_clear N as [|? ? F U]. cbn [find].
    destruct (eq (key q) (key p)) as [E|E]; destruct I as [D|I].
    - now rewrite D.
    - exfalso. apply F. rewrite E. now apply in_map.
    - congruence.
    - now apply IH.
  Qed.
  Lemma unique_keys xs : NoDup (map key xs) -> consistent xs.
  Proof.
    intros N p q P Q E. pose proof (lookup_exact xs N p P) as H.
    now rewrite E, (lookup_exact xs N q Q) in H; injection H.
  Qed.
  Lemma consistent_keys xs : NoDup xs -> consistent xs -> NoDup (map key xs).
  Proof.
    induction 1 as [|p xs F U IH]; intro C; [constructor|]. constructor.
    - intro H. apply in_map_iff in H as [q [E I]].
      assert (D : q = p) by (apply C; auto using in_eq, in_cons). now subst.
    - apply IH. intros a b A B. apply C; now right.
  Qed.
End Lookup.

Section NamedOffers.
  Context {A V K : Type} (ae : forall a b : A, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b}) (le : V -> V -> bool)
    (site_ok : K -> bool) (label_ok : V -> bool) (site : K).
  Local Notation Row := (A * V)%type.

  (* Scan left to right. The table of first occurrences is kept in reverse
     until canonicalization; lookup by value is unique at every step. *)
  Fixpoint gather (seen xs : list Row) : option (list Row) :=
    match xs with
    | [] => Some seen
    | p :: rest =>
        if label_ok (snd p) then
          match lookup_row fst ae (fst p) seen with
          | None => gather (p::seen) rest
          | Some old => if ve (snd old) (snd p) then gather seen rest else None
          end
        else None
    end.

  Lemma gather_sound xs seen d : NoDup (map fst seen) -> gather seen xs = Some d ->
    NoDup (map fst d) /\ (forall p, In p d <-> In p seen \/ In p xs) /\
    (forall p, In p xs -> label_ok (snd p) = true).
  Proof.
    revert seen. induction xs as [|p xs IH]; intros seen N H; cbn [gather] in H.
    - injection H as <-. split; [exact N|]. cbn. tauto.
    - destruct (label_ok (snd p)) eqn:L; [|discriminate].
      destruct (lookup_row fst ae (fst p) seen) as [q|] eqn:F.
      + destruct (ve (snd q) (snd p)) as [E|]; [|discriminate].
        apply lookup_hit in F as [I D]. assert (q = p) by (destruct p,q; cbn in *; congruence).
        subst q. destruct (IH seen N H) as [U [M O]]. split; [exact U|]. split.
        * intro a. rewrite M. cbn [In]. intuition congruence.
        * intros a [<-|J]; auto.
      + apply lookup_miss in F. assert (U : NoDup (map fst (p::seen))) by now constructor.
        destruct (IH _ U H) as [D [M O]]. split; [exact D|]. split.
        * intro a. rewrite M. cbn [In]. tauto.
        * intros a [<-|J]; auto.
  Qed.

  Lemma gather_complete (rows : list Row) :
    (forall p, In p rows -> label_ok (snd p) = true) -> consistent fst rows ->
    forall xs seen, incl xs rows -> incl seen rows -> exists d, gather seen xs = Some d.
  Proof.
    intros L C xs. induction xs as [|p xs IH]; intros seen X S; [now exists seen|].
    assert (P : In p rows) by (apply X; now left).
    assert (T : incl xs rows) by (intros a I; apply X; now right).
    cbn [gather]. rewrite (L p P). destruct (lookup_row fst ae (fst p) seen) as [q|] eqn:F.
    - apply lookup_hit in F as [I D]. assert (q = p) by (apply C; auto).
      subst q. destruct (ve (snd p) (snd p)); [now apply IH|contradiction].
    - apply IH; [exact T|]. intros a [<-|I]; auto.
  Qed.

  (* A BTreeMap's observable operations here are key count and ordered
     traversal. Count distinct labels only AFTER collapsing equal offers. *)
  Definition distinct (vs : list V) := length (nodup ve vs) =? length vs.
  Lemma distinct_exact vs : distinct vs = true <-> NoDup vs.
  Proof.
    unfold distinct. rewrite Nat.eqb_eq. split.
    - intro H. apply NoDup_incl_NoDup with (l:=nodup ve vs); [apply NoDup_nodup|lia|].
      intros x I. now apply nodup_In in I.
    - intro H. now rewrite (nodup_fixed_point ve H).
  Qed.
  Fixpoint place (p : Row) (d : list Row) :=
    match d with
    | [] => [p]
    | q::qs => if le (snd p) (snd q) then p::d else q::place p qs
    end.
  Definition canonical := fold_right place [].
  Lemma place_perm p d : Permutation (p::d) (place p d).
  Proof.
    induction d as [|q qs IH]; [reflexivity|]. cbn [place].
    destruct (le (snd p) (snd q)); [reflexivity|].
    eapply Permutation_trans; [apply perm_swap|now apply perm_skip].
  Qed.
  Lemma canonical_perm d : Permutation d (canonical d).
  Proof.
    induction d as [|p d IH]; [reflexivity|].
    eapply Permutation_trans; [apply perm_skip; exact IH|apply place_perm].
  Qed.
  Definition precedes (p q : Row) := le (snd p) (snd q) = true.
  Lemma canonical_sorted
    (total : forall a b, le a b = false -> le b a = true)
    (trans : forall a b c, le a b = true -> le b c = true -> le a c = true) d :
    StronglySorted precedes (canonical d).
  Proof.
    unfold canonical. induction d as [|p d IH]; [constructor|]. cbn [fold_right].
    induction IH as [|q qs S IH F]; [repeat constructor|]. cbn [place].
    destruct (le (snd p) (snd q)) eqn:E.
    - constructor; [now constructor|]. constructor; [exact E|].
      eapply Forall_impl; [|exact F]. intros a H. eapply trans; eauto.
    - constructor; [exact IH|]. apply Forall_forall. intros a H.
      apply (Permutation_in _ (Permutation_sym (place_perm p qs))) in H.
      destruct H as [<-|I]; [now apply total|now apply Forall_forall with (x:=a) in F].
  Qed.

  Definition prepare (s : Choices Row) :=
    if site_ok site then
      match gather [] (leaves s) with
      | Some d => if distinct (map snd d) then Some (canonical d) else None
      | None => None
      end
    else None.
  Definition admissible (s : Choices Row) :=
    site_ok site = true /\ (forall p, In p (leaves s) -> label_ok (snd p) = true) /\
    consistent fst (leaves s) /\ consistent snd (leaves s).

  Theorem prepare_sound s d : prepare s = Some d ->
    d <> [] /\ (forall p, In p d <-> In p (leaves s)) /\
    NoDup (map fst d) /\ NoDup (map snd d).
  Proof.
    unfold prepare. destruct (site_ok site); [|discriminate].
    destruct (gather [] (leaves s)) as [xs|] eqn:G; [|discriminate].
    destruct (distinct (map snd xs)) eqn:D; [|discriminate]. intro H. injection H as <-.
    destruct (gather_sound _ [] _ (NoDup_nil _) G) as [U [M _]].
    pose proof (canonical_perm xs) as P.
    assert (E : forall p, In p (canonical xs) <-> In p (leaves s)).
    { intro p. rewrite <- P, M. cbn [In]. tauto. }
    split; [|split; [exact E|]].
    - intro Z. pose proof (E (first s)) as F. rewrite Z, (nonempty s) in F. cbn in F. tauto.
    - split; [exact (Permutation_NoDup (Permutation_map fst P) U)|].
      exact (Permutation_NoDup (Permutation_map snd P) (proj1 (distinct_exact _) D)).
  Qed.

  Theorem prepare_exact s : (exists d, prepare s = Some d) <-> admissible s.
  Proof.
    split.
    - intros [d H]. destruct (prepare_sound _ _ H) as [_ [M [U N]]].
      unfold prepare in H. destruct (site_ok site) eqn:S; [|discriminate].
      destruct (gather [] (leaves s)) as [xs|] eqn:G; [|discriminate].
      destruct (gather_sound _ [] _ (NoDup_nil _) G) as [_ [_ L]].
      split; [exact S|]. split; [exact L|]. split; intros p q P Q.
      + apply (unique_keys fst ae d U); now apply M.
      + apply (unique_keys snd ve d N); now apply M.
    - intros [S [L [C J]]].
      destruct (gather_complete _ L C (leaves s) [] (incl_refl _) (incl_nil_l _)) as [d G].
      destruct (gather_sound _ [] _ (NoDup_nil _) G) as [U [M _]].
      assert (D : distinct (map snd d) = true).
      { apply distinct_exact, consistent_keys; [exact (NoDup_map_inv fst d U)|].
        intros p q P Q. apply M in P, Q. apply J; cbn in P,Q; tauto. }
      exists (canonical d). unfold prepare. now rewrite S, G, D.
  Qed.

  Theorem prepare_ordered
    (total : forall a b, le a b = false -> le b a = true)
    (trans : forall a b c, le a b = true -> le b c = true -> le a c = true) s d :
    prepare s = Some d -> StronglySorted precedes d.
  Proof.
    unfold prepare. destruct (site_ok site), (gather [] (leaves s)) as [xs|]; try discriminate.
    destruct (distinct (map snd xs)); [|discriminate].
    intro H. injection H as <-. now apply canonical_sorted.
  Qed.

  (* Default values only totalize functions off the finite domain. *)
  Definition encode (s : Choices Row) d x :=
    snd (match lookup_row fst ae x d with Some p => p | None => first s end).
  Definition decode_row (s : Choices Row) d v :=
    fst (match lookup_row snd ve v d with Some p => p | None => first s end).
  Definition expose s d := named site (encode s d) (decode_row s d) (map fst d).
  Definition checked_named s := option_map (expose s) (prepare s).

  Theorem named_accepts s : (exists t, checked_named s = Some t) <-> admissible s.
  Proof.
    unfold checked_named. rewrite <- prepare_exact.
    destruct (prepare s); cbn; split; intros [x H]; try discriminate; eauto.
  Qed.

  Theorem named_label_law s t x v y w :
    checked_named s = Some t -> In (x,v) (leaves s) -> In (y,w) (leaves s) ->
    (x = y <-> v = w).
  Proof.
    intros H P Q. destruct (proj1 (named_accepts s) (ex_intro _ t H)) as [_ [_ [C J]]].
    split; intro E; [pose proof (C _ _ P Q E)|pose proof (J _ _ P Q E)]; congruence.
  Qed.

  Theorem named_conflict s x v y w :
    In (x,v) (leaves s) -> In (y,w) (leaves s) ->
    (x = y /\ v <> w \/ x <> y /\ v = w) -> checked_named s = None.
  Proof.
    intros P Q C. destruct (checked_named s) as [t|] eqn:H; [|reflexivity].
    pose proof (named_label_law s t x v y w H P Q). tauto.
  Qed.

  Theorem named_repeated s x v :
    site_ok site = true -> label_ok v = true ->
    (forall p, In p (leaves s) -> p = (x,v)) -> checked_named s = Some (result x).
  Proof.
    intros S L R. assert (A' : admissible s).
    { split; [exact S|]. split; [intros p I; now rewrite (R p I)|].
      split; intros p q P Q _; now rewrite (R p P), (R q Q). }
    destruct (proj2 (prepare_exact s) A') as [d H].
    destruct (prepare_sound _ _ H) as [B [M [U _]]].
    unfold checked_named. rewrite H. destruct d as [|a d]; [contradiction|].
    assert (D : a = (x,v)) by (apply R, M; now left).
    destruct d as [|b d]; [now rewrite D|].
    assert (E : b = (x,v)) by (apply R, M; now right; left).
    inversion_clear U as [|? ? F _]. exfalso. apply F. left. now rewrite D, E.
  Qed.

  (* The ordered result, not just membership: one path per prepared row,
     with the value paired to its own label, not its position in the input. *)
  Theorem prepared_paths s d : prepare s = Some d ->
    paths (expose s d) =
      match d with
      | [p] => [([],fst p)]
      | _ => map (fun p => ([(site,snd p)],fst p)) d
      end.
  Proof.
    intro H. destruct (prepare_sound _ _ H) as [B [_ [U N]]].
    assert (R : forall xs, incl xs d ->
      flat_map (fun v => [([(site,v)],decode_row s d v)]) (map (encode s d) (map fst xs)) =
      map (fun p => ([(site,snd p)],fst p)) xs).
    { induction xs as [|p xs IH]; intro I; [reflexivity|].
      assert (P : In p d) by (apply I; now left).
      cbn [flat_map map app]. rewrite IH; [|intros q Q; apply I; now right].
      unfold encode, decode_row. rewrite (lookup_exact fst ae d U p P).
      cbn [snd]. now rewrite (lookup_exact snd ve d N p P). }
    specialize (R d (incl_refl _)).
    destruct d as [|p [|q xs]]; [contradiction|reflexivity|exact R].
  Qed.

  Definition values (s : Choices Row) := flatMap s (fun p => offer (fst p)).
  Lemma values_order s : leaves (values s) = map fst (leaves s).
  Proof. unfold values. induction s; cbn; [reflexivity|now rewrite IHs1, IHs2, map_app]. Qed.

  (* Discharge all the premises of named_valid and named_exact from
     the actual occurrence trace, without an externally supplied codec. *)
  Lemma prepared_codec s d : prepare s = Some d ->
    (forall x, In x (map fst d) <-> In x (leaves (values s))) /\
    NoDup (map (encode s d) (map fst d)) /\
    (forall x, In x (map fst d) -> decode_row s d (encode s d x) = x).
  Proof.
    intro H. destruct (prepare_sound _ _ H) as [_ [M [U N]]].
    assert (E : forall p, In p d -> encode s d (fst p) = snd p).
    { intros p P. unfold encode. now rewrite (lookup_exact fst ae d U p P). }
    split.
    - intro x. rewrite values_order, !in_map_iff. setoid_rewrite M. reflexivity.
    - split.
      + rewrite map_map. replace (map (fun p => encode s d (fst p)) d) with (map snd d); [exact N|].
        apply map_ext_in. intros p I. symmetry. now apply E.
      + intros x I. apply in_map_iff in I as [p [<- P]]. rewrite (E _ P).
        unfold decode_row. now rewrite (lookup_exact snd ve d N p P).
  Qed.

  Theorem checked_named_valid s t : checked_named s = Some t -> valid t.
  Proof.
    unfold checked_named. destruct (prepare s) as [d|] eqn:H; [|discriminate].
    intro T. injection T as <-. destruct (prepared_codec _ _ H) as [M [U I]].
    exact (named_valid site (encode s d) (decode_row s d) (values s) (map fst d) M U I).
  Qed.

  Theorem checked_named_exact s t r x : checked_named s = Some t ->
    (In (r,x) (paths t) <-> exists v, In (x,v) (leaves s) /\
      ((r = [] /\ forall p, In p (leaves s) -> fst p = x) \/
       (r = [(site,v)] /\ exists p, In p (leaves s) /\ fst p <> x))).
  Proof.
    unfold checked_named. destruct (prepare s) as [d|] eqn:H; [|discriminate].
    intro T. injection T as <-. destruct (prepared_codec _ _ H) as [M [N I]].
    destruct (prepare_sound _ _ H) as [B [P [U _]]].
    unfold expose. rewrite (named_exact site (encode s d) (decode_row s d)
      (values s) (map fst d) M N I), <- M.
    assert (E : forall v, In (x,v) (leaves s) -> encode s d x = v).
    { intros v V'. unfold encode. apply P in V'.
      pose proof (lookup_exact fst ae d U (x,v) V') as L. cbn [fst] in L. now rewrite L. }
    assert (R : In x (map fst d) <-> exists v, In (x,v) (leaves s)).
    { rewrite in_map_iff. split.
      - intros [[a v] [D Q]]. cbn in D. subst. exists v. now apply P.
      - intros [v Q]. exists (x,v). split; [reflexivity|now apply P]. }
    rewrite R. split.
    - intros [[v V'] ->]. exists v. split; [exact V'|]. unfold address. rewrite (E v V').
      destruct d as [|a [|b d]]; [contradiction| |].
      + left. split; [reflexivity|]. intros p Q. apply P in Q, V'.
        destruct Q as [<-|[]], V' as [D|[]]. now rewrite D.
      + right. split; [reflexivity|]. inversion_clear U as [|? ? F _].
        destruct (ae (fst a) x) as [D|D].
        * exists b. split; [apply P; now right; left|].
          intro J. apply F. left. congruence.
        * exists a. split; [apply P; now left|exact D].
    - intros [v [V' D]]. split; [now exists v|]. unfold address. rewrite (E v V').
      destruct d as [|a [|b d]]; [contradiction| |].
      + destruct D as [[-> _]|[_ [p [Q F]]]]; [reflexivity|].
        apply P in Q, V'. destruct Q as [<-|[]], V' as [D|[]]. now rewrite D in F.
      + destruct D as [[_ F]|[-> _]]; [|reflexivity]. inversion_clear U as [|? ? J _].
        exfalso. apply J. left. rewrite (F b), (F a); [reflexivity|apply P; now left|apply P; now right; left].
  Qed.
End NamedOffers.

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
(* Zero encodes an empty site or label; positive labels are lexical ranks. *)
Definition named_rows (site : nat) (x : nat * nat) (xs : list (nat * nat)) :=
  option_map paths (checked_named Nat.eq_dec Nat.eq_dec Nat.leb
    (Nat.ltb 0) (Nat.ltb 0) site (offers x xs)).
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
Print Assumptions gather_sound.
Print Assumptions gather_complete.
Print Assumptions distinct_exact.
Print Assumptions prepare_sound.
Print Assumptions prepare_exact.
Print Assumptions prepare_ordered.
Print Assumptions named_accepts.
Print Assumptions named_label_law.
Print Assumptions named_conflict.
Print Assumptions named_repeated.
Print Assumptions prepared_paths.
Print Assumptions prepared_codec.
Print Assumptions checked_named_valid.
Print Assumptions checked_named_exact.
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
