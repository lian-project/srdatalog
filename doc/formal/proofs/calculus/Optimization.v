From Stdlib Require Import List PeanoNat Bool Sorting.Permutation.
From Calculus Require Import Pipeline Contracts Symbolic Parameters Scoped Outcomes.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* Only generation branches. The continuation consumes the selected private
   artifact and checks the actual lowering, not a prediction of its result.
   A failed check is a terminal error, never an empty alternative. *)
Section Continuation.
  Context {S W I P B E : Type}
    (analyze : S -> W -> I -> P + E)
    (lower : I -> P -> B + E)
    (validate : S -> W -> P -> B -> unit + E).

  Definition finish s w i : B + E :=
    match analyze s w i with
    | inr e => inr e
    | inl p => match lower i p with
      | inr e => inr e
      | inl y => match validate s w p y with
        | inr e => inr e | inl _ => inl y end
      end
    end.

  Lemma finish_exact s w i y : finish s w i = inl y <->
      exists p, analyze s w i = inl p /\ lower i p = inl y /\ validate s w p y = inl tt.
  Proof.
    split.
    - unfold finish. destruct (analyze s w i) as [p|]; [|discriminate].
      destruct (lower i p) as [z|] eqn:L; [|discriminate].
      destruct (validate s w p z) as [[]|] eqn:V; [|discriminate].
      injection 1 as <-. exists p. auto.
    - intros [p [A [L V]]]. unfold finish. now rewrite A,L,V.
  Qed.
End Continuation.

(* An arbitrary scoring policy cannot manufacture a row. Membership needs
   no order laws and no hypothesis that the rows exhaust a design space. *)
Section Selection.
  Context {R X C E : Type} (eligible : X -> bool + E) (price : X -> C + E)
    (before : C * R -> C * R -> bool).

  Lemma selected_row rows c b y :
      select eligible price before rows = inl (Some (c,b,y)) ->
      In (b,inl y) rows /\ eligible y = inl true /\ price y = inl c.
  Proof.
    unfold select. destruct (collect eligible price rows) as [l|] eqn:L; [|discriminate].
    injection 1 as M.
    assert (H : In (c,b,y) l).
    { clear L. induction l as [|a l IH]; [discriminate|]. cbn [minimum] in M.
      destruct (minimum before l) as [d|]; [destruct (before (fst a) (fst d))|];
        [left; congruence|right; auto|left; congruence]. }
    clear M. revert l L H. induction rows as [|[k r] rows IH]; intros l L H.
    - injection L as <-. contradiction.
    - cbn [collect] in L. destruct (assess eligible price k r) as [[a|]|] eqn:D;
        [|destruct (IH l L H) as [J F]; split; [now right|exact F]|discriminate].
      destruct (collect eligible price rows) as [tail|]; [|discriminate].
      injection L as <-. destruct H as [->|H].
      + destruct r as [x|]; [|discriminate]. cbn [assess] in D.
        destruct (eligible x) as [[]|] eqn:A; try discriminate.
        destruct (price x) as [d|] eqn:P; [|discriminate].
        injection D as <- <- <-. split; [now left|auto].
      + destruct (IH tail eq_refl H) as [J F]. split; [now right|exact F].
  Qed.

  Theorem error_not_filtered rows b e answer : In (b,inr e) rows ->
      select eligible price before rows <> inl answer.
  Proof.
    intros H. unfold select. destruct (collect eligible price rows) as [l|] eqn:L; [|discriminate].
    destruct (collected eligible price rows l L b _ H) as [o [D _]]. discriminate.
  Qed.
End Selection.

Section Optimization.
  Context {S K V W P E : Type} {A I B : Stage S}
    (prepare : S -> artifact A -> W + E)
    (generate : S -> artifact A -> W -> @Tree K V (artifact I + E))
    (analyze : S -> W -> artifact I -> P + E)
    (lower : artifact I -> P -> artifact B + E)
    (validate : S -> W -> P -> artifact B -> unit + E).
  Local Notation Receipt := (list (K * V)).
  Local Notation check := (finish analyze lower validate).

  Definition search s x w : @Tree K V (artifact B + E) :=
    Outcomes.bind (generate s x w) (fun i => result (check s w i)).

  (* Preparation precedes all domains. A structural error has no tree and
     hence no receipt that pinning or replay could discard. *)
  Definition linked s x : @Tree K V (artifact B + E) + E :=
    match prepare s x with
    | inr e => inr e
    | inl w => inl (search s x w)
    end.

  Theorem preparation_error s x e : prepare s x = inr e -> linked s x = inr e.
  Proof. unfold linked. now intros ->. Qed.

  Lemma checked_path s x w b r :
      In (b,r) (paths (search s x w)) <->
      exists z, In (b,z) (paths (generate s x w)) /\
        match z with inl i => check s w i | inr e => inr e end = r.
  Proof.
    unfold search, Outcomes.bind. rewrite sequence_path. split.
    - intros [z [p [q [-> [G T]]]]]. exists z. destruct z; destruct T as [D|[]];
        injection D as <- <-; now rewrite app_nil_r.
    - intros [z [G <-]]. exists z,b,[]. rewrite app_nil_r. split; [reflexivity|].
      split; [exact G|destruct z; now left].
  Qed.

  Definition accepted s x b i p y := exists w,
    prepare s x = inl w /\ In (b,inl i) (paths (generate s x w)) /\
    analyze s w i = inl p /\ lower i p = inl y /\ validate s w p y = inl tt.

  (* Coverage of the generated tree, independently of any selection rule.
     Completeness of the generator for a desired class of IRs is a separate
     provider obligation; neither direction silently assumes it. *)
  Theorem coverage s x t b y : linked s x = inl t ->
      (In (b,inl y) (paths t) <-> exists i p, accepted s x b i p y).
  Proof.
    unfold linked. destruct (prepare s x) as [w|] eqn:H; [|discriminate].
    injection 1 as <-. rewrite checked_path. split.
    - intros [[i|] [G D]]; [|discriminate].
      apply finish_exact in D as [p F]. exists i,p,w. auto.
    - intros [i [p [v [R [G F]]]]]. assert (v = w) by congruence. subst v.
      exists (inl i). split; [exact G|]. apply finish_exact. now exists p.
  Qed.

  (* Equal specifications alone need not determine emitted code. For the
     same input and selected IR the witness and analysis are deterministic;
     neither receipts nor prices are arguments to lowering. *)
  Theorem same_ir {Code : Type} (emit : artifact B -> Code) s x b c i p q y z :
      accepted s x b i p y -> accepted s x c i q z ->
      p = q /\ y = z /\ emit y = emit z.
  Proof.
    intros [w [H [_ [D [L _]]]]] [v [J [_ [F [M _]]]]].
    assert (w = v) by congruence. subst v. assert (p = q) by congruence.
    subst q. repeat split; congruence.
  Qed.

  (* The provider relates different carriers, not just three independent
     predicates on the goal. The two measurements are semantic observations
     of artifacts; the price used by selection is not one of these laws. *)
  Context (enters : S -> artifact A -> artifact I -> Prop)
    (leaves : S -> artifact I -> artifact B -> Prop)
    (private_property : S -> artifact I -> P)
    (public_property : S -> artifact B -> P).

  Record Laws : Prop := {
    enter_preserves : forall s x i, realizes A s x -> enters s x i -> realizes I s i;
    leave_preserves : forall s i y, realizes I s i -> leaves s i y -> realizes B s y;
    analysis_sound : forall s x w i p, realizes A s x -> prepare s x = inl w ->
      analyze s w i = inl p -> enters s x i /\ private_property s i = p;
    validation_sound : forall s x w i p y, realizes A s x -> prepare s x = inl w ->
      realizes I s i -> enters s x i -> private_property s i = p ->
      lower i p = inl y -> validate s w p y = inl tt ->
      leaves s i y /\ public_property s y = p
  }.

  Definition certified s x b y := realizes B s y /\ exists i p,
    accepted s x b i p y /\ enters s x i /\ realizes I s i /\ leaves s i y /\
    private_property s i = p /\ public_property s y = p.

  Hypothesis laws : Laws.

  Theorem preservation s x t b y : realizes A s x -> linked s x = inl t ->
      In (b,inl y) (paths t) -> certified s x b y.
  Proof.
    intros X A' H. apply (coverage s x t b y A') in H as [i [p T]].
    destruct T as [w [R [G [D [L V']]]]].
    destruct (analysis_sound laws s x w i p X R D) as [U M].
    pose proof (enter_preserves laws s x i X U) as J.
    destruct (validation_sound laws s x w i p y X R J U M L V') as [T N].
    split; [exact (leave_preserves laws s i y J T)|]. exists i,p.
    split; [exists w|]; repeat split; assumption.
  Qed.

  (* A selector that returns only successful rows can be linked to any
     downstream Contracts.Arrow. No completeness or price law is needed. *)
  Definition as_arrow (choose : S -> artifact A -> option (artifact B))
      (origin : forall s x y, choose s x = Some y ->
        exists t b, linked s x = inl t /\ In (b,inl y) (paths t)) : Arrow A B.
  Proof.
    refine {| run := choose |}. intros s x y X H. destruct (origin s x y H) as [t [b [L T]]].
    exact (proj1 (preservation s x t b y X L T)).
  Defined.

  Context (ke : forall a b : K, {a=b}+{a<>b}) (ve : forall a b : V, {a=b}+{a<>b}).

  Definition replay s x b :=
    match linked s x with
    | inr e => inr e
    | inl t => inl (Symbolic.resolve _ (interpret ke ve t) b)
    end.

  Definition played s x b r := NoDup (map fst b) /\
    exists ks, replay s x b = inl (Some (r,ks)) /\ Permutation ks (map fst b).

  Theorem linked_manual s x t b r : linked s x = inl t ->
      (played s x b r <-> Symbolic.exact (interpret ke ve t) b r).
  Proof.
    intro L. unfold played, replay, Symbolic.exact. rewrite L.
    split; intros [N [ks [R M]]]; split; try exact N; exists ks; split; congruence.
  Qed.

  Theorem manual s x b y : realizes A s x -> played s x b (inl y) ->
      exists c, Permutation c b /\ certified s x c y.
  Proof.
    intros X H. destruct (linked s x) as [t|] eqn:L.
    - apply (linked_manual s x t b _ L) in H. apply enumeration_exact in H as [_ [c [T M]]].
      exists c. split; [exact M|exact (preservation s x t c y X L T)].
    - destruct H as [_ [ks [R _]]]. unfold replay in R. rewrite L in R. discriminate.
  Qed.

  Context {C : Type} (eligible : artifact B -> bool + E) (price : artifact B -> C + E)
    (before : C * Receipt -> C * Receipt -> bool).

  Definition ranked_search s x pins :=
    match linked s x with
    | inr e => inr e
    | inl t => inl (select eligible price before (restrict ke ve pins t))
    end.

  Theorem preparation_failure s x e b pins : prepare s x = inr e ->
      replay s x b = inr e /\ ranked_search s x pins = inr e.
  Proof. intro H. unfold replay, ranked_search. now rewrite (preparation_error s x e H). Qed.

  Theorem linked_automatic s x t pins : linked s x = inl t ->
      ranked_search s x pins = inl (select eligible price before (restrict ke ve pins t)).
  Proof. unfold ranked_search. now intros ->. Qed.

  Theorem automatic s x pins c b y : realizes A s x ->
      ranked_search s x pins = inl (inl (Some (c,b,y))) ->
      incl pins b /\ certified s x b y /\ eligible y = inl true /\ price y = inl c.
  Proof.
    intro X. unfold ranked_search. destruct (linked s x) as [t|] eqn:L; [|discriminate].
    injection 1 as H. apply selected_row in H as [T F]. apply restricted_path in T as [T U].
    split; [exact U|]. split; [exact (preservation s x t b y X L T)|exact F].
  Qed.

  (* Only the ranking claim needs an order. Its competitors are successful,
     eligible, pin-compatible generated paths, not arbitrary implementations. *)
  Theorem ranked (total : forall a b, before a b = false -> before b a = true)
      (trans : forall a b c, before a b = true -> before b c = true -> before a c = true)
      s x pins c b y :
      ranked_search s x pins = inl (inl (Some (c,b,y))) ->
      forall k i p z d, incl pins k -> accepted s x k i p z ->
        eligible z = inl true -> price z = inl d -> before (c,b) (d,k) = true.
  Proof.
    unfold ranked_search. destruct (linked s x) as [t|] eqn:L; [|discriminate].
    injection 1 as H. intros k i p z d U T.
    apply (selected_minimal eligible price before total trans _ c b y H k z d).
    apply restricted_path. split; [apply (coverage s x t k z L); now exists i,p|exact U].
  Qed.
End Optimization.

(* A concrete provider. The property is the vector of chunk lengths: its
   maximum measures width, while all boundaries matter for faithful lowering.
   Validation gets only the input witness, the property and the actual output.
   It cannot compare against the private IR directly. *)
Definition shape (chunks : list (list nat)) := map (@length nat) chunks.
Definition width (sizes : list nat) := fold_right Nat.max 0 sizes.
Definition fits capacity chunks :=
  Forall (fun xs => xs <> []) chunks /\ width (shape chunks) <= capacity.
Definition layout (goal : nat * list nat) chunks :=
  concat chunks = snd goal /\ fits (fst goal) chunks.
Definition source : Stage (nat * list nat) :=
  {| artifact := list nat; realizes := fun goal input => input = snd goal |}.
Definition blocks : Stage (nat * list nat) :=
  {| artifact := list (list nat); realizes := layout |}.

Lemma boundaries xs ys : concat xs = concat ys -> shape xs = shape ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] H M; try discriminate; [reflexivity|].
  cbn [concat] in H. injection M as N D.
  assert (F : x = y).
  { apply (f_equal (firstn (length x))) in H. rewrite firstn_app, Nat.sub_diag,
      firstn_all, firstn_O, app_nil_r, N, firstn_app, Nat.sub_diag, firstn_all,
      firstn_O, app_nil_r in H. exact H. }
  subst y. apply app_inv_head in H. now rewrite (IH ys H D).
Qed.

Definition chunk_analysis (goal : nat * list nat) (input : list nat) (chunks : list (list nat)) :
    list nat + unit :=
  if list_eq_dec Nat.eq_dec (concat chunks) input then
    let sizes := shape chunks in
    if forallb (fun n => 0 <? n) sizes && (width sizes <=? fst goal)
    then inl sizes else inr tt
  else inr tt.
Definition chunk_validation (_ : nat * list nat) (input sizes : list nat) (actual : list (list nat)) :
    unit + unit :=
  if list_eq_dec Nat.eq_dec (concat actual) input then
    if list_eq_dec Nat.eq_dec (shape actual) sizes then inl tt else inr tt
  else inr tt.

Lemma analysis_exact goal input chunks sizes :
    chunk_analysis goal input chunks = inl sizes <->
    concat chunks = input /\ fits (fst goal) chunks /\ shape chunks = sizes.
Proof.
  assert (N : forallb (fun n => 0 <? n) (shape chunks) = true <->
      Forall (fun xs => xs <> []) chunks).
  { unfold shape. rewrite forallb_forall, Forall_forall. split.
    - intros H xs J. specialize (H _ (in_map (@length nat) _ _ J)).
      destruct xs; discriminate.
    - intros H n J. apply in_map_iff in J as [xs [<- X]].
      specialize (H xs X). destruct xs; [contradiction|reflexivity]. }
  unfold chunk_analysis. destruct (list_eq_dec Nat.eq_dec (concat chunks) input) as [H|H];
    [|intuition discriminate]. unfold fits. rewrite <- N, <- Nat.leb_le, <- andb_true_iff.
  destruct (_ && _); intuition congruence.
Qed.

Lemma validation_exact goal input sizes actual :
    chunk_validation goal input sizes actual = inl tt <->
    concat actual = input /\ shape actual = sizes.
Proof.
  unfold chunk_validation. destruct (list_eq_dec Nat.eq_dec (concat actual) input),
    (list_eq_dec Nat.eq_dec (shape actual) sizes); intuition congruence.
Qed.

(* Even an arbitrary faulty lowerer cannot pass by preserving just the
   flattened contents or just the maximum width. *)
Theorem chunk_laws (lower : list (list nat) -> list nat -> list (list nat) + unit) :
    @Laws _ _ _ _ source blocks blocks (fun _ input => inl input)
      chunk_analysis lower chunk_validation
      (fun goal input i => concat i = input /\ fits (fst goal) i)
      (fun _ i y => i = y) (fun _ => shape) (fun _ => shape).
Proof.
  constructor.
  - intros s x i X [F H]. split; [now rewrite F|exact H].
  - intros s i y H ->. exact H.
  - intros s x w i p X R D. injection R as <-. apply analysis_exact in D. tauto.
  - intros s x w i p y X R J [F _] M L D. injection R as <-.
    apply validation_exact in D as [G N]. split; [apply boundaries; congruence|exact N].
Qed.

Definition check_chunks (capacity : nat) (input : list nat) (proposed actual : list (list nat)) :
    option nat :=
  match finish chunk_analysis (fun _ _ => inl actual) chunk_validation
      (capacity,input) input proposed with
  | inl y => Some (width (shape y)) | inr _ => None end.

Theorem check_chunks_exact capacity input proposed actual n :
    check_chunks capacity input proposed actual = Some n <->
    concat proposed = input /\ fits capacity proposed /\ actual = proposed /\
    width (shape proposed) = n.
Proof.
  unfold check_chunks. split.
  - destruct (finish _ _ _ _ _ _) as [y|] eqn:H; [|discriminate]. injection 1 as <-.
    apply finish_exact in H as [p [D [L V]]]. injection L as <-.
    apply analysis_exact in D as [F [J M]]. apply validation_exact in V as [G N].
    assert (actual = proposed) by (apply boundaries; congruence). now subst actual.
  - intros [F [J [-> <-]]].
    assert (D : chunk_analysis (capacity,input) input proposed = inl (shape proposed))
      by (apply analysis_exact; auto).
    assert (V : chunk_validation (capacity,input) input (shape proposed) proposed = inl tt)
      by (apply validation_exact; auto).
    unfold finish. now rewrite D,V.
Qed.

Print Assumptions finish_exact.
Print Assumptions selected_row.
Print Assumptions error_not_filtered.
Print Assumptions preparation_error.
Print Assumptions preparation_failure.
Print Assumptions linked_manual.
Print Assumptions linked_automatic.
Print Assumptions checked_path.
Print Assumptions coverage.
Print Assumptions same_ir.
Print Assumptions preservation.
Print Assumptions as_arrow.
Print Assumptions manual.
Print Assumptions automatic.
Print Assumptions ranked.
Print Assumptions chunk_laws.
Print Assumptions check_chunks_exact.
