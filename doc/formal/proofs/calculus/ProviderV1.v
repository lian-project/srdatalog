From Stdlib Require Import List.
From Calculus Require Export Pipeline Parameters Optimization.
Set Universe Polymorphism.

(* The checks, representation relations and measurements are packaged with
   their proofs. The generator need not be trusted or fixed by the provider. *)
Record Provider := {
  spec : Type;
  witness : Type;
  property : Type;
  error : Type;
  source : Stage spec;
  private : Stage spec;
  target : Stage spec;

  prepare : spec -> artifact source -> witness + error;
  analyze : spec -> witness -> artifact private -> property + error;
  lower : artifact private -> property -> artifact target + error;
  validate : spec -> witness -> property -> artifact target -> unit + error;

  enters : spec -> artifact source -> artifact private -> Prop;
  leaves : spec -> artifact private -> artifact target -> Prop;
  private_property : spec -> artifact private -> property;
  public_property : spec -> artifact target -> property;
  laws : @Optimization.Laws spec witness property error source private target
    prepare analyze lower validate enters leaves private_property public_property
}.

Definition Generator (p : Provider) (K V : Type) :=
  spec p -> artifact (source p) -> witness p ->
    @Tree K V (artifact (private p) + error p).

Section SuccessfulPaths.
  Context (p : Provider) {K V : Type} (generate : Generator p K V).

  Definition linked :=
    @Optimization.linked _ K V _ _ _ (source p) (private p) (target p)
      (prepare p) generate (analyze p) (lower p) (validate p).

  Definition certified :=
    @Optimization.certified _ K V _ _ _ (source p) (private p) (target p)
      (prepare p) generate (analyze p) (lower p) (validate p)
      (enters p) (leaves p) (private_property p) (public_property p).

  Theorem preservation s x t b y : realizes (source p) s x ->
      linked s x = inl t -> In (b, inl y) (paths t) -> certified s x b y.
  Proof.
    exact (Optimization.preservation _ generate _ _ _ _ _ _ _ (laws p) s x t b y).
  Qed.
End SuccessfulPaths.

Print Assumptions preservation.

From Calculus Require Contracts Elaboration Requests Scoped Outcomes.

Local Lemma successful_bind {K V E X Y : Type} (t : @Tree K V (X + E))
    (f : X -> @Tree K V (Y + E)) r y :
    In (r,inl y) (paths (Outcomes.bind t f)) <->
    exists x p q, r = p ++ q /\ In (p,inl x) (paths t) /\ In (q,inl y) (paths (f x)).
Proof.
  unfold Outcomes.bind. rewrite Scoped.sequence_path. split.
  - intros [[x|e] [p [q [H [P Q]]]]].
    + now exists x,p,q.
    + destruct Q as [D|[]]. discriminate.
  - intros [x [p [q H]]]. now exists (inl x),p,q.
Qed.

(* One refinement round on the same original export x. The child tree can
   combine several families inspecting the same parent solution. An
   inapplicable family contributes result (inl nil), not a missing path. *)
Module Refinement.
Section Round.
  Context {I D A K V E : Type} (x : I) (solve : I -> list D -> A + E)
    (parents : @Tree K V (list D + E))
    (children : list D -> A -> @Tree K V (list D + E)).

  Definition refined := Outcomes.bind parents (fun base =>
    match solve x base with
    | inr e => result (inr e)
    | inl a => Outcomes.bind (children base a) (fun extra =>
        result (solve x (base ++ extra)))
    end).

  Definition reached r y base a extra :=
    exists p q, r = p ++ q /\ In (p,inl base) (paths parents) /\
      solve x base = inl a /\ In (q,inl extra) (paths (children base a)) /\
      solve x (base ++ extra) = inl y.

  Theorem refined_exact r y : In (r,inl y) (paths refined) <->
      exists base a extra, reached r y base a extra.
  Proof.
    unfold refined, reached. rewrite successful_bind. split.
    - intros [base [p [q [-> [P Q]]]]].
      destruct (solve x base) as [a|] eqn:S; [|destruct Q as [D'|[]]; discriminate].
      apply successful_bind in Q as [extra [k [l [-> [T F]]]]].
      destruct F as [H|[]]. injection H as <- R. rewrite app_nil_r.
      exists base,a,extra,p,k. auto 6.
    - intros [base [a [extra [p [q [-> [P [S [T R]]]]]]]]].
      exists base,p,q. rewrite S, successful_bind. split; [reflexivity|].
      split; [exact P|]. exists extra,q,nil. rewrite app_nil_r, R.
      split; [reflexivity|]. split; [exact T|now left].
  Qed.

  Context (allows : D -> A -> Prop).
  Definition satisfies ds a := Forall (fun d => allows d a) ds.
  Hypothesis sound : forall ds a, solve x ds = inl a -> satisfies ds a.

  (* Selection sees only complete receipts. Neither an optimal prefix nor
     coverage of all parent solutions by the children is required. *)
  Context {C : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b})
    (eligible : A -> bool + E) (price : A -> C + E)
    (before : C * list (K * V) -> C * list (K * V) -> bool).

  Theorem selected_refinement pins c r y :
      Outcomes.select eligible price before (Outcomes.restrict ke ve pins refined)
        = inl (Some (c,r,y)) ->
      incl pins r /\ eligible y = inl true /\ price y = inl c /\
      exists base a extra, reached r y base a extra /\
        satisfies base a /\ satisfies base y /\ satisfies extra y.
  Proof.
    intro W. apply Optimization.selected_row in W as [P [T F]].
    apply Outcomes.restricted_path in P as [P U].
    apply refined_exact in P as [base [a [extra H]]].
    split; [exact U|]. split; [exact T|]. split; [exact F|].
    exists base,a,extra. split; [exact H|].
    destruct H as [p [q [_ [_ [S [_ R]]]]]].
    split; [now apply sound|]. apply Forall_app. now apply sound.
  Qed.
End Round.
End Refinement.

Print Assumptions Refinement.refined_exact.
Print Assumptions Refinement.selected_refinement.

(* Independent policies share preparation, not state. The solver may change
   the valuation, reject layouts and reprice before returning. In particular
   its final index-accounting state is not the input of the next policy. *)
Module PolicySearch.
Section Prepared.
  Context {K V M P State A B E : Type}
    (m : M) (initial : M -> State)
    (policies : M -> @Tree K V (P + E))
    (solve : M -> P -> State -> (A + E) * State)
    (compile : A -> @Tree K V (B + E)).

  Definition branch p := match fst (solve m p (initial m)) with
    | inl a => Outcomes.bind (compile a) (fun b => result (inl (a,b)))
    | inr e => result (inr e)
    end.
  Definition shared := Outcomes.bind (policies m) branch.

  Theorem shared_exact r a b :
      In (r,inl (a,b)) (paths shared) <->
      exists p q k final, r = q ++ k /\ In (q,inl p) (paths (policies m)) /\
        solve m p (initial m) = (inl a,final) /\ In (k,inl b) (paths (compile a)).
  Proof.
    unfold shared, branch. rewrite successful_bind. split.
    - intros [p [q [k [-> [P' B']]]]].
      destruct (solve m p (initial m)) as [[x|e] last] eqn:S;
        cbn [fst] in B'; [|destruct B' as [D|[]]; discriminate].
      apply successful_bind in B' as [y [u [v [-> [C D]]]]].
      destruct D as [D|[]]. injection D as <- <- <-. rewrite app_nil_r.
      exists p,q,u,last. auto.
    - intros [p [q [k [last [-> [P' [S C]]]]]]].
      exists p,q,k. rewrite S. cbn [fst]. split; [reflexivity|].
      split; [exact P'|]. rewrite successful_bind. exists b,k,nil.
      rewrite app_nil_r. split; [reflexivity|]. split; [exact C|now left].
  Qed.

  (* Varying any state not reachable from a fresh start cannot change
     even the failure paths or their order. No extensionality axiom. *)
  Variable other : M -> P -> State -> (A + E) * State.
  Hypothesis fresh : forall p,
    fst (solve m p (initial m)) = fst (other m p (initial m)).
  Theorem independent :
    equivalent shared (Outcomes.bind (policies m) (fun p =>
      match fst (other m p (initial m)) with
      | inl a => Outcomes.bind (compile a) (fun b => result (inl (a,b)))
      | inr e => result (inr e)
      end)).
  Proof.
    unfold shared, branch, Outcomes.bind.
    apply subst_congruent; [apply equivalent_refl|].
    intros [p|e]; [rewrite fresh|]; apply equivalent_refl.
  Qed.
End Prepared.
End PolicySearch.

Print Assumptions PolicySearch.shared_exact.
Print Assumptions PolicySearch.independent.

(* One resolved provider. The graph is specialized at its own goal G, not
   at the semantic specification S or a member of a fixed target enum.
   None abstracts rejection; select may also supply a plan directly. *)
Module Backend.
Section Lowering.
  Context {S G : Type} {I A B O : Stage S}
    (goal : G) (accept : artifact I -> bool)
    (select : artifact I -> option (artifact A))
    (validate : artifact I -> artifact A -> bool)
    (graph : G -> artifact A -> option (artifact B))
    (check : artifact B -> artifact A -> bool)
    (emit : artifact I -> artifact A -> artifact B -> option (artifact O)).

  Definition compose x :=
    if accept x then
      match select x with
      | Some a => if validate x a then
          match graph goal a with
          | Some b => if check b a then emit x a b else None
          | None => None
          end
        else None
      | None => None
      end
    else None.

  Theorem acceptance x o : compose x = Some o <->
      accept x = true /\ exists a b, select x = Some a /\ validate x a = true /\
        graph goal a = Some b /\ check b a = true /\ emit x a b = Some o.
  Proof.
    unfold compose. split.
    - destruct (accept x); [|discriminate].
      destruct (select x) as [a|]; [|discriminate].
      destruct (validate x a) eqn:V; [|discriminate].
      destruct (graph goal a) as [b|] eqn:H; [|discriminate].
      destruct (check b a) eqn:C; [|discriminate].
      intro E. split; [reflexivity|]. exists a,b. auto 6.
    - intros [X [a [b [P [V [H [C E]]]]]]]. now rewrite X,P,V,H,C.
  Qed.

  (* Two packets can implement the same spec but different decisions. The
     provider must justify agreement with this plan, not just validity of B. *)
  Context (implements : S -> artifact A -> artifact B -> Prop).
  Record Laws : Prop := {
    validation_sound : forall s x a, realizes I s x -> accept x = true ->
      validate x a = true -> realizes A s a;
    packet_sound : forall s a b, realizes A s a -> graph goal a = Some b ->
      check b a = true -> realizes B s b /\ implements s a b;
    emission_sound : forall s x a b o, realizes I s x -> accept x = true ->
      realizes A s a -> realizes B s b -> implements s a b ->
      emit x a b = Some o -> realizes O s o
  }.

  Theorem preservation (proofs : Laws) s x o : realizes I s x ->
      compose x = Some o -> realizes O s o.
  Proof.
    intros X R. apply acceptance in R as [T [a [b [_ [V [H [C E]]]]]]].
    pose proof (validation_sound proofs s x a X T V) as A'.
    destruct (packet_sound proofs s a b A' H C) as [B' M].
    exact (emission_sound proofs s x a b o X T A' B' M E).
  Qed.

  Definition checked (proofs : Laws) : Contracts.Arrow I O :=
    {| Contracts.run := fun _ => compose; Contracts.law := preservation proofs |}.
End Lowering.

Section Alternatives.
  Context {S G K V E : Type} {I A B O : Stage S}
    (goal : G) (accept : artifact I -> bool)
    (validate : artifact I -> artifact A -> bool)
    (graph : G -> artifact A -> @Tree K V (artifact B + E))
    (check : artifact B -> artifact A -> bool)
    (emit : artifact I -> artifact A -> artifact B -> option (artifact O))
    (implements : S -> artifact A -> artifact B -> Prop).
  Local Notation Receipt := (list (K * V)).
  Local Notation Candidate := (artifact A * artifact B)%type.

  (* Index only the proof obligation, not the execution. Every successful
     occurrence gives a deterministic projection, even with repeated names. *)
  Definition projection n g a :=
    match nth_error (paths (graph g a)) n with
    | Some (_,inl b) => Some b
    | _ => None
    end.
  Hypothesis proofs : forall n,
    Laws goal accept validate (projection n) check emit implements.

  Context (rejected : E) (plans : @Tree K V (artifact A + E)).

  (* A bad packet is an error at its own receipt, not an ineligible row.
     The original plan is carried through this particular graph invocation. *)
  Definition alternatives x : @Tree K V (Candidate + E) :=
    if accept x then Outcomes.bind plans (fun a =>
      if validate x a then Outcomes.bind (graph goal a) (fun b =>
        result (if check b a then inl (a,b) else inr rejected))
      else result (inr rejected))
    else result (inr rejected).

  Theorem alternatives_exact x r a b :
      In (r,inl (a,b)) (paths (alternatives x)) <->
      accept x = true /\ validate x a = true /\ check b a = true /\
      exists p q, r = p ++ q /\ In (p,inl a) (paths plans) /\
        In (q,inl b) (paths (graph goal a)).
  Proof.
    unfold alternatives. split.
    - destruct (accept x); [|intros [D|[]]; discriminate].
      rewrite successful_bind. intros [u [p [q [-> [P Q]]]]].
      destruct (validate x u) eqn:V'; [|destruct Q as [D|[]]; discriminate].
      apply successful_bind in Q as [v [k [l [-> [T F]]]]].
      destruct (check v u) eqn:C; destruct F as [D|[]]; [|discriminate].
      injection D as <- <- <-. rewrite app_nil_r. repeat split; auto. now exists p,k.
    - intros [X [V' [C [p [q [-> [P Q]]]]]]]. rewrite X, successful_bind.
      exists a,p,q. rewrite V', successful_bind. split; [reflexivity|].
      split; [exact P|]. exists b,q,nil. rewrite C, app_nil_r.
      split; [reflexivity|]. split; [exact Q|now left].
  Qed.

  Theorem alternatives_sound s x r a b : realizes I s x ->
      In (r,inl (a,b)) (paths (alternatives x)) ->
      realizes A s a /\ realizes B s b /\ implements s a b /\
      forall o, emit x a b = Some o -> realizes O s o.
  Proof.
    intros X H. apply alternatives_exact in H as [T [V' [C [p [q [_ [_ Q]]]]]]].
    apply In_nth_error in Q as [n N].
    assert (D : projection n goal a = Some b) by (unfold projection; now rewrite N).
    pose proof (validation_sound _ _ _ _ _ _ _ (proofs n) s x a X T V') as A'.
    destruct (packet_sound _ _ _ _ _ _ _ (proofs n) s a b A' D C) as [B' M].
    repeat split; try assumption. intro o.
    exact (emission_sound _ _ _ _ _ _ _ (proofs n) s x a b o X T A' B' M).
  Qed.

  (* One selection over concatenated receipts. Use the returned pair as is:
     neither choosing a second graph path nor scoring the winner again. *)
  Context {C : Type} (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b})
    (eligible : Candidate -> bool + E) (price : Candidate -> C + E)
    (before : C * Receipt -> C * Receipt -> bool).

  Theorem selected_emission s x pins c r a b o : realizes I s x ->
      Outcomes.select eligible price before (Outcomes.restrict ke ve pins (alternatives x))
        = inl (Some (c,r,(a,b))) ->
      emit x a b = Some o -> incl pins r /\ implements s a b /\ realizes O s o.
  Proof.
    intros X W D. apply Optimization.selected_row in W as [P _].
    apply Outcomes.restricted_path in P as [P U].
    destruct (alternatives_sound s x r a b X P) as [_ [_ [M F]]].
    split; [exact U|]. split; [exact M|now apply F].
  Qed.
  (* The macro adapter consumes the selected packet once. The edits operate
     on its emitted assembly, not on the plan. Request checks see exactly
     the assembly consumed by the final encoding, before publication. *)
  Context {Wire : Stage S} (edits : Contracts.Arrow O O)
    (requests : list (artifact O -> bool))
    (* Capture the original evidence before any edit. Unlike a request,
       this check applies even to decisions made without a user pin. *)
    (agrees : artifact O -> artifact O -> bool)
    (encode : Contracts.Arrow O Wire).

  Definition finish s x a b :=
    match emit x a b with
    | None => None
    | Some o => Contracts.run _ _
        (Contracts.link
          (Contracts.link
            (Contracts.link edits (Contracts.guard (fun _ => Requests.discharge requests)))
            (Contracts.guard (fun _ => agrees o)))
          encode) s o
    end.

  Theorem selected_output s x pins c r a b y : realizes I s x ->
      Outcomes.select eligible price before (Outcomes.restrict ke ve pins (alternatives x))
        = inl (Some (c,r,(a,b))) ->
      finish s x a b = Some y ->
      incl pins r /\ implements s a b /\ realizes Wire s y /\
      exists o z, emit x a b = Some o /\ Contracts.run _ _ edits s o = Some z /\
        (forall test, In test requests -> test z = true) /\
        agrees o z = true /\ Contracts.run _ _ encode s z = Some y.
  Proof.
    intros X W. unfold finish. destruct (emit x a b) as [o|] eqn:Eo; [|discriminate].
    destruct (selected_emission s x pins c r a b o X W Eo) as [P [M R]].
    rewrite Contracts.link_exact. intros [z [H Z]].
    rewrite !Contracts.guard_exact, Requests.discharge_exact in H.
    destruct H as [[D T] G']. split; [exact P|]. split; [exact M|]. split.
    - exact (Contracts.law _ _ encode s z y (Contracts.law _ _ edits s o z R D) Z).
    - exists o,z. auto 6.
  Qed.

  (* The wire may be an entirely different representation. Agreement
     need only imply equality of the provider's chosen observation. *)
  Theorem reported_output {D : Type}
      (reported : artifact O -> D) (observe : artifact O -> option D)
      (decode : artifact Wire -> option D)
      (sound : forall o z, agrees o z = true -> observe z = Some (reported o))
      (faithful : forall s z y, Contracts.run _ _ encode s z = Some y ->
         decode y = observe z)
      s x a b y : finish s x a b = Some y ->
      exists o, emit x a b = Some o /\ decode y = Some (reported o).
  Proof.
    unfold finish. destruct (emit x a b) as [o|] eqn:H; [|discriminate].
    rewrite Contracts.link_exact. intros [z [Z Enc]].
    apply Contracts.guard_exact in Z as [_ G'].
    exists o. split; [reflexivity|]. rewrite (faithful s z y Enc). now apply sound.
  Qed.
End Alternatives.

(* A physical generator can inspect the accepted order. No local winner
   is needed, and a policy's generator cannot vouch for a different policy's
   packet. This combines both search stages under one selection. *)
Section Joint.
  Context {S G K V E M P State C : Type} {I A B O : Stage S}
    (m : M) (initial : M -> State)
    (policies : M -> @Tree K V (P + E))
    (solve : M -> P -> State -> (artifact I + E) * State)
    (plans : artifact I -> @Tree K V (artifact A + E))
    (goal : G) (accept : artifact I -> bool)
    (validate : artifact I -> artifact A -> bool)
    (graph : G -> artifact A -> @Tree K V (artifact B + E))
    (check : artifact B -> artifact A -> bool)
    (emit : artifact I -> artifact A -> artifact B -> option (artifact O))
    (implements : S -> artifact A -> artifact B -> Prop)
    (rejected : E).
  Local Notation Full := (artifact I * (artifact A * artifact B))%type.
  Hypothesis proofs : forall n, Laws (I:=I) (A:=A) (B:=B) (O:=O)
    goal accept validate (projection (A:=A) (B:=B) graph n) check emit implements.

  Definition joint := PolicySearch.shared m initial policies solve (fun x =>
    alternatives (I:=I) (A:=A) (B:=B) goal accept validate graph check rejected (plans x) x).

  Context (ke : forall a b : K, {a=b}+{a<>b})
    (ve : forall a b : V, {a=b}+{a<>b})
    (eligible : Full -> bool + E) (price : Full -> C + E)
    (before : C * list (K * V) -> C * list (K * V) -> bool).

  (* A query can have one logical specification across all orders. A
     downstream consumer such as Cursor instead specifies the chosen order. *)
  Theorem selected_joint (specification : artifact I -> S) pins c r x a b o :
    (forall p y last, solve m p (initial m) = (inl y,last) ->
      realizes I (specification y) y) ->
    Outcomes.select eligible price before (Outcomes.restrict ke ve pins joint)
      = inl (Some (c,r,(x,(a,b)))) ->
    emit x a b = Some o ->
    incl pins r /\ implements (specification x) a b /\ realizes O (specification x) o /\
    exists p last u v w, r = u ++ (v ++ w) /\
      In (u,inl p) (paths (policies m)) /\ solve m p (initial m) = (inl x,last) /\
      In (v,inl a) (paths (plans x)) /\ In (w,inl b) (paths (graph goal a)).
  Proof.
    intros sound W D. apply Optimization.selected_row in W as [L _].
    apply Outcomes.restricted_path in L as [L U]. unfold joint in L.
    apply PolicySearch.shared_exact in L as [p [u [k [last [R [Q [X Y]]]]]]].
    destruct (alternatives_sound goal accept validate graph check emit implements
      proofs rejected (plans x) (specification x) x k a b (sound p x last X) Y) as [_ [_ [M' F]]].
    apply alternatives_exact in Y as [_ [_ [_ [v [w [T [H J]]]]]]].
    split; [exact U|]. split; [exact M'|]. split; [now apply F|].
    exists p,last,u,v,w. rewrite R,T. auto.
  Qed.
End Joint.
End Backend.

Print Assumptions Backend.acceptance.
Print Assumptions Backend.preservation.
Print Assumptions Backend.checked.
Print Assumptions Backend.alternatives_exact.
Print Assumptions Backend.alternatives_sound.
Print Assumptions Backend.selected_emission.
Print Assumptions Backend.selected_joint.
Print Assumptions Backend.selected_output.
Print Assumptions Backend.reported_output.

(* Edits can be registered at unrelated nominal ports. Link the entire
   source-ordered list before running even the first edit. Each action
   consumes and returns its own port; the final transform may change it. *)
Module Edits.
Import Contracts.
Section Schedule.
  Context {S Port : Type} (stage : Port -> Stage S)
    (dec : forall a b : Port, {a=b}+{a<>b}).
  Record Edit := { port : Port; update : Arrow (stage port) (stage port) }.
  Definition edge e := Elaboration.Build_Edge stage (port e) (port e) (update e).
  Definition queue p es := Elaboration.elaborate stage dec p p (map edge es).

  Theorem ports_exact p es : (exists q, queue p es = Some q) <->
      Forall (fun e => p = port e) es.
  Proof.
    unfold queue. rewrite Elaboration.elaborates_exactly.
    induction es as [|[i edit] es IH].
    - split; [intro; constructor|intro; reflexivity].
    - cbn [map edge Elaboration.connected Elaboration.src Elaboration.dst port].
      rewrite Forall_cons_iff. cbn [port]. split; intros [E H]; subst i;
        split; [reflexivity|now apply IH|reflexivity|now apply IH].
  Qed.

  Context {I O : Stage S} (p : Port) (lower : Arrow I (stage p))
    (transform : Arrow (stage p) O) (checks : list (artifact O -> bool)).

  Definition realize es s x :=
    match queue p es with
    | None => None
    | Some q => run _ _ (link (link (link lower q) transform)
        (guard (fun _ => Requests.discharge checks))) s x
    end.

  Theorem realize_exact es s x y : realize es s x = Some y <->
      exists q a b, queue p es = Some q /\ run _ _ lower s x = Some a /\
        run _ _ q s a = Some b /\ run _ _ transform s b = Some y /\
        forall test, In test checks -> test y = true.
  Proof.
    unfold realize. destruct (queue p es) as [q|].
    - rewrite guard_exact, Requests.discharge_exact, link_exact. split.
      + intros [[b [L T]] C]. apply link_exact in L as [a [L U]].
        exists q,a,b. auto 6.
      + intros [r [a [b [E [L [U [T C]]]]]]]. injection E as <-.
        split; [exists b|exact C]. split; [apply link_exact; now exists a|exact T].
    - split; [discriminate|intros [q [a [b [E _]]]]; discriminate].
  Qed.

  Theorem preservation es s x y : realizes I s x -> realize es s x = Some y ->
      Forall (fun e => p = port e) es /\ realizes O s y /\
      forall test, In test checks -> test y = true.
  Proof.
    intros X H. apply realize_exact in H as [q [a [b [Q [L [U [T C]]]]]]].
    split; [apply ports_exact; now exists q|]. split; [|exact C].
    exact (law _ _ transform s b y (law _ _ q s a b (law _ _ lower s x a X L) U) T).
  Qed.
End Schedule.
End Edits.

Print Assumptions Edits.ports_exact.
Print Assumptions Edits.realize_exact.
Print Assumptions Edits.preservation.
