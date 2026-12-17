From Calculus Require Import Owned Strategy Positive.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* The interface of a pure candidate producer is (committed, delta) ->
   candidates. A script can rewrite its internals but not the publication.
   The weaker coverage contract admits alternatives which are NOT equal
   pointwise. Thus they cannot be substituted into arbitrary pure contexts. *)
Definition port := atom tt.
Section Planning.
  Context {A : Type} {Op : Ty unit -> Ty unit -> Type}.
  Local Notation data := (fun _ : unit => Facts A).
  Variable semantics : forall a b, Op a b -> Val data a -> Val data b.
  Definition model : Model Op := {| carrier := data; denote := semantics |}.
  Local Notation Producer := (Tm Op (port ** port) port).
  Definition driver (p : Producer) : @Driver A := fun r d => eval model p (r, d).
  Variable F : Facts A -> Facts A.
  Definition valid (p : Producer) := covers F (driver p).

  Theorem rewrite_driver (L : Laws Op) (H : satisfies L model) (p : Producer)
      (V : valid p) (s : Script L _ _ p) : every valid (run s).
  Proof.
    eapply consequence; [exact (derives_all s)|].
    intros q D old now d U x. unfold union, driver.
    rewrite <- (sound L model H _ _ _ _ D (now, d)). exact (V old now d U x).
  Qed.

  (* Choose once for a whole snapshot. Choosing independently for each
     fact would require a different proof if observations carried counts. *)
  Definition adaptive (space : Choices Producer) (price : @State A -> Producer -> nat)
      : @Driver A := fun now d => driver (best (price (now, d)) space) now d.

  Theorem adaptive_covers (space : Choices Producer) (V : every valid space) price :
      covers F (adaptive space price).
  Proof.
    intros old now d J. exact (best_preserves (price (now, d)) space valid V old now d J).
  Qed.

  Context {K : Type} (dec : forall i j : K, {i = j} + {i <> j}) (key : K).
  Variable domain : list A.
  Variable seed : Facts A.
  Hypothesis M : monotone F.
  Hypothesis Z : strict F.
  Hypothesis finite : forall n, Iteration.inside domain (reference seed F n).
  Variable R : @Heap K (@State A) -> Prop.

  Definition solves (d : @Driver A) :=
    triple (separate disjointUnion (initialized key seed) R)
      (saturate dec key domain d)
      (separate disjointUnion (finished key seed F) R).
  Definition correct (p : Producer) := solves (driver p).

  Theorem adaptive_correct (space : Choices Producer) (V : every valid space) price :
      solves (adaptive space price).
  Proof.
    exact (isolated dec key domain _ seed F M (adaptive_covers space V price) finite Z R).
  Qed.

  Theorem alternatives (space : Choices Producer) : every valid space -> every correct space.
  Proof.
    intro V. eapply consequence; [exact V|]. intros p P.
    exact (isolated dec key domain (driver p) seed F M P finite Z R).
  Qed.

  Theorem manual (space : Choices Producer) (V : every valid space) path p :
      follow space path = Some p -> correct p.
  Proof. exact (follow_preserves _ _ (alternatives space V) path p). Qed.

  Theorem automatic (space : Choices Producer) (V : every valid space) price :
      correct (best price space).
  Proof. exact (best_preserves price _ _ (alternatives space V)). Qed.
End Planning.

(* The positive-rule instance. Distinct implementations of a round need
   agree only after admission. This vocabulary belongs to the client. *)
Section Producers.
  Context {A : Type}.
  Inductive Source : Ty unit -> Ty unit -> Type :=
    | fromAll : Source (port ** port) port
    | fromDelta : Source (port ** port) port.
  Variable rules : A -> list (@Witness A).
  Local Notation data := (fun _ : unit => Facts A).
  Definition meaning a b (o : Source a b) : Val data a -> Val data b :=
    match o with
    | fromAll => fun v => derive rules (fst v)
    | fromDelta => fun v => delta rules (fst v) (snd v)
    end.
  Definition drivers := either (offer (prim fromAll)) (offer (prim fromDelta)).
  Theorem certified : every (valid meaning (derive rules)) drivers.
  Proof. split; [exact (cover_full _ (positive rules))|exact (cover_delta rules)]. Qed.
End Producers.

Print Assumptions rewrite_driver.
Print Assumptions alternatives.
Print Assumptions adaptive_correct.
Print Assumptions manual.
Print Assumptions automatic.
Print Assumptions certified.
