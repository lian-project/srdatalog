From Stdlib Require Import List Sorting.Permutation.
From Calculus Require Import Pipeline Contracts.
Import ListNotations.
Unset Implicit Arguments.
Set Universe Polymorphism.

(* One coordinate of a heterogeneous product. X is the implementation
   space; D describes restrictions on X. None denotes an empty domain,
   not an unconstrained coordinate. *)
Section Restrictions.
  Context {X D : Type} (allows : D -> X -> Prop) (meet : D -> D -> option D).
  Definition accepts d x := match d with Some v => allows v x | None => False end.
  Hypothesis intersection : forall a b x,
    accepts (meet a b) x <-> allows a x /\ allows b x.

  Fixpoint solve (initial : D) (xs : list D) : option D :=
    match xs with
    | [] => Some initial
    | a :: rest => match meet initial a with
      | None => None | Some next => solve next rest end
    end.

  Theorem solve_exact xs initial x : accepts (solve initial xs) x <->
      allows initial x /\ Forall (fun d => allows d x) xs.
  Proof.
    revert initial. induction xs as [|a xs IH]; intro initial; cbn [solve].
    - cbn [accepts]. split; [intro H; split; [exact H|constructor]|tauto].
    - rewrite Forall_cons_iff. pose proof (intersection initial a x) as M.
      destruct (meet initial a) as [d|]; cbn [accepts] in M.
      + rewrite IH. tauto.
      + cbn [accepts]. tauto.
  Qed.

  Theorem order_independent xs ys a b x : Permutation (a::xs) (b::ys) ->
      (accepts (solve a xs) x <-> accepts (solve b ys) x).
  Proof.
    intro P.
    assert (M : forall d ds, accepts (solve d ds) x <-> Forall (fun v => allows v x) (d::ds)).
    { intros. rewrite solve_exact, Forall_cons_iff. reflexivity. }
    rewrite !M, !Forall_forall. split; intro F.
    - intros v E. apply F. exact (Permutation_in v (Permutation_sym P) E).
    - intros v E. apply F. exact (Permutation_in v P E).
  Qed.

  Theorem conflict xs initial : solve initial xs = None ->
      ~ exists x, allows initial x /\ Forall (fun d => allows d x) xs.
  Proof. intros E [x H]. apply solve_exact in H. rewrite E in H. exact H. Qed.
End Restrictions.

(* A name denotes a typed constant, never a capability. Names here are
   fully resolved paths. A consumer checks its own premise on the value.
   No equality or ordering on arbitrary values is required. *)
Section Constants.
  Context {Name Sort : Type} (V : Sort -> Type)
          (eq_sort : forall i j : Sort, {i = j} + {i <> j}).
  Definition Environment := Name -> option {i : Sort & V i}.
  Definition lookup (env : Environment) n i : option (V i) :=
    match env n with
    | Some (existT _ j x) =>
        match eq_sort j i with
        | left e => Some (eq_rect j V x i e)
        | right _ => None
        end
    | None => None
    end.

  Context {S : Type} (A B : Stage S) (i : Sort)
          (requires : V i -> bool)
          (interpret : forall x, requires x = true -> @Arrow S A B).
  Definition resolve (env : Environment) n : option (@Arrow S A B) :=
    match lookup env n i with
    | Some x =>
        match Bool.bool_dec (requires x) true with
        | left h => Some (interpret x h)
        | right _ => None
        end
    | None => None
    end.

  Theorem resolves_exactly env n :
      (exists p, resolve env n = Some p) <->
      exists x, lookup env n i = Some x /\ requires x = true.
  Proof.
    unfold resolve. destruct (lookup env n i) as [x|].
    - destruct (Bool.bool_dec (requires x) true) as [H|H].
      + split; [intro; now exists x | intro; eexists; reflexivity].
      + split; [intros [? E]; discriminate|intros [y [E T]]].
        injection E as <-. contradiction.
    - split; [intros [? E]|intros [? [E _]]]; discriminate.
  Qed.

  Theorem same_binding env env' n m :
      env n = env' m -> resolve env n = resolve env' m.
  Proof. unfold resolve, lookup. now intros ->. Qed.

  Theorem constant_sound env n p s x y :
      resolve env n = Some p -> realizes A s x ->
      @run S _ _ p s x = Some y -> realizes B s y.
  Proof. intros _ H E. exact (@law S _ _ p s x y H E). Qed.
End Constants.

(* Syntax carries existentially packaged ports. Equality is nominal and
   decidable; no equality on the denotations of arbitrary stages is used. *)
Section Chains.
  Context {S I : Type} (stage : I -> Stage S) (dec : forall a b : I, {a=b}+{a<>b}).
  Local Definition Path (a b : I) := @Arrow S (stage a) (stage b).
  Record Edge := { src : I; dst : I; action : Path src dst }.

  Definition transport a b (eq : a=b) : Path a b.
  Proof.
    subst b. refine (@Build_Arrow S (stage a) (stage a) (fun _ x => Some x) _).
    intros s x y X H. now injection H as <-.
  Defined.

  Fixpoint elaborate (a b : I) (xs : list Edge) : option (Path a b) :=
    match xs with
    | [] => match dec a b with left e => Some (transport a b e) | right _ => None end
    | h :: rest => match dec a (src h), elaborate (dst h) b rest with
      | left e, Some r => Some (@link S _ _ _ (@link S _ _ _ (transport _ _ e) (action h)) r)
      | _, _ => None end
    end.

  Fixpoint connected (a b : I) (xs : list Edge) : Prop :=
    match xs with
    | [] => a = b
    | h :: rest => a = src h /\ connected (dst h) b rest
    end.

  Theorem elaborates_exactly xs a b : (exists p, elaborate a b xs = Some p) <-> connected a b xs.
  Proof.
    revert a. induction xs as [|h rest IH]; intro a; cbn [elaborate connected].
    - destruct (dec a b) as [E|N].
      + split; [auto|intro; eexists; reflexivity].
      + split; [intros [? H]; discriminate|contradiction].
    - rewrite <- IH. destruct (dec a (src h)) as [E|N].
      + destruct (elaborate (dst h) b rest) as [r|].
        * split; [intro; split; [exact E|now exists r]|intro; eexists; reflexivity].
        * split; [intros [? H]|intros [_ [? H]]]; discriminate.
      + split; [intros [? H]; discriminate|intros [H _]; contradiction].
  Qed.

  Theorem elaboration_sound xs a b p s x y : elaborate a b xs = Some p ->
      realizes (stage a) s x -> @run S _ _ p s x = Some y -> realizes (stage b) s y.
  Proof. intros _ H R. exact (@law S _ _ p s x y H R). Qed.
End Chains.

Print Assumptions solve_exact.
Print Assumptions order_independent.
Print Assumptions conflict.
Print Assumptions resolves_exactly.
Print Assumptions same_binding.
Print Assumptions constant_sound.
Print Assumptions elaborates_exactly.
Print Assumptions elaboration_sound.
