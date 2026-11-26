(** * Subtyping

    The subtyping preorder and the join (spec 2.3.2): contract-literal
    types, structural sub-traits and equivalent traits, the join among
    principal-like types (two distinct equivalent traits join to
    [principal]), the join of a set taken as a whole rather than as a
    pairwise fold, and the "meet" relation used by overload checks. With
    equivalent traits, the join is not a least upper bound in the
    order-theoretic sense. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types.

(** ** Sub-traits

    [(trait X) <: (trait Y)] when every function required by [Y] is
    present in [X] with an identical signature (spec 2.3.2): name, kind
    and types. Two distinct traits that require the same functions are
    equivalent: each is a sub-trait of the other, and they stay distinct
    types. Which functions a trait requires is read from the trait
    definitions ([trait_defs], [Syntax.Types]); a sub-trait relation
    involving a trait with no definition is false. *)

(** [sigs] has the signature [s]. *)
Definition has_sig (sigs : list fn_sig) (s : fn_sig) : bool :=
  existsb (fun s' => if fn_sig_eq_dec s s' then true else false) sigs.

Lemma has_sig_In (sigs : list fn_sig) (s : fn_sig) :
  has_sig sigs s = true <-> In s sigs.
Proof.
  unfold has_sig. rewrite existsb_exists. split.
  - intros [s' [Hin Heq]]. destruct (fn_sig_eq_dec s s'); congruence.
  - intros Hin. exists s. split; [exact Hin |].
    destruct (fn_sig_eq_dec s s); congruence.
Qed.

Definition sub_trait (defs : trait_defs) (x y : trait_id) : bool :=
  match defs x, defs y with
  | Some sx, Some sy => forallb (has_sig sx) sy
  | _, _ => false
  end.

Definition equivalent_traits (defs : trait_defs) (x y : trait_id) : bool :=
  sub_trait defs x y && sub_trait defs y x.

(** [x] is a sub-trait of [y] when every signature of [y] is one of
    [x]. *)
Lemma sub_trait_spec (defs : trait_defs) (x y : trait_id) :
  sub_trait defs x y = true <->
  exists sx sy, defs x = Some sx /\ defs y = Some sy /\
                (forall s, In s sy -> In s sx).
Proof.
  unfold sub_trait. destruct (defs x) as [sx |], (defs y) as [sy |];
    split; try discriminate; try (intros (? & ? & H & H' & _); discriminate).
  - rewrite forallb_forall. intros H. exists sx, sy.
    split; [reflexivity | split; [reflexivity |]].
    intros s Hs. apply has_sig_In, H, Hs.
  - intros (sx' & sy' & Hx & Hy & H). injection Hx as <-. injection Hy as <-.
    apply forallb_forall. intros s Hs. apply has_sig_In, H, Hs.
Qed.

Lemma sub_trait_refl (defs : trait_defs) (x : trait_id) (sx : list fn_sig) :
  defs x = Some sx -> sub_trait defs x x = true.
Proof.
  intros Hx. apply sub_trait_spec. exists sx, sx. auto.
Qed.

Lemma sub_trait_trans (defs : trait_defs) (x y z : trait_id) :
  sub_trait defs x y = true -> sub_trait defs y z = true -> sub_trait defs x z = true.
Proof.
  rewrite !sub_trait_spec.
  intros (sx & sy & Hx & Hy & Hxy) (sy' & sz & Hy' & Hz & Hyz).
  rewrite Hy in Hy'. injection Hy' as <-.
  exists sx, sz. auto.
Qed.

(** The traits of 2.3.2: [p] requires [f] and [g], [q] requires [f]
    and [h], [r] requires only [f]; [a] and [b] both require [f] and
    [g]. [p] and [q] are sub-traits of [r] and not of each other; [a]
    and [b] are equivalent. *)
Section TraitExamples.
  Let sig (name : string) : fn_sig :=
    {| fs_name := name; fs_kind := IfPublic; fs_params := [];
       fs_result := TResponse TBool TUInt |}.
  Let trait (name : string) : trait_id :=
    {| ti_contract := example_contract; ti_name := name |}.
  Let defs : trait_defs := fun x =>
    match ti_name x with
    | "p" | "a" | "b" => Some [sig "f"; sig "g"]
    | "q" => Some [sig "f"; sig "h"]
    | "r" => Some [sig "f"]
    | _ => None
    end%string.

  Example trait_examples :
    sub_trait defs (trait "p") (trait "r") = true
    /\ sub_trait defs (trait "q") (trait "r") = true
    /\ sub_trait defs (trait "p") (trait "q") = false
    /\ sub_trait defs (trait "r") (trait "p") = false
    /\ equivalent_traits defs (trait "a") (trait "b") = true
    /\ sub_trait defs (trait "z") (trait "z") = false.
  Proof. repeat split. Qed.
End TraitExamples.

(** ** The subtyping relation

    Subtyping is "the smallest reflexive, transitive relation" closed
    under the rules of spec 2.3.2. [subtype] states it as written: one
    constructor per rule, and two for reflexivity and transitivity. It
    is the reference definition; a structural decision procedure is
    proved equivalent to it in a later section.

    Two rules depend on facts outside the type: [(trait X) <: (trait Y)]
    on the trait definitions ([defs], [sub_trait]), and the contract
    literal type of [c] [<: (trait X)] on whether [c] conforms to [X]
    ([conforms]). Conformance is the rule of [impl-trait] applied to
    [c]'s declared signatures in [abi.types] (value layer 5.2), so it
    is a parameter here, provided by the host ([Host.Abi]).

    The size rules compare numerals, [N <= M], as the spec states them.
    Subtyping compares closed types: instantiation substitutes before it
    compares (2.6.2), and typing works on instances. So the rules have
    no case for a size variable, and a type with one is related only
    through the rules that do not look at sizes: reflexivity, [never],
    and the components of [optional], [response] and tuples.

    Two tuple types are related when they have the same field names, in
    the same order, and related field types: [fields_subtype]. On
    sorted tuples ([sorted_tuples]), which elaboration produces, "the
    same field names" in order is the same as the same set of field
    names (2.3.2). As the tuple rule needs a relation on field lists,
    [subtype] and [fields_subtype] are mutually inductive, and [Scheme]
    generates their joint induction principle. *)

Section Subtype.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  Inductive subtype : ty -> ty -> Prop :=
  | ST_refl t : subtype t t
  | ST_trans s t u : subtype s t -> subtype t u -> subtype s u
  | ST_never t : subtype TNever t
  | ST_buff (n m : N) :
      (n <= m)%N -> subtype (TBuff (SLit n)) (TBuff (SLit m))
  | ST_ascii (n m : N) :
      (n <= m)%N -> subtype (TAscii (SLit n)) (TAscii (SLit m))
  | ST_utf8 (n m : N) :
      (n <= m)%N -> subtype (TUtf8 (SLit n)) (TUtf8 (SLit m))
  | ST_list (n m : N) s t :
      (n <= m)%N -> subtype s t ->
      subtype (TList (SLit n) s) (TList (SLit m) t)
  | ST_optional s t : subtype s t -> subtype (TOptional s) (TOptional t)
  | ST_response s1 s2 t1 t2 :
      subtype s1 t1 -> subtype s2 t2 ->
      subtype (TResponse s1 s2) (TResponse t1 t2)
  | ST_tuple fs gs : fields_subtype fs gs -> subtype (TTuple fs) (TTuple gs)
  | ST_contract_trait c x :
      conforms c x = true -> subtype (TContract c) (TTrait x)
  | ST_contract_principal c : subtype (TContract c) TPrincipal
  | ST_trait_trait x y :
      sub_trait defs x y = true -> subtype (TTrait x) (TTrait y)
  | ST_trait_principal x : subtype (TTrait x) TPrincipal

  with fields_subtype : list (string * ty) -> list (string * ty) -> Prop :=
  | FS_nil : fields_subtype [] []
  | FS_cons x s t fs gs :
      subtype s t -> fields_subtype fs gs ->
      fields_subtype ((x, s) :: fs) ((x, t) :: gs).

End Subtype.

Scheme subtype_mut := Induction for subtype Sort Prop
  with fields_subtype_mut := Induction for fields_subtype Sort Prop.

(** The two lubs of 2.3.2 rest on [(response int never) <: (response int
    uint)] and [(list 0 never) <: (list 1 int)]; a contract literal is
    a [principal]. A negative example, such as [(buff 32)] not below
    [(buff 20)], needs the decision procedure: transitivity makes it
    hard to refute directly. *)
Example subtype_examples (defs : trait_defs) conforms :
  subtype defs conforms (TResponse TInt TNever) (TResponse TInt TUInt)
  /\ subtype defs conforms (TList (SLit 0) TNever) (TList (SLit 1) TInt)
  /\ subtype defs conforms (TContract example_contract) TPrincipal.
Proof.
  repeat split.
  - apply ST_response; [apply ST_refl | apply ST_never].
  - apply ST_list; [lia | apply ST_never].
  - apply ST_contract_principal.
Qed.
