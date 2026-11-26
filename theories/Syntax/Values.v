(** * Values

    Runtime values and the value-has-type relation. Values carry no static
    type information (spec 2.7.1); tuples have exactly the fields of their
    type (2.3.2). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Lexical
  Syntax.Principals
  Syntax.Types.

(** ** Integers

    [int] values are signed 128-bit integers and [uint] values unsigned
    ones (spec 2.3.1). A literal outside the range is a parse error
    (2.2), and an operation whose result falls outside is a runtime error
    (3.1), so every integer value is in range. The range is part of the
    representation: [bounded lo hi] is the [Z]s from [lo] to [hi], both
    included, as a refinement ([Common.Base]), and [int128] and [uint128]
    are its two instances. Arithmetic computes on [Z] and comes back
    through [bounded_of_Z], which is [None] out of range: that [None] is
    the overflow error of the primitives. *)

Section Integers.

Local Open Scope Z_scope.

Definition int_min : Z := - 2 ^ 127.
Definition int_max : Z := 2 ^ 127 - 1.
Definition uint_max : Z := 2 ^ 128 - 1.

Definition in_range (lo hi z : Z) : bool := (lo <=? z) && (z <=? hi).

Lemma in_range_spec (lo hi z : Z) :
  in_range lo hi z = true <-> lo <= z <= hi.
Proof.
  unfold in_range. rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition bounded (lo hi : Z) : Type := refined (in_range lo hi).
Definition bounded_of_Z (lo hi z : Z) : option (bounded lo hi) :=
  refined_of (in_range lo hi) z.

Definition int128 : Type := bounded int_min int_max.
Definition uint128 : Type := bounded 0 uint_max.

Lemma bounded_range {lo hi : Z} (x : bounded lo hi) : lo <= rval x <= hi.
Proof. apply in_range_spec, rwf. Qed.

Lemma bounded_of_Z_none (lo hi z : Z) :
  bounded_of_Z lo hi z = None <-> ~ (lo <= z <= hi).
Proof.
  unfold bounded_of_Z, bounded. rewrite refined_of_none, <- in_range_spec.
  symmetry. apply not_true_iff_false.
Qed.

(** The bounds of [int] and [uint]. One past either end of [int] is out
    of range, and so is [-1] as a [uint]. *)
Example integer_examples :
  option_map rval (bounded_of_Z int_min int_max int_max) = Some int_max
  /\ bounded_of_Z int_min int_max (int_max + 1) = None
  /\ bounded_of_Z int_min int_max (int_min - 1) = None
  /\ option_map rval (bounded_of_Z 0 uint_max uint_max) = Some uint_max
  /\ bounded_of_Z 0 uint_max (-1) = None.
Proof. repeat split. Qed.

End Integers.

(** ** String characters

    A [string-ascii] value is a sequence of bytes from the [string-ascii]
    character set, and a [string-utf8] value a sequence of Unicode scalar
    values ([Syntax.Lexical], spec 2.2). Both are lists of characters,
    each a refinement by its set: of [Byte.byte] for [string-ascii], as
    for buffers, and of [N] for [string-utf8], whose code points go up to
    U+10FFFF. So a substring, a concatenation or a filtered string needs
    no new proof. The length of the list is what the type's bound counts:
    bytes for [string-ascii], code points for [string-utf8] (2.3.1). A
    [string-utf8] value is encoded in UTF-8 only at the chain ABI
    ([Host.Abi]). *)

Definition is_ascii_byte (b : Byte.byte) : bool :=
  in_ascii_charset (Byte.to_N b).

Definition ascii_char : Type := refined is_ascii_byte.
Definition code_point : Type := refined is_scalar_value.

Definition ascii_string : Type := list ascii_char.
Definition utf8_string : Type := list code_point.

(** The [\u{E9}] of [u"caf\u{E9}"] is a character; a surrogate is not,
    and neither is the byte DEL in a [string-ascii]. *)
Example string_examples :
  option_map rval (refined_of is_scalar_value 0xE9%N) = Some 0xE9%N
  /\ refined_of is_scalar_value 0xD800%N = None
  /\ option_map rval (refined_of is_ascii_byte Byte.x41) = Some Byte.x41
  /\ refined_of is_ascii_byte Byte.x7f = None.
Proof. repeat split. Qed.

(** ** Values

    The runtime values: one constructor for each kind of value of the
    type grammar (spec 2.3.1), and for each value prefix of the canonical
    encoding (value layer, section 3). A value carries no static type
    information (2.7.1): a list does not record its element type, and
    [none] or [(err e)] does not record the other side of its type.
    Whether a value has a type is a relation, stated in a later section.

    Contract-literal and trait-typed values are contract principals,
    [VPrincipal (PContract c)]: the type that names one contract, or a
    trait it conforms to, is static (2.3.1). Integers and characters are
    in range by construction ([int128], [uint128], [ascii_char],
    [code_point]). A buffer is a list of bytes. A tuple lists its fields
    as (name, value) pairs; as for tuple types, the order and distinctness
    of the names is a predicate, not part of [value].

    As for [ty], the generated induction principle has no hypothesis for
    the elements of a list or the fields of a tuple, so it is turned off
    and [value_ind] is written here, with [Forall] for both. *)

Local Unset Elimination Schemes.

Inductive value :=
| VInt (i : int128)
| VUInt (u : uint128)
| VBool (b : bool)
| VPrincipal (p : principal)
| VBuff (bs : list Byte.byte)
| VAscii (s : ascii_string)
| VUtf8 (s : utf8_string)
| VList (vs : list value)
| VNone
| VSome (v : value)
| VOk (v : value)
| VErr (v : value)
| VTuple (fields : list (string * value)).

Local Set Elimination Schemes.

Section ValueInd.
  Variable P : value -> Prop.

  Hypothesis H_int : forall i, P (VInt i).
  Hypothesis H_uint : forall u, P (VUInt u).
  Hypothesis H_bool : forall b, P (VBool b).
  Hypothesis H_principal : forall p, P (VPrincipal p).
  Hypothesis H_buff : forall bs, P (VBuff bs).
  Hypothesis H_ascii : forall s, P (VAscii s).
  Hypothesis H_utf8 : forall s, P (VUtf8 s).
  Hypothesis H_list : forall vs, Forall P vs -> P (VList vs).
  Hypothesis H_none : P VNone.
  Hypothesis H_some : forall v, P v -> P (VSome v).
  Hypothesis H_ok : forall v, P v -> P (VOk v).
  Hypothesis H_err : forall v, P v -> P (VErr v).
  Hypothesis H_tuple :
    forall fields, Forall (fun f => P (snd f)) fields -> P (VTuple fields).

  Fixpoint value_ind (v : value) : P v :=
    match v with
    | VInt i => H_int i
    | VUInt u => H_uint u
    | VBool b => H_bool b
    | VPrincipal p => H_principal p
    | VBuff bs => H_buff bs
    | VAscii s => H_ascii s
    | VUtf8 s => H_utf8 s
    | VList vs =>
        H_list vs
          ((fix elems_ind (ws : list value) : Forall P ws :=
              match ws with
              | [] => Forall_nil _
              | w :: rest => Forall_cons w (value_ind w) (elems_ind rest)
              end) vs)
    | VNone => H_none
    | VSome w => H_some w (value_ind w)
    | VOk w => H_ok w (value_ind w)
    | VErr w => H_err w (value_ind w)
    | VTuple fields =>
        H_tuple fields
          ((fix fields_ind (fs : list (string * value))
              : Forall (fun f => P (snd f)) fs :=
              match fs with
              | [] => Forall_nil _
              | (x, w) :: rest =>
                  Forall_cons (x, w) (value_ind w) (fields_ind rest)
              end) fields)
    end.
End ValueInd.

Register Scheme value_ind as ind_nodep for value.

(** A value of [example_listings_type]'s element type: listing 1, at
    price 100, by [example_principal]. A literal integer is built with
    [eq_refl] as its range proof. *)
Example example_listing : value :=
  VTuple
    [("id"%string, VUInt {| rval := 1%Z; rwf := eq_refl |});
     ("price"%string, VUInt {| rval := 100%Z; rwf := eq_refl |});
     ("seller"%string, VPrincipal (PStandard example_principal))].

(** ** Values of a type

    [value_has_type v t] says whether [v] is a value of type [t] (spec
    2.3.1):
    - a sequence fits when its length is within the bound: bytes for
      [buff] and [string-ascii], code points for [string-utf8], elements
      for [list], whose elements all have the element type;
    - [none] has every optional type, [(ok v)] and [(err v)] the response
      types whose side has [v]'s type;
    - a tuple has exactly the type's fields, in the same order, each with
      its field type; as the fields of a type are sorted
      ([sorted_tuples]), so are those of its values;
    - [never] has no value ([never_empty], 2.3.3);
    - a trait type [(trait X)] has every contract principal. Conformance
      is checked at compile time, never at runtime: a principal passed
      in a trait-typed parameter is not checked against the trait (2.5.8),
      and decoding a [(trait X)] admits any contract principal (value
      layer, section 3). The contract-literal type has its one
      principal.

    Runtime values have closed types: instantiation replaces type and
    size variables (2.6.2). The size rules compare a length with a
    numeral, so a type whose bound is a size variable has no value, and
    a type variable has none either. [none] still has type
    [(optional T)] for every [T], as the rule for [none] does not look
    at [T].

    [value_has_type] states these rules as an inductive relation, the
    reference definition, with one constructor per rule. Lists of
    elements and tuple fields have their own relations,
    [values_have_type] and [fields_have_types], mutually inductive with
    it. [value_has_typeb] decides it ([value_has_typeb_spec]). *)

Inductive value_has_type : value -> ty -> Prop :=
| VT_int i : value_has_type (VInt i) TInt
| VT_uint u : value_has_type (VUInt u) TUInt
| VT_bool b : value_has_type (VBool b) TBool
| VT_principal p : value_has_type (VPrincipal p) TPrincipal
| VT_trait c x : value_has_type (VPrincipal (PContract c)) (TTrait x)
| VT_contract c : value_has_type (VPrincipal (PContract c)) (TContract c)
| VT_buff bs (n : N) :
    (N.of_nat (length bs) <= n)%N -> value_has_type (VBuff bs) (TBuff (SLit n))
| VT_ascii s (n : N) :
    (N.of_nat (length s) <= n)%N -> value_has_type (VAscii s) (TAscii (SLit n))
| VT_utf8 s (n : N) :
    (N.of_nat (length s) <= n)%N -> value_has_type (VUtf8 s) (TUtf8 (SLit n))
| VT_list vs (n : N) t :
    (N.of_nat (length vs) <= n)%N -> values_have_type vs t ->
    value_has_type (VList vs) (TList (SLit n) t)
| VT_none t : value_has_type VNone (TOptional t)
| VT_some v t : value_has_type v t -> value_has_type (VSome v) (TOptional t)
| VT_ok v t e : value_has_type v t -> value_has_type (VOk v) (TResponse t e)
| VT_err v t e : value_has_type v e -> value_has_type (VErr v) (TResponse t e)
| VT_tuple fs gs :
    fields_have_types fs gs -> value_has_type (VTuple fs) (TTuple gs)

with values_have_type : list value -> ty -> Prop :=
| VsT_nil t : values_have_type [] t
| VsT_cons v vs t :
    value_has_type v t -> values_have_type vs t -> values_have_type (v :: vs) t

with fields_have_types : list (string * value) -> list (string * ty) -> Prop :=
| FT_nil : fields_have_types [] []
| FT_cons x v t fs gs :
    value_has_type v t -> fields_have_types fs gs ->
    fields_have_types ((x, v) :: fs) ((x, t) :: gs).

Scheme value_has_type_mut := Induction for value_has_type Sort Prop
  with values_have_type_mut := Induction for values_have_type Sort Prop
  with fields_have_types_mut := Induction for fields_have_types Sort Prop.

(** The decision procedure. It answers [false] wherever no rule applies,
    a size variable included: that is what the relation says, as
    [value_has_typeb_spec] proves. *)
Fixpoint value_has_typeb (v : value) (t : ty) : bool :=
  match v, t with
  | VInt _, TInt | VUInt _, TUInt | VBool _, TBool => true
  | VPrincipal _, TPrincipal => true
  | VPrincipal (PContract _), TTrait _ => true
  | VPrincipal (PContract c), TContract d =>
      if contract_id_eq_dec c d then true else false
  | VBuff bs, TBuff (SLit n) => (N.of_nat (length bs) <=? n)%N
  | VAscii s, TAscii (SLit n) => (N.of_nat (length s) <=? n)%N
  | VUtf8 s, TUtf8 (SLit n) => (N.of_nat (length s) <=? n)%N
  | VList vs, TList (SLit n) u =>
      (N.of_nat (length vs) <=? n)%N
      && forallb (fun w => value_has_typeb w u) vs
  | VNone, TOptional _ => true
  | VSome w, TOptional u => value_has_typeb w u
  | VOk w, TResponse u _ => value_has_typeb w u
  | VErr w, TResponse _ e => value_has_typeb w e
  | VTuple fs, TTuple gs =>
      (fix fields_have_typesb (fs : list (string * value))
           (gs : list (string * ty)) : bool :=
         match fs, gs with
         | [], [] => true
         | (x, w) :: fs', (y, u) :: gs' =>
             String.eqb x y && value_has_typeb w u && fields_have_typesb fs' gs'
         | _, _ => false
         end) fs gs
  | _, _ => false
  end.

Lemma value_has_typeb_sound (v : value) :
  forall t, value_has_typeb v t = true -> value_has_type v t.
Proof.
  (* Keep the pairs of a value and a type that the function can accept;
     a principal is matched on its kind, so split it to drop the rest. *)
  induction v as [| | | p | | | | vs IH | | v IH | v IH | v IH | fs IH];
    intros t H; destruct t; simpl in H;
    try discriminate; try (destruct p; discriminate).
  (* Scalars and the principal type. *)
  1-4: constructor.
  (* Buffers and strings: the bound is a numeral, the length within it. *)
  3-5: destruct n; try discriminate; constructor; apply N.leb_le, H.
  (* A contract principal and a trait or contract-literal type. *)
  - destruct p as [| c]; [discriminate | constructor].
  - destruct p as [| c']; simpl in H; [discriminate |].
    destruct (contract_id_eq_dec c' c) as [-> |]; [constructor | discriminate].
  (* Lists: the bound, then each element by its induction hypothesis. *)
  - destruct n; try discriminate. apply andb_prop in H as [Hn Hall].
    constructor; [apply N.leb_le, Hn |]. clear Hn. revert Hall.
    induction IH as [| w ws Hw _ IHws]; intros Hall; constructor.
    + apply Hw. simpl in Hall. now apply andb_prop in Hall as [? _].
    + apply IHws. simpl in Hall. now apply andb_prop in Hall as [_ ?].
  (* Options and responses. *)
  - constructor.
  - constructor. now apply IH.
  - constructor. now apply IH.
  - constructor. now apply IH.
  (* Tuples: field by field, with equal names. *)
  - constructor. revert fields H.
    induction IH as [| [x w] fs' Hw _ IHfs];
      intros [| [y u] gs] H; try discriminate.
    + constructor.
    + simpl in H. apply andb_prop in H as [H Hrest].
      apply andb_prop in H as [Hxy Hwu]. apply String.eqb_eq in Hxy as ->.
      constructor; [apply Hw, Hwu | apply IHfs, Hrest].
Qed.

Lemma value_has_typeb_complete (v : value) (t : ty) :
  value_has_type v t -> value_has_typeb v t = true.
Proof.
  (* By the joint induction principle: a list of elements decides to
     [forallb], and a list of fields to the tuple case of the
     function. *)
  revert v t.
  apply (value_has_type_mut
           (fun v t _ => value_has_typeb v t = true)
           (fun vs t _ => forallb (fun w => value_has_typeb w t) vs = true)
           (fun fs gs _ => value_has_typeb (VTuple fs) (TTuple gs) = true));
    intros; simpl in *;
    (* Rewrite with the induction hypotheses: a field's name equals
       itself, and each part decides to [true]. *)
    rewrite ?String.eqb_refl;
    repeat match goal with H : _ = true |- _ => rewrite H; clear H end;
    try reflexivity.
  (* A principal has the [principal] type, whatever its kind. *)
  all: try (destruct p; reflexivity).
  (* The contract-literal type of the value's own contract. *)
  all: try match goal with |- context [contract_id_eq_dec ?c ?c] =>
             destruct (contract_id_eq_dec c c); congruence end.
  (* Buffers, strings and lists: the length within the bound. *)
  all: rewrite ?andb_true_r; now apply N.leb_le.
Qed.

Lemma value_has_typeb_spec (v : value) (t : ty) :
  value_has_typeb v t = true <-> value_has_type v t.
Proof.
  split; [apply value_has_typeb_sound | apply value_has_typeb_complete].
Qed.

Lemma never_empty (v : value) : ~ value_has_type v TNever.
Proof. intros H. inversion H. Qed.

(** The listing has the element type of [example_listings_type], and a
    list of it the listings type. [none] is an [(optional never)], but
    no [some] is. [(err u1)] is not a [(response bool never)]. Three
    bytes do not fit a [(buff 2)]. A tuple with its fields out of order
    has no tuple type. A buffer has no type whose bound is a size
    variable. *)
Example value_has_type_examples :
  value_has_typeb (VList [example_listing]) example_listings_type = true
  /\ value_has_typeb VNone (TOptional TNever) = true
  /\ value_has_typeb (VSome (VBool true)) (TOptional TNever) = false
  /\ value_has_typeb (VErr (VUInt {| rval := 1%Z; rwf := eq_refl |}))
       (TResponse TBool TNever) = false
  /\ value_has_typeb (VBuff [Byte.x01; Byte.x02; Byte.x03]) (TBuff (SLit 2))
     = false
  /\ value_has_typeb
       (VTuple [("b"%string, VBool true); ("a"%string, VBool true)])
       (TTuple [("a"%string, TBool); ("b"%string, TBool)]) = false
  /\ value_has_typeb (VBuff []) (TBuff (SVar "N")) = false.
Proof. repeat split. Qed.
