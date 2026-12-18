(** * Primitive signatures

    Typing signatures of the 71 primitives (spec chapter 3), including
    families over [int]/[uint], rest parameters, size-term arguments, a
    reference-kind argument ([emit]), and size arithmetic.

    Signatures are data: a call of a primitive is typed by the same
    instantiation and overload resolution as a call of a generic
    definition (spec 2.6.2, [Typing.Instantiation]). A family, "for [I]
    in {...}", is one signature per listed type, so its members are
    overloads of one name. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Syntax.Ast.

(** ** The signature language

    Chapter 3 writes signatures in the notation of spec 2.1, with three
    things a contract author never writes:
    - a sequence-kind variable [S], with [S[N]] for that kind at bound
      [N] and [elem(S)] for its element type (3.3). [S] is one variable,
      not a family of four signatures: a kind has no least member, so a
      call that only an argument of type [never] would fix, such as
      [(len (panic))], is a type error, where four overloads would make
      it an ambiguity error (2.6.2);
    - size arithmetic in results: [N + M], [K × M] (2.3.5, note), and
      [serialized-size(T)], the largest encoding of a value of [T]
      (3.4);
    - parameters that are not values: a size term ([size], as in
      [as-max-len?]) and a type expression ([type], in
      [from-consensus-buff?]), besides the reference kinds of 2.3.7.

    [sig_ty] is the type of a parameter or result. It has the types of
    [ty] that a parameter can have, a type variable ([SgVar]), and the
    two forms of a kind variable ([SgSeq], [SgElem]). Its sizes are
    [sig_size]s. The three kinds of variables have separate names: [K]
    is a type variable in [(map K V)]. A trait type ([SgTrait]) occurs
    in no primitive signature, but a [define-private] may take one, and
    the generic definitions of a contract are written in the same
    language, so that one instantiation serves both
    ([Typing.Instantiation]). The contract-literal type ([SgContract])
    cannot be written in source, so no definition's parameter has it;
    an instantiation can put it in one, since a type variable takes the
    type of its argument, and a contract literal's is that type
    (2.3.1). A function parameter is called inside its instance at
    such a type, so the signature it has there has it.

    [SzRestSum] is the size of [concat]'s result beyond its first
    argument: the exact sum of the bounds [M1 ... Mk] of the rest
    arguments, which are sequences, or [K × M] for a spread of type
    [(list K S[M])] (3.3). It reads the bounds of the arguments' own
    types, so it names no variable. The rest arguments are admitted as
    for any rest parameter, as one list with one instantiation of [M];
    only the result is tighter than that instantiation gives, which
    2.6.5 allows a primitive: "Their result type may be tighter than a
    user definition could state; [concat]'s bound, for example, is the
    exact sum of its arguments' bounds".

    [SzSerialized t] is [serialized-size] of the type [t] under the
    instantiation. It takes a type, as the spec's notation does, so
    sizes contain types and types contain sizes: [sig_size] and
    [sig_ty] are mutually inductive.

    As for [ty], a tuple holds its fields in a list, so the generated
    induction principle would have no hypothesis for them. Generation
    is turned off around the two types, and their joint induction
    principle, [sig_ty_size_ind], is written by hand, with [Forall]
    over the fields. *)

Local Unset Elimination Schemes.

Inductive sig_size :=
| SzLit (n : N)
| SzVar (x : string)
| SzAdd (a b : sig_size)
| SzMul (a b : sig_size)
| SzSerialized (t : sig_ty)
| SzRestSum

with sig_ty :=
| SgInt
| SgUInt
| SgBool
| SgPrincipal
| SgNever
| SgBuff (n : sig_size)
| SgAscii (n : sig_size)
| SgUtf8 (n : sig_size)
| SgList (n : sig_size) (t : sig_ty)
| SgOptional (t : sig_ty)
| SgResponse (t e : sig_ty)
| SgTuple (fields : list (string * sig_ty))
| SgVar (x : string)
| SgSeq (s : string) (n : sig_size)
| SgElem (s : string)
| SgTrait (x : trait_id)
| SgContract (c : contract_id).

Local Set Elimination Schemes.

(** The joint induction principle: [P] on types and [Q] on sizes, each
    case assuming them of the components, sizes included. [induction]
    takes it with [using sig_ty_size_ind] and both motives;
    [sig_size_ty_ind] is the same with the conclusion on sizes. *)
Section SigInd.
  Variable P : sig_ty -> Prop.
  Variable Q : sig_size -> Prop.

  Hypothesis H_lit : forall n, Q (SzLit n).
  Hypothesis H_svar : forall x, Q (SzVar x).
  Hypothesis H_add : forall a b, Q a -> Q b -> Q (SzAdd a b).
  Hypothesis H_mul : forall a b, Q a -> Q b -> Q (SzMul a b).
  Hypothesis H_serialized : forall t, P t -> Q (SzSerialized t).
  Hypothesis H_rest_sum : Q SzRestSum.

  Hypothesis H_int : P SgInt.
  Hypothesis H_uint : P SgUInt.
  Hypothesis H_bool : P SgBool.
  Hypothesis H_principal : P SgPrincipal.
  Hypothesis H_never : P SgNever.
  Hypothesis H_buff : forall n, Q n -> P (SgBuff n).
  Hypothesis H_ascii : forall n, Q n -> P (SgAscii n).
  Hypothesis H_utf8 : forall n, Q n -> P (SgUtf8 n).
  Hypothesis H_list : forall n t, Q n -> P t -> P (SgList n t).
  Hypothesis H_optional : forall t, P t -> P (SgOptional t).
  Hypothesis H_response : forall t e, P t -> P e -> P (SgResponse t e).
  Hypothesis H_tuple :
    forall fields, Forall (fun f => P (snd f)) fields -> P (SgTuple fields).
  Hypothesis H_var : forall x, P (SgVar x).
  Hypothesis H_seq : forall s n, Q n -> P (SgSeq s n).
  Hypothesis H_elem : forall s, P (SgElem s).
  Hypothesis H_trait : forall x, P (SgTrait x).
  Hypothesis H_contract : forall c, P (SgContract c).

  Fixpoint sig_ty_size_ind (t : sig_ty) : P t :=
    match t with
    | SgInt => H_int
    | SgUInt => H_uint
    | SgBool => H_bool
    | SgPrincipal => H_principal
    | SgNever => H_never
    | SgBuff n => H_buff n (sig_size_ty_ind n)
    | SgAscii n => H_ascii n (sig_size_ty_ind n)
    | SgUtf8 n => H_utf8 n (sig_size_ty_ind n)
    | SgList n u => H_list n u (sig_size_ty_ind n) (sig_ty_size_ind u)
    | SgOptional u => H_optional u (sig_ty_size_ind u)
    | SgResponse u e => H_response u e (sig_ty_size_ind u) (sig_ty_size_ind e)
    | SgTuple fields =>
        H_tuple fields
          ((fix fields_ind (fs : list (string * sig_ty))
              : Forall (fun f => P (snd f)) fs :=
              match fs with
              | [] => Forall_nil _
              | (x, u) :: rest =>
                  Forall_cons (x, u) (sig_ty_size_ind u) (fields_ind rest)
              end) fields)
    | SgVar x => H_var x
    | SgSeq s n => H_seq s n (sig_size_ty_ind n)
    | SgElem s => H_elem s
    | SgTrait x => H_trait x
    | SgContract c => H_contract c
    end

  with sig_size_ty_ind (n : sig_size) : Q n :=
    match n with
    | SzLit k => H_lit k
    | SzVar x => H_svar x
    | SzAdd a b => H_add a b (sig_size_ty_ind a) (sig_size_ty_ind b)
    | SzMul a b => H_mul a b (sig_size_ty_ind a) (sig_size_ty_ind b)
    | SzSerialized t => H_serialized t (sig_ty_size_ind t)
    | SzRestSum => H_rest_sum
    end.
End SigInd.

(** A parameter: a value of a type; a reference to a definition
    (2.3.7); a size term, which fixes the size variable it names; or a
    type expression, which fixes the type variable it names. *)
Inductive sig_param :=
| PValue (t : sig_ty)
| PReference (r : ref_kind sig_ty)
| PSize (n : string)
| PType (t : string).

(** Conditions the table states on an instantiation, outside the types:
    a type that MUST be storable ([to-consensus-buff],
    [from-consensus-buff?]), and a size with an upper bound (the width of
    the [*-to-buff-*] family, at most 16). *)
Inductive sig_cond :=
| CStorable (t : string)
| CSizeAtMost (n : string) (bound : N).

(** Where a signature's result comes from:
    - a primitive's result type is stated, in chapter 3 ([RStated]);
    - a contract function's is inferred from the body of each instance
      (2.6.4): the instance is typed with the substitution applied, so
      the function has no result type of its own, only results, one per
      instance ([RInferred]). It names the function, and with the
      parameters, the definition: definitions of one name are told
      apart by their parameters, which do not overlap (2.6.2). *)
Inductive sig_result :=
| RStated (t : sig_ty)
| RInferred (f : string).

(** A signature: fixed parameters, an optional rest parameter (written
    [T...], 2.6.5), the result, and the conditions. *)
Record signature := {
  sg_params : list sig_param;
  sg_rest : option sig_ty;
  sg_result : sig_result;
  sg_conds : list sig_cond;
}.

(** The result type a signature states, if it states one. *)
Definition stated_result (s : signature) : option sig_ty :=
  match sg_result s with
  | RStated t => Some t
  | RInferred _ => None
  end.

(** Rows of chapter 3, written in this language:
    - [+] at [int], [(int int...) -> int] (3.1);
    - [concat], [(S[N] S[M]...) -> S[N + M1 + ... + Mk]] (3.3);
    - [map], [((function (elem(S)) U) S[N]) -> (list N U)] (3.3);
    - [uint-to-buff-be], [(uint size) -> (buff W)], [W] at most 16
      (3.4);
    - [to-consensus-buff], [(T) -> (buff serialized-size(T))], [T]
      storable (3.4);
    - [emit], [((event T) T) -> bool] (3.10). *)
Section SignatureExamples.
Local Open Scope string_scope.

#[local] Definition ex_add_int : signature :=
  {| sg_params := [PValue SgInt]; sg_rest := Some SgInt;
     sg_result := RStated SgInt; sg_conds := [] |}.

#[local] Definition ex_concat : signature :=
  {| sg_params := [PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := Some (SgSeq "S" (SzVar "M"));
     sg_result := RStated (SgSeq "S" (SzAdd (SzVar "N") SzRestSum));
     sg_conds := [] |}.

#[local] Definition ex_map : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None;
     sg_result := RStated (SgList (SzVar "N") (SgVar "U"));
     sg_conds := [] |}.

#[local] Definition ex_uint_to_buff_be : signature :=
  {| sg_params := [PValue SgUInt; PSize "W"]; sg_rest := None;
     sg_result := RStated (SgBuff (SzVar "W")); sg_conds := [CSizeAtMost "W" 16] |}.

#[local] Definition ex_to_consensus_buff : signature :=
  {| sg_params := [PValue (SgVar "T")]; sg_rest := None;
     sg_result := RStated (SgBuff (SzSerialized (SgVar "T")));
     sg_conds := [CStorable "T"] |}.

#[local] Definition ex_emit : signature :=
  {| sg_params := [PReference (REvent (SgVar "T")); PValue (SgVar "T")];
     sg_rest := None; sg_result := RStated SgBool; sg_conds := [] |}.

End SignatureExamples.

(** ** Decidable equality

    Overload resolution tells two candidates apart, and two definitions
    of a function argument (2.6.2), so equality on signatures is
    decidable. As for [ty], [decide equality] has no induction
    hypothesis for the field types of a tuple, and here sizes and types
    are mutually inductive: equality on them is first a pair of boolean
    functions, [sig_ty_eqb] and [sig_size_eqb], proved correct with
    [sig_ty_size_ind], and [sig_ty_eq_dec] is built from them. *)

(** Two sizes, and two types, are the same term, compared constructor by
    constructor; a tuple's fields in order, name and type. *)
Fixpoint sig_size_eqb (a b : sig_size) : bool :=
  match a, b with
  | SzLit n, SzLit m => N.eqb n m
  | SzVar x, SzVar y => String.eqb x y
  | SzAdd a1 a2, SzAdd b1 b2 | SzMul a1 a2, SzMul b1 b2 =>
      sig_size_eqb a1 b1 && sig_size_eqb a2 b2
  | SzSerialized t, SzSerialized u => sig_ty_eqb t u
  | SzRestSum, SzRestSum => true
  | _, _ => false
  end

with sig_ty_eqb (s t : sig_ty) : bool :=
  match s, t with
  | SgInt, SgInt | SgUInt, SgUInt | SgBool, SgBool
  | SgPrincipal, SgPrincipal | SgNever, SgNever => true
  | SgBuff n, SgBuff m | SgAscii n, SgAscii m | SgUtf8 n, SgUtf8 m => sig_size_eqb n m
  | SgList n u, SgList m v => sig_size_eqb n m && sig_ty_eqb u v
  | SgOptional u, SgOptional v => sig_ty_eqb u v
  | SgResponse u e, SgResponse v f => sig_ty_eqb u v && sig_ty_eqb e f
  | SgTuple fs, SgTuple gs =>
      (fix fields_eqb (fs gs : list (string * sig_ty)) : bool :=
         match fs, gs with
         | [], [] => true
         | (x, u) :: fs', (y, v) :: gs' =>
             String.eqb x y && sig_ty_eqb u v && fields_eqb fs' gs'
         | _, _ => false
         end) fs gs
  | SgVar x, SgVar y => String.eqb x y
  | SgSeq x n, SgSeq y m => String.eqb x y && sig_size_eqb n m
  | SgElem x, SgElem y => String.eqb x y
  | SgTrait x, SgTrait y => if trait_id_eq_dec x y then true else false
  | SgContract c, SgContract d => if contract_id_eq_dec c d then true else false
  | _, _ => false
  end.

Lemma sig_ty_eqb_true (s t : sig_ty) : sig_ty_eqb s t = true -> s = t.
Proof.
  revert s t.
  apply (sig_ty_size_ind (fun s => forall t, sig_ty_eqb s t = true -> s = t)
                         (fun a => forall b, sig_size_eqb a b = true -> a = b)).
  (* The components first, up to the term compared with. *)
  all: repeat lazymatch goal with
         | |- forall t : sig_ty, sig_ty_eqb _ t = true -> _ => fail
         | |- forall b : sig_size, sig_size_eqb _ b = true -> _ => fail
         | |- _ => intro
         end.
  (* Then split it; mismatched constructors give [false = true], and
     each component is equal, by its test or the induction hypothesis. *)
  all: intros [] Heq; cbn in Heq; try discriminate Heq;
    repeat match goal with
      | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
      | H : (if ?d then _ else false) = true |- _ => destruct d; [| discriminate H]
      | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
      | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
      | IH : forall t, sig_ty_eqb ?u t = true -> ?u = t,
        H : sig_ty_eqb ?u _ = true |- _ => apply IH in H
      | IH : forall b, sig_size_eqb ?a b = true -> ?a = b,
        H : sig_size_eqb ?a _ = true |- _ => apply IH in H
      end;
    subst; try reflexivity.
  (* Tuples are left: walk both field lists together, with the induction
     hypothesis for each field type from [Forall]. *)
  match goal with
  | H : Forall _ ?fs |- SgTuple ?fs = SgTuple ?gs =>
      revert gs Heq; induction H as [| [x u] fs Hu _ IH]
  end;
    intros [| [y v] gs] Heq; cbn in *; try discriminate; [reflexivity |].
  apply andb_prop in Heq as [Heq Hgs]. apply andb_prop in Heq as [Hx Huv].
  apply String.eqb_eq in Hx as ->. apply Hu in Huv as ->.
  specialize (IH gs Hgs). congruence.
Qed.

Lemma sig_ty_eqb_refl (t : sig_ty) : sig_ty_eqb t t = true.
Proof.
  revert t.
  apply (sig_ty_size_ind (fun t => sig_ty_eqb t t = true) (fun a => sig_size_eqb a a = true));
    cbv beta; intros; cbn;
    (* A decision on two equal traits: its [right] case is a
       contradiction. *)
    repeat match goal with
      | |- context [if ?d then _ else false] => destruct d; [| congruence]
      end;
    (* Equal names and numerals compare [true]; a component does by
       induction. *)
    rewrite ?String.eqb_refl, ?N.eqb_refl;
    repeat match goal with H : ?b = true |- context [?b] => rewrite H end;
    try reflexivity.
  (* Tuples: walk the field list, with the induction hypothesis for each
     field type from [Forall]. *)
  match goal with H : Forall _ _ |- _ => induction H as [| [x u] fs Hu _ IH] end;
    cbn in *; [reflexivity |].
  now rewrite String.eqb_refl, Hu, IH.
Qed.

Lemma sig_ty_eqb_eq (s t : sig_ty) : sig_ty_eqb s t = true <-> s = t.
Proof. split; [apply sig_ty_eqb_true | intros ->; apply sig_ty_eqb_refl]. Qed.

Lemma sig_ty_eq_dec (s t : sig_ty) : {s = t} + {s <> t}.
Proof.
  destruct (sig_ty_eqb s t) eqn:E; [left | right].
  - now apply sig_ty_eqb_eq.
  - intros H. apply sig_ty_eqb_eq in H. congruence.
Defined.

Lemma sig_param_eq_dec (p q : sig_param) : {p = q} + {p <> q}.
Proof.
  decide equality;
    solve [apply sig_ty_eq_dec | apply (ref_kind_eq_dec sig_ty_eq_dec) | apply string_dec].
Defined.

Lemma sig_cond_eq_dec (c d : sig_cond) : {c = d} + {c <> d}.
Proof. decide equality; solve [apply string_dec | apply N.eq_dec]. Defined.

Lemma sig_result_eq_dec (r q : sig_result) : {r = q} + {r <> q}.
Proof. decide equality; solve [apply sig_ty_eq_dec | apply string_dec]. Defined.

Lemma signature_eq_dec (s t : signature) : {s = t} + {s <> t}.
Proof.
  decide equality;
    solve [ apply (list_eq_dec sig_param_eq_dec) | apply (list_eq_dec sig_cond_eq_dec)
          | apply sig_result_eq_dec | decide equality; apply sig_ty_eq_dec ].
Defined.

(** [map]'s signature is itself, and not [concat]'s: the decision
    computes. *)
Example signature_eq_dec_computes :
  (if signature_eq_dec ex_map ex_map then 1 else 2) = 1
  /\ (if signature_eq_dec ex_map ex_concat then 1 else 2) = 2.
Proof. split; reflexivity. Qed.

(** ** The primitives

    The 71 primitives of chapter 3, one inductive per section (3.1 to
    3.10), so that the semantics of a section, in its own file, matches
    on that section's primitives alone. [prim] gathers them, and
    [prim_name] gives the name a contract writes.

    The count of each section and the total are those of 3.11, and the
    names are distinct ([prim_counts], [prim_names_distinct]). Every
    primitive is in [all_prims] ([all_prims_complete]), so the counts
    are those of the inductives, not of a list that could miss one. *)

(** 3.1 Arithmetic. *)
Inductive arith_prim :=
| ArAdd | ArSub | ArMul | ArDiv | ArMod | ArToInt | ArToUInt
| ArBitAnd | ArBitOr | ArBitXor | ArBitNot | ArBitShiftLeft | ArBitShiftRight.

(** 3.2 Comparison and equality. *)
Inductive compare_prim :=
| CmpLt | CmpLe | CmpGt | CmpGe | CmpIsEq.

(** 3.3 Sequences. *)
Inductive seq_prim :=
| SqLen | SqConcat | SqElementAt | SqSlice | SqAsMaxLen
| SqMap | SqFilter | SqFoldLeft | SqFoldRight.

(** 3.4 Conversions and serialization, with Bitcoin transaction
    parsing. *)
Inductive conv_prim :=
| CvBuffToUIntBE | CvUIntToBuffBE | CvUIntToBuffLE | CvIntToBuffBE
| CvIntToBuffLE | CvToConsensusBuff | CvFromConsensusBuff
| CvGetBitcoinTxOutput.

(** 3.5 Principals. *)
Inductive principal_prim :=
| PrPrincipalToAscii | PrContractHash.

(** 3.6 Cryptography. *)
Inductive crypto_prim :=
| CrRipemd160 | CrSha256 | CrSha512 | CrSha512_256 | CrKeccak256
| CrSecp256k1Recover | CrSecp256k1Verify | CrSecp256k1Decompress
| CrSecp256r1Verify | CrEd25519Verify.

(** 3.7 Contract storage. *)
Inductive storage_prim :=
| StVarGet | StVarSet | StMapGet | StMapSet | StMapDelete.

(** 3.8 Assets. *)
Inductive asset_prim :=
| AsFtMint | AsFtBurn | AsFtTransfer | AsFtGetBalance | AsFtGetSupply
| AsNftMint | AsNftBurn | AsNftTransfer | AsNftGetOwner
| AsStxTransfer | AsStxBurn | AsStxAccount.

(** 3.9 Transaction and chain context. *)
Inductive context_prim :=
| CxGetCurrentContext | CxGetStacksBlockInfo | CxGetTenureInfo
| CxGetBurnBlockInfo.

(** 3.10 Events and control. *)
Inductive control_prim :=
| EvEmit | EvLog | EvPanic.

Inductive prim :=
| PrimArith (p : arith_prim)
| PrimCompare (p : compare_prim)
| PrimSeq (p : seq_prim)
| PrimConv (p : conv_prim)
| PrimPrincipal (p : principal_prim)
| PrimCrypto (p : crypto_prim)
| PrimStorage (p : storage_prim)
| PrimAsset (p : asset_prim)
| PrimContext (p : context_prim)
| PrimControl (p : control_prim).

(** *** Names *)

Section Names.
Local Open Scope string_scope.

Definition arith_name (p : arith_prim) : string :=
  match p with
  | ArAdd => "+" | ArSub => "-" | ArMul => "*" | ArDiv => "/"
  | ArMod => "mod" | ArToInt => "to-int" | ArToUInt => "to-uint"
  | ArBitAnd => "bit-and" | ArBitOr => "bit-or" | ArBitXor => "bit-xor"
  | ArBitNot => "bit-not" | ArBitShiftLeft => "bit-shift-left"
  | ArBitShiftRight => "bit-shift-right"
  end.

Definition compare_name (p : compare_prim) : string :=
  match p with
  | CmpLt => "<" | CmpLe => "<=" | CmpGt => ">" | CmpGe => ">="
  | CmpIsEq => "is-eq"
  end.

Definition seq_name (p : seq_prim) : string :=
  match p with
  | SqLen => "len" | SqConcat => "concat" | SqElementAt => "element-at?"
  | SqSlice => "slice?" | SqAsMaxLen => "as-max-len?" | SqMap => "map"
  | SqFilter => "filter" | SqFoldLeft => "fold-left"
  | SqFoldRight => "fold-right"
  end.

Definition conv_name (p : conv_prim) : string :=
  match p with
  | CvBuffToUIntBE => "buff-to-uint-be"
  | CvUIntToBuffBE => "uint-to-buff-be"
  | CvUIntToBuffLE => "uint-to-buff-le"
  | CvIntToBuffBE => "int-to-buff-be"
  | CvIntToBuffLE => "int-to-buff-le"
  | CvToConsensusBuff => "to-consensus-buff"
  | CvFromConsensusBuff => "from-consensus-buff?"
  | CvGetBitcoinTxOutput => "get-bitcoin-tx-output?"
  end.

Definition principal_name (p : principal_prim) : string :=
  match p with
  | PrPrincipalToAscii => "principal-to-ascii"
  | PrContractHash => "contract-hash?"
  end.

Definition crypto_name (p : crypto_prim) : string :=
  match p with
  | CrRipemd160 => "ripemd160" | CrSha256 => "sha256" | CrSha512 => "sha512"
  | CrSha512_256 => "sha512/256" | CrKeccak256 => "keccak256"
  | CrSecp256k1Recover => "secp256k1-recover?"
  | CrSecp256k1Verify => "secp256k1-verify"
  | CrSecp256k1Decompress => "secp256k1-decompress?"
  | CrSecp256r1Verify => "secp256r1-verify"
  | CrEd25519Verify => "ed25519-verify"
  end.

Definition storage_name (p : storage_prim) : string :=
  match p with
  | StVarGet => "var-get" | StVarSet => "var-set" | StMapGet => "map-get?"
  | StMapSet => "map-set" | StMapDelete => "map-delete"
  end.

Definition asset_name (p : asset_prim) : string :=
  match p with
  | AsFtMint => "ft-mint?" | AsFtBurn => "ft-burn?"
  | AsFtTransfer => "ft-transfer?" | AsFtGetBalance => "ft-get-balance"
  | AsFtGetSupply => "ft-get-supply" | AsNftMint => "nft-mint?"
  | AsNftBurn => "nft-burn?" | AsNftTransfer => "nft-transfer?"
  | AsNftGetOwner => "nft-get-owner?" | AsStxTransfer => "stx-transfer?"
  | AsStxBurn => "stx-burn?" | AsStxAccount => "stx-account"
  end.

Definition context_name (p : context_prim) : string :=
  match p with
  | CxGetCurrentContext => "get-current-context"
  | CxGetStacksBlockInfo => "get-stacks-block-info?"
  | CxGetTenureInfo => "get-tenure-info?"
  | CxGetBurnBlockInfo => "get-burn-block-info?"
  end.

Definition control_name (p : control_prim) : string :=
  match p with
  | EvEmit => "emit" | EvLog => "log" | EvPanic => "panic"
  end.

End Names.

Definition prim_name (p : prim) : string :=
  match p with
  | PrimArith p => arith_name p
  | PrimCompare p => compare_name p
  | PrimSeq p => seq_name p
  | PrimConv p => conv_name p
  | PrimPrincipal p => principal_name p
  | PrimCrypto p => crypto_name p
  | PrimStorage p => storage_name p
  | PrimAsset p => asset_name p
  | PrimContext p => context_name p
  | PrimControl p => control_name p
  end.

(** *** All the primitives, counted *)

Definition all_arith : list arith_prim :=
  [ArAdd; ArSub; ArMul; ArDiv; ArMod; ArToInt; ArToUInt; ArBitAnd; ArBitOr;
   ArBitXor; ArBitNot; ArBitShiftLeft; ArBitShiftRight].
Definition all_compare : list compare_prim :=
  [CmpLt; CmpLe; CmpGt; CmpGe; CmpIsEq].
Definition all_seq : list seq_prim :=
  [SqLen; SqConcat; SqElementAt; SqSlice; SqAsMaxLen; SqMap; SqFilter;
   SqFoldLeft; SqFoldRight].
Definition all_conv : list conv_prim :=
  [CvBuffToUIntBE; CvUIntToBuffBE; CvUIntToBuffLE; CvIntToBuffBE;
   CvIntToBuffLE; CvToConsensusBuff; CvFromConsensusBuff;
   CvGetBitcoinTxOutput].
Definition all_principal : list principal_prim :=
  [PrPrincipalToAscii; PrContractHash].
Definition all_crypto : list crypto_prim :=
  [CrRipemd160; CrSha256; CrSha512; CrSha512_256; CrKeccak256;
   CrSecp256k1Recover; CrSecp256k1Verify; CrSecp256k1Decompress;
   CrSecp256r1Verify; CrEd25519Verify].
Definition all_storage : list storage_prim :=
  [StVarGet; StVarSet; StMapGet; StMapSet; StMapDelete].
Definition all_asset : list asset_prim :=
  [AsFtMint; AsFtBurn; AsFtTransfer; AsFtGetBalance; AsFtGetSupply;
   AsNftMint; AsNftBurn; AsNftTransfer; AsNftGetOwner; AsStxTransfer;
   AsStxBurn; AsStxAccount].
Definition all_context : list context_prim :=
  [CxGetCurrentContext; CxGetStacksBlockInfo; CxGetTenureInfo;
   CxGetBurnBlockInfo].
Definition all_control : list control_prim := [EvEmit; EvLog; EvPanic].

Definition all_prims : list prim :=
  map PrimArith all_arith ++ map PrimCompare all_compare
  ++ map PrimSeq all_seq ++ map PrimConv all_conv
  ++ map PrimPrincipal all_principal ++ map PrimCrypto all_crypto
  ++ map PrimStorage all_storage ++ map PrimAsset all_asset
  ++ map PrimContext all_context ++ map PrimControl all_control.

Lemma all_prims_complete (p : prim) : In p all_prims.
Proof.
  unfold all_prims. rewrite !in_app_iff, !in_map_iff.
  destruct p as [p | p | p | p | p | p | p | p | p | p];
    [left | do 1 right; left | do 2 right; left | do 3 right; left
    | do 4 right; left | do 5 right; left | do 6 right; left
    | do 7 right; left | do 8 right; left | do 9 right];
    exists p; split; trivial; destruct p; simpl; tauto.
Qed.

(** The counts of 3.11: arithmetic 13, comparison and equality 5,
    sequences 9, conversions 8, principals 2, cryptography 10, storage
    5, assets 12, context 4, events and control 3; 71 in all. *)
Example prim_counts :
  length all_arith = 13 /\ length all_compare = 5 /\ length all_seq = 9
  /\ length all_conv = 8 /\ length all_principal = 2
  /\ length all_crypto = 10 /\ length all_storage = 5
  /\ length all_asset = 12 /\ length all_context = 4
  /\ length all_control = 3 /\ length all_prims = 71.
Proof. repeat split. Qed.

(** A list of names with no repetition, decided. *)
Fixpoint distinctb (l : list string) : bool :=
  match l with
  | [] => true
  | x :: rest => negb (existsb (String.eqb x) rest) && distinctb rest
  end.

Lemma distinctb_NoDup (l : list string) : distinctb l = true -> NoDup l.
Proof.
  induction l as [| x rest IH]; simpl; intros H; [constructor |].
  apply andb_prop in H as [Hx Hrest]. constructor; [| now apply IH].
  intros Hin. apply negb_true_iff in Hx.
  assert (existsb (String.eqb x) rest = true)
    by (apply existsb_exists; exists x; split; [exact Hin | apply String.eqb_refl]).
  congruence.
Qed.

(** Two primitives never share a name, so a name selects at most one
    primitive. *)
Lemma prim_names_distinct : NoDup (map prim_name all_prims).
Proof. apply distinctb_NoDup. vm_compute. reflexivity. Qed.

(** ** Building signatures

    Most rows have value parameters only and no condition: [fixed_sig]
    for a fixed arity, [rest_sig] for a last parameter written [T...].
    A family "for [I] in {...}" is one signature per listed type:
    [family f ts] applies the row [f] to each. *)

Definition fixed_sig (params : list sig_ty) (result : sig_ty) : signature :=
  {| sg_params := map PValue params; sg_rest := None;
     sg_result := RStated result; sg_conds := [] |}.

Definition rest_sig (params : list sig_ty) (rest result : sig_ty) : signature :=
  {| sg_params := map PValue params; sg_rest := Some rest;
     sg_result := RStated result; sg_conds := [] |}.

Definition family (f : sig_ty -> signature) (ts : list sig_ty) : list signature :=
  map f ts.

(** ** 3.1 Arithmetic

    "For [I] in {[int], [uint]}": every row is a family over the two
    integer types, except the conversions [to-int] and [to-uint], which
    have one signature each. *)

Definition integers : list sig_ty := [SgInt; SgUInt].

Definition arith_sigs (p : arith_prim) : list signature :=
  match p with
  (* [(I I...) -> I] *)
  | ArAdd | ArSub | ArMul | ArDiv | ArBitAnd | ArBitOr | ArBitXor =>
      family (fun i => rest_sig [i] i i) integers
  (* [(I I) -> I] *)
  | ArMod => family (fun i => fixed_sig [i; i] i) integers
  (* [(uint) -> int] and [(int) -> uint] *)
  | ArToInt => [fixed_sig [SgUInt] SgInt]
  | ArToUInt => [fixed_sig [SgInt] SgUInt]
  (* [(I) -> I] *)
  | ArBitNot => family (fun i => fixed_sig [i] i) integers
  (* [(I uint) -> I]: the shift amount is a [uint] in both members. *)
  | ArBitShiftLeft | ArBitShiftRight =>
      family (fun i => fixed_sig [i; SgUInt] i) integers
  end.

(** [+] is [(int int...) -> int] and [(uint uint...) -> uint];
    [bit-shift-right] on [int] still takes a [uint] amount; [to-int] has
    one signature. *)
Example arith_sigs_examples :
  arith_sigs ArAdd =
    [ {| sg_params := [PValue SgInt]; sg_rest := Some SgInt;
         sg_result := RStated SgInt; sg_conds := [] |};
      {| sg_params := [PValue SgUInt]; sg_rest := Some SgUInt;
         sg_result := RStated SgUInt; sg_conds := [] |} ]
  /\ In (fixed_sig [SgInt; SgUInt] SgInt) (arith_sigs ArBitShiftRight)
  /\ arith_sigs ArToInt = [fixed_sig [SgUInt] SgInt].
Proof. repeat split; simpl; auto. Qed.

(** ** 3.2 Comparison and equality

    The order primitives are a family "for [C] in {[int], [uint],
    [(buff N)], [(string-ascii N)], [(string-utf8 N)]}": five signatures
    each. In a sequence member both parameters have the bound [N], so
    the least instantiation takes the larger of the two arguments'
    bounds, and sequences of different lengths compare.

    [is-eq] is [(T T) -> bool]. Its row adds that "both arguments are
    admitted at [lub] of their types; an undefined lub is a type error".
    The signature already says so: the least instantiation of [T] is
    the [lub] of the two argument types (2.6.2), and when it is
    undefined there is no instantiation, so the call is not admitted.
    No rule of its own is needed. *)

Definition comparables : list sig_ty :=
  [SgInt; SgUInt; SgBuff (SzVar "N"); SgAscii (SzVar "N"); SgUtf8 (SzVar "N")].

Definition compare_sigs (p : compare_prim) : list signature :=
  match p with
  (* [(C C) -> bool] *)
  | CmpLt | CmpLe | CmpGt | CmpGe =>
      family (fun c => fixed_sig [c; c] SgBool) comparables
  (* [(T T) -> bool] *)
  | CmpIsEq => [fixed_sig [SgVar "T"; SgVar "T"] SgBool]
  end.

(** [<] has five signatures, one at [(string-ascii N)]; [is-eq] has
    one, generic. *)
Example compare_sigs_examples :
  length (compare_sigs CmpLt) = 5
  /\ In (fixed_sig [SgAscii (SzVar "N"); SgAscii (SzVar "N")] SgBool)
       (compare_sigs CmpLt)
  /\ compare_sigs CmpIsEq = [fixed_sig [SgVar "T"; SgVar "T"] SgBool].
Proof. repeat split; simpl; auto 6. Qed.

(** ** 3.3 Sequences

    Every row ranges over the sequence kind [S], one variable rather
    than a family (see the signature language): [seq n] is [S[n]] and
    [elem] is [elem(S)].

    - [concat]'s result bound is [N] plus [SzRestSum], the exact sum of
      the rest arguments' bounds (2.6.5).
    - [as-max-len?] takes a size term, which fixes [M], the bound of its
      result.
    - [map], [filter] and the two folds take a function by name, a
      [(function ...)] reference (2.3.7). The accumulator [A] of the
      folds occurs in the function's parameters and result: its least
      instantiation is a least fixpoint, which is instantiation's
      concern (2.6.2), not the signature's. *)

Section SeqSigs.
Local Open Scope string_scope.

Definition seq (n : sig_size) : sig_ty := SgSeq "S" n.
Definition elem : sig_ty := SgElem "S".

Definition seq_sigs (p : seq_prim) : list signature :=
  match p with
  (* [(S[N]) -> uint] *)
  | SqLen => [fixed_sig [seq (SzVar "N")] SgUInt]
  (* [(S[N] S[M]...) -> S[N + M1 + ... + Mk]] *)
  | SqConcat =>
      [rest_sig [seq (SzVar "N")] (seq (SzVar "M"))
         (seq (SzAdd (SzVar "N") SzRestSum))]
  (* [(S[N] uint) -> (optional elem(S))] *)
  | SqElementAt => [fixed_sig [seq (SzVar "N"); SgUInt] (SgOptional elem)]
  (* [(S[N] uint uint) -> (optional S[N])] *)
  | SqSlice =>
      [fixed_sig [seq (SzVar "N"); SgUInt; SgUInt] (SgOptional (seq (SzVar "N")))]
  (* [(S[N] size) -> (optional S[M])] *)
  | SqAsMaxLen =>
      [{| sg_params := [PValue (seq (SzVar "N")); PSize "M"]; sg_rest := None;
          sg_result := RStated (SgOptional (seq (SzVar "M"))); sg_conds := [] |}]
  (* [((function (elem(S)) U) S[N]) -> (list N U)] *)
  | SqMap =>
      [{| sg_params := [PReference (RFunction [elem] (SgVar "U"));
                        PValue (seq (SzVar "N"))];
          sg_rest := None; sg_result := RStated (SgList (SzVar "N") (SgVar "U"));
          sg_conds := [] |}]
  (* [((function (elem(S)) bool) S[N]) -> S[N]] *)
  | SqFilter =>
      [{| sg_params := [PReference (RFunction [elem] SgBool);
                        PValue (seq (SzVar "N"))];
          sg_rest := None; sg_result := RStated (seq (SzVar "N")); sg_conds := [] |}]
  (* [((function (A elem(S)) A) A S[N]) -> A] *)
  | SqFoldLeft =>
      [{| sg_params := [PReference (RFunction [SgVar "A"; elem] (SgVar "A"));
                        PValue (SgVar "A"); PValue (seq (SzVar "N"))];
          sg_rest := None; sg_result := RStated (SgVar "A"); sg_conds := [] |}]
  (* [((function (elem(S) A) A) S[N] A) -> A] *)
  | SqFoldRight =>
      [{| sg_params := [PReference (RFunction [elem; SgVar "A"] (SgVar "A"));
                        PValue (seq (SzVar "N")); PValue (SgVar "A")];
          sg_rest := None; sg_result := RStated (SgVar "A"); sg_conds := [] |}]
  end.

End SeqSigs.

(** Every sequence primitive has one signature, not a family; [concat]
    and [map] are the examples of the signature language. *)
Example seq_sigs_examples :
  Forall (fun p => length (seq_sigs p) = 1) all_seq
  /\ seq_sigs SqConcat = [ex_concat]
  /\ seq_sigs SqMap = [ex_map].
Proof. repeat split; repeat constructor. Qed.

(** ** 3.4 Conversions and serialization

    - The four [*-to-buff-*] primitives take a size term, which fixes
      the width [W] of the result, "at most 16" ([CSizeAtMost]).
    - [to-consensus-buff]'s result bound is [serialized-size(T)] of its
      argument's type, which "MUST be storable" ([CStorable]).
    - [from-consensus-buff?] takes a type expression, which fixes [T],
      also storable.
    - [get-bitcoin-tx-output?] returns a tuple. A tuple type keeps its
      fields in ascending byte order of name (see [Syntax.Types]), so
      the spec's [{ script, amount, txid }] is written with [amount]
      first: the same type, as field order does not matter (2.3.1). *)

Section ConvSigs.
Local Open Scope string_scope.

(** The [*-to-buff-*] row, from an integer type: [(I size) -> (buff W)],
    [W] at most 16. *)
Definition to_buff_sig (i : sig_ty) : signature :=
  {| sg_params := [PValue i; PSize "W"]; sg_rest := None;
     sg_result := RStated (SgBuff (SzVar "W")); sg_conds := [CSizeAtMost "W" 16] |}.

Definition bitcoin_tx_output : sig_ty :=
  SgTuple [("amount", SgUInt); ("script", SgBuff (SzLit 1024));
           ("txid", SgBuff (SzLit 32))].

Definition conv_sigs (p : conv_prim) : list signature :=
  match p with
  (* [((buff 16)) -> uint] *)
  | CvBuffToUIntBE => [fixed_sig [SgBuff (SzLit 16)] SgUInt]
  (* [(uint size) -> (buff W)] and [(int size) -> (buff W)] *)
  | CvUIntToBuffBE | CvUIntToBuffLE => [to_buff_sig SgUInt]
  | CvIntToBuffBE | CvIntToBuffLE => [to_buff_sig SgInt]
  (* [(T) -> (buff serialized-size(T))], [T] storable *)
  | CvToConsensusBuff =>
      [{| sg_params := [PValue (SgVar "T")]; sg_rest := None;
          sg_result := RStated (SgBuff (SzSerialized (SgVar "T")));
          sg_conds := [CStorable "T"] |}]
  (* [(type (buff N)) -> (optional T)], [T] storable *)
  | CvFromConsensusBuff =>
      [{| sg_params := [PType "T"; PValue (SgBuff (SzVar "N"))]; sg_rest := None;
          sg_result := RStated (SgOptional (SgVar "T")); sg_conds := [CStorable "T"] |}]
  (* [((buff N) uint) -> (response { amount: uint, script: (buff 1024),
     txid: (buff 32) } uint)] *)
  | CvGetBitcoinTxOutput =>
      [fixed_sig [SgBuff (SzVar "N"); SgUInt] (SgResponse bitcoin_tx_output SgUInt)]
  end.

End ConvSigs.

(** [uint-to-buff-be] and [to-consensus-buff] are the examples of the
    signature language; [int-to-buff-le] takes an [int] and the same
    size term. *)
Example conv_sigs_examples :
  conv_sigs CvUIntToBuffBE = [ex_uint_to_buff_be]
  /\ conv_sigs CvToConsensusBuff = [ex_to_consensus_buff]
  /\ map sg_params (conv_sigs CvIntToBuffLE) = [[PValue SgInt; PSize "W"]].
Proof. repeat split. Qed.

(** ** 3.5 Principals

    Two fixed signatures. [principal-to-ascii]'s bound, 82, is the
    longest text form: 41 characters of address, the dot, and 40 of
    contract name. *)

Definition principal_sigs (p : principal_prim) : list signature :=
  match p with
  (* [(principal) -> (string-ascii 82)] *)
  | PrPrincipalToAscii => [fixed_sig [SgPrincipal] (SgAscii (SzLit 82))]
  (* [(principal) -> (response (buff 32) uint)] *)
  | PrContractHash =>
      [fixed_sig [SgPrincipal] (SgResponse (SgBuff (SzLit 32)) SgUInt)]
  end.

Example principal_sigs_examples :
  principal_sigs PrPrincipalToAscii = [fixed_sig [SgPrincipal] (SgAscii (SzLit 82))].
Proof. reflexivity. Qed.

(** ** 3.6 Cryptography

    Hash functions accept buffers only, of any length, and return a
    digest of fixed length ([hash_sig]). The signature schemes take
    fixed-length buffers, except the message of [ed25519-verify], which
    has any length. *)

Section CryptoSigs.
Local Open Scope string_scope.

Definition buff (n : N) : sig_ty := SgBuff (SzLit n).

(** [((buff N)) -> (buff k)]. *)
Definition hash_sig (k : N) : signature :=
  fixed_sig [SgBuff (SzVar "N")] (buff k).

Definition crypto_sigs (p : crypto_prim) : list signature :=
  match p with
  | CrRipemd160 => [hash_sig 20]
  | CrSha256 | CrSha512_256 | CrKeccak256 => [hash_sig 32]
  | CrSha512 => [hash_sig 64]
  (* [((buff 32) (buff 65)) -> (response (buff 33) uint)] *)
  | CrSecp256k1Recover =>
      [fixed_sig [buff 32; buff 65] (SgResponse (buff 33) SgUInt)]
  (* [((buff 32) (buff 64) (buff 33)) -> bool], for both curves *)
  | CrSecp256k1Verify | CrSecp256r1Verify =>
      [fixed_sig [buff 32; buff 64; buff 33] SgBool]
  (* [((buff 33)) -> (response (buff 65) uint)] *)
  | CrSecp256k1Decompress =>
      [fixed_sig [buff 33] (SgResponse (buff 65) SgUInt)]
  (* [((buff N) (buff 64) (buff 32)) -> bool] *)
  | CrEd25519Verify =>
      [fixed_sig [SgBuff (SzVar "N"); buff 64; buff 32] SgBool]
  end.

End CryptoSigs.

(** The digest lengths: 20 for [ripemd160], 32 for [sha256],
    [sha512/256] and [keccak256], 64 for [sha512]. *)
Example crypto_sigs_examples :
  map (fun p => map stated_result (crypto_sigs p))
      [CrRipemd160; CrSha256; CrSha512; CrSha512_256; CrKeccak256]
  = [[Some (buff 20)]; [Some (buff 32)]; [Some (buff 64)]; [Some (buff 32)];
     [Some (buff 32)]].
Proof. reflexivity. Qed.

(** ** 3.7 Contract storage

    Each primitive takes a data variable or a map by reference, [(var
    T)] or [(map K V)] (2.3.7), then values. That the named definition's
    declared types are identical to [T], or to [K] and [V], with no
    subtyping either way, is part of instantiation (2.6.2), not of the
    signature. *)

Section StorageSigs.
Local Open Scope string_scope.

(** A signature whose first parameter is a reference. *)
Definition ref_sig (r : ref_kind sig_ty) (params : list sig_ty) (result : sig_ty)
    : signature :=
  {| sg_params := PReference r :: map PValue params; sg_rest := None;
     sg_result := RStated result; sg_conds := [] |}.

Definition var_ref : ref_kind sig_ty := RVar (SgVar "T").
Definition map_ref : ref_kind sig_ty := RMap (SgVar "K") (SgVar "V").

Definition storage_sigs (p : storage_prim) : list signature :=
  match p with
  (* [((var T)) -> T] *)
  | StVarGet => [ref_sig var_ref [] (SgVar "T")]
  (* [((var T) T) -> bool] *)
  | StVarSet => [ref_sig var_ref [SgVar "T"] SgBool]
  (* [((map K V) K) -> (optional V)] *)
  | StMapGet => [ref_sig map_ref [SgVar "K"] (SgOptional (SgVar "V"))]
  (* [((map K V) K V) -> bool] *)
  | StMapSet => [ref_sig map_ref [SgVar "K"; SgVar "V"] SgBool]
  (* [((map K V) K) -> bool] *)
  | StMapDelete => [ref_sig map_ref [SgVar "K"] SgBool]
  end.

End StorageSigs.

(** [map-set] takes the map, a key and a value. *)
Example storage_sigs_examples :
  map sg_params (storage_sigs StMapSet)
  = [[PReference (RMap (SgVar "K") (SgVar "V"));
      PValue (SgVar "K"); PValue (SgVar "V")]].
Proof. reflexivity. Qed.

(** ** 3.8 Assets

    The [ft-*] primitives take a fungible token by reference, which has
    no type; the [nft-*] primitives take a non-fungible token,
    [(non-fungible-token T)], and identifiers of its type [T] (as for
    storage, the declared type must be identical, 2.6.2). The STX
    primitives take values only. The operations that can fail return
    [(response bool uint)], with the [err] codes of the table.

    [stx-account]'s tuple is written as the spec writes it: its fields,
    [locked], [unlock-height] and [unlocked], are already in byte order,
    since [-] is below [e]. *)

Section AssetSigs.
Local Open Scope string_scope.

Definition asset_result : sig_ty := SgResponse SgBool SgUInt.
Definition ft_ref : ref_kind sig_ty := RFungibleToken.
Definition nft_ref : ref_kind sig_ty := RNonFungibleToken (SgVar "T").

Definition stx_account : sig_ty :=
  SgTuple [("locked", SgUInt); ("unlock-height", SgUInt); ("unlocked", SgUInt)].

Definition asset_sigs (p : asset_prim) : list signature :=
  match p with
  (* [((fungible-token) uint principal) -> (response bool uint)] *)
  | AsFtMint | AsFtBurn => [ref_sig ft_ref [SgUInt; SgPrincipal] asset_result]
  (* [((fungible-token) uint principal principal) -> (response bool uint)] *)
  | AsFtTransfer =>
      [ref_sig ft_ref [SgUInt; SgPrincipal; SgPrincipal] asset_result]
  (* [((fungible-token) principal) -> uint] *)
  | AsFtGetBalance => [ref_sig ft_ref [SgPrincipal] SgUInt]
  (* [((fungible-token)) -> uint] *)
  | AsFtGetSupply => [ref_sig ft_ref [] SgUInt]
  (* [((non-fungible-token T) T principal) -> (response bool uint)] *)
  | AsNftMint | AsNftBurn =>
      [ref_sig nft_ref [SgVar "T"; SgPrincipal] asset_result]
  (* [((non-fungible-token T) T principal principal) -> (response bool uint)] *)
  | AsNftTransfer =>
      [ref_sig nft_ref [SgVar "T"; SgPrincipal; SgPrincipal] asset_result]
  (* [((non-fungible-token T) T) -> (optional principal)] *)
  | AsNftGetOwner => [ref_sig nft_ref [SgVar "T"] (SgOptional SgPrincipal)]
  (* [(uint principal principal (optional (buff 34))) -> (response bool uint)] *)
  | AsStxTransfer =>
      [fixed_sig [SgUInt; SgPrincipal; SgPrincipal; SgOptional (SgBuff (SzLit 34))]
         asset_result]
  (* [(uint principal) -> (response bool uint)] *)
  | AsStxBurn => [fixed_sig [SgUInt; SgPrincipal] asset_result]
  (* [(principal) -> { locked: uint, unlock-height: uint, unlocked: uint }] *)
  | AsStxAccount => [fixed_sig [SgPrincipal] stx_account]
  end.

End AssetSigs.

(** [ft-get-supply] takes only the token; [nft-transfer?] the token, an
    identifier, the sender and the recipient. *)
Example asset_sigs_examples :
  map sg_params (asset_sigs AsFtGetSupply) = [[PReference RFungibleToken]]
  /\ map sg_params (asset_sigs AsNftTransfer)
     = [[PReference (RNonFungibleToken (SgVar "T")); PValue (SgVar "T");
         PValue SgPrincipal; PValue SgPrincipal]].
Proof. split; reflexivity. Qed.

(** ** 3.9 Transaction and chain context

    [get-current-context] returns the context record; the three lookups
    take a height and return an optional record. The records are tuples,
    written here with their fields in byte order, as every tuple type
    is: the context record's [sender], [caller], [sponsor], ... become
    [burn-height], [caller], [chain-id], .... *)

Section ContextSigs.
Local Open Scope string_scope.

Definition buff32 : sig_ty := SgBuff (SzLit 32).

(** [context] (3.9). *)
Definition context_record : sig_ty :=
  SgTuple [("burn-height", SgUInt); ("caller", SgPrincipal);
           ("chain-id", SgUInt); ("contract", SgPrincipal);
           ("is-mainnet", SgBool); ("is-regtest", SgBool);
           ("liquid-supply", SgUInt); ("sender", SgPrincipal);
           ("sponsor", SgOptional SgPrincipal); ("stacks-height", SgUInt);
           ("tenure-height", SgUInt); ("time", SgUInt)].

Definition stacks_block_info : sig_ty :=
  SgTuple [("header-hash", buff32); ("id-header-hash", buff32);
           ("time", SgUInt)].

Definition tenure_info : sig_ty :=
  SgTuple [("block-reward", SgOptional SgUInt);
           ("burnchain-header-hash", buff32);
           ("miner-address", SgPrincipal); ("miner-spend-total", SgUInt);
           ("miner-spend-winner", SgUInt); ("time", SgUInt);
           ("vrf-seed", buff32)].

Definition burn_block_info : sig_ty :=
  SgTuple [("header-hash", buff32);
           ("pox-addrs",
             SgTuple [("addrs",
                        SgList (SzLit 2)
                          (SgTuple [("hash-bytes", buff32);
                                    ("version", SgBuff (SzLit 1))]));
                      ("payout", SgUInt)])].

Definition context_sigs (p : context_prim) : list signature :=
  match p with
  (* [() -> context] *)
  | CxGetCurrentContext => [fixed_sig [] context_record]
  (* [(uint) -> (optional { ... })] *)
  | CxGetStacksBlockInfo => [fixed_sig [SgUInt] (SgOptional stacks_block_info)]
  | CxGetTenureInfo => [fixed_sig [SgUInt] (SgOptional tenure_info)]
  | CxGetBurnBlockInfo => [fixed_sig [SgUInt] (SgOptional burn_block_info)]
  end.

End ContextSigs.

(** The context record has the twelve fields of 3.9. *)
Example context_sigs_examples :
  match context_record with SgTuple fs => length fs = 12 | _ => False end
  /\ map sg_params (context_sigs CxGetCurrentContext) = [[]].
Proof. split; reflexivity. Qed.

(** ** 3.10 Events and control

    [emit] takes an event by reference, [(event T)], and a value of [T].
    Unlike [var], [map] and the tokens, an event reference bounds [T]
    only from above: the named definition's declared type is a supertype
    of [T] (2.6.2), so the value may be narrower than the event. That
    rule is instantiation's; the signature only records the reference.
    [log] returns its argument; [panic] returns [never]. *)

Section ControlSigs.
Local Open Scope string_scope.

Definition control_sigs (p : control_prim) : list signature :=
  match p with
  (* [((event T) T) -> bool] *)
  | EvEmit => [ref_sig (REvent (SgVar "T")) [SgVar "T"] SgBool]
  (* [(T) -> T] *)
  | EvLog => [fixed_sig [SgVar "T"] (SgVar "T")]
  (* [() -> never] *)
  | EvPanic => [fixed_sig [] SgNever]
  end.

End ControlSigs.

(** [emit] is the example of the signature language. *)
Example control_sigs_examples : control_sigs EvEmit = [ex_emit].
Proof. reflexivity. Qed.

(** ** All the signatures

    [prim_sigs] gives each primitive its signatures, one per member of
    its family. Three properties of the whole table are checked by
    computation:
    - every primitive has a signature ([prim_sigs_nonempty]);
    - every tuple has its fields in strictly ascending byte order, as a
      tuple type must ([prim_sigs_sorted], see [Syntax.Types]);
    - every variable of a result or a condition occurs in a parameter
      ([prim_sigs_vars_fixed]). Spec 2.3.5 requires it of a definition,
      "each MUST occur in at least one parameter", and instantiation
      relies on it: a variable that no argument fixes has no least
      instantiation. A size or type parameter fixes the variable it
      names, and a reference fixes the variables it mentions. *)

Definition prim_sigs (p : prim) : list signature :=
  match p with
  | PrimArith p => arith_sigs p
  | PrimCompare p => compare_sigs p
  | PrimSeq p => seq_sigs p
  | PrimConv p => conv_sigs p
  | PrimPrincipal p => principal_sigs p
  | PrimCrypto p => crypto_sigs p
  | PrimStorage p => storage_sigs p
  | PrimAsset p => asset_sigs p
  | PrimContext p => context_sigs p
  | PrimControl p => control_sigs p
  end.

Lemma prim_sigs_nonempty : forall p, prim_sigs p <> [].
Proof.
  assert (H : forallb (fun p => match prim_sigs p with [] => false | _ => true end)
                all_prims = true) by (vm_compute; reflexivity).
  intros p Hp. rewrite forallb_forall in H.
  specialize (H p (all_prims_complete p)). now rewrite Hp in H.
Qed.

(** *** The types a signature mentions *)

(** Every type a parameter, the rest parameter or the result mentions at
    its top: the types of value parameters and references. *)
Definition param_tys (s : signature) : list sig_ty :=
  flat_map (fun q => match q with
                     | PValue t => [t]
                     | PReference r => ref_kind_tys r
                     | PSize _ | PType _ => []
                     end) (sg_params s)
  ++ match sg_rest s with Some t => [t] | None => [] end.

(** The types a signature states: its result type, if stated, and its
    parameter types. *)
Definition sig_tys (s : signature) : list sig_ty :=
  match stated_result s with
  | Some t => t :: param_tys s
  | None => param_tys s
  end.

(** *** Sorted tuples *)

(** Strictly ascending, by [String.ltb], which compares byte by byte. *)
Fixpoint ascending (xs : list string) : bool :=
  match xs with
  | x :: ((y :: _) as rest) => String.ltb x y && ascending rest
  | _ => true
  end.

Fixpoint ty_sorted (t : sig_ty) : bool :=
  match t with
  | SgBuff n | SgAscii n | SgUtf8 n | SgSeq _ n => size_sorted n
  | SgList n u => size_sorted n && ty_sorted u
  | SgOptional u => ty_sorted u
  | SgResponse u e => ty_sorted u && ty_sorted e
  | SgTuple fields =>
      ascending (map fst fields)
      && (fix go (fs : list (string * sig_ty)) : bool :=
            match fs with
            | [] => true
            | (_, u) :: rest => ty_sorted u && go rest
            end) fields
  | _ => true
  end

with size_sorted (n : sig_size) : bool :=
  match n with
  | SzAdd a b | SzMul a b => size_sorted a && size_sorted b
  | SzSerialized t => ty_sorted t
  | _ => true
  end.

Lemma prim_sigs_sorted :
  forallb (fun p => forallb (fun s => forallb ty_sorted (sig_tys s)) (prim_sigs p))
    all_prims = true.
Proof. vm_compute. reflexivity. Qed.

(** *** Variables fixed by parameters *)

(** The three kinds of variables, with separate names. *)
Inductive sig_var :=
| VType (x : string)
| VSize (x : string)
| VKind (x : string).

Definition sig_var_eqb (v w : sig_var) : bool :=
  match v, w with
  | VType x, VType y | VSize x, VSize y | VKind x, VKind y => String.eqb x y
  | _, _ => false
  end.

Fixpoint ty_vars (t : sig_ty) : list sig_var :=
  match t with
  | SgBuff n | SgAscii n | SgUtf8 n => size_vars n
  | SgList n u => size_vars n ++ ty_vars u
  | SgOptional u => ty_vars u
  | SgResponse u e => ty_vars u ++ ty_vars e
  | SgTuple fields =>
      (fix go (fs : list (string * sig_ty)) : list sig_var :=
         match fs with
         | [] => []
         | (_, u) :: rest => ty_vars u ++ go rest
         end) fields
  | SgVar x => [VType x]
  | SgSeq s n => VKind s :: size_vars n
  | SgElem s => [VKind s]
  | _ => []
  end

with size_vars (n : sig_size) : list sig_var :=
  match n with
  | SzVar x => [VSize x]
  | SzAdd a b | SzMul a b => size_vars a ++ size_vars b
  | SzSerialized t => ty_vars t
  | _ => []
  end.

(** The variables the parameters fix, and those the result and the
    conditions use. *)
Definition fixed_vars (s : signature) : list sig_var :=
  flat_map ty_vars (param_tys s)
  ++ flat_map (fun q => match q with
                        | PSize n => [VSize n]
                        | PType t => [VType t]
                        | _ => []
                        end) (sg_params s).

(** The variables of the result type a signature states, if it states
    one. *)
Definition stated_vars (s : signature) : list sig_var :=
  match stated_result s with
  | Some t => ty_vars t
  | None => []
  end.

Definition used_vars (s : signature) : list sig_var :=
  stated_vars s
  ++ flat_map (fun c => match c with
                        | CStorable t => [VType t]
                        | CSizeAtMost n _ => [VSize n]
                        end) (sg_conds s).

Definition vars_fixed (s : signature) : bool :=
  forallb (fun v => existsb (sig_var_eqb v) (fixed_vars s)) (used_vars s).

Lemma prim_sigs_vars_fixed :
  forallb (fun p => forallb vars_fixed (prim_sigs p)) all_prims = true.
Proof. vm_compute. reflexivity. Qed.

(** The checks are not vacuous: a tuple out of order, and a result
    variable that no parameter mentions, are caught. [as-max-len?]
    passes because its size parameter fixes [M]. *)
Section CheckExamples.
Local Open Scope string_scope.

Example check_examples :
  ty_sorted (SgTuple [("b", SgInt); ("a", SgInt)]) = false
  /\ vars_fixed (fixed_sig [SgVar "T"] (SgVar "U")) = false
  /\ forallb vars_fixed (seq_sigs SqAsMaxLen) = true.
Proof. vm_compute. repeat split. Qed.

End CheckExamples.
