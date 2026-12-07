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
    [ty] that signatures use (no trait or contract-literal type), a type
    variable ([SgVar]), and the two forms of a kind variable ([SgSeq],
    [SgElem]). Its sizes are [sig_size]s. The three kinds of variables
    have separate names: [K] is a type variable in [(map K V)].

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
| SgElem (s : string).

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

(** A signature: fixed parameters, an optional rest parameter (written
    [T...], 2.6.5), the result type, and the conditions. *)
Record signature := {
  sg_params : list sig_param;
  sg_rest : option sig_ty;
  sg_result : sig_ty;
  sg_conds : list sig_cond;
}.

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
     sg_result := SgInt; sg_conds := [] |}.

#[local] Definition ex_concat : signature :=
  {| sg_params := [PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := Some (SgSeq "S" (SzVar "M"));
     sg_result := SgSeq "S" (SzAdd (SzVar "N") SzRestSum);
     sg_conds := [] |}.

#[local] Definition ex_map : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None;
     sg_result := SgList (SzVar "N") (SgVar "U");
     sg_conds := [] |}.

#[local] Definition ex_uint_to_buff_be : signature :=
  {| sg_params := [PValue SgUInt; PSize "W"]; sg_rest := None;
     sg_result := SgBuff (SzVar "W"); sg_conds := [CSizeAtMost "W" 16] |}.

#[local] Definition ex_to_consensus_buff : signature :=
  {| sg_params := [PValue (SgVar "T")]; sg_rest := None;
     sg_result := SgBuff (SzSerialized (SgVar "T"));
     sg_conds := [CStorable "T"] |}.

#[local] Definition ex_emit : signature :=
  {| sg_params := [PReference (REvent (SgVar "T")); PValue (SgVar "T")];
     sg_rest := None; sg_result := SgBool; sg_conds := [] |}.

End SignatureExamples.
