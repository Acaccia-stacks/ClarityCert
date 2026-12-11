(** * Elaboration

    Elaboration turns the source syntax ([Syntax.Ast]) into the form the
    type checker and the semantics work on: names in types, sizes,
    contracts and traits are resolved against the contract being
    deployed. Its context is the deployer, the aliases (2.3.6), the
    static constants (2.4.1), the type and size variables in scope
    (2.3.5) and the traits the contract defines. It runs after the
    name-level static checks, which make the names it resolves unique
    (2.4). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Syntax.Values
  Syntax.Ast.

(** ** Contracts and literals

    A contract named relative to the deployer, [.c], is the contract [c]
    of the deployer (spec 2.2). The validity of [c] is carried over from
    the source name, so resolution needs no new proof. Every other
    literal denotes its value as is: the lexer has already checked its
    range ([Syntax.Ast]). *)

Definition resolve_contract (deployer : standard_principal)
    (c : src_contract) : contract_id :=
  match c with
  | ContractAbs c => c
  | ContractRel n => {| ci_issuer := deployer; ci_name := rval n; ci_wf := rwf n |}
  end.

(** The value a literal denotes in a contract deployed by [deployer]. *)
Definition literal_value (deployer : standard_principal) (l : literal) : value :=
  match l with
  | LInt i => VInt i
  | LUInt u => VUInt u
  | LBool b => VBool b
  | LBuff bs => VBuff bs
  | LAscii s => VAscii s
  | LUtf8 s => VUtf8 s
  | LPrincipal p => VPrincipal (PStandard p)
  | LContract c => VPrincipal (PContract (resolve_contract deployer c))
  | LNone => VNone
  end.

(** [.counter], deployed by [example_principal], is [example_contract].
    The same contract written in full is the same value. *)
Example literal_examples :
  literal_value example_principal example_contract_literal
  = VPrincipal (PContract example_contract)
  /\ literal_value example_principal (LContract (ContractAbs example_contract))
     = VPrincipal (PContract example_contract).
Proof. split; reflexivity. Qed.

(** ** Types

    A source type becomes a [ty] by resolving its names (spec 2.3.5,
    2.3.6):
    - a name in type position is an alias, which stands for its type; a
      trait of this contract, which is an error there, since the type of
      a trait is written [(trait X)] (C10); or else a type variable;
    - a name in size position is a static constant of type [uint], which
      stands for its value; another name bound as a value, which is an
      error, since only a static [uint] constant may be a size; or else
      a size variable;
    - a trait written [.c.t] is resolved against the deployer, and a
      bare trait name must be a trait of this contract;
    - a tuple type has distinct field names (C15), and its fields are
      sorted by name, as every [ty] keeps them ([sorted_tuples]).

    Elaboration produces type and size variables wherever such names
    occur. Where variables are not allowed (traits, public and read-only
    functions, storage, constants, 2.3.5) is a separate static check,
    on [has_var].

    Elaboration is a function: it resolves names, one source type has at
    most one meaning, and its cases are the classification of a name,
    not inference rules.

    Its result is a [ty], or every error the source type has. A
    contract with several errors may be reported by any one of them:
    the errors of a phase form a set, with no order among them, and a
    conforming compiler reports one of the set. That is the resolution
    adopted here for clarity-vision#54, to be proposed to the spec once
    this part is formalized. So elaboration does not stop at the first
    error: the components of a type are all elaborated, and their errors
    gathered, in a list whose order means nothing.

    The context ([elab_ctx]) is what elaboration reads:
    - the contract being deployed, whose issuer is the deployer;
    - the aliases, already elaborated: an alias has no variable and is
      not recursive (2.3.6), so aliases elaborate in dependency order;
    - the traits this contract defines;
    - the names bound as values where the type is written (definitions,
      parameters, locals);
    - the value of each static constant of type [uint]. Computing it
      evaluates the constant's initializer at analysis time (2.4.1),
      with the semantics of the primitives; until that exists, it is a
      field of the context, and elaboration only reads it. *)

Record elab_ctx := {
  ec_contract : contract_id;
  ec_aliases : string -> option ty;
  ec_traits : string -> bool;
  ec_values : string -> bool;
  ec_static_sizes : string -> option N;
}.

(** The errors of elaboration, by the rule of 5.4 they break; a check
    that 5.4 does not number says so. *)
Inductive elab_error :=
(* A bare trait name in type position (C10). *)
| ETraitInType (x : string)
(* A name in a size position that is not a size variable or a static
   [uint] constant (C12). *)
| ESizeNotStatic (x : string)
(* A bare trait name that is not a trait of this contract (not numbered
   in 5.4). *)
| EUnknownTrait (x : string)
(* Two fields with the same name in one tuple type (C15). *)
| EDuplicateField (x : string).

(** A value, or at least one error. *)
Inductive elab (A : Type) :=
| Ok (a : A)
| Err (e : elab_error) (es : list elab_error).

Arguments Ok {A}.
Arguments Err {A}.

Definition errors_of {A} (m : elab A) : list elab_error :=
  match m with
  | Ok _ => []
  | Err e es => e :: es
  end.

(** Combine two independent results: a value when both are values, and
    otherwise the errors of both. *)
Definition elab_map2 {A B C} (f : A -> B -> C) (x : elab A) (y : elab B) : elab C :=
  match x, y with
  | Ok a, Ok b => Ok (f a b)
  | Ok _, Err e es => Err e es
  | Err e es, _ => Err e (es ++ errors_of y)
  end.

Definition elab_map {A B} (f : A -> B) (x : elab A) : elab B :=
  match x with
  | Ok a => Ok (f a)
  | Err e es => Err e es
  end.

(** A result with more errors, found by a check independent of it. *)
Definition with_errors {A} (extra : list elab_error) (x : elab A) : elab A :=
  match x, extra with
  | _, [] => x
  | Ok _, e :: es => Err e es
  | Err e es, _ => Err e (es ++ extra)
  end.

Section ElabTy.
  Variable ctx : elab_ctx.

  Definition elab_size (n : src_size) : elab size :=
    match n with
    | SizeLit k => Ok (SLit k)
    | SizeName x =>
        match ec_static_sizes ctx x with
        | Some k => Ok (SLit k)
        | None => if ec_values ctx x then Err (ESizeNotStatic x) [] else Ok (SVar x)
        end
    end.

  Definition elab_trait (t : src_trait) : elab trait_id :=
    match t with
    | TraitLit c name =>
        Ok {| ti_contract := resolve_contract (ci_issuer (ec_contract ctx)) c;
              ti_name := name |}
    | TraitName x =>
        if ec_traits ctx x
        then Ok {| ti_contract := ec_contract ctx; ti_name := x |}
        else Err (EUnknownTrait x) []
    end.

  (** The names that occur more than once in a list, each once. *)
  Definition duplicates (xs : list string) : list string :=
    fold_left
      (fun acc x =>
         if (1 <? length (filter (String.eqb x) xs))%nat
            && negb (existsb (String.eqb x) acc)
         then acc ++ [x] else acc)
      xs [].

  (** Insertion by name into fields sorted by name. *)
  Fixpoint insert_field (f : string * ty) (fs : list (string * ty))
      : list (string * ty) :=
    match fs with
    | [] => [f]
    | g :: rest =>
        if String.ltb (fst f) (fst g) then f :: fs else g :: insert_field f rest
    end.

  Definition sort_fields (fs : list (string * ty)) : list (string * ty) :=
    fold_right insert_field [] fs.

  (** Every component is elaborated, whatever the others give, and the
      errors of all of them are gathered. The repeated names of a tuple
      are read from the source, so they are found even when a field type
      has an error. *)
  Fixpoint elab_ty (t : src_ty) : elab ty :=
    match t with
    | SrcInt => Ok TInt
    | SrcUInt => Ok TUInt
    | SrcBool => Ok TBool
    | SrcPrincipal => Ok TPrincipal
    | SrcNever => Ok TNever
    | SrcBuff n => elab_map TBuff (elab_size n)
    | SrcAscii n => elab_map TAscii (elab_size n)
    | SrcUtf8 n => elab_map TUtf8 (elab_size n)
    | SrcList n u => elab_map2 TList (elab_size n) (elab_ty u)
    | SrcOptional u => elab_map TOptional (elab_ty u)
    | SrcResponse u e => elab_map2 TResponse (elab_ty u) (elab_ty e)
    | SrcTuple fields =>
        with_errors (map EDuplicateField (duplicates (map fst fields)))
          (elab_map (fun fs => TTuple (sort_fields fs))
             ((fix go (fs : list (string * src_ty)) : elab (list (string * ty)) :=
                 match fs with
                 | [] => Ok []
                 | (x, u) :: rest =>
                     elab_map2 (fun u rest => (x, u) :: rest) (elab_ty u) (go rest)
                 end) fields))
    | SrcTrait x => elab_map TTrait (elab_trait x)
    | SrcName x =>
        match ec_aliases ctx x with
        | Some a => Ok a
        | None => if ec_traits ctx x then Err (ETraitInType x) [] else Ok (TVar x)
        end
    end.
End ElabTy.

(** A context for [example_contract] ([.counter]): it defines the trait
    [extension] and the alias [price-list]; it binds [MAX-LISTINGS], a
    static constant of 10, and [owner], a value that is not a static
    [uint]. *)
Section ElabExamples.
Local Open Scope string_scope.

#[local] Definition ex_ctx : elab_ctx := {|
  ec_contract := example_contract;
  ec_aliases := fun x => if String.eqb x "price-list"
                         then Some (TList (SLit 5) TUInt) else None;
  ec_traits := fun x => String.eqb x "extension";
  ec_values := fun x => String.eqb x "MAX-LISTINGS" || String.eqb x "owner";
  ec_static_sizes := fun x => if String.eqb x "MAX-LISTINGS" then Some 10%N else None;
|}.

(** - The listings type of 3.10, with its bound the static constant
      [MAX-LISTINGS], is the listings type of [Syntax.Types].
    - A size that no definition names is a size variable.
    - A size naming [owner], not a static [uint], is an error.
    - [extension] is [(trait .counter.extension)] when written
      [(trait extension)], and an error as a bare name in type position.
    - An alias stands for its type; another unknown name is a type
      variable.
    - Tuple fields are sorted, and a repeated name is an error.
    - Every error is reported: a tuple with a bare trait name in one
      field, a non-static size in another, and a repeated name has all
      three. *)
Example elab_ty_examples :
  elab_ty ex_ctx example_src_listings = Ok example_listings_type
  /\ elab_ty ex_ctx (SrcBuff (SizeName "N")) = Ok (TBuff (SVar "N"))
  /\ elab_ty ex_ctx (SrcBuff (SizeName "owner")) = Err (ESizeNotStatic "owner") []
  /\ elab_ty ex_ctx (SrcTrait (TraitName "extension")) = Ok (TTrait example_trait)
  /\ elab_ty ex_ctx (SrcName "extension") = Err (ETraitInType "extension") []
  /\ elab_ty ex_ctx (SrcTrait (TraitName "other")) = Err (EUnknownTrait "other") []
  /\ elab_ty ex_ctx (SrcName "price-list") = Ok (TList (SLit 5) TUInt)
  /\ elab_ty ex_ctx (SrcName "T") = Ok (TVar "T")
  /\ elab_ty ex_ctx (SrcTuple [("b", SrcInt); ("a", SrcUInt)])
     = Ok (TTuple [("a", TUInt); ("b", TInt)])
  /\ elab_ty ex_ctx (SrcTuple [("a", SrcInt); ("a", SrcUInt)])
     = Err (EDuplicateField "a") []
  /\ elab_ty ex_ctx
       (SrcTuple [("a", SrcName "extension"); ("b", SrcBuff (SizeName "owner"));
                  ("a", SrcInt)])
     = Err (ETraitInType "extension")
         [ESizeNotStatic "owner"; EDuplicateField "a"].
Proof. repeat split; vm_compute; reflexivity. Qed.

End ElabExamples.
