(** * Elaboration

    Elaboration turns the source syntax ([Syntax.Ast]) into the form the
    type checker and the semantics work on: names in types, sizes,
    contracts and traits are resolved against the contract being
    deployed. Its context is the deployer, the aliases (2.3.6), the
    static constants (2.4.1), the type and size variables in scope
    (2.3.5) and the traits the contract defines. It runs after the
    name-level static checks, which make the names it resolves unique
    (2.4). *)

From Stdlib Require Import ListDec Relations.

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
      bare name is a trait of this contract. Either MUST name a trait
      (C19): one this contract defines, for a bare name or a literal of
      this contract, and one the [abi.types] of the other contract
      declares, for a literal of another;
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
    conforming compiler reports one of the set. So elaboration does not
    stop at the first error: the components of a type are all
    elaborated, and their errors gathered, in a list whose order means
    nothing.

    The context ([elab_ctx]) is what elaboration reads:
    - the contract being deployed, whose issuer is the deployer;
    - the aliases, each with the result of its own elaboration: aliases
      are not recursive (2.3.6), so they elaborate first, in dependency
      order (section Aliases). A use of an alias gives that result, so a
      use of an alias with an error reports the alias's errors again,
      which the set of errors absorbs, instead of reading the name as a
      type variable;
    - the traits this contract defines;
    - the traits other contracts declare, which the host provides from
      their [abi.types] ([Host.Abi]): a contract with no usable section,
      or a principal with no contract deployed, declares none
      (08-value-interpretation 5.2, 5.3);
    - the names bound as values where the type is written (definitions,
      parameters, locals);
    - the value of each static constant of type [uint]. Computing it
      evaluates the constant's initializer at analysis time (2.4.1),
      with the semantics of the primitives; until that exists, it is a
      field of the context, and elaboration only reads it. *)

(** The errors of elaboration, by the rule of 5.4 they break. *)
Inductive elab_error :=
(* A bare trait name in type position (C10). *)
| ETraitInType (x : string)
(* A name in a size position that is not a size variable or a static
   [uint] constant (C12). *)
| ESizeNotStatic (x : string)
(* A trait identifier, bare or a literal, that names no trait: [x] is
   not a trait of this contract, nor of another contract's [abi.types]
   (2.3.1, C19). *)
| EUnknownTrait (x : trait_id)
(* Two fields with the same name in one tuple type (C15). *)
| EDuplicateField (x : string)
(* A type or size variable in the signature of the trait function [f]
   (C6). *)
| ETraitVariable (f : string)
(* The result of the trait function [f] is not a [response] type
   (2.4.1, C16). *)
| ETraitResult (f : string)
(* Two functions named [f] in one trait (2.4.1, C17). *)
| EDuplicateTraitFunction (f : string)
(* A type or size variable in the alias [x] (2.3.6, C6). *)
| EAliasVariable (x : string)
(* The definition [x] is on a cycle of the definition graph (2.4.3,
   C18). *)
| ECycle (x : string).

Section ElabErrorClasses.
Local Open Scope string_scope.

(** The class of an elaboration error, as a compile-error vector names
    it (2.4.6). *)
Definition elab_error_class (e : elab_error) : string :=
  match e with
  | ETraitInType _ => "trait-name-as-type"
  | ESizeNotStatic _ => "non-static-size"
  | EUnknownTrait _ => "undefined-trait"
  | EDuplicateField _ => "duplicate-field"
  | ETraitVariable _ | EAliasVariable _ => "misplaced-type-variable"
  | ETraitResult _ => "trait-result-not-response"
  | EDuplicateTraitFunction _ => "duplicate-trait-function"
  | ECycle _ => "definition-cycle"
  end.

End ElabErrorClasses.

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

Record elab_ctx := {
  ec_contract : contract_id;
  ec_aliases : string -> option (elab ty);
  ec_traits : string -> bool;
  ec_external : trait_defs;
  ec_values : string -> bool;
  ec_static_sizes : string -> option N;
}.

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

  (** [x] if it names a trait: one this contract defines, when [x] is
      of this contract, or one the host has for another contract. *)
  Definition known_trait (x : trait_id) : elab trait_id :=
    let found :=
      if contract_id_eq_dec (ti_contract x) (ec_contract ctx)
      then ec_traits ctx (ti_name x)
      else match ec_external ctx x with Some _ => true | None => false end in
    if found then Ok x else Err (EUnknownTrait x) [].

  (** A trait identifier: a literal resolved against the deployer, or a
      bare name of this contract; either must name a trait. *)
  Definition elab_trait (t : src_trait) : elab trait_id :=
    match t with
    | TraitLit c name =>
        known_trait {| ti_contract := resolve_contract (ci_issuer (ec_contract ctx)) c;
                       ti_name := name |}
    | TraitName x => known_trait {| ti_contract := ec_contract ctx; ti_name := x |}
    end.

  (** The names that occur more than once in a list, each once. *)
  Definition duplicates (xs : list string) : list string :=
    nodup string_dec (filter (fun x => (1 <? count_occ string_dec xs x)%nat) xs).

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

  (** The field types of a tuple, elaborated with [f], their errors
      gathered. [f] is a parameter so that the tuple case of [elab_ty]
      has a name in proofs. *)
  Definition elab_fields (f : src_ty -> elab ty) :=
    fix go (fs : list (string * src_ty)) : elab (list (string * ty)) :=
      match fs with
      | [] => Ok []
      | (x, u) :: rest => elab_map2 (fun u rest => (x, u) :: rest) (f u) (go rest)
      end.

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
             (elab_fields elab_ty fields))
    | SrcTrait x => elab_map TTrait (elab_trait x)
    | SrcName x =>
        match ec_aliases ctx x with
        | Some r => r
        | None => if ec_traits ctx x then Err (ETraitInType x) [] else Ok (TVar x)
        end
    end.
End ElabTy.

Section ElabExamples.
Local Open Scope string_scope.

(** The contract [.registry] of the deployer of [example_contract]. *)
#[local] Definition ex_registry : contract_id :=
  {| ci_issuer := example_principal; ci_name := "registry"; ci_wf := eq_refl |}.

(** The trait [extension] of [.registry]. *)
#[local] Definition ex_registry_extension : trait_id :=
  {| ti_contract := ex_registry; ti_name := "extension" |}.

(** A context for [example_contract] ([.counter]): it defines the trait
    [extension] and the alias [price-list]; the host has the trait
    [extension] of [.registry], with no functions; it binds
    [MAX_LISTINGS], a static constant of 10, and [owner], a value that
    is not a static [uint]. *)
#[local] Definition ex_ctx : elab_ctx := {|
  ec_contract := example_contract;
  ec_aliases := fun x => if String.eqb x "price-list"
                         then Some (Ok (TList (SLit 5) TUInt)) else None;
  ec_traits := fun x => String.eqb x "extension";
  ec_external := fun x => if trait_id_eq_dec x ex_registry_extension then Some [] else None;
  ec_values := fun x => String.eqb x "MAX_LISTINGS" || String.eqb x "owner";
  ec_static_sizes := fun x => if String.eqb x "MAX_LISTINGS" then Some 10%N else None;
|}.

(** - The listings type of 3.10, with its bound the static constant
      [MAX_LISTINGS], is the listings type of [Syntax.Types].
    - A size that no definition names is a size variable.
    - A size naming [owner], not a static [uint], is an error.
    - [extension] is [(trait .counter.extension)] when written
      [(trait extension)], and an error as a bare name in type position;
      [(trait other)] names no trait, an error (C19).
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
  /\ elab_ty ex_ctx (SrcTrait (TraitName "other"))
     = Err (EUnknownTrait {| ti_contract := example_contract; ti_name := "other" |}) []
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

(** [.counter], [.registry] and [.vault], as written in source. *)
#[local] Definition src_counter : src_contract :=
  ContractRel {| rval := "counter"; rwf := eq_refl |}.
#[local] Definition src_registry : src_contract :=
  ContractRel {| rval := "registry"; rwf := eq_refl |}.
#[local] Definition src_vault : src_contract :=
  ContractRel {| rval := "vault"; rwf := eq_refl |}.

(** A trait literal must name a trait (C19):
    - [(trait .registry.extension)] names the trait the host has for
      [.registry]; [(trait .registry.missing)] names none, nor does
      [(trait .vault.extension)], whose contract the host has no trait
      of;
    - [(trait .counter.extension)], a literal of this contract, names
      the trait it defines, as [(trait extension)] does;
      [(trait .counter.missing)] names none. *)
Example elab_trait_literal_examples :
  elab_ty ex_ctx (SrcTrait (TraitLit src_registry "extension"))
  = Ok (TTrait ex_registry_extension)
  /\ elab_ty ex_ctx (SrcTrait (TraitLit src_registry "missing"))
     = Err (EUnknownTrait {| ti_contract := ex_registry; ti_name := "missing" |}) []
  /\ elab_ty ex_ctx (SrcTrait (TraitLit src_vault "extension"))
     = Err (EUnknownTrait
              {| ti_contract := {| ci_issuer := example_principal; ci_name := "vault";
                                   ci_wf := eq_refl |};
                 ti_name := "extension" |}) []
  /\ elab_ty ex_ctx (SrcTrait (TraitLit src_counter "extension")) = Ok (TTrait example_trait)
  /\ elab_ty ex_ctx (SrcTrait (TraitLit src_counter "missing"))
     = Err (EUnknownTrait {| ti_contract := example_contract; ti_name := "missing" |}) [].
Proof. repeat split; vm_compute; reflexivity. Qed.

End ElabExamples.

(** ** Successful results

    When a combination of results is a value, so is each part, and the
    value is built from theirs. The proofs about [elab_ty] go down
    through these lemmas: a type that elaborates has components that
    elaborate. *)

Lemma elab_map_ok {A B} (f : A -> B) (x : elab A) (b : B) :
  elab_map f x = Ok b -> exists a, x = Ok a /\ b = f a.
Proof. destruct x; simpl; intros H; [injection H as <-; eauto | discriminate]. Qed.

Lemma elab_map2_ok {A B C} (f : A -> B -> C) (x : elab A) (y : elab B) (c : C) :
  elab_map2 f x y = Ok c -> exists a b, x = Ok a /\ y = Ok b /\ c = f a b.
Proof.
  destruct x, y; simpl; intros H; try discriminate. injection H as <-. eauto.
Qed.

Lemma with_errors_ok {A} (extra : list elab_error) (x : elab A) (a : A) :
  with_errors extra x = Ok a -> extra = [] /\ x = Ok a.
Proof. destruct x, extra; simpl; intros H; try discriminate; auto. Qed.

(** The field types elaborate one by one, and keep their names. *)
Lemma elab_fields_ok (f : src_ty -> elab ty) (fs : list (string * src_ty)) :
  forall gs, elab_fields f fs = Ok gs ->
  map fst gs = map fst fs /\ Forall2 (fun s g => f (snd s) = Ok (snd g)) fs gs.
Proof.
  induction fs as [| [x u] fs IH]; intros gs H; cbn [elab_fields] in H.
  - injection H as <-. split; [reflexivity | constructor].
  - apply elab_map2_ok in H as (v & rest & Hv & Hrest & ->).
    destruct (IH rest Hrest) as [Hn H2]. simpl. rewrite Hn.
    split; [reflexivity | now constructor].
Qed.

(** A member of the right list of [Forall2] has a partner on the left. *)
Lemma Forall2_in_right {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ R x y.
Proof.
  induction 1 as [| x y l1 l2 Hxy _ IH]; intros z Hz; [contradiction |].
  destruct Hz as [<- | Hz]; [exists x; split; [left |]; auto |].
  destruct (IH z Hz) as [w [Hw Hwz]]. exists w. split; [right |]; auto.
Qed.

(** ** Elaborated types have sorted tuples

    Every type elaboration produces keeps the fields of each tuple in
    strictly ascending byte order ([elab_ty_sorted]), as every [ty] is
    meant to ([sorted_tuples], [Syntax.Types]), when the aliases it
    expands do. A tuple is elaborated only when its names are distinct,
    and [sort_fields] orders distinct names strictly
    ([sort_fields_sorted]). *)

(** *** Sorting distinct names *)

(** Two distinct names: when the first is not below the second, the
    second is below the first. *)
Lemma ltb_flip (x y : string) :
  x <> y -> String.ltb x y = false -> String.ltb y x = true.
Proof.
  intros Hne H. unfold String.ltb in *. rewrite String.compare_antisym.
  destruct (x ?= y)%string eqn:E; simpl in *; try discriminate; try reflexivity.
  exfalso. apply Hne, String.compare_eq_iff, E.
Qed.

Lemma fields_sorted_cons2 (f g : string * ty) (rest : list (string * ty)) :
  fields_sorted (f :: g :: rest)
  = String.ltb (fst f) (fst g) && fields_sorted (g :: rest).
Proof. reflexivity. Qed.

Lemma fields_sorted_tail (f : string * ty) (rest : list (string * ty)) :
  fields_sorted (f :: rest) = true -> fields_sorted rest = true.
Proof.
  destruct rest as [| g rest]; [reflexivity |].
  rewrite fields_sorted_cons2. now intros [_ H]%andb_prop.
Qed.

Lemma in_insert_field (f g : string * ty) (l : list (string * ty)) :
  In g (insert_field f l) <-> f = g \/ In g l.
Proof.
  induction l as [| h l IH]; cbn [insert_field]; [simpl; tauto |].
  destruct (String.ltb (fst f) (fst h)); simpl; [tauto | rewrite IH; tauto].
Qed.

Lemma sort_fields_cons (f : string * ty) (fs : list (string * ty)) :
  sort_fields (f :: fs) = insert_field f (sort_fields fs).
Proof. reflexivity. Qed.

Lemma in_sort_fields (g : string * ty) (fs : list (string * ty)) :
  In g (sort_fields fs) <-> In g fs.
Proof.
  induction fs as [| f fs IH]; [simpl; tauto |].
  rewrite sort_fields_cons, in_insert_field, IH. simpl. tauto.
Qed.

(** Inserting into a non-empty list puts the new field first, or keeps
    the first one. *)
Lemma insert_field_head (f h : string * ty) (l : list (string * ty)) :
  insert_field f (h :: l) = f :: h :: l
  \/ exists r, insert_field f (h :: l) = h :: r.
Proof.
  cbn [insert_field]. destruct (String.ltb (fst f) (fst h)); [left | right; eexists];
    reflexivity.
Qed.

Lemma insert_field_sorted (f : string * ty) (l : list (string * ty)) :
  fields_sorted l = true -> ~ In (fst f) (map fst l) ->
  fields_sorted (insert_field f l) = true.
Proof.
  induction l as [| g rest IH]; intros Hs Hin; [reflexivity |].
  cbn [insert_field]. destruct (String.ltb (fst f) (fst g)) eqn:E.
  - (* [f] goes first. *)
    rewrite fields_sorted_cons2, E, Hs. reflexivity.
  - (* [g] stays first, and is below whatever comes next. *)
    assert (Hgf : String.ltb (fst g) (fst f) = true).
    { apply ltb_flip; [| exact E]. intros Heq. apply Hin. left. now rewrite Heq. }
    assert (IH' := IH (fields_sorted_tail g rest Hs) (fun H => Hin (or_intror H))).
    destruct rest as [| h rest'].
    + cbn [insert_field]. rewrite fields_sorted_cons2, Hgf. reflexivity.
    + destruct (insert_field_head f h rest') as [E2 | [r E2]];
        rewrite E2 in IH' |- *; rewrite fields_sorted_cons2, IH', andb_true_r.
      * exact Hgf.
      * rewrite fields_sorted_cons2 in Hs. now apply andb_prop in Hs as [Hs _].
Qed.

Lemma sort_fields_sorted (fs : list (string * ty)) :
  NoDup (map fst fs) -> fields_sorted (sort_fields fs) = true.
Proof.
  induction fs as [| f fs IH]; intros Hnd; [reflexivity |].
  cbn [map] in Hnd. inversion Hnd as [| ? ? Hnot Hnd']; subst.
  rewrite sort_fields_cons. apply insert_field_sorted; [now apply IH |].
  intros Hin. apply in_map_iff in Hin as [g [Hg Hin]].
  apply (proj1 (in_sort_fields g fs)) in Hin.
  apply Hnot. rewrite <- Hg. exact (in_map fst fs g Hin).
Qed.

(** A list with no repeated name has distinct names. *)
Lemma duplicates_nil (xs : list string) : duplicates xs = [] -> NoDup xs.
Proof.
  unfold duplicates. intros H. apply (NoDup_count_occ string_dec). intros x.
  destruct (count_occ string_dec xs x) as [| [| n]] eqn:E; [lia | lia | exfalso].
  assert (Hin : In x xs) by (apply (count_occ_In string_dec); lia).
  assert (Hf : In x (filter (fun x => (1 <? count_occ string_dec xs x)%nat) xs))
    by (apply filter_In; split; [exact Hin | rewrite E; reflexivity]).
  apply (nodup_In string_dec) in Hf. rewrite H in Hf. contradiction.
Qed.

(** *** Every elaborated type *)

Lemma sorted_tuples_tuple (fs : list (string * ty)) :
  sorted_tuples (TTuple fs)
  = fields_sorted fs && forallb (fun f => sorted_tuples (snd f)) fs.
Proof.
  unfold sorted_tuples. cbn [ty_existsb]. rewrite negb_orb, negb_involutive.
  f_equal. induction fs as [| f fs IH]; [reflexivity |].
  cbn [existsb forallb]. now rewrite negb_orb, IH.
Qed.

(** The aliases of a context that elaborated are sorted. They are
    elaborated types, so [elab_ty_sorted] gives it when they are
    elaborated in a context that has it (section Aliases). *)
Definition aliases_sorted (ctx : elab_ctx) : Prop :=
  forall x a, ec_aliases ctx x = Some (Ok a) -> sorted_tuples a = true.

Theorem elab_ty_sorted (ctx : elab_ctx) :
  aliases_sorted ctx ->
  forall t u, elab_ty ctx t = Ok u -> sorted_tuples u = true.
Proof.
  intros Hal t.
  induction t as [| | | | | n | n | n | n t IH | t IH | t e IHt IHe
                  | fields IH | x | x];
    intros u H; cbn [elab_ty] in H.
  (* Types with no component. *)
  1-5: injection H as <-; reflexivity.
  (* Buffers and strings. *)
  1-3: apply elab_map_ok in H as [n' [_ ->]]; reflexivity.
  - (* Lists: as their element type. *)
    apply elab_map2_ok in H as (n' & t' & _ & Ht & ->). exact (IH t' Ht).
  - apply elab_map_ok in H as [t' [Ht ->]]. exact (IH t' Ht).
  - apply elab_map2_ok in H as (t' & e' & Ht & He & ->).
    unfold sorted_tuples in *. cbn [ty_existsb]. rewrite !negb_orb.
    specialize (IHt t' Ht). specialize (IHe e' He). simpl in *.
    now rewrite IHt, IHe.
  - (* Tuples: names distinct, so sorted, and every field type sorted. *)
    apply with_errors_ok in H as [Hd H].
    apply elab_map_ok in H as [fs [Hfs ->]].
    apply elab_fields_ok in Hfs as [Hnames H2].
    rewrite sorted_tuples_tuple. apply andb_true_intro. split.
    + apply sort_fields_sorted. rewrite Hnames. apply duplicates_nil.
      now apply map_eq_nil in Hd.
    + apply forallb_forall. intros g Hg. apply (proj1 (in_sort_fields g fs)) in Hg.
      destruct (Forall2_in_right _ _ _ H2 g Hg) as [s [Hs Hsg]].
      rewrite Forall_forall in IH. exact (IH s Hs (snd g) Hsg).
  - apply elab_map_ok in H as [x' [_ ->]]. reflexivity.
  - (* A name: an alias is sorted; a type variable has no tuple. *)
    destruct (ec_aliases ctx x) as [r |] eqn:E.
    + subst r. exact (Hal x u E).
    + destruct (ec_traits ctx x); [discriminate | injection H as <-; reflexivity].
Qed.

(** ** Elaboration introduces no variable

    A type variable or size variable in an elaborated type comes from a
    name in the source that resolves to nothing else: a name in type
    position with no alias, or a name in size position with no static
    value ([src_has_var]). [elab_ty_has_var] proves the two agree on
    every type that elaborates, when the aliases have no variable, as
    2.3.6 requires of them. So the static check that a definition has no
    variable (C6) can be made on the elaborated type, with [has_var],
    and it says the same as a check on the source. *)

Section SrcHasVar.
  Variable ctx : elab_ctx.

  Definition size_unresolved (n : src_size) : bool :=
    match n with
    | SizeLit _ => false
    | SizeName x => match ec_static_sizes ctx x with Some _ => false | None => true end
    end.

  Fixpoint src_has_var (t : src_ty) : bool :=
    match t with
    | SrcBuff n | SrcAscii n | SrcUtf8 n => size_unresolved n
    | SrcList n u => size_unresolved n || src_has_var u
    | SrcOptional u => src_has_var u
    | SrcResponse u e => src_has_var u || src_has_var e
    | SrcTuple fields => existsb (fun f => src_has_var (snd f)) fields
    | SrcName x => match ec_aliases ctx x with Some _ => false | None => true end
    | _ => false
    end.
End SrcHasVar.

(** The aliases of a context that elaborated have no variable (2.3.6). *)
Definition aliases_closed (ctx : elab_ctx) : Prop :=
  forall x a, ec_aliases ctx x = Some (Ok a) -> has_var a = false.

(** *** [has_var], by shape *)

Definition size_is_var (n : size) : bool :=
  match n with SVar _ => true | SLit _ => false end.

Lemma has_var_buff n : has_var (TBuff n) = size_is_var n.
Proof. reflexivity. Qed.
Lemma has_var_ascii n : has_var (TAscii n) = size_is_var n.
Proof. reflexivity. Qed.
Lemma has_var_utf8 n : has_var (TUtf8 n) = size_is_var n.
Proof. reflexivity. Qed.
Lemma has_var_list n u : has_var (TList n u) = size_is_var n || has_var u.
Proof. reflexivity. Qed.
Lemma has_var_optional u : has_var (TOptional u) = has_var u.
Proof. reflexivity. Qed.
Lemma has_var_response u e : has_var (TResponse u e) = has_var u || has_var e.
Proof. reflexivity. Qed.
Lemma has_var_tuple fs : has_var (TTuple fs) = existsb (fun f => has_var (snd f)) fs.
Proof. reflexivity. Qed.

(** *** Lists *)

(** Sorting keeps the fields, so a property holds of some field after
    sorting exactly when it did before. *)
Lemma existsb_sort_fields (p : string * ty -> bool) (fs : list (string * ty)) :
  existsb p (sort_fields fs) = existsb p fs.
Proof.
  destruct (existsb p fs) eqn:E.
  - apply existsb_exists in E as [g [Hg Hpg]].
    apply existsb_exists. exists g. split; [apply (proj2 (in_sort_fields g fs)), Hg | exact Hpg].
  - apply not_true_iff_false. intros H.
    apply existsb_exists in H as [g [Hg Hpg]].
    apply (proj1 (in_sort_fields g fs)) in Hg.
    assert (existsb p fs = true) by (apply existsb_exists; eauto). congruence.
Qed.

(** Two lists related pointwise, by a relation under which two
    predicates agree, have a member with the first property exactly
    when they have one with the second. *)
Lemma existsb_Forall2 {A B} (R : A -> B -> Prop) (p : A -> bool) (q : B -> bool)
    (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> (forall a b, In a l1 -> R a b -> p a = q b) ->
  existsb p l1 = existsb q l2.
Proof.
  induction 1 as [| a b l1 l2 Hab _ IH]; intros H; [reflexivity |].
  cbn [existsb]. rewrite (H a b (or_introl eq_refl) Hab), IH; [reflexivity |].
  intros a' b' Ha' Hr. apply H; [right |]; assumption.
Qed.

(** *** Every elaborated type *)

Lemma elab_size_var (ctx : elab_ctx) (n : src_size) (n' : size) :
  elab_size ctx n = Ok n' -> size_is_var n' = size_unresolved ctx n.
Proof.
  destruct n as [k | x]; cbn [elab_size size_unresolved]; intros H.
  - now injection H as <-.
  - destruct (ec_static_sizes ctx x); [now injection H as <- |].
    destruct (ec_values ctx x); [discriminate | now injection H as <-].
Qed.

Theorem elab_ty_has_var (ctx : elab_ctx) :
  aliases_closed ctx ->
  forall t u, elab_ty ctx t = Ok u -> has_var u = src_has_var ctx t.
Proof.
  intros Hal t.
  induction t as [| | | | | n | n | n | n t IH | t IH | t e IHt IHe
                  | fields IH | x | x];
    intros u H; cbn [elab_ty src_has_var] in H |- *.
  (* Types with no component. *)
  1-5: injection H as <-; reflexivity.
  (* Buffers and strings: as their size. *)
  1-3: apply elab_map_ok in H as [n' [Hn ->]]; exact (elab_size_var ctx n n' Hn).
  - apply elab_map2_ok in H as (n' & t' & Hn & Ht & ->).
    rewrite has_var_list, (elab_size_var ctx n n' Hn), (IH t' Ht). reflexivity.
  - apply elab_map_ok in H as [t' [Ht ->]]. exact (IH t' Ht).
  - apply elab_map2_ok in H as (t' & e' & Ht & He & ->).
    rewrite has_var_response, (IHt t' Ht), (IHe e' He). reflexivity.
  - (* Tuples: some field type has one, before and after sorting. *)
    apply with_errors_ok in H as [_ H].
    apply elab_map_ok in H as [fs [Hfs ->]].
    apply elab_fields_ok in Hfs as [_ H2].
    rewrite has_var_tuple, existsb_sort_fields. symmetry.
    apply (existsb_Forall2 _ _ _ _ _ H2).
    intros s g Hs Hsg. rewrite Forall_forall in IH. symmetry. exact (IH s Hs (snd g) Hsg).
  - (* A trait type has no variable. *)
    apply elab_map_ok in H as [x' [_ ->]]. reflexivity.
  - (* A name: an alias has none; a type variable is one. *)
    destruct (ec_aliases ctx x) as [r |] eqn:E.
    + subst r. exact (Hal x u E).
    + destruct (ec_traits ctx x); [discriminate | injection H as <-; reflexivity].
Qed.

(** A source type that names no variable elaborates to a closed type. *)
Corollary elab_ty_closed (ctx : elab_ctx) (t : src_ty) (u : ty) :
  aliases_closed ctx -> src_has_var ctx t = false ->
  elab_ty ctx t = Ok u -> has_var u = false.
Proof. intros Hal Ht H. now rewrite (elab_ty_has_var ctx Hal t u H). Qed.

(** ** Aliases

    [(define-type x t)] makes [x] stand for [t] (2.3.6). An alias may
    use other aliases, but not itself, directly or through others: the
    definition graph is acyclic (2.4.3). And it has no type or size
    variable (2.3.6, C6). So aliases are elaborated before the rest of
    the contract, each in a context holding the aliases it uses, and the
    context of everything else holds the results ([alias_ctx]).

    [alias_env] does it in three steps:
    - an alias on a cycle ([on_cycle]: reachable from itself through the
      aliases its type names) gets the error [ECycle], the class the
      check of 2.4.3 reports for it;
    - the other aliases are elaborated by rounds: an alias is ready when
      every alias its type names has a result ([alias_round]). Each round
      elaborates at least one ready alias while some remain, so as many
      rounds as there are aliases are enough ([alias_rounds]);
    - an alias whose type elaborates to a type with a variable gets the
      error [EAliasVariable] ([elab_alias]).
    An alias that uses one with an error gets that error again, by the
    result it reads ([ec_aliases]). Its own definition is not otherwise
    in error, and the set of errors absorbs the repetition.

    The order of the [define-type] forms in the source does not matter:
    an alias may use one defined after it (2.4.2). *)

(** The names in type position of a source type: the aliases it may
    use. *)
Fixpoint alias_deps (t : src_ty) : list string :=
  match t with
  | SrcList _ u | SrcOptional u => alias_deps u
  | SrcResponse u e => alias_deps u ++ alias_deps e
  | SrcTuple fields => flat_map (fun f => alias_deps (snd f)) fields
  | SrcName x => [x]
  | _ => []
  end.

(** The [define-type] forms of a contract, by name. *)
Definition alias_defs (forms : list top_level_form) : list (string * src_ty) :=
  flat_map (fun f => match f with
                     | TopDef (DType x t) => [(x, t)]
                     | _ => []
                     end) forms.

(** A context with other aliases. *)
Definition with_aliases (ctx : elab_ctx) (al : string -> option (elab ty)) : elab_ctx :=
  {| ec_contract := ec_contract ctx; ec_aliases := al; ec_traits := ec_traits ctx;
     ec_external := ec_external ctx; ec_values := ec_values ctx;
     ec_static_sizes := ec_static_sizes ctx |}.

(** The results of the aliases elaborated so far, by name. *)
Definition env_lookup (env : list (string * elab ty)) (x : string) : option (elab ty) :=
  option_map snd (find (fun p => String.eqb (fst p) x) env).

(** *** Cycles *)

Section Cycles.
  Variable defs : list (string * src_ty).

  Definition is_alias (x : string) : bool := existsb (String.eqb x) (map fst defs).

  (** The aliases the type of [x] names. *)
  Definition alias_succ (x : string) : list string :=
    match find (fun p => String.eqb (fst p) x) defs with
    | Some p => filter is_alias (alias_deps (snd p))
    | None => []
    end.

  (** The aliases reachable from [xs] in at most [fuel] more steps. *)
  Fixpoint reach (fuel : nat) (xs : list string) : list string :=
    match fuel with
    | O => xs
    | S f => reach f (nodup string_dec (xs ++ flat_map alias_succ xs))
    end.

  (** [x] is reachable from itself in one step or more. A path with no
      repeated alias has at most as many steps as there are aliases. *)
  Definition on_cycle (x : string) : bool :=
    existsb (String.eqb x) (reach (length defs) (alias_succ x)).
End Cycles.

(** *** Elaboration by rounds *)

Section AliasRounds.
  Variable ctx : elab_ctx.
  Variable names : list string.

  (** An alias: its type elaborated with the aliases done so far, and
      rejected if it has a variable. *)
  Definition elab_alias (env : list (string * elab ty)) (p : string * src_ty) : elab ty :=
    match elab_ty (with_aliases ctx (env_lookup env)) (snd p) with
    | Ok u => if has_var u then Err (EAliasVariable (fst p)) [] else Ok u
    | Err e es => Err e es
    end.

  (** Every alias the type names has a result. A name that is not an
      alias is no dependency: it is a type variable or a trait. *)
  Definition ready (env : list (string * elab ty)) (t : src_ty) : bool :=
    forallb (fun y => negb (existsb (String.eqb y) names)
                      || existsb (fun p => String.eqb (fst p) y) env)
      (alias_deps t).

  (** One round: elaborate the ready aliases, keep the others. *)
  Fixpoint alias_round (env : list (string * elab ty)) (todo : list (string * src_ty))
      : list (string * elab ty) * list (string * src_ty) :=
    match todo with
    | [] => (env, [])
    | p :: rest =>
        if ready env (snd p)
        then alias_round ((fst p, elab_alias env p) :: env) rest
        else let r := alias_round env rest in (fst r, p :: snd r)
    end.

  Fixpoint alias_rounds (fuel : nat) (env : list (string * elab ty))
      (todo : list (string * src_ty)) : list (string * elab ty) :=
    match fuel with
    | O => env
    | S f => let r := alias_round env todo in alias_rounds f (fst r) (snd r)
    end.
End AliasRounds.

(** The results of all the aliases of a contract. *)
Definition alias_env (ctx : elab_ctx) (forms : list top_level_form)
    : list (string * elab ty) :=
  let defs := alias_defs forms in
  let cyclic := filter (fun p => on_cycle defs (fst p)) defs in
  let acyclic := filter (fun p => negb (on_cycle defs (fst p))) defs in
  alias_rounds ctx (map fst defs) (length defs)
    (map (fun p => (fst p, Err (ECycle (fst p)) [])) cyclic) acyclic.

(** The context of everything but the aliases themselves. *)
Definition alias_ctx (ctx : elab_ctx) (forms : list top_level_form) : elab_ctx :=
  with_aliases ctx (env_lookup (alias_env ctx forms)).

(** A contract with these aliases:
    - [listing], a tuple using [price], which is defined after it;
    - [a] and [b], each defined with the other: a cycle;
    - [c], using [a]: it reports [a]'s error;
    - [gen], with a size variable.
    [listing] elaborates with [price] expanded and its fields sorted;
    the others have their errors. *)
Section AliasExamples.
Local Open Scope string_scope.

#[local] Definition ex_alias_forms : list top_level_form :=
  [ TopDef (DType "listing" (SrcTuple [("seller", SrcPrincipal); ("price", SrcName "price")]));
    TopDef (DType "price" SrcUInt);
    TopDef (DType "a" (SrcName "b"));
    TopDef (DType "b" (SrcList (SizeLit 2) (SrcName "a")));
    TopDef (DType "c" (SrcOptional (SrcName "a")));
    TopDef (DType "gen" (SrcList (SizeName "N") SrcInt)) ].

Example alias_examples :
  let al := ec_aliases (alias_ctx ex_ctx ex_alias_forms) in
  al "listing" = Some (Ok (TTuple [("price", TUInt); ("seller", TPrincipal)]))
  /\ al "a" = Some (Err (ECycle "a") [])
  /\ al "b" = Some (Err (ECycle "b") [])
  /\ al "c" = Some (Err (ECycle "a") [])
  /\ al "gen" = Some (Err (EAliasVariable "gen") [])
  /\ al "other" = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

End AliasExamples.

(** ** The cycles are found

    [on_cycle] computes with fuel: [reach] follows the aliases a type
    names for as many steps as there are aliases. [on_cycle_spec] proves
    the fuel is enough: [on_cycle defs x] holds exactly when [x] reaches
    itself through one step or more of [alias_edge].

    One direction holds at any fuel: everything [reach] adds is
    reachable ([reach_closed]). The other needs two facts:
    - [reach] with fuel [f] finds every alias at most [f] steps away
      ([reach_walk]);
    - a walk can be shortened to one that repeats no alias, by cutting
      out the part between two visits of the same alias
      ([walk_shorten]). A walk that repeats no alias visits each at
      most once, so it has at most as many steps as there are aliases
      ([NoDup_incl_length]).
    So a cycle through [x] has a version of at most that many steps,
    which [reach] finds. *)

Section CyclesSpec.
  Variable defs : list (string * src_ty).

  (** [x] names [y] in its type, and [y] is an alias. *)
  Definition alias_edge (x y : string) : Prop := In y (alias_succ defs x).

  (** [walk a l b]: from [a], through the aliases [l] in order, to [b].
      [l] lists the alias reached by each step, [b] last. *)
  Fixpoint walk (a : string) (l : list string) (b : string) : Prop :=
    match l with
    | [] => a = b
    | v :: r => alias_edge a v /\ walk v r b
    end.

  Lemma walk_app (l1 l2 : list string) :
    forall a b, walk a (l1 ++ l2) b <-> exists m, walk a l1 m /\ walk m l2 b.
  Proof.
    induction l1 as [| v l1 IH]; intros a b; simpl.
    - split; [intros H; exists a; auto | intros (m & -> & H); exact H].
    - rewrite IH. split.
      + intros [He (m & H1 & H2)]. exists m. auto.
      + intros (m & [He H1] & H2). split; [exact He | exists m; auto].
  Qed.

  (** Cutting out the part between two visits of [c]. *)
  Lemma walk_cut (a b c : string) (l1 l2 l3 : list string) :
    walk a (l1 ++ c :: l2 ++ c :: l3) b -> walk a (l1 ++ c :: l3) b.
  Proof.
    intros H. apply walk_app in H as (m & H1 & H2). destruct H2 as [Hc H2].
    apply walk_app in H2 as (m2 & _ & H3). destruct H3 as [_ H3].
    apply walk_app. exists m. split; [exact H1 | split; [exact Hc | exact H3]].
  Qed.

  (** Every step reaches an alias. *)
  Lemma alias_succ_alias (x y : string) :
    In y (alias_succ defs x) -> In y (map fst defs).
  Proof.
    unfold alias_succ. destruct (find _ defs) as [p |]; [| contradiction].
    intros H. apply filter_In in H as [_ H]. unfold is_alias in H.
    apply existsb_exists in H as [z [Hz Hyz]]. apply String.eqb_eq in Hyz. now subst.
  Qed.

  Lemma walk_aliases (l : list string) :
    forall a b, walk a l b -> incl l (map fst defs).
  Proof.
    induction l as [| v l IH]; intros a b H y Hy; [contradiction |].
    destruct H as [He H]. destruct Hy as [<- | Hy].
    - exact (alias_succ_alias a v He).
    - exact (IH v b H y Hy).
  Qed.

  Definition string_decidable : decidable_eq string :=
    fun x y => match string_dec x y with
               | left h => or_introl h
               | right h => or_intror h
               end.

  (** A walk of one step or more has a version that repeats no alias,
      no longer, and of one step or more. By induction on a bound of its
      length: a walk that repeats [c] is cut, which makes it shorter. *)
  Lemma walk_shorten (n : nat) :
    forall l a b, length l <= n -> walk a l b -> l <> [] ->
    exists l', l' <> [] /\ NoDup l' /\ length l' <= length l /\ walk a l' b.
  Proof.
    induction n as [| n IH]; intros l a b Hlen H Hne.
    - destruct l; [contradiction | simpl in Hlen; lia].
    - destruct (NoDup_dec string_dec l) as [Hnd | Hnd].
      + exists l. auto.
      + apply (not_NoDup string_decidable) in Hnd as (c & l1 & l2 & l3 & ->).
        destruct (IH (l1 ++ c :: l3) a b) as (l' & Hne' & Hnd' & Hlen' & Hw').
        * repeat (rewrite length_app in * ; simpl in * ). lia.
        * now apply walk_cut with l2.
        * destruct l1; discriminate.
        * exists l'. repeat split; auto.
          repeat (rewrite length_app in * ; simpl in * ). lia.
  Qed.

  (** *** What [reach] finds *)

  Lemma reach_incl (f : nat) : forall xs, incl xs (reach defs f xs).
  Proof.
    induction f as [| f IH]; intros xs y Hy; [exact Hy |].
    cbn [reach]. apply IH, nodup_In, in_or_app. now left.
  Qed.

  (** Everything at most [f] steps from [xs]. *)
  Lemma reach_walk (f : nat) :
    forall xs a l y, In a xs -> walk a l y -> length l <= f -> In y (reach defs f xs).
  Proof.
    induction f as [| f IH]; intros xs a l y Ha Hw Hlen.
    - destruct l; [simpl in Hw; now subst | simpl in Hlen; lia].
    - cbn [reach]. destruct l as [| v r].
      + simpl in Hw. subst. apply reach_incl, nodup_In, in_or_app. now left.
      + destruct Hw as [He Hw]. apply (IH _ v r); [| exact Hw | simpl in Hlen; lia].
        apply nodup_In, in_or_app. right. apply in_flat_map. exists a. now split.
  Qed.

  (** Only what is reachable: a property of [xs] closed under steps
      holds of everything [reach] adds. *)
  Lemma reach_closed (P : string -> Prop) (f : nat) :
    forall xs, (forall z, In z xs -> P z) ->
    (forall a b, P a -> alias_edge a b -> P b) ->
    forall y, In y (reach defs f xs) -> P y.
  Proof.
    induction f as [| f IH]; intros xs Hxs Hstep y Hy; cbn [reach] in Hy;
      [exact (Hxs y Hy) |].
    apply (IH (nodup string_dec (xs ++ flat_map (alias_succ defs) xs)));
      [| exact Hstep | exact Hy].
    intros z Hz. apply nodup_In, in_app_or in Hz as [Hz | Hz]; [exact (Hxs z Hz) |].
    apply in_flat_map in Hz as [a [Ha Hza]]. exact (Hstep a z (Hxs a Ha) Hza).
  Qed.

  Lemma clos_trans_walk (a b : string) :
    clos_trans _ alias_edge a b -> exists l, l <> [] /\ walk a l b.
  Proof.
    intros H. apply clos_trans_t1n in H.
    induction H as [a b Hab | a m b Ham _ (l & _ & Hl)].
    - exists [b]. split; [discriminate | now split].
    - exists (m :: l). split; [discriminate | now split].
  Qed.

  (** *** The fuel is enough *)

  Theorem on_cycle_spec (x : string) :
    on_cycle defs x = true <-> clos_trans _ alias_edge x x.
  Proof.
    unfold on_cycle. rewrite existsb_exists. split.
    - (* Everything [reach] finds from the aliases [x] names is
         reachable from [x]. *)
      intros (y & Hy & Heq). apply String.eqb_eq in Heq. subst y.
      apply (reach_closed (fun z => clos_trans _ alias_edge x z)
               (length defs) (alias_succ defs x)); [| | exact Hy].
      + intros z Hz. now apply t_step.
      + intros a b Ha Hab. eapply t_trans; [exact Ha | now apply t_step].
    - (* A cycle through [x] that repeats no alias is short enough. *)
      intros H. apply clos_trans_walk in H as (l & Hne & Hw).
      destruct (walk_shorten (length l) l x x (le_n _) Hw Hne)
        as (l' & Hne' & Hnd & _ & Hw').
      assert (Hlen : length l' <= length defs).
      { rewrite <- (length_map fst defs).
        exact (NoDup_incl_length Hnd (walk_aliases l' x x Hw')). }
      destruct l' as [| v r]; [contradiction |]. destruct Hw' as [Hv Hr].
      exists x. split; [| apply String.eqb_refl].
      apply (reach_walk (length defs) (alias_succ defs x) v r x);
        [exact Hv | exact Hr | simpl in Hlen; lia].
  Qed.
End CyclesSpec.

(** ** Every alias gets a result

    [alias_rounds] also computes with fuel: as many rounds as there are
    aliases. [alias_env_complete] proves the fuel is enough: every alias
    of the contract has a result in [alias_env], so no use of an alias
    falls back to a type variable for want of one.

    The aliases on a cycle get theirs before the rounds. For the others,
    the rounds keep an invariant ([rounds_inv]): every alias has a
    result or is still to do, and what is still to do is not on a
    cycle. Under it, a round makes progress while aliases remain
    ([round_ready]): if none were ready, each would name another one
    still to do; following those names inside the finite list to do
    repeats an alias, which is then on a cycle, against the invariant.
    So each round removes at least one alias, and as many rounds as
    there are aliases empty the list.

    The proof assumes the aliases have distinct names, as every
    top-level definition does (C1): the name-level checks run before
    elaboration. With two aliases of one name, [alias_succ] would read
    the type of the first only. *)

(** *** Lists and walks *)

Lemma forallb_false_exists {A} (f : A -> bool) (l : list A) :
  forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [| a l IH]; cbn [forallb]; [discriminate |].
  destruct (f a) eqn:E; cbn [andb].
  - intros H. destruct (IH H) as [x [Hx Hfx]]. exists x. split; [right |]; assumption.
  - intros _. exists a. split; [left |]; auto.
Qed.

(** A name with a result has a result to look up. *)
Lemma in_keys_lookup (env : list (string * elab ty)) (x : string) :
  In x (map fst env) -> env_lookup env x <> None.
Proof.
  unfold env_lookup. intros H. destruct (find _ env) eqn:E; [discriminate |].
  apply in_map_iff in H as [p [<- Hp]].
  assert (Hn := find_none _ _ E p Hp). simpl in Hn. rewrite String.eqb_refl in Hn.
  discriminate.
Qed.

(** With distinct names, a name finds its own definition. *)
Lemma find_unique (defs : list (string * src_ty)) (p : string * src_ty) :
  NoDup (map fst defs) -> In p defs ->
  find (fun q => String.eqb (fst q) (fst p)) defs = Some p.
Proof.
  induction defs as [| q defs IH]; [contradiction |].
  intros Hnd [<- | Hp]; cbn [find]; [now rewrite String.eqb_refl |].
  inversion Hnd as [| ? ? Hq Hnd']; subst.
  destruct (String.eqb (fst q) (fst p)) eqn:E; [| now apply IH].
  apply String.eqb_eq in E. exfalso. apply Hq. rewrite E. now apply in_map.
Qed.

(** An alias the type of a definition names is a step from it. *)
Lemma succ_of_def (defs : list (string * src_ty)) (p : string * src_ty) (y : string) :
  NoDup (map fst defs) -> In p defs -> In y (alias_deps (snd p)) ->
  In y (map fst defs) -> alias_edge defs (fst p) y.
Proof.
  intros Hnd Hp Hy Hn. unfold alias_edge, alias_succ. rewrite (find_unique defs p Hnd Hp).
  apply filter_In. split; [exact Hy |].
  unfold is_alias. apply existsb_exists. exists y. split; [exact Hn | apply String.eqb_refl].
Qed.

Lemma walk_extend (defs : list (string * src_ty)) (a b c : string) (l : list string) :
  walk defs a l b -> alias_edge defs b c -> walk defs a (l ++ [c]) c.
Proof. intros Hw He. apply walk_app. exists b. split; [exact Hw | now split]. Qed.

Lemma walk_clos_trans (defs : list (string * src_ty)) (l : list string) :
  forall a b, walk defs a l b -> l <> [] -> clos_trans _ (alias_edge defs) a b.
Proof.
  induction l as [| v r IH]; intros a b Hw Hne; [contradiction |].
  destruct Hw as [He Hw]. destruct r as [| w r].
  - simpl in Hw. subst. now apply t_step.
  - eapply t_trans; [apply t_step, He | apply (IH v b Hw); discriminate].
Qed.

(** A walk that visits [c] twice goes around a cycle through [c]. *)
Lemma walk_repeat (defs : list (string * src_ty)) (a b c : string)
    (l1 l2 l3 : list string) :
  walk defs a (l1 ++ c :: l2 ++ c :: l3) b -> clos_trans _ (alias_edge defs) c c.
Proof.
  intros H. apply walk_app in H as (m & _ & H). destruct H as [_ H].
  apply walk_app in H as (m2 & H2 & H3). destruct H3 as [Hc _].
  apply (walk_clos_trans defs (l2 ++ [c])).
  - now apply walk_extend with m2.
  - intros E. apply app_eq_nil in E as [_ E]. discriminate.
Qed.

(** When every alias of [keys] names one of [keys], there are walks of
    every length inside [keys]. *)
Lemma walk_long (defs : list (string * src_ty)) (keys : list string) (x0 : string) :
  In x0 keys ->
  (forall x, In x keys -> exists y, In y keys /\ alias_edge defs x y) ->
  forall k, exists l b, length l = k /\ incl l keys /\ In b keys /\ walk defs x0 l b.
Proof.
  intros H0 Hsucc k. induction k as [| k IH].
  - exists [], x0. repeat split; [intros y [] | exact H0].
  - destruct IH as (l & b & Hlen & Hincl & Hb & Hw).
    destruct (Hsucc b Hb) as [y [Hy He]].
    exists (l ++ [y]), y. repeat split.
    + rewrite length_app. simpl. lia.
    + apply incl_app; [exact Hincl | intros z [<- | []]; exact Hy].
    + exact Hy.
    + now apply walk_extend with b.
Qed.

(** *** Readiness *)

Lemma ready_true (names : list string) (env : list (string * elab ty)) (t : src_ty) :
  ready names env t = true <->
  forall y, In y (alias_deps t) -> In y names -> In y (map fst env).
Proof.
  unfold ready. rewrite forallb_forall. split.
  - intros H y Hy Hn. specialize (H y Hy). apply orb_true_iff in H as [H | H].
    + apply negb_true_iff in H. exfalso. apply (proj2 (not_true_iff_false _) H).
      apply existsb_exists. exists y. split; [exact Hn | apply String.eqb_refl].
    + apply existsb_exists in H as [p [Hp Hyp]]. apply String.eqb_eq in Hyp.
      rewrite <- Hyp. now apply in_map.
  - intros H y Hy. apply orb_true_iff.
    destruct (existsb (String.eqb y) names) eqn:E; [right | left; reflexivity].
    apply existsb_exists in E as [z [Hz Hyz]]. apply String.eqb_eq in Hyz. subst z.
    specialize (H y Hy Hz). apply in_map_iff in H as [p [Hpy Hp]].
    apply existsb_exists. exists p. split; [exact Hp | now apply String.eqb_eq].
Qed.

(** *** One round *)

Section Round.
  Variable ctx : elab_ctx.
  Variable names : list string.

  Lemma round_env_incl (todo : list (string * src_ty)) :
    forall env, incl (map fst env) (map fst (fst (alias_round ctx names env todo))).
  Proof.
    induction todo as [| p rest IH]; intros env; cbn [alias_round fst snd];
      [apply incl_refl |].
    destruct (ready names env (snd p)); cbn [fst snd].
    - intros y Hy. apply IH. now right.
    - apply IH.
  Qed.

  Lemma round_todo_incl (todo : list (string * src_ty)) :
    forall env, incl (snd (alias_round ctx names env todo)) todo.
  Proof.
    induction todo as [| p rest IH]; intros env; cbn [alias_round fst snd];
      [apply incl_refl |].
    destruct (ready names env (snd p)); cbn [fst snd].
    - intros q Hq. right. exact (IH _ q Hq).
    - intros q [<- | Hq]; [now left | right; exact (IH env q Hq)].
  Qed.

  (** An alias to do has a result after the round, or is still to do. *)
  Lemma round_keys (todo : list (string * src_ty)) :
    forall env x, In x (map fst todo) ->
    In x (map fst (fst (alias_round ctx names env todo)))
    \/ In x (map fst (snd (alias_round ctx names env todo))).
  Proof.
    induction todo as [| p rest IH]; intros env x Hx; [contradiction |].
    cbn [alias_round]. destruct (ready names env (snd p)); cbn [fst snd map].
    - destruct Hx as [<- | Hx].
      + left. apply round_env_incl. now left.
      + exact (IH _ x Hx).
    - destruct Hx as [<- | Hx]; [now right; left |].
      destruct (IH env x Hx) as [H | H]; [now left | now right; right].
  Qed.

  (** A round that finds an alias ready removes at least one. *)
  Lemma round_progress (todo : list (string * src_ty)) :
    forall env, (exists p, In p todo /\ ready names env (snd p) = true) ->
    length (snd (alias_round ctx names env todo)) < length todo.
  Proof.
    assert (Hle : forall todo env,
              length (snd (alias_round ctx names env todo)) <= length todo).
    { induction todo0 as [| p rest IH]; intros env; cbn [alias_round]; [simpl; lia |].
      destruct (ready names env (snd p)); cbn [fst snd length];
        [specialize (IH ((fst p, elab_alias ctx env p) :: env)) | specialize (IH env)];
        lia. }
    induction todo as [| p rest IH]; intros env (q & Hq & Hr); [contradiction |].
    cbn [alias_round]. destruct (ready names env (snd p)) eqn:E; cbn [fst snd length].
    - specialize (Hle rest ((fst p, elab_alias ctx env p) :: env)). lia.
    - destruct Hq as [<- | Hq]; [congruence |].
      assert (H := IH env (ex_intro _ q (conj Hq Hr))). lia.
  Qed.
End Round.

(** *** The rounds *)

(** Every alias has a result or is still to do, and what is still to do
    is an alias not on a cycle. *)
Definition rounds_inv (defs : list (string * src_ty)) (env : list (string * elab ty))
    (todo : list (string * src_ty)) : Prop :=
  (forall p, In p todo -> In p defs /\ on_cycle defs (fst p) = false)
  /\ (forall x, In x (map fst defs) -> In x (map fst env) \/ In x (map fst todo)).

(** While aliases remain to do, one of them is ready. *)
Lemma round_ready (defs : list (string * src_ty)) (env : list (string * elab ty))
    (todo : list (string * src_ty)) :
  NoDup (map fst defs) -> rounds_inv defs env todo -> todo <> [] ->
  exists p, In p todo /\ ready (map fst defs) env (snd p) = true.
Proof.
  intros Hnd [Htodo Hkeys] Hne.
  destruct (existsb (fun p => ready (map fst defs) env (snd p)) todo) eqn:E.
  { apply existsb_exists in E. exact E. }
  exfalso.
  (* No alias is ready, so each names another one still to do. *)
  assert (Hsucc : forall x, In x (map fst todo) ->
                  exists y, In y (map fst todo) /\ alias_edge defs x y).
  { intros x Hx. apply in_map_iff in Hx as [p [<- Hp]].
    assert (Hr : ready (map fst defs) env (snd p) = false).
    { destruct (ready _ env (snd p)) eqn:Er; [| reflexivity].
      assert (existsb (fun p => ready (map fst defs) env (snd p)) todo = true)
        by (apply existsb_exists; exists p; auto).
      congruence. }
    unfold ready in Hr. apply forallb_false_exists in Hr as [y [Hy Hry]].
    apply orb_false_iff in Hry as [Hn Hk]. apply negb_false_iff in Hn.
    apply existsb_exists in Hn as [z [Hz Hyz]]. apply String.eqb_eq in Hyz. subst z.
    destruct (Hkeys y Hz) as [Hin | Hin].
    - (* It has no result: [existsb] found none. *)
      exfalso. apply in_map_iff in Hin as [q [Hqy Hq]].
      assert (existsb (fun p => String.eqb (fst p) y) env = true)
        by (apply existsb_exists; exists q; split; [exact Hq | now apply String.eqb_eq]).
      congruence.
    - exists y. split; [exact Hin |].
      apply succ_of_def; [exact Hnd | exact (proj1 (Htodo p Hp)) | exact Hy | exact Hz]. }
  (* A walk longer than the list to do repeats an alias: a cycle. *)
  destruct todo as [| p0 rest]; [contradiction |].
  destruct (walk_long defs (map fst (p0 :: rest)) (fst p0) (or_introl eq_refl) Hsucc
              (S (length (p0 :: rest)))) as (l & b & Hlen & Hincl & _ & Hw).
  destruct (NoDup_dec string_dec l) as [Hnd' | Hnd'].
  - pose proof (NoDup_incl_length Hnd' Hincl) as H. rewrite length_map in H. lia.
  - apply (not_NoDup string_decidable) in Hnd' as (c & l1 & l2 & l3 & ->).
    apply walk_repeat, on_cycle_spec in Hw.
    assert (Hc : In c (map fst (p0 :: rest)))
      by (apply Hincl, in_or_app; right; now left).
    apply in_map_iff in Hc as [q [<- Hq]].
    destruct (Htodo q Hq) as [_ Hq']. congruence.
Qed.

Lemma rounds_inv_round (ctx : elab_ctx) (defs : list (string * src_ty))
    (env : list (string * elab ty)) (todo : list (string * src_ty)) :
  rounds_inv defs env todo ->
  rounds_inv defs (fst (alias_round ctx (map fst defs) env todo))
    (snd (alias_round ctx (map fst defs) env todo)).
Proof.
  intros [Htodo Hkeys]. split.
  - intros p Hp. apply Htodo. exact (round_todo_incl ctx _ todo env p Hp).
  - intros x Hx. destruct (Hkeys x Hx) as [H | H].
    + left. exact (round_env_incl ctx _ todo env x H).
    + exact (round_keys ctx _ todo env x H).
Qed.

Lemma rounds_complete (ctx : elab_ctx) (defs : list (string * src_ty)) (fuel : nat) :
  NoDup (map fst defs) ->
  forall env todo, rounds_inv defs env todo -> length todo <= fuel ->
  forall x, In x (map fst defs) ->
  In x (map fst (alias_rounds ctx (map fst defs) fuel env todo)).
Proof.
  intros Hnd. induction fuel as [| fuel IH]; intros env todo Hinv Hlen x Hx;
    cbn [alias_rounds].
  - destruct todo; [| simpl in Hlen; lia].
    destruct (proj2 Hinv x Hx) as [H | H]; [exact H | contradiction].
  - assert (Hlen' : length (snd (alias_round ctx (map fst defs) env todo)) <= fuel).
    { destruct todo as [| p rest]; [simpl; lia |].
      pose proof (round_progress ctx (map fst defs) (p :: rest) env
                    (round_ready defs env (p :: rest) Hnd Hinv ltac:(discriminate)))
        as H.
      cbn [length] in Hlen, H. lia. }
    exact (IH _ _ (rounds_inv_round ctx defs env todo Hinv) Hlen' x Hx).
Qed.

(** *** The fuel is enough *)

Theorem alias_env_complete (ctx : elab_ctx) (forms : list top_level_form) :
  NoDup (map fst (alias_defs forms)) ->
  forall x, In x (map fst (alias_defs forms)) -> env_lookup (alias_env ctx forms) x <> None.
Proof.
  intros Hnd x Hx. apply in_keys_lookup. unfold alias_env.
  apply rounds_complete; [exact Hnd | | apply filter_length_le | exact Hx].
  split.
  - (* Still to do: the aliases not on a cycle. *)
    intros p Hp. apply filter_In in Hp as [Hp Hc]. split; [exact Hp |].
    now apply negb_true_iff in Hc.
  - (* Every alias is on a cycle, with its result, or still to do. *)
    intros y Hy. apply in_map_iff in Hy as [p [<- Hp]].
    destruct (on_cycle (alias_defs forms) (fst p)) eqn:E.
    + left. rewrite map_map. apply in_map_iff. exists p.
      split; [reflexivity | apply filter_In; auto].
    + right. apply in_map, filter_In. split; [exact Hp | now rewrite E].
Qed.

(** ** The aliases are sorted and closed

    [elab_ty_sorted] and [elab_ty_has_var] assume of their context that
    the aliases which elaborated are sorted ([aliases_sorted]) and have
    no variable ([aliases_closed]). [alias_ctx_sorted] and
    [alias_ctx_closed] prove both of [alias_ctx], the context the rest
    of a contract is elaborated in, so the two theorems hold there with
    no premise left.

    The rounds keep the invariant [env_good]: every alias with a value
    among the results so far is sorted and closed. An alias is
    elaborated in the context of those results, so its value is sorted
    by [elab_ty_sorted], and closed because [elab_alias] rejects a type
    with a variable. The aliases on a cycle start with an error, which
    the invariant does not constrain. *)

Definition env_good (env : list (string * elab ty)) : Prop :=
  forall x u, In (x, Ok u) env -> sorted_tuples u = true /\ has_var u = false.

(** A context built from good results has sorted, closed aliases. *)
Lemma env_good_lookup (env : list (string * elab ty)) (x : string) (u : ty) :
  env_good env -> env_lookup env x = Some (Ok u) ->
  sorted_tuples u = true /\ has_var u = false.
Proof.
  unfold env_lookup. intros Hg H.
  destruct (find _ env) as [[y r] |] eqn:E; [| discriminate].
  injection H as ->. apply find_some in E as [Hin _]. exact (Hg y u Hin).
Qed.

Lemma env_good_sorted (ctx : elab_ctx) (env : list (string * elab ty)) :
  env_good env -> aliases_sorted (with_aliases ctx (env_lookup env)).
Proof. intros Hg x u H. exact (proj1 (env_good_lookup env x u Hg H)). Qed.

Lemma env_good_closed (ctx : elab_ctx) (env : list (string * elab ty)) :
  env_good env -> aliases_closed (with_aliases ctx (env_lookup env)).
Proof. intros Hg x u H. exact (proj2 (env_good_lookup env x u Hg H)). Qed.

(** An alias elaborated from good results is sorted and closed. *)
Lemma elab_alias_good (ctx : elab_ctx) (env : list (string * elab ty))
    (p : string * src_ty) (u : ty) :
  env_good env -> elab_alias ctx env p = Ok u ->
  sorted_tuples u = true /\ has_var u = false.
Proof.
  unfold elab_alias. intros Hg H.
  destruct (elab_ty _ (snd p)) as [u' |] eqn:E; [| discriminate].
  destruct (has_var u') eqn:Hv; [discriminate |]. injection H as <-.
  split; [| exact Hv].
  exact (elab_ty_sorted _ (env_good_sorted ctx env Hg) (snd p) u' E).
Qed.

Lemma alias_round_good (ctx : elab_ctx) (names : list string)
    (todo : list (string * src_ty)) :
  forall env, env_good env -> env_good (fst (alias_round ctx names env todo)).
Proof.
  induction todo as [| p rest IH]; intros env Hg; cbn [alias_round fst snd]; [exact Hg |].
  destruct (ready names env (snd p)); cbn [fst snd]; [| exact (IH env Hg)].
  apply IH. intros x u [Hx | Hx].
  - injection Hx as _ Hu. exact (elab_alias_good ctx env p u Hg Hu).
  - exact (Hg x u Hx).
Qed.

Lemma alias_rounds_good (ctx : elab_ctx) (names : list string) (fuel : nat) :
  forall env todo, env_good env -> env_good (alias_rounds ctx names fuel env todo).
Proof.
  induction fuel as [| fuel IH]; intros env todo Hg; cbn [alias_rounds]; [exact Hg |].
  apply IH, alias_round_good, Hg.
Qed.

Lemma alias_env_good (ctx : elab_ctx) (forms : list top_level_form) :
  env_good (alias_env ctx forms).
Proof.
  unfold alias_env. apply alias_rounds_good.
  (* The aliases on a cycle start with an error, not a value. *)
  intros x u Hin. apply in_map_iff in Hin as [p [Hp _]]. discriminate.
Qed.

Theorem alias_ctx_sorted (ctx : elab_ctx) (forms : list top_level_form) :
  aliases_sorted (alias_ctx ctx forms).
Proof. apply env_good_sorted, alias_env_good. Qed.

Theorem alias_ctx_closed (ctx : elab_ctx) (forms : list top_level_form) :
  aliases_closed (alias_ctx ctx forms).
Proof. apply env_good_closed, alias_env_good. Qed.

(** So the two theorems on types hold in the context of a contract with
    no premise on its aliases. *)
Corollary elab_ty_sorted_in (ctx : elab_ctx) (forms : list top_level_form)
    (t : src_ty) (u : ty) :
  elab_ty (alias_ctx ctx forms) t = Ok u -> sorted_tuples u = true.
Proof. apply elab_ty_sorted, alias_ctx_sorted. Qed.

Corollary elab_ty_has_var_in (ctx : elab_ctx) (forms : list top_level_form)
    (t : src_ty) (u : ty) :
  elab_ty (alias_ctx ctx forms) t = Ok u ->
  has_var u = src_has_var (alias_ctx ctx forms) t.
Proof. apply elab_ty_has_var, alias_ctx_closed. Qed.

(** ** Traits

    A [define-trait] lists function signatures, each with a name, a
    kind, parameter types and a result type (2.4.1). Elaborating it
    elaborates every type of every signature, and checks:
    - that the types have no type or size variable: a trait is
      monomorphic (2.3.5, C6). This is checked on the elaborated types,
      which have a variable exactly where the source names one
      ([elab_ty_has_var]);
    - that each result is a [response] type: "a set of function names
      with interface-typed signatures whose result types are [response]
      types" (2.4.1). An interface type is one with no variable and no
      contract-literal type (2.3.4); no source type elaborates to the
      latter, so the first check covers it;
    - that the trait names each function once, as "a set of function
      names" implies.
    The checks on a signature read its elaborated types, so they run
    when those elaborate; every error found is reported.

    [trait_defs_with] then gives the trait definitions the checker
    knows ([trait_defs], [Syntax.Types]): the traits of this contract,
    elaborated here, and those of other contracts, which the host
    provides from their [abi.types] ([Host.Abi]). *)

(** Elaborate every member of a list, gathering the errors of all. *)
Definition elab_list {A B} (f : A -> elab B) : list A -> elab (list B) :=
  fix go (l : list A) : elab (list B) :=
    match l with
    | [] => Ok []
    | a :: rest => elab_map2 cons (f a) (go rest)
    end.

Definition is_response (t : ty) : bool :=
  match t with TResponse _ _ => true | _ => false end.

(** The errors of an elaborated signature. *)
Definition check_trait_sig (s : fn_sig) : list elab_error :=
  (if existsb has_var (fs_result s :: fs_params s) then [ETraitVariable (fs_name s)] else [])
  ++ (if is_response (fs_result s) then [] else [ETraitResult (fs_name s)]).

Definition elab_trait_sig (ctx : elab_ctx) (s : trait_signature) : elab fn_sig :=
  match elab_map2 (fun ps r => {| fs_name := ts_name s; fs_kind := ts_kind s;
                                  fs_params := ps; fs_result := r |})
          (elab_list (elab_ty ctx) (ts_params s)) (elab_ty ctx (ts_result s)) with
  | Ok sg => with_errors (check_trait_sig sg) (Ok sg)
  | Err e es => Err e es
  end.

(** A trait's signatures, with its function names distinct. *)
Definition elab_trait_def (ctx : elab_ctx) (sigs : list trait_signature)
    : elab (list fn_sig) :=
  with_errors (map EDuplicateTraitFunction (duplicates (map ts_name sigs)))
    (elab_list (elab_trait_sig ctx) sigs).

(** The [define-trait] forms of a contract, by name. *)
Definition local_traits (forms : list top_level_form)
    : list (string * list trait_signature) :=
  flat_map (fun f => match f with
                     | TopDef (DTrait x sigs) => [(x, sigs)]
                     | _ => []
                     end) forms.

Definition elab_local_traits (ctx : elab_ctx) (forms : list top_level_form)
    : elab (list (string * list fn_sig)) :=
  elab_list (fun p => elab_map (fun sigs => (fst p, sigs)) (elab_trait_def ctx (snd p)))
    (local_traits forms).

(** The trait definitions: a trait of the contract [here] is looked up
    among its elaborated traits, any other is the host's. Trait names
    are distinct within a contract (C1), so the first match is the
    only one. *)
Definition trait_defs_with (here : contract_id)
    (local : list (string * list fn_sig)) (external : trait_defs) : trait_defs :=
  fun x =>
    if contract_id_eq_dec (ti_contract x) here
    then option_map snd (find (fun p => String.eqb (fst p) (ti_name x)) local)
    else external x.

(** A contract that defines [narrow], requiring [read] on [(buff 4)],
    and [bad], whose [get] is generic, whose [put] returns [bool], and
    which names [get] twice. [narrow] elaborates and is found in the
    trait definitions; [bad] has all four errors. *)
Section TraitExamples.
Local Open Scope string_scope.

#[local] Definition ex_trait_ctx : elab_ctx := {|
  ec_contract := example_contract;
  ec_aliases := fun _ => None;
  ec_traits := fun x => String.eqb x "narrow" || String.eqb x "bad";
  ec_external := fun _ => None;
  ec_values := fun _ => false;
  ec_static_sizes := fun _ => None;
|}.

#[local] Definition ex_read : trait_signature :=
  {| ts_name := "read"; ts_kind := IfPublic; ts_params := [SrcBuff (SizeLit 4)];
     ts_result := SrcResponse SrcBool SrcUInt |}.

#[local] Definition ex_bad : list trait_signature :=
  [ {| ts_name := "get"; ts_kind := IfReadOnly; ts_params := [SrcName "T"];
       ts_result := SrcResponse (SrcName "T") SrcUInt |};
    {| ts_name := "put"; ts_kind := IfPublic; ts_params := [SrcUInt];
       ts_result := SrcBool |};
    {| ts_name := "get"; ts_kind := IfPublic; ts_params := [];
       ts_result := SrcResponse SrcBool SrcUInt |} ].

Example trait_examples :
  elab_trait_def ex_trait_ctx [ex_read]
  = Ok [{| fs_name := "read"; fs_kind := IfPublic; fs_params := [TBuff (SLit 4)];
           fs_result := TResponse TBool TUInt |}]
  /\ elab_trait_def ex_trait_ctx ex_bad
     = Err (ETraitVariable "get") [ETraitResult "put"; EDuplicateTraitFunction "get"]
  /\ match elab_local_traits ex_trait_ctx [TopDef (DTrait "narrow" [ex_read])] with
     | Ok local =>
         trait_defs_with example_contract local (fun _ => None)
           {| ti_contract := example_contract; ti_name := "narrow" |}
         = Some [{| fs_name := "read"; fs_kind := IfPublic;
                    fs_params := [TBuff (SLit 4)];
                    fs_result := TResponse TBool TUInt |}]
     | Err _ _ => False
     end.
Proof. repeat split; vm_compute; reflexivity. Qed.

End TraitExamples.

(** ** Elaborated traits are well formed

    A trait definition is well formed ([sigs_wf]) when it names each
    function once and its parameter types have no variable. The meet
    soundness proof assumes it of every trait the checker knows
    ([defs_wf] in [Typing.Subtyping]). [trait_defs_wf] proves it of the
    traits this contract defines, once they elaborate, and carries it
    over from the host for the others: a contract's [abi.types] declares
    traits that were checked when that contract was deployed. *)

Definition sigs_wf (sx : list fn_sig) : Prop :=
  NoDup (map fs_name sx)
  /\ Forall (fun f => Forall (fun p => has_var p = false) (fs_params f)) sx.

(** *** Successful lists *)

Lemma elab_list_ok {A B} (f : A -> elab B) (l : list A) :
  forall bs, elab_list f l = Ok bs -> Forall2 (fun a b => f a = Ok b) l bs.
Proof.
  induction l as [| a l IH]; intros bs H; cbn [elab_list] in H.
  - injection H as <-. constructor.
  - apply elab_map2_ok in H as (b & rest & Hb & Hrest & ->).
    constructor; [exact Hb | now apply IH].
Qed.

(** Related lists that agree pointwise on two maps have equal images. *)
Lemma Forall2_map_eq {A B C} (R : A -> B -> Prop) (g : A -> C) (h : B -> C)
    (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> (forall a b, R a b -> g a = h b) -> map g l1 = map h l2.
Proof.
  induction 1 as [| a b l1 l2 Hab _ IH]; intros H; [reflexivity |].
  cbn [map]. now rewrite (H a b Hab), IH.
Qed.

(** No member of a list has a property, when [existsb] finds none. *)
Lemma existsb_false {A} (p : A -> bool) (l : list A) :
  existsb p l = false -> Forall (fun x => p x = false) l.
Proof.
  intros H. apply Forall_forall. intros x Hx. apply not_true_iff_false. intros Hpx.
  assert (existsb p l = true) by (apply existsb_exists; eauto). congruence.
Qed.

(** *** One signature, one trait *)

(** An elaborated signature keeps its name, and its parameter types have
    no variable: the check that rejects a variable found none. *)
Lemma elab_trait_sig_ok (ctx : elab_ctx) (s : trait_signature) (sg : fn_sig) :
  elab_trait_sig ctx s = Ok sg ->
  fs_name sg = ts_name s /\ Forall (fun p => has_var p = false) (fs_params sg).
Proof.
  unfold elab_trait_sig. intros H.
  destruct (elab_map2 _ _ _) as [sg' |] eqn:E; [| discriminate].
  apply with_errors_ok in H as [Hc Hsg]. injection Hsg as <-.
  apply elab_map2_ok in E as (ps & r & _ & _ & ->). cbn [fs_name fs_params].
  split; [reflexivity |].
  unfold check_trait_sig in Hc. cbn [fs_result fs_params fs_name] in Hc.
  apply app_eq_nil in Hc as [Hv _].
  destruct (existsb has_var (r :: ps)) eqn:Ev; [discriminate |].
  apply existsb_false in Ev. now inversion Ev.
Qed.

Lemma elab_trait_def_ok (ctx : elab_ctx) (sigs : list trait_signature)
    (sx : list fn_sig) :
  elab_trait_def ctx sigs = Ok sx -> sigs_wf sx.
Proof.
  unfold elab_trait_def. intros H.
  apply with_errors_ok in H as [Hd H].
  apply elab_list_ok in H.
  split.
  - (* The names are the source's, which have no repetition. *)
    rewrite <- (Forall2_map_eq _ ts_name fs_name _ _ H).
    + apply duplicates_nil. now apply map_eq_nil in Hd.
    + intros s sg Hs. symmetry. exact (proj1 (elab_trait_sig_ok ctx s sg Hs)).
  - apply Forall_forall. intros sg Hsg.
    destruct (Forall2_in_right _ _ _ H sg Hsg) as [s [_ Hs]].
    exact (proj2 (elab_trait_sig_ok ctx s sg Hs)).
Qed.

(** *** Every trait the checker knows

    [trait_defs_wf]: when the traits of this contract elaborate, every
    trait in [trait_defs_with here local external] is well formed,
    provided the host's are.

    The two kinds of traits get the property differently:
    - a trait of this contract is looked up in [local], the list
      [elab_local_traits] built. It came from a [define-trait] of the
      contract that elaborated, so [elab_trait_def_ok] applies: its
      function names are its source names, which [duplicates] found
      without repetition, and its parameter types are closed, since
      [check_trait_sig] found no variable;
    - a trait of another contract is the host's, read from that
      contract's [abi.types]. Elaboration does not see its source, so
      its well-formedness is a premise: it was checked when that
      contract was deployed, and [Host.Abi] will prove it once it
      builds the traits it provides from checked contracts.

    The property is the body of [defs_wf], the hypothesis on trait
    definitions of the meet soundness proof ([Typing.Subtyping]). So
    this theorem discharges that hypothesis for the contract's own
    traits; what remains assumed is the same property of the traits of
    other contracts, here the premise on [external]. *)

Theorem trait_defs_wf (ctx : elab_ctx) (forms : list top_level_form)
    (here : contract_id) (local : list (string * list fn_sig))
    (external : trait_defs) :
  elab_local_traits ctx forms = Ok local ->
  (forall x sx, external x = Some sx -> sigs_wf sx) ->
  forall x sx, trait_defs_with here local external x = Some sx -> sigs_wf sx.
Proof.
  intros Hloc Hext x sx. unfold trait_defs_with.
  destruct (contract_id_eq_dec (ti_contract x) here) as [_ | _]; [| apply Hext].
  (* A local trait: found in the elaborated list, so elaborated. *)
  destruct (find _ local) as [p |] eqn:E; [| discriminate].
  intros H. injection H as <-.
  apply find_some in E as [Hp _].
  unfold elab_local_traits in Hloc. apply elab_list_ok in Hloc.
  destruct (Forall2_in_right _ _ _ Hloc p Hp) as [q [_ Hq]].
  apply elab_map_ok in Hq as [sigs [Hsigs ->]]. cbn [snd].
  exact (elab_trait_def_ok ctx (snd q) sigs Hsigs).
Qed.
