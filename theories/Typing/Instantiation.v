(** * Instantiation and overload resolution

    Instantiations as substitutions over type, size and reference
    variables; reference arguments matched by kind, with identical types
    except for [(event T)], whose declared type may be a supertype
    (2.3.7); least instantiation, read through the join; the capped
    fold-accumulator fixpoint, with the referenced definition fixed for
    the whole fixpoint; and overload resolution for calls and for
    function references (spec 2.6.2). Instances are what typing and
    compilation operate on; the definition graph is over names and is
    checked before any instance exists (2.4.3).

    The candidates of a call are written in the signature language of
    [Primitives.Signatures]: the primitives' signatures, and the
    generic definitions of the contract, whose parameter types are
    written there too. One instantiation serves both, as 2.6.2 treats
    them alike. *)

From ClarityCert Require Import
  Common.Base
  Common.Limits
  Syntax.Principals
  Syntax.Types
  Syntax.Ast
  Typing.Subtyping
  Primitives.Signatures.

(** ** Substitutions

    A substitution [σ] assigns a type to each type variable, a size to
    each size variable (2.1, 2.6.2), and, for a primitive, a sequence
    kind to each kind variable (3.3). [apply_ty σ t] is [t[σ]]: [t] with
    each variable replaced, and its size arithmetic evaluated, so that
    every size of the result is a numeral. A variable [σ] does not
    assign gives no result ([None]); an instantiation assigns every
    variable of its candidate (a later section).

    Two sizes depend on more than [σ]:
    - [SzRestSum] is the exact sum of the bounds of the rest arguments
      of the call (2.6.5, 3.3), which the caller computes from the
      argument types and passes as [rest_sum];
    - [SzSerialized t] is the largest encoding of a value of [t[σ]],
      [serialized-size], which the value layer defines (section 4.1).
      Until it is formalized, it is a parameter of application,
      [serialized_size]. Nothing is assumed of it: only the result
      bound of [to-consensus-buff] reads it. *)

Record subst := {
  sb_types : string -> option ty;
  sb_sizes : string -> option N;
  sb_kinds : string -> option seq_kind;
}.

Section Apply.
  Variable serialized_size : ty -> N.
  Variable sb : subst.
  Variable rest_sum : option N.

  Fixpoint apply_ty (t : sig_ty) : option ty :=
    match t with
    | SgInt => Some TInt
    | SgUInt => Some TUInt
    | SgBool => Some TBool
    | SgPrincipal => Some TPrincipal
    | SgNever => Some TNever
    | SgBuff n => option_map (fun k => TBuff (SLit k)) (eval_size n)
    | SgAscii n => option_map (fun k => TAscii (SLit k)) (eval_size n)
    | SgUtf8 n => option_map (fun k => TUtf8 (SLit k)) (eval_size n)
    | SgList n u =>
        match eval_size n, apply_ty u with
        | Some k, Some v => Some (TList (SLit k) v)
        | _, _ => None
        end
    | SgOptional u => option_map TOptional (apply_ty u)
    | SgResponse u e =>
        match apply_ty u, apply_ty e with
        | Some v, Some f => Some (TResponse v f)
        | _, _ => None
        end
    | SgTuple fields =>
        option_map TTuple
          ((fix go (fs : list (string * sig_ty)) : option (list (string * ty)) :=
              match fs with
              | [] => Some []
              | (x, u) :: rest =>
                  match apply_ty u, go rest with
                  | Some v, Some vs => Some ((x, v) :: vs)
                  | _, _ => None
                  end
              end) fields)
    | SgVar x => sb_types sb x
    | SgSeq s n =>
        match sb_kinds sb s, eval_size n with
        | Some k, Some m => Some (seq_ty k (SLit m))
        | _, _ => None
        end
    | SgElem s => option_map elem_ty (sb_kinds sb s)
    | SgTrait x => Some (TTrait x)
    end

  with eval_size (n : sig_size) : option N :=
    match n with
    | SzLit k => Some k
    | SzVar x => sb_sizes sb x
    | SzAdd a b =>
        match eval_size a, eval_size b with
        | Some p, Some q => Some (p + q)%N
        | _, _ => None
        end
    | SzMul a b =>
        match eval_size a, eval_size b with
        | Some p, Some q => Some (p * q)%N
        | _, _ => None
        end
    | SzSerialized t => option_map serialized_size (apply_ty t)
    | SzRestSum => rest_sum
    end.

  (** A reference kind, with its types substituted. *)
  Definition apply_ref (r : ref_kind sig_ty) : option (ref_kind ty) :=
    match r with
    | RVar t => option_map RVar (apply_ty t)
    | RMap k v =>
        match apply_ty k, apply_ty v with
        | Some k', Some v' => Some (RMap k' v')
        | _, _ => None
        end
    | RFungibleToken => Some RFungibleToken
    | RNonFungibleToken t => option_map RNonFungibleToken (apply_ty t)
    | REvent t => option_map REvent (apply_ty t)
    | RFunction ps r =>
        match
          fold_right (fun p acc =>
                        match apply_ty p, acc with
                        | Some p', Some acc' => Some (p' :: acc')
                        | _, _ => None
                        end) (Some []) ps,
          apply_ty r
        with
        | Some ps', Some r' => Some (RFunction ps' r')
        | _, _ => None
        end
    end.
End Apply.

(** Signatures of chapter 3, instantiated. A stand-in [serialized_size]
    is used where it is read, since it is a parameter here. *)
Section ApplyExamples.
Local Open Scope string_scope.

#[local] Definition only_size (sz : list (string * N)) : string -> option N :=
  fun x => option_map snd (find (fun p => String.eqb (fst p) x) sz).

#[local] Definition no_size : ty -> N := fun _ => 0%N.

(** The call [(concat 0x0102 0x0304 0x050607)]: [S := buff], [N := 2],
    and [M := 3], the larger bound of the rest arguments. *)
#[local] Definition concat_sigma : subst := {|
  sb_types := fun _ => None;
  sb_sizes := only_size [("N", 2%N); ("M", 3%N)];
  sb_kinds := fun s => if String.eqb s "S" then Some KBuff else None;
|}.

(** The call [(map f xs)] with [xs : (list 4 int)] and
    [f : (function (int) bool)]: [S := (list _ int)], [N := 4],
    [U := bool]. *)
#[local] Definition map_sigma : subst := {|
  sb_types := fun x => if String.eqb x "U" then Some TBool else None;
  sb_sizes := only_size [("N", 4%N)];
  sb_kinds := fun s => if String.eqb s "S" then Some (KList TInt) else None;
|}.

(** [(concat 0x0102 0x0304 0x050607)], the result:
    [S[N + M1 + ... + Mk]] becomes [(buff 7)], with [2 + (2 + 3)], the
    rest arguments' bounds summed exactly. *)
Example apply_concat_result :
  map (fun s => apply_ty no_size concat_sigma (Some 5%N) (sg_result s))
      (seq_sigs SqConcat)
  = [Some (TBuff (SLit 7))].
Proof. vm_compute. reflexivity. Qed.

(** [(concat 0x0102 0x0304 0x050607)], the rest parameter:
    [S[M]...] becomes [(buff 3)...], which admits both rest arguments. *)
Example apply_concat_rest :
  map (fun s => option_map (apply_ty no_size concat_sigma None) (sg_rest s))
      (seq_sigs SqConcat)
  = [Some (Some (TBuff (SLit 3)))].
Proof. vm_compute. reflexivity. Qed.

(** [(map f xs)], the result: [(list N U)] becomes [(list 4 bool)]. *)
Example apply_map_result :
  map (fun s => apply_ty no_size map_sigma None (sg_result s)) (seq_sigs SqMap)
  = [Some (TList (SLit 4) TBool)].
Proof. vm_compute. reflexivity. Qed.

(** [(map f xs)], the function parameter: [(function (elem(S)) U)]
    becomes [(function (int) bool)], the element type of
    [(list 4 int)] being [int]. *)
Example apply_map_function :
  apply_ref no_size map_sigma None (RFunction [SgElem "S"] (SgVar "U"))
  = Some (RFunction [TInt] TBool).
Proof. vm_compute. reflexivity. Qed.

(** [T] has no type in [map_sigma]: [T] becomes nothing. *)
Example apply_unassigned :
  apply_ty no_size map_sigma None (SgVar "T") = None.
Proof. reflexivity. Qed.

End ApplyExamples.
