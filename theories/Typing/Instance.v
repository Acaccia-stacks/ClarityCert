(** * The instances of a contract function

    A call of a contract function resolves to an instance: the
    definition under the substitution [σ] of its least instantiation
    and, for a rest-parameter definition, the number of its rest
    arguments (2.6.2, 2.6.5). Instance bodies are type-checked with the
    concrete substitution applied, and the result type is inferred from
    the body (2.6.4). This module builds the context an instance body
    is typed in. *)

From ClarityCert Require Import
  Common.Base
  Common.Limits
  Syntax.Types
  Syntax.Principals
  Primitives.Signatures
  Typing.Instantiation
  Typing.Typing.

(** ** The context of an instance

    An instance body is typed in the contract's context with the
    instance's parameters bound (2.6.2):
    - every type a parameter has is under [σ] ([subst_ty]). [σ] is the
      identity on a variable it does not assign; the instance a call
      resolves to assigns every variable of the parameters, so none is
      left;
    - a value parameter is a value of its type, subject to the value
      size limit, as every name (2.3.1);
    - a reference parameter denotes the definition its argument names,
      of the declared types of its kind under [σ] (2.3.7): a data
      variable, a map or a non-fungible token has exactly those types,
      and an event's argument is emitted at the type of the kind, which
      every value emitted through it fits. A function parameter is
      called at the instance its argument names, whose parameter types
      are supertypes of [Q[σ]] and whose result type is a subtype of
      [R[σ]] (2.6.2): in the body it is a function of the one signature
      [Q[σ] -> R[σ]], stated, with no variable ([fn_param_sig]). Its
      types may have the contract-literal type, which a type variable
      takes from its argument;
    - the rest parameter is a [(list N T[σ])], [N] the number of rest
      arguments (2.6.5), and subject to the value size limit;
    - each size variable stands for its size under [σ] in the body's
      size terms ([tc_sizes]);
    - a parameter that is a name already in scope, or a primitive's, is
      [rebound-name] (2.5.2), and is not bound.
    A definition's types are elaborated ([Typing.Elaborate]), so its
    parameters are given here with elaborated types. *)

(** A size under [σ]: a size variable [σ] assigns is its size. *)
Definition subst_size (sb : subst) (n : size) : size :=
  match n with
  | SVar x => match sb_sizes sb x with Some k => SLit k | None => n end
  | SLit _ => n
  end.

(** A type under [σ], constructor by constructor: a type variable [σ]
    assigns is its type, and every size is under [σ]. *)
Fixpoint subst_ty (sb : subst) (t : ty) : ty :=
  match t with
  | TBuff n => TBuff (subst_size sb n)
  | TAscii n => TAscii (subst_size sb n)
  | TUtf8 n => TUtf8 (subst_size sb n)
  | TList n u => TList (subst_size sb n) (subst_ty sb u)
  | TOptional u => TOptional (subst_ty sb u)
  | TResponse u e => TResponse (subst_ty sb u) (subst_ty sb e)
  | TTuple fields =>
      TTuple
        ((fix go (fs : list (string * ty)) : list (string * ty) :=
            match fs with
            | [] => []
            | (x, u) :: rest => (x, subst_ty sb u) :: go rest
            end) fields)
  | TVar x => match sb_types sb x with Some u => u | None => t end
  | _ => t
  end.

(** The signature of a function parameter of the kind
    [(function (Q ...) R)] in an instance where [Q[σ] ...] are [qs] and
    [R[σ]] is [r]: value parameters of those types, and the stated
    result [r]. *)
Definition fn_param_sig (qs : list ty) (r : ty) : signature :=
  {| sg_params := map (fun q => PValue (sig_of_ty q)) qs; sg_rest := None;
     sg_result := RStated (sig_of_ty r); sg_conds := [] |}.

(** What a parameter of the kind [p] denotes in an instance, kind by
    kind. *)
Definition param_entry (sb : subst) (p : param_kind ty) : entry :=
  match p with
  | PTy t => EValue (subst_ty sb t)
  | PRef (RVar t) => EDataVar (subst_ty sb t)
  | PRef (RMap k v) => EMap (subst_ty sb k) (subst_ty sb v)
  | PRef RFungibleToken => EFungibleToken
  | PRef (RNonFungibleToken t) => ENonFungibleToken (subst_ty sb t)
  | PRef (REvent t) => EEvent (subst_ty sb t)
  | PRef (RFunction qs r) => EFunction [fn_param_sig (map (subst_ty sb) qs) (subst_ty sb r)]
  end.

Section InstanceCtx.
  Variable serialized_size : ty -> N.

  (** The value size limit and the type depth limit on a value
      parameter's type in an instance; a reference has no value. *)
  Definition param_limit_errors (sb : subst) (p : param_kind ty) : list type_error :=
    match p with
    | PTy t => limit_errors serialized_size PosValue (subst_ty sb t)
    | PRef _ => []
    end.

  (** [ctx] with the parameters [ps] bound in order, and the errors of
      their limits and their names. *)
  Fixpoint bind_params (sb : subst) (ctx : tctx) (ps : list (string * param_kind ty))
      : tctx * list type_error :=
    match ps with
    | [] => (ctx, [])
    | (x, p) :: rest =>
        let lim := param_limit_errors sb p in
        match bind_name ctx x (param_entry sb p) with
        | inl ctx' => let (c, es) := bind_params sb ctx' rest in (c, lim ++ es)
        | inr e => let (c, es) := bind_params sb ctx rest in (c, lim ++ e :: es)
        end
    end.

  (** [ctx] with each size variable [σ] assigns standing for its size. *)
  Definition with_sizes (sb : subst) (ctx : tctx) : tctx :=
    {| tc_contract := tc_contract ctx; tc_names := tc_names ctx;
       tc_sizes := fun y => match sb_sizes sb y with
                            | Some k => Some k
                            | None => tc_sizes ctx y
                            end |}.

  (** The parameters of an instance with [n] rest arguments: the fixed
      parameters [params], then the rest parameter [rest] as a value of
      a list of [n] of its type. An instance of a rest-parameter
      definition has a number of rest arguments ([rest_count]); without
      one, there is no list to bind. *)
  Definition instance_params (params : list (string * param_kind ty))
      (rest : option (string * ty)) (n : option N) : list (string * param_kind ty) :=
    params ++ match rest, n with
              | Some (x, t), Some k => [(x, PTy (TList (SLit k) t))]
              | _, _ => []
              end.

  (** The context an instance body is typed in, in the contract's
      context [ctx], and the errors of its parameters. *)
  Definition instance_ctx (ctx : tctx) (params : list (string * param_kind ty))
      (rest : option (string * ty)) (sb : subst) (n : option N) : tctx * list type_error :=
    bind_params sb (with_sizes sb ctx) (instance_params params rest n).
End InstanceCtx.

Section InstanceCtxExamples.
Local Open Scope string_scope.

(** A substitution of [T] by [t] and [N] by [n]. *)
#[local] Definition sub_tn (t : ty) (n : N) : subst :=
  {| sb_types := fun x => if String.eqb x "T" then Some t else None;
     sb_sizes := fun x => if String.eqb x "N" then Some n else None;
     sb_kinds := fun _ => None |}.

(** A contract context with no name and no size. *)
#[local] Definition ctx0 : tctx :=
  {| tc_contract := example_contract; tc_names := fun _ => None; tc_sizes := fun _ => None |}.

(** Every size [1]. *)
#[local] Definition sz1 : ty -> N := fun _ => 1%N.

(** The entry of [x] and the size [y] stands for in the context of an
    instance, with the errors of its parameters. *)
#[local] Definition look (r : tctx * list type_error) (x y : string)
    : option entry * option N * list type_error :=
  (tc_names (fst r) x, tc_sizes (fst r) y, snd r).

(** [(define-private (app (f (function ((buff N)) bool)) (x (buff N))) (f x))]
    at [N = 2]: [x] is a [(buff 2)], [f] a function of [(buff 2)] to
    [bool], and [N] stands for [2]. *)
Example instance_ctx_app :
  let r := instance_ctx sz1 ctx0
             [("f", PRef (RFunction [TBuff (SVar "N")] TBool)); ("x", PTy (TBuff (SVar "N")))]
             None (sub_tn TNever 2) None in
  look r "x" "N" = (Some (EValue (TBuff (SLit 2))), Some 2%N, [])
  /\ tc_names (fst r) "f"
     = Some (EFunction [{| sg_params := [PValue (SgBuff (SzLit 2))]; sg_rest := None;
                           sg_result := RStated SgBool; sg_conds := [] |}]).
Proof. split; reflexivity. Qed.

(** [(define-private (max (left T) (right T...)) ...)] at [T = uint],
    called as [(max a b c d)]: [right] is a [(list 3 uint)]. *)
Example instance_ctx_rest :
  look (instance_ctx sz1 ctx0 [("left", PTy (TVar "T"))] (Some ("right", TVar "T"))
          (sub_tn TUInt 0) (Some 3%N)) "right" "M"
  = (Some (EValue (TList (SLit 3) TUInt)), None, []).
Proof. reflexivity. Qed.

(** [(define-private (on (c T) (f (function (T) bool))) (f c))] called
    as [(on .counter g)]: [T] is the contract-literal type of [.counter],
    and [f] a function of it. *)
Example instance_ctx_contract :
  tc_names (fst (instance_ctx sz1 ctx0
                   [("c", PTy (TVar "T")); ("f", PRef (RFunction [TVar "T"] TBool))]
                   None (sub_tn (TContract example_contract) 0) None)) "f"
  = Some (EFunction [{| sg_params := [PValue (SgContract example_contract)]; sg_rest := None;
                        sg_result := RStated SgBool; sg_conds := [] |}]).
Proof. reflexivity. Qed.

(** [(define-private (f (len uint) (m (map T uint)) (m bool)) ...)]:
    [len] names a primitive, and the second [m] is in scope; both are
    [rebound-name], and the map reference is bound. *)
Example instance_ctx_rebound :
  look (instance_ctx sz1 ctx0
          [("len", PTy TUInt); ("m", PRef (RMap (TVar "T") TUInt)); ("m", PTy TBool)]
          None (sub_tn TInt 0) None) "m" "N"
  = (Some (EMap TInt TUInt), Some 0%N, [TReboundName "len"; TReboundName "m"]).
Proof. vm_compute. reflexivity. Qed.

(** With a size of [int] one above the value size limit,
    [(define-private (f (x T)) ...)] at [T = int] is [value-too-large];
    a reference has no value, and no limit. *)
Example instance_ctx_limits :
  snd (instance_ctx (fun t => match t with TInt => N.succ max_value_size | _ => 1%N end) ctx0
         [("x", PTy (TVar "T")); ("v", PRef (RVar (TVar "T")))] None (sub_tn TInt 0) None)
  = [TValueTooLarge].
Proof. vm_compute. reflexivity. Qed.

End InstanceCtxExamples.
