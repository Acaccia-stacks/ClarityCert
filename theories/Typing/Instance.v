(** * The instances of a contract function

    A call of a contract function resolves to an instance: the
    definition under the substitution [σ] of its least instantiation
    and, for a rest-parameter definition, the number of its rest
    arguments (2.6.2, 2.6.5). Instance bodies are type-checked with the
    concrete substitution applied, and the result type is inferred from
    the body (2.6.4). This module builds the context an instance body
    is typed in, and types the body. *)

From ClarityCert Require Import
  Common.Base
  Common.Limits
  Syntax.Types
  Syntax.Ast
  Syntax.Principals
  Typing.Elaborate
  Primitives.Signatures
  Typing.Instantiation
  Typing.Typing
  Typing.Reports.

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

(** ** Typing an instance

    An instance's outcome is its body's, typed in the instance's context
    ([instance_ctx]) as a function body, [return] allowed (2.5.11), its
    expressions as [begin]'s are ([body_outcome]); its result type is
    inferred from the body's type and the [return]s' operand types
    ([result_type]). A type written in the body is under [σ], as every
    type of the instance (2.6.2). The errors of the instance are those
    of its parameters, of its body and of its result type; an instance
    with an error has no type, and its errors are reported at the call
    that created it (2.6.2). *)

(** What an outcome gives a call: its type when it has no error, its
    errors otherwise, and no outcome ([None]) when it has neither. *)
Definition typed_of (o : outcome) : option typed :=
  match o_errors o, o_type o with
  | e :: es, _ => Some (Untyped e es)
  | [], Some t => Some (Typed t)
  | [], None => None
  end.

Section InstanceTyping.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  (** The outcomes of the instances the body calls. *)
  Variable def_result : signature -> subst -> option N -> option typed.
  Variable decls : fn_decls.
  (** The contract's elaboration of a type written in source. *)
  Variable elab_src : src_ty -> elab ty.

  (** The outcome of typing an expression of an instance's body in the
      context [c], under [σ]. *)
  Definition instance_expr (sb : subst) (c : tctx) : expr -> outcome :=
    type_expr defs conforms serialized_size def_result decls
      (fun t => elab_map (subst_ty sb) (elab_src t)) c true PosIntermediate.

  (** The outcome of the instance under [σ], with [n] rest arguments,
      of a function, public or not, of the parameters [params] and
      [rest] and the body [b], in the contract's context [ctx]: the
      errors of its parameters, then its body's outcome with the
      inferred result type. *)
  Definition instance_outcome (public : bool) (ctx : tctx)
      (params : list (string * param_kind ty)) (rest : option (string * ty))
      (b : body expr) (sb : subst) (n : option N) : outcome :=
    let (c, pes) := instance_ctx serialized_size ctx params rest sb n in
    let o := match b with
             | Body e es => body_outcome (instance_expr sb c e) (map (instance_expr sb c) es)
             end in
    after [errors_only pes]
      (with_result [o]
         (rule1 o (fun t => Some (result_type defs conforms serialized_size public t
                                     (o_returns o))))).

  (** What the instance gives a call. *)
  Definition instance_typed (public : bool) (ctx : tctx)
      (params : list (string * param_kind ty)) (rest : option (string * ty))
      (b : body expr) (sb : subst) (n : option N) : option typed :=
    typed_of (instance_outcome public ctx params rest b sb n).
End InstanceTyping.

Section InstanceTypingExamples.
Local Open Scope string_scope.

(** No trait, and no contract conforming to one. *)
#[local] Definition no_traits : trait_defs := fun _ => None.
#[local] Definition no_conform : contract_id -> trait_id -> bool := fun _ _ => false.

(** An elaboration context with no alias, trait, value or constant. *)
#[local] Definition elab_e : elab_ctx :=
  {| ec_contract := example_contract; ec_aliases := fun _ => None; ec_traits := fun _ => false;
     ec_external := fun _ => None; ec_values := fun _ => false;
     ec_static_sizes := fun _ => None |}.

(** A contract context with no name and no size. *)
#[local] Definition ctx_e : tctx :=
  {| tc_contract := example_contract; tc_names := fun _ => None; tc_sizes := fun _ => None |}.

(** The outcome of an instance at [T = uint], [N = 0], with no trait,
    no conformance, every size [1], and no call of a contract
    function. *)
#[local] Definition inst (public : bool) (params : list (string * param_kind ty))
    (rest : option (string * ty)) (b : body expr) (n : option N) : option typed :=
  instance_typed no_traits no_conform (fun _ => 1%N) (fun _ _ _ => None)
    (fun _ _ => None) (elab_ty elab_e) public ctx_e params rest b
    {| sb_types := fun x => if String.eqb x "T" then Some TUInt else None;
       sb_sizes := fun _ => None; sb_kinds := fun _ => None |} n.

(** [(define-private (id (x T)) x)] at [T = uint] has the result [uint];
    [(define-public (id (x uint)) x)] is [public-result-not-response]. *)
Example instance_typed_id :
  inst false [("x", PTy (TVar "T"))] None (Body (EName "x") []) None = Some (Typed TUInt)
  /\ inst true [("x", PTy TUInt)] None (Body (EName "x") []) None
     = Some (Untyped TPublicResultNotResponse []).
Proof. split; reflexivity. Qed.

(** [(define-private (f (x T)) (begin (return true) x))] at [T = uint]:
    the body has the type [uint] and the [return] the type [bool],
    which have no lub: [incompatible-types]. *)
Example instance_typed_return :
  inst false [("x", PTy (TVar "T"))] None
    (Body (EBegin (Body (EReturn (ELit (LBool true))) [EName "x"])) []) None
  = Some (Untyped TIncompatibleTypes []).
Proof. vm_compute. reflexivity. Qed.

(** [(define-private (len (x T)) x)] rebinds the primitive [len], and
    its body names a primitive where a value is expected: both errors
    are reported. *)
Example instance_typed_errors :
  inst false [("len", PTy (TVar "T"))] None (Body (EName "len") []) None
  = Some (Untyped (TReboundName "len") [TNotAValue "len"]).
Proof. vm_compute. reflexivity. Qed.

(** [(define-private (last (xs T...)) xs)] called with two arguments:
    the result is a [(list 2 uint)]. *)
Example instance_typed_rest :
  inst false [] (Some ("xs", TVar "T")) (Body (EName "xs") []) (Some 2%N)
  = Some (Typed (TList (SLit 2) TUInt)).
Proof. reflexivity. Qed.

End InstanceTypingExamples.

(** ** An instance always has an outcome

    Typing an instance gives a type or its errors, when every instance
    its body calls does: the step of the proof that the contract's
    [def_result] always gives an outcome, made by induction over the
    order of its definitions, which the acyclic definition graph gives
    (2.4.3). By [type_expr_reports], the body's outcome is reported
    when the functions of its context satisfy [rest_seq]; the
    contract's do, and so does a function parameter's signature, which
    states a result with no size arithmetic. *)

(** The signature type of a type mentions no [SzRestSum]. *)
Lemma sig_of_ty_no_rest_sum (t : ty) : uses_rest_sum (sig_of_ty t) = false.
Proof.
  revert t. apply (ty_ind (fun t => uses_rest_sum (sig_of_ty t) = false)).
  1-5: reflexivity.
  1-3: intros n; now destruct n.
  - intros n t IH. cbn [sig_of_ty uses_rest_sum]. rewrite IH. now destruct n.
  - intros t IH. exact IH.
  - intros t e IHt IHe. cbn [sig_of_ty uses_rest_sum]. now rewrite IHt, IHe.
  - intros fields IH. rewrite sig_of_ty_tuple. induction IH as [| [x t] fields Ht _ IHf];
      [reflexivity |].
    cbn [snd] in Ht. cbn [map fst snd uses_rest_sum] in IHf |- *. now rewrite Ht, IHf.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** A function parameter's signature satisfies [rest_seq]. *)
Lemma fn_param_sig_rest_seq (qs : list ty) (r : ty) : rest_seq (fn_param_sig qs r) = true.
Proof. unfold rest_seq, fn_param_sig. cbn. now rewrite sig_of_ty_no_rest_sum. Qed.

(** The functions a parameter denotes satisfy [rest_seq]. *)
Lemma param_entry_rest_seq (sb : subst) (p : param_kind ty) :
  forall gs g, param_entry sb p = EFunction gs -> In g gs -> rest_seq g = true.
Proof.
  intros gs g E Hg. destruct p as [t | [t | k v | | t | t | qs r]]; try discriminate E.
  injection E as <-. destruct Hg as [<- | []]. apply fn_param_sig_rest_seq.
Qed.

(** Binding parameters keeps the functions of a context satisfying
    [rest_seq]. *)
Lemma bind_params_fns_rest_seq (serialized_size : ty -> N) (sb : subst)
    (ps : list (string * param_kind ty)) :
  forall ctx, fns_rest_seq ctx -> fns_rest_seq (fst (bind_params serialized_size sb ctx ps)).
Proof.
  induction ps as [| [x p] ps IH]; intros ctx Hf; [exact Hf |]. cbn [bind_params].
  destruct (bind_name ctx x (param_entry sb p)) as [c | e] eqn:Eb.
  - destruct (bind_params serialized_size sb c ps) as [c' es] eqn:Ep. cbn [fst].
    specialize (IH c (bind_name_fns_rest_seq ctx c x _ Hf (param_entry_rest_seq sb p) Eb)).
    now rewrite Ep in IH.
  - destruct (bind_params serialized_size sb ctx ps) as [c' es] eqn:Ep. cbn [fst].
    specialize (IH ctx Hf). now rewrite Ep in IH.
Qed.

(** The context of an instance keeps the functions of the contract's
    context satisfying [rest_seq]. *)
Lemma instance_ctx_fns_rest_seq (serialized_size : ty -> N) (ctx : tctx)
    (params : list (string * param_kind ty)) (rest : option (string * ty))
    (sb : subst) (n : option N) :
  fns_rest_seq ctx -> fns_rest_seq (fst (instance_ctx serialized_size ctx params rest sb n)).
Proof. intros Hf. apply bind_params_fns_rest_seq. exact Hf. Qed.

(** A reported outcome gives a call an outcome. *)
Lemma typed_of_reported (o : outcome) : reported o -> typed_of o <> None.
Proof.
  unfold reported, typed_of. intros H.
  destruct (o_errors o) as [| e es]; [| discriminate].
  destruct (o_type o) as [t |]; [discriminate |]. exfalso. exact (H eq_refl eq_refl).
Qed.

Section InstanceDefined.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable def_result : signature -> subst -> option N -> option typed.
  Variable decls : fn_decls.
  Variable elab_src : src_ty -> elab ty.

  (** Every instance the body calls has an outcome. It is the induction
      hypothesis of the proof that the contract's [def_result] always
      gives one: there, [def_result] is that of the definitions before
      this one in the order of the definition graph. *)
  Hypothesis def_result_defined : forall s sb n, def_result s sb n <> None.

  (** An instance, typed in a context whose functions satisfy
      [rest_seq], has an outcome: a type or its errors. *)
  Theorem instance_typed_defined (public : bool) (ctx : tctx)
      (params : list (string * param_kind ty)) (rest : option (string * ty))
      (b : body expr) (sb : subst) (n : option N) :
    fns_rest_seq ctx ->
    instance_typed defs conforms serialized_size def_result decls elab_src
      public ctx params rest b sb n <> None.
  Proof.
    intros Hf. apply typed_of_reported. unfold instance_outcome.
    pose proof (instance_ctx_fns_rest_seq serialized_size ctx params rest sb n Hf) as Hc.
    destruct (instance_ctx serialized_size ctx params rest sb n) as [c pes]. cbn [fst] in Hc.
    (* Every expression of the body is reported. *)
    assert (He : forall e, reported (instance_expr defs conforms serialized_size def_result
                                       decls elab_src sb c e)).
    { intros e. exact (type_expr_reports defs conforms serialized_size def_result decls _
                         def_result_defined e c true PosIntermediate Hc). }
    set (o := match b with
              | Body e es => body_outcome _ _
              end).
    assert (Ho : reported o).
    { subst o. destruct b as [e es]. apply body_outcome_reported; [apply He |].
      apply Forall_forall. intros o' Hin. apply in_map_iff in Hin as (e' & <- & _). apply He. }
    apply after_reported, with_result_reported; [now constructor |].
    apply blames_rule1; [now left |]. intros t. discriminate.
  Qed.
End InstanceDefined.
