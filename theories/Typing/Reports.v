(** * Typing reports every rejection

    Typing an expression ([type_expr], [Typing.Typing]) gives it a type,
    or the errors that prevent one: an expression with no type has an
    error (5.4). A rule that gave no type and no error would reject a
    program with nothing to report. A rule's rejection carries an error
    by its type ([Untyped e es]); what is left to prove is that typing
    never skips a rule without one ([type_expr_reports]), that is, a
    form's rule gives no outcome ([None]) only when an operand has no
    type, so the operand's error is reported. One rule could give none
    with every operand typed: a call, when the result type of the
    instance resolution picks is undefined. It never is, since every
    variable of the result is assigned and the bounds [concat]'s result
    sums are those of sequences ([call_type_defined]). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Types
  Syntax.Ast
  Syntax.Principals
  Typing.Elaborate
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastDecide
  Typing.ResolveDecide
  Typing.Typing.

(** ** A resolved call has a result type

    A primitive's stated result is defined at the instance a call
    resolves to ([call_result]):
    - every variable it mentions is assigned, since resolution picks an
      instantiation, and an instantiation assigns every variable of its
      candidate ([check_inst]);
    - the size [SzRestSum], the sum of the bounds of the rest arguments
      or of a spread's elements ([rest_sum]), is defined when the rest
      parameter is a sequence type [S[M]]: a rest argument below it is a
      sequence type with a bound, or [never], of bound [0], and a spread
      below a list of it is a list of such, or [never]. Only [concat]
      states a result with [SzRestSum], and its rest parameter is
      [S[M]] ([prim_sigs_rest_seq]).
    The functions a context holds satisfy the same ([fns_rest_seq]):
    the contract's infer their results ([def_sig_rest_seq]), and a
    function parameter states a result with no size arithmetic. A
    contract function's result is inferred from its body ([def_result],
    a parameter): it is assumed to have an outcome at every instance
    ([def_result_defined]), which the contract's [def_result], built
    from its definitions, is proved to have. *)

(** [t] mentions [SzRestSum]. *)
Fixpoint uses_rest_sum (t : sig_ty) : bool :=
  match t with
  | SgBuff n | SgAscii n | SgUtf8 n | SgSeq _ n => size_uses_rest_sum n
  | SgList n u => size_uses_rest_sum n || uses_rest_sum u
  | SgOptional u => uses_rest_sum u
  | SgResponse u e => uses_rest_sum u || uses_rest_sum e
  | SgTuple fields =>
      (fix go (fs : list (string * sig_ty)) : bool :=
         match fs with
         | [] => false
         | (_, u) :: rest => uses_rest_sum u || go rest
         end) fields
  | _ => false
  end

(** [n] mentions [SzRestSum]. *)
with size_uses_rest_sum (n : sig_size) : bool :=
  match n with
  | SzAdd a b | SzMul a b => size_uses_rest_sum a || size_uses_rest_sum b
  | SzSerialized t => uses_rest_sum t
  | SzRestSum => true
  | _ => false
  end.

(** A signature whose stated result mentions [SzRestSum] has a rest
    parameter of a sequence type [S[M]]. *)
Definition rest_seq (s : signature) : bool :=
  match sg_result s with
  | RStated t =>
      negb (uses_rest_sum t)
      || match sg_rest s with Some (SgSeq _ _) => true | _ => false end
  | RInferred _ => true
  end.

(** Every signature of every primitive satisfies [rest_seq]. *)
Lemma prim_sigs_rest_seq : forallb (fun p => forallb rest_seq (prim_sigs p)) all_prims = true.
Proof. vm_compute. reflexivity. Qed.

(** A signature of a primitive satisfies [rest_seq]. *)
Lemma prim_rest_seq (p : prim) (s : signature) : In s (prim_sigs p) -> rest_seq s = true.
Proof.
  intros Hs. pose proof prim_sigs_rest_seq as H. rewrite forallb_forall in H.
  specialize (H p (all_prims_complete p)). rewrite forallb_forall in H. exact (H s Hs).
Qed.

(** A contract function's signature satisfies [rest_seq]: it infers
    its result. *)
Lemma def_sig_rest_seq (f : string) (params : list (param_kind ty)) (rest : option ty) :
  rest_seq (def_sig f params rest) = true.
Proof. reflexivity. Qed.

(** The functions [ctx] holds satisfy [rest_seq]. *)
Definition fns_rest_seq (ctx : tctx) : Prop :=
  forall x gs g, tc_names ctx x = Some (EFunction gs) -> In g gs -> rest_seq g = true.

(** Binding a value keeps the functions of a context satisfying
    [rest_seq]. *)
Lemma bind_value_fns_rest_seq (ctx ctx' : tctx) (x : string) (t : ty) :
  fns_rest_seq ctx -> bind_value ctx x t = inl ctx' -> fns_rest_seq ctx'.
Proof.
  unfold bind_value, bind_name. destruct (prim_named x); [discriminate |].
  destruct (bind ctx x (EValue t)) as [c |] eqn:Eb; [| discriminate]. intros Hf [= <-].
  apply bind_names in Eb as (_ & Hx & Hy). intros y gs g Hg.
  destruct (String.eqb_spec y x) as [-> | Hne]; [congruence |].
  rewrite (Hy y Hne) in Hg. exact (Hf y gs g Hg).
Qed.

(** Binding a name to an entry whose functions, if it has any, satisfy
    [rest_seq] keeps the functions of a context satisfying it. *)
Lemma bind_name_fns_rest_seq (ctx ctx' : tctx) (x : string) (e : entry) :
  fns_rest_seq ctx ->
  (forall gs g, e = EFunction gs -> In g gs -> rest_seq g = true) ->
  bind_name ctx x e = inl ctx' -> fns_rest_seq ctx'.
Proof.
  unfold bind_name. destruct (prim_named x); [discriminate |].
  destruct (bind ctx x e) as [c |] eqn:Eb; [| discriminate]. intros Hf He [= <-].
  apply bind_names in Eb as (_ & Hx & Hy). intros y gs g Hg.
  destruct (String.eqb_spec y x) as [-> | Hne].
  - rewrite Hx in Hg. injection Hg as Hg. exact (He gs g Hg).
  - rewrite (Hy y Hne) in Hg. exact (Hf y gs g Hg).
Qed.

(** Closes a premise of the induction hypothesis of [apply_ty_defined]
    from the case's own: a variable of a component is one of the type,
    and a component that mentions [SzRestSum] makes the type mention
    it. *)
Ltac premise :=
  first
    [ let v := fresh "v" in
      let Hin := fresh "Hin" in
      intros v Hin;
      match goal with Hv : forall v, In v _ -> assigned _ v |- _ => apply Hv end;
      cbn [ty_vars size_vars]; rewrite ?in_app_iff; cbn; tauto
    | let Hu := fresh "Hu" in
      intros Hu;
      match goal with Hr : _ = true -> _ <> None |- _ => apply Hr end;
      cbn [uses_rest_sum size_uses_rest_sum]; rewrite ?orb_true_iff; tauto ].

Section ApplyDefined.
  (** The largest encoding of a value of a type, which [SzSerialized]
      reads ([apply_ty]). *)
  Variable serialized_size : ty -> N.
  (** The substitution applied: a type, a size or a kind for each
      variable it assigns. *)
  Variable sb : subst.
  (** The sum of the bounds of the call's rest arguments or spread
      elements, which [SzRestSum] evaluates to: [rest_sum], [None] when
      it has none. *)
  Variable rs : option N.

  (** [t[σ]] is defined when [σ] assigns every variable of [t], and the
      rest sum is given when [t] mentions it. *)
  Lemma apply_ty_defined (t : sig_ty) :
    (forall v, In v (ty_vars t) -> assigned sb v) ->
    (uses_rest_sum t = true -> rs <> None) ->
    apply_ty serialized_size sb rs t <> None.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => (forall v, In v (ty_vars t) -> assigned sb v) ->
                       (uses_rest_sum t = true -> rs <> None) ->
                       apply_ty serialized_size sb rs t <> None)
             (fun n => (forall v, In v (size_vars n) -> assigned sb v) ->
                       (size_uses_rest_sum n = true -> rs <> None) ->
                       eval_size serialized_size sb rs n <> None)).
    (* Sizes. *)
    - intros k _ _. discriminate.
    - intros x Hv _. exact (Hv (VSize x) (or_introl eq_refl)).
    - intros a b IHa IHb Hv Hr. specialize (IHa ltac:(premise) ltac:(premise)).
      specialize (IHb ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ a), (eval_size _ _ _ b); congruence.
    - intros a b IHa IHb Hv Hr. specialize (IHa ltac:(premise) ltac:(premise)).
      specialize (IHb ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ a), (eval_size _ _ _ b); congruence.
    - intros u IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      destruct (apply_ty _ _ _ u); cbn; congruence.
    - intros _ Hr. exact (Hr eq_refl).
    (* Types with no component. *)
    - intros _ _. discriminate.
    - intros _ _. discriminate.
    - intros _ _. discriminate.
    - intros _ _. discriminate.
    - intros _ _. discriminate.
    (* Sequences, optionals and responses. *)
    - intros n IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ n); cbn; congruence.
    - intros n IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ n); cbn; congruence.
    - intros n IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ n); cbn; congruence.
    - intros n u IHn IHu Hv Hr. specialize (IHn ltac:(premise) ltac:(premise)).
      specialize (IHu ltac:(premise) ltac:(premise)). simpl.
      destruct (eval_size _ _ _ n), (apply_ty _ _ _ u); congruence.
    - intros u IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      destruct (apply_ty _ _ _ u); cbn; congruence.
    - intros u e IHu IHe Hv Hr. specialize (IHu ltac:(premise) ltac:(premise)).
      specialize (IHe ltac:(premise) ltac:(premise)). simpl.
      destruct (apply_ty _ _ _ u), (apply_ty _ _ _ e); congruence.
    (* Tuples: field by field. *)
    - intros fields IH Hv Hr. simpl. cbn [ty_vars] in Hv. cbn [uses_rest_sum] in Hr.
      induction IH as [| [x u] rest Hu _ IHrest]; [discriminate |].
      simpl in Hv, Hr, Hu |- *.
      specialize (Hu (fun v H => Hv v (in_or_app _ _ _ (or_introl H)))
                     (fun H => Hr (orb_true_intro _ _ (or_introl H)))).
      specialize (IHrest (fun v H => Hv v (in_or_app _ _ _ (or_intror H)))
                         (fun H => Hr (orb_true_intro _ _ (or_intror H)))).
      destruct (apply_ty _ _ _ u); [| congruence].
      match type of IHrest with option_map _ ?g <> None => destruct g end;
        cbn in IHrest |- *; congruence.
    (* Variables. *)
    - intros x Hv _. exact (Hv (VType x) (or_introl eq_refl)).
    - intros s n IH Hv Hr. specialize (IH ltac:(premise) ltac:(premise)). simpl.
      pose proof (Hv (VKind s) (or_introl eq_refl)) as Hk. cbn [assigned] in Hk.
      destruct (sb_kinds sb s), (eval_size _ _ _ n); congruence.
    - intros s Hv _. pose proof (Hv (VKind s) (or_introl eq_refl)) as Hk.
      cbn [assigned] in Hk. simpl. destruct (sb_kinds sb s); cbn; congruence.
    (* Traits and contract literals. *)
    - intros x _ _. discriminate.
    - intros c _ _. discriminate.
  Qed.
End ApplyDefined.

(** A type below a sequence type of a numeral bound has a bound itself:
    it is a sequence of that kind, or [never]. *)
Lemma seq_bound_below (defs : trait_defs) (conforms : contract_id -> trait_id -> bool)
    (a : ty) (k : seq_kind) (m : N) :
  subtypeb defs conforms a (seq_ty k (SLit m)) = true -> seq_bound a <> None.
Proof.
  intros H. destruct (ty_eqb a (seq_ty k (SLit m))) eqn:E.
  - apply ty_eqb_true in E as ->. destruct k; cbn; discriminate.
  - destruct k, a; repeat match goal with n : size |- _ => destruct n end;
      cbn [seq_ty subtypeb] in H; rewrite ?E in H; cbn in H |- *; congruence.
Qed.

(** [S[M]] under [σ] is a sequence type of a numeral bound. *)
Lemma apply_seq (serialized_size : ty -> N) (sb : subst) (rs : option N) (s : string)
    (n : sig_size) (u : ty) :
  apply_ty serialized_size sb rs (SgSeq s n) = Some u -> exists k m, u = seq_ty k (SLit m).
Proof.
  simpl. destruct (sb_kinds sb s), (eval_size serialized_size sb rs n); intros H;
    try discriminate.
  injection H as <-. eauto.
Qed.

(** The rest arguments or the spread a rest parameter [S[M]] accepts
    have a sum of bounds. *)
Lemma rest_sum_defined (defs : trait_defs) (conforms : contract_id -> trait_id -> bool)
    (serialized_size : ty -> N) (sb : subst) (s : string) (n : sig_size)
    (ra : option rest_args) :
  rest_okb defs conforms serialized_size sb (Some (SgSeq s n)) ra = true -> rest_sum ra <> None.
Proof.
  unfold rest_okb.
  destruct (apply_ty serialized_size sb None (SgSeq s n)) as [u |] eqn:Eu;
    [| destruct ra as [[] |]; rewrite ?andb_false_r; discriminate].
  destruct (apply_seq _ _ _ _ _ _ Eu) as (k & m & ->).
  destruct ra as [[ts | l] |]; [| | discriminate].
  - (* Rest arguments: each has a bound. *)
    intros H. apply andb_prop in H as [_ H]. rewrite forallb_forall in H. cbn [rest_sum].
    induction ts as [| a ts IH]; [discriminate |]. cbn [fold_right].
    pose proof (seq_bound_below defs conforms a k m (H a (or_introl eq_refl))) as Ha.
    specialize (IH (fun b Hb => H b (or_intror Hb))).
    destruct (seq_bound a), (fold_right _ _ ts); congruence.
  - (* A spread: a list of elements with a bound, or [never]. *)
    intros H. destruct (ty_eqb l (TList (SLit (spread_bound l)) (seq_ty k (SLit m)))) eqn:E.
    + apply ty_eqb_true in E. rewrite E. cbn [rest_sum].
      destruct k; cbn; discriminate.
    + destruct l; repeat match goal with n : size |- _ => destruct n end;
        cbn [spread_bound subtypeb] in H, E; rewrite ?E in H; cbn in H;
        try discriminate; cbn [rest_sum].
      apply andb_prop in H as [_ H]. apply seq_bound_below in H.
      destruct (seq_bound _); cbn; congruence.
Qed.

(** The instance [resolveb] resolves a call to is a candidate's, at an
    instantiation [check_inst] accepts. *)
Lemma resolveb_checked (defs : trait_defs) (conforms : contract_id -> trait_id -> bool)
    (serialized_size : ty -> N) (inst_resultb : signature -> subst -> option ty)
    (cands : list signature) (cargs : list call_arg) (spread : option ty)
    (s : signature) (args : list arg) (ra : option rest_args) (c : subst) :
  resolveb defs conforms serialized_size inst_resultb cands cargs spread = Resolved s args ra c ->
  In s cands /\ check_inst defs conforms serialized_size inst_resultb c s args ra = true.
Proof.
  unfold resolveb.
  destruct (admitting defs conforms serialized_size inst_resultb cands cargs spread)
    as [| [[[s0 args0] ra0] c0] rest] eqn:E; [discriminate |].
  destruct (forallb _ rest); [| discriminate]. intros [= <- <- <- <-].
  assert (Hin : In (s0, args0, ra0, c0)
                  (admitting defs conforms serialized_size inst_resultb cands cargs spread))
    by (rewrite E; now left).
  unfold admitting in Hin. apply in_flat_map in Hin as (s1 & Hs1 & Hin).
  destruct (split_callb s1 cargs spread) as [[fixed ra1] |]; [| contradiction].
  apply in_flat_map in Hin as (args1 & _ & Hin).
  destruct (leastb defs conforms serialized_size inst_resultb s1 args1 ra1) as [c1 |] eqn:El;
    [| contradiction].
  destruct Hin as [[= <- <- <- <-] | []].
  split; [exact Hs1 |].
  unfold leastb in El.
  destruct (jointb _ _ _ _ _ _ _ _) as [[h hz] |]; [| discriminate].
  cbn zeta in El.
  destruct (check_inst _ _ _ _ _ _ _ _) eqn:Ec; [| discriminate].
  injection El as <-. exact Ec.
Qed.

Section CallDefined.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable def_result : signature -> subst -> option N -> option typed.

  (** [def_result] has an outcome at every instance. It is a parameter
      here; the contract's [def_result], built from its definitions in
      the order of their calls, is proved to, from this module's
      theorem at each step. *)
  Hypothesis def_result_defined : forall s sb n, def_result s sb n <> None.

  (** The result of the instance a call resolves to is defined. *)
  Lemma call_result_defined (ctx : tctx) (f : string) (cargs : list call_arg)
      (spread : option ty) (s : signature) (args : list arg) (ra : option rest_args)
      (c : subst) :
    fns_rest_seq ctx ->
    resolveb defs conforms serialized_size (instance_result serialized_size def_result)
      (call_candidates ctx f) cargs spread = Resolved s args ra c ->
    call_result serialized_size def_result s c ra <> None.
  Proof.
    intros Hf Hres. unfold call_result.
    destruct (sg_result s) as [t | g] eqn:Er; [| apply def_result_defined].
    apply resolveb_checked in Hres as [Hs Hc].
    unfold check_inst in Hc. apply andb_prop in Hc as [Hc _].
    apply andb_prop in Hc as [Hc _]. apply andb_prop in Hc as [Hc Hrest].
    apply andb_prop in Hc as [Ha _].
    (* [s] is a function of the context or a primitive's signature. *)
    assert (Hseq : rest_seq s = true).
    { unfold call_candidates in Hs.
      destruct (tc_names ctx f) as [[] |] eqn:En; try contradiction.
      - exact (Hf f gs s En Hs).
      - destruct (prim_named f) as [p |]; [exact (prim_rest_seq p s Hs) | contradiction]. }
    destruct (apply_ty serialized_size c (rest_sum ra) t) as [u |] eqn:Et; [discriminate |].
    exfalso. revert Et. apply apply_ty_defined.
    - intros v Hv. apply assignedb_spec. rewrite forallb_forall in Ha. apply Ha.
      apply in_or_app. right. unfold used_vars, stated_vars, stated_result. rewrite Er.
      apply in_or_app. now left.
    - intros Hu. unfold rest_seq in Hseq. rewrite Er, Hu in Hseq. cbn in Hseq.
      destruct (sg_rest s) as [[] |] eqn:Erest; try discriminate.
      exact (rest_sum_defined _ _ _ _ _ _ _ Hrest).
  Qed.

  (** A call has an outcome: a type or its errors. *)
  Theorem call_type_defined (ctx : tctx) (f : string) (cargs : list call_arg)
      (spread : option ty) :
    fns_rest_seq ctx -> call_type defs conforms serialized_size def_result ctx f cargs spread <> None.
  Proof.
    intros Hf. unfold call_type.
    destruct (tc_names ctx f) as [[] |] eqn:En, (prim_named f); try discriminate;
      destruct (resolveb _ _ _ _ _ _ _) as [s args ra c | [] |] eqn:Eres; try discriminate.
    all: unfold resolved_type;
      pose proof (call_result_defined ctx f cargs spread s args ra c Hf Eres) as Hr;
      destruct (call_result _ _ _ _ _) as [[] |]; [| congruence | congruence];
      destruct (fun_arg_errors _ _ _ _ _ _ _); congruence.
  Qed.

  (** A form with a size argument has an outcome. *)
  Lemma prim_with_size_defined (ctx : tctx) (p : prim_with_size) (t : ty) (n : size_term) :
    fns_rest_seq ctx ->
    prim_with_size_type defs conforms serialized_size def_result ctx p t n <> None.
  Proof.
    intros Hf. unfold prim_with_size_type. cbv zeta.
    destruct (size_term_size ctx n); [| discriminate].
    destruct (size_bound_errors _ _); [apply call_type_defined, Hf | discriminate].
  Qed.

  (** [from-consensus-buff?] has an outcome. *)
  Lemma from_consensus_buff_defined (ctx : tctx) (u t : ty) :
    fns_rest_seq ctx ->
    from_consensus_buff_type defs conforms serialized_size def_result ctx u t <> None.
  Proof.
    intros Hf. unfold from_consensus_buff_type.
    destruct (storable u); [apply call_type_defined, Hf | discriminate].
  Qed.
End CallDefined.

(** ** Typing an expression reports every rejection

    An outcome with no type has an error ([reported]). The outcome of a
    form is its operands' errors and its rule's ([with_result]), so it
    is reported when its operands are, and when its rule, if it gives
    no outcome, has an operand with no type to blame ([blames]): the
    rules of one or two operands, or of all of them, apply when each
    has a type ([rule1], [rule2], [rule_all]), and the rules that call
    have an outcome ([call_type_defined]). A name bound in a [let] or a
    [match] arm keeps the context's functions the contract's
    ([bind_value_fns_rest_seq]), so the induction holds in every scope;
    a [let] binding that cannot be bound is itself reported, and stops
    the [let] there. *)

(** An outcome with no type has an error. *)
Definition reported (o : outcome) : Prop := o_type o = None -> o_errors o <> [].

(** When a rule gives no outcome, an operand of [os] has no type. *)
Definition blames (os : list outcome) (r : option typed) : Prop :=
  r = None -> exists o, In o os /\ o_type o = None.

(** When one of the operands [os] has an error, the errors of all of
    them together are not empty. *)
Lemma flat_map_errors_nonempty (os : list outcome) (o : outcome) :
  In o os -> o_errors o <> [] -> flat_map o_errors os <> [].
Proof.
  intros Hin He E. destruct (o_errors o) as [| x xs] eqn:Eo; [exact (He eq_refl) |].
  assert (Hx : In x (flat_map o_errors os))
    by (apply in_flat_map; exists o; rewrite Eo; split; [exact Hin | now left]).
  rewrite E in Hx. exact Hx.
Qed.

(** A form's outcome is reported when its operands' are, and when its
    rule, if it gives no outcome, blames one of them. *)
Lemma with_result_reported (os : list outcome) (r : option typed) :
  Forall reported os -> blames os r -> reported (with_result os r).
Proof.
  intros Hos Hb. unfold reported, with_result. destruct r as [[t | e es] |]; cbn; intros Ht.
  - discriminate.
  - intros E. apply app_eq_nil in E as [_ E]. discriminate.
  - destruct (Hb eq_refl) as (o & Hin & Ho). rewrite Forall_forall in Hos.
    exact (flat_map_errors_nonempty os o Hin (Hos o Hin Ho)).
Qed.

(** Adding errors to a reported outcome keeps it reported. *)
Lemma add_errors_reported (es : list type_error) (o : outcome) :
  reported o -> reported (add_errors es o).
Proof.
  unfold reported, add_errors. cbn. intros H Ht E. apply app_eq_nil in E as [E _].
  exact (H Ht E).
Qed.

(** An outcome of errors only, at least one, is reported. *)
Lemma errors_only_reported (e : type_error) (es : list type_error) :
  reported (errors_only (e :: es)).
Proof. unfold reported. cbn. discriminate. Qed.

(** A reported outcome stays reported after the outcomes that precede
    it in its scope. *)
Lemma after_reported (os : list outcome) (o : outcome) : reported o -> reported (after os o).
Proof.
  unfold reported, after. cbn. intros H Ht E. apply app_eq_nil in E as [_ E].
  exact (H Ht E).
Qed.

(** [(return e)] is reported when [e] is. *)
Lemma returned_reported (in_function : bool) (o : outcome) :
  reported o -> reported (returned in_function o).
Proof.
  intros Ho. unfold returned. cbv zeta.
  assert (Hr : reported (with_result [o] (rule1 o (fun _ => Some (return_type in_function))))).
  { apply with_result_reported; [now constructor |].
    unfold rule1. destruct (o_type o) eqn:E; [discriminate |].
    intros _. exists o. split; [now left | exact E]. }
  exact Hr.
Qed.

(** A type written in source, elaborated, is reported: its elaboration
    gives a type or at least one error. *)
Lemma of_elab_reported (r : elab ty) : reported (of_elab r).
Proof. destruct r; unfold reported; cbn; discriminate. Qed.

(** A name in value position is reported. *)
Lemma name_outcome_reported (ctx : tctx) (x : string) : reported (name_outcome ctx x).
Proof. apply with_result_reported; [constructor | discriminate]. Qed.

(** A rule that gives an outcome has nothing to blame. *)
Lemma blames_some (os : list outcome) (x : typed) : blames os (Some x).
Proof. discriminate. Qed.

(** A rule shown to give an outcome has nothing to blame. *)
Lemma blames_defined (os : list outcome) (r : option typed) : r <> None -> blames os r.
Proof. intros H E. contradiction. Qed.

(** A rule of one operand among [os], with no outcome, blames it when
    it has no type, or what the rule gives for its type blames one. *)
Lemma blames_rule1(os : list outcome) (o : outcome) (f : ty -> option typed) :
  In o os -> (forall t, blames os (f t)) -> blames os (rule1 o f).
Proof.
  unfold rule1. intros Hin Hf. destruct (o_type o) eqn:E; [apply Hf |].
  intros _. exists o. split; [exact Hin | exact E].
Qed.

(** A rule of two operands among [os], with no outcome, blames one of
    them when it has no type, or what the rule gives for their types
    blames one. *)
Lemma blames_rule2 (os : list outcome) (o1 o2 : outcome) (f : ty -> ty -> option typed) :
  In o1 os -> In o2 os -> (forall t1 t2, blames os (f t1 t2)) -> blames os (rule2 o1 o2 f).
Proof.
  unfold rule2. intros H1 H2 Hf.
  destruct (o_type o1) eqn:E1; [destruct (o_type o2) eqn:E2; [apply Hf |] |];
    intros _; [exists o2 | exists o1]; split; assumption.
Qed.

(** A function gives [None] on some element of a list when [all_some]
    of it does. *)
Lemma all_some_none {A B : Type} (f : A -> option B) (l : list A) :
  all_some f l = None -> exists a, In a l /\ f a = None.
Proof.
  induction l as [| a l IH]; cbn; [discriminate |].
  destruct (f a) as [y |] eqn:Ea; [| intros _; exists a; split; [now left | exact Ea]].
  destruct (all_some f l); [discriminate |]. intros _.
  destruct (IH eq_refl) as (a' & Ha' & Ea'). exists a'. split; [now right | exact Ea'].
Qed.

(** A rule of all the operands [os'], each among [os], with no outcome,
    blames one of them when it has no type, or what the rule gives for
    their types blames one. *)
Lemma blames_rule_all (os os' : list outcome) (f : list ty -> option typed) :
  incl os' os -> (forall ts, blames os (f ts)) -> blames os (rule_all os' f).
Proof.
  unfold rule_all. intros Hi Hf. destruct (all_some o_type os') eqn:E; [apply Hf |].
  intros _. destruct (all_some_none _ _ E) as (o & Ho & Eo).
  exists o. split; [exact (Hi o Ho) | exact Eo].
Qed.

(** An allowance whose arguments do not all have types has one with
    no type. *)
Lemma allowance_types_none (a : allowance outcome) :
  allowance_types a = None -> exists o, In o (allowance_args a) /\ o_type o = None.
Proof.
  destruct a as [x | c n x | c n x | x |]; cbn; [| | | | discriminate].
  all: repeat match goal with
              | |- context [o_type ?o] => destruct (o_type o) eqn:?
              end; try discriminate; intros _.
  all: match goal with H : o_type ?o = None |- _ => exists o; split; [cbn; tauto | exact H] end.
Qed.

(** A rule of allowances whose arguments are among [os] blames an
    argument with no type when they do not all have one. *)
Lemma blames_allowances (os : list outcome) (oas : list (allowance outcome))
    (k : list (allowance ty) -> option typed) :
  incl (flat_map allowance_args oas) os -> (forall las, blames os (k las)) ->
  blames os (match all_some allowance_types oas with Some las => k las | None => None end).
Proof.
  intros Hi Hk. destruct (all_some allowance_types oas) eqn:E; [apply Hk |]. intros _.
  destruct (all_some_none _ _ E) as (a & Ha & Ea).
  destruct (allowance_types_none a Ea) as (o & Ho & Eo).
  exists o. split; [apply Hi, in_flat_map; exists a; split; assumption | exact Eo].
Qed.

(** A body is reported when its expressions are. *)
Lemma body_outcome_reported (o : outcome) (os : list outcome) :
  reported o -> Forall reported os -> reported (body_outcome o os).
Proof.
  intros Ho Hos. apply with_result_reported; [now constructor |].
  apply blames_rule1; [now left |]. intros t.
  apply blames_rule_all; [intros x Hx; now right | intros; apply blames_some].
Qed.

(** A [match] is reported when its scrutinee and arms are. *)
Lemma arms_outcome_reported (defs : trait_defs) (conforms : contract_id -> trait_id -> bool)
    (o o1 o2 : outcome) :
  reported o -> reported o1 -> reported o2 -> reported (arms_outcome defs conforms o o1 o2).
Proof.
  intros H H1 H2. apply with_result_reported; [repeat constructor; assumption |].
  apply blames_rule2; [cbn; tauto | cbn; tauto | intros; apply blames_some].
Qed.

(** A [match] with the wrong arms for its scrutinee is reported. *)
Lemma wrong_arms_reported (o : outcome) : reported o -> reported (wrong_arms o).
Proof. intros H. apply with_result_reported; [now constructor | apply blames_some]. Qed.

(** Checking the size limits keeps an outcome reported. *)
Lemma limited_reported (serialized_size : ty -> N) (p : size_position) (o : outcome) :
  reported o -> reported (limited serialized_size p o).
Proof. apply add_errors_reported. Qed.

(** An arm that binds a name is reported when its body is, in every
    context of the contract's functions: the name is bound, or it
    cannot be, which is reported. *)
Lemma bound_arm_reported (serialized_size : ty -> N) (ctx : tctx) (x : string) (t : ty)
    (k : tctx -> outcome) :
  fns_rest_seq ctx -> (forall c, fns_rest_seq c -> reported (k c)) ->
  reported (bound_arm serialized_size ctx x t k).
Proof.
  intros Hf Hk. unfold bound_arm.
  destruct (bind_value ctx x t) as [c | err] eqn:Eb; [| apply errors_only_reported].
  apply add_errors_reported, Hk. exact (bind_value_fns_rest_seq ctx c x t Hf Eb).
Qed.

(** The allowances' arguments are reported when each argument
    expression's outcome is. *)
Lemma allowances_reported (te : expr -> outcome) (l : list (allowance expr)) :
  Forall (fun a => Forall (fun e => reported (te e)) (allowance_args a)) l ->
  Forall reported
    (flat_map allowance_args
       (map (fun a => match a with
                      | WithStx x => WithStx (te x)
                      | WithStaking x => WithStaking (te x)
                      | WithFt c n x => WithFt (te c) (te n) (te x)
                      | WithNft c n ids => WithNft (te c) (te n) (te ids)
                      | WithPox => WithPox
                      end) l)).
Proof.
  intros H. apply Forall_forall. intros o Ho.
  apply in_flat_map in Ho as (a' & Ha' & Ho). apply in_map_iff in Ha' as (a & <- & Ha).
  rewrite Forall_forall in H. specialize (H a Ha). rewrite Forall_forall in H.
  destruct a; cbn in Ho; repeat destruct Ho as [<- | Ho]; try contradiction;
    apply H; cbn; tauto.
Qed.

(** The argument expressions of an application are reported when each
    one's outcome is. *)
Lemma app_args_reported (ctx : tctx) (te : expr -> outcome) (args : list expr) :
  Forall (fun e => reported (te e)) args ->
  Forall reported
    (flat_map (fun r => match r with inl _ => [] | inr o => [o] end)
       (map (fun a => match a with
                      | EName x =>
                          match arg_of_name ctx x with
                          | Some ca => inl ca
                          | None => inr (te a)
                          end
                      | _ => inr (te a)
                      end) args)).
Proof.
  intros H. rewrite Forall_forall in H. apply Forall_forall. intros o Ho.
  apply in_flat_map in Ho as (r & Hr & Ho). apply in_map_iff in Hr as (a & <- & Ha).
  destruct a; try destruct (arg_of_name ctx x); cbn in Ho; try contradiction;
    destruct Ho as [<- | []]; apply H, Ha.
Qed.

Section TypeExprReports.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable def_result : signature -> subst -> option N -> option typed.
  Variable decls : fn_decls.
  Variable elab_src : src_ty -> elab ty.

  (** [def_result] has an outcome at every instance, as for
      [call_type_defined]. *)
  Hypothesis def_result_defined : forall s sb n, def_result s sb n <> None.

  Local Abbreviation te := (type_expr defs conforms serialized_size def_result decls elab_src).

  (** The outcomes of expressions that are each reported in every
      context of the contract's functions. *)
  Lemma map_reported (ctx : tctx) (in_fn : bool) (pos : size_position) (es : list expr) :
    Forall (fun e => forall ctx in_fn pos, fns_rest_seq ctx -> reported (te ctx in_fn pos e)) es ->
    fns_rest_seq ctx -> Forall reported (map (te ctx in_fn pos) es).
  Proof.
    intros H Hf. apply Forall_map. eapply Forall_impl; [| exact H]. cbv beta. eauto.
  Qed.

  (** What a [let]'s bindings leave: their outcomes reported, and the
      context of the contract's functions, or, when one could not be
      bound, an outcome with no type among them. *)
  Definition let_inv (acc : option tctx * list outcome) : Prop :=
    Forall reported (snd acc)
    /\ match fst acc with
       | Some c => fns_rest_seq c
       | None => exists o, In o (snd acc) /\ o_type o = None
       end.

  (** Typing an expression in a context of the contract's functions
      reports every rejection. *)
  Theorem type_expr_reports :
    forall e ctx in_fn pos, fns_rest_seq ctx -> reported (te ctx in_fn pos e).
  Proof.
    apply (expr_ind (fun e => forall ctx in_fn pos, fns_rest_seq ctx -> reported (te ctx in_fn pos e)));
      cbv beta.
    (* A literal. *)
    - intros l ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      unfold reported. cbn. discriminate.
    (* A name. *)
    - intros x ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported, name_outcome_reported.
    (* [let]: the bindings, then the body in their scope. *)
    - intros bs b IHbs IHb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      lazymatch goal with
      | |- context [fold_left ?step bs ?init] =>
          assert (Hinv : forall acc, let_inv acc -> let_inv (fold_left step bs acc));
          [| specialize (Hinv init (conj (Forall_nil _) Hf));
             destruct (fold_left step bs init) as [[c |] os]]
      end.
      + clear IHb. induction IHbs as [| [x e1] bs He1 _ IHrest]; intros acc Hacc; [exact Hacc |].
        cbn [fold_left]. apply IHrest.
        destruct acc as [[c |] os]; cbn [fst snd] in *; [| exact Hacc].
        destruct Hacc as [Hos Hc]. cbn [snd] in He1. pose proof (He1 c in_fn PosValue Hc) as Ho.
        destruct (o_type (te c in_fn PosValue e1)) as [t |] eqn:Et.
        * destruct (bind_value c x t) as [c' | err] eqn:Eb; split; cbn [fst snd].
          -- apply Forall_app. split; [exact Hos | now constructor].
          -- exact (bind_value_fns_rest_seq c c' x t Hc Eb).
          -- apply Forall_app. split; [exact Hos |].
             constructor; [exact Ho | constructor; [apply errors_only_reported | constructor]].
          -- exists (errors_only [err]). split; [| reflexivity].
             apply in_or_app. right. right. now left.
        * split; cbn [fst snd].
          -- apply Forall_app. split; [exact Hos | now constructor].
          -- exists (te c in_fn PosValue e1). split; [| exact Et].
             apply in_or_app. right. now left.
      + destruct Hinv as [Hos Hc]. cbn [fst snd] in Hos, Hc.
        apply after_reported. destruct b as [e0 es]. cbn in IHb. inversion IHb as [| ? ? H0 Hes]; subst.
        apply body_outcome_reported; [exact (H0 c in_fn PosIntermediate Hc) |].
        exact (map_reported c in_fn PosIntermediate es Hes Hc).
      + destruct Hinv as [Hos (o & Ho & Eo)]. cbn [fst snd] in Hos, Ho.
        apply with_result_reported; [exact Hos |]. intros _. exists o. split; assumption.
    (* [begin]. *)
    - intros b IHb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct b as [e0 es]. cbn in IHb. inversion IHb as [| ? ? H0 Hes]; subst.
      apply body_outcome_reported; [exact (H0 ctx in_fn PosIntermediate Hf) |].
      exact (map_reported ctx in_fn PosIntermediate es Hes Hf).
    (* [match] on an optional. *)
    - intros s x sb nb IHs IHsb IHnb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      pose proof (IHs ctx in_fn PosIntermediate Hf) as Hs.
      destruct sb as [e0 es], nb as [f0 fs]. cbn in IHsb, IHnb.
      inversion IHsb as [| ? ? He0 Hes]; inversion IHnb as [| ? ? Hf0 Hfs]; subst.
      destruct (o_type (te ctx in_fn PosIntermediate s)) as [t |] eqn:Et;
        [destruct t; cbv beta iota; try (apply wrong_arms_reported, Hs) |].
      + apply arms_outcome_reported; [exact Hs | |].
        * apply bound_arm_reported; [exact Hf |]. intros c Hc.
          apply body_outcome_reported; [exact (He0 c in_fn PosIntermediate Hc) |].
          exact (map_reported c in_fn PosIntermediate es Hes Hc).
        * apply body_outcome_reported; [exact (Hf0 ctx in_fn PosIntermediate Hf) |].
          exact (map_reported ctx in_fn PosIntermediate fs Hfs Hf).
      + apply with_result_reported; [now constructor |].
        intros _. eexists. split; [now left | exact Et].
    (* [match] on a response. *)
    - intros s x ob y eb IHs IHob IHeb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      pose proof (IHs ctx in_fn PosIntermediate Hf) as Hs.
      destruct ob as [e0 es], eb as [f0 fs]. cbn in IHob, IHeb.
      inversion IHob as [| ? ? He0 Hes]; inversion IHeb as [| ? ? Hf0 Hfs]; subst.
      destruct (o_type (te ctx in_fn PosIntermediate s)) as [t |] eqn:Et;
        [destruct t; cbv beta iota; try (apply wrong_arms_reported, Hs) |].
      + apply arms_outcome_reported; [exact Hs | |].
        * apply bound_arm_reported; [exact Hf |]. intros c Hc.
          apply body_outcome_reported; [exact (He0 c in_fn PosIntermediate Hc) |].
          exact (map_reported c in_fn PosIntermediate es Hes Hc).
        * apply bound_arm_reported; [exact Hf |]. intros c Hc.
          apply body_outcome_reported; [exact (Hf0 c in_fn PosIntermediate Hc) |].
          exact (map_reported c in_fn PosIntermediate fs Hfs Hc).
      + apply with_result_reported; [now constructor |].
        intros _. eexists. split; [now left | exact Et].
    (* [match] on a [bool]. *)
    - intros s tb fb IHs IHtb IHfb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      pose proof (IHs ctx in_fn PosIntermediate Hf) as Hs.
      destruct tb as [e0 es], fb as [f0 fs]. cbn in IHtb, IHfb.
      inversion IHtb as [| ? ? He0 Hes]; inversion IHfb as [| ? ? Hf0 Hfs]; subst.
      destruct (o_type (te ctx in_fn PosIntermediate s)) as [t |] eqn:Et;
        [destruct t; cbv beta iota; try (apply wrong_arms_reported, Hs) |].
      + apply arms_outcome_reported; [exact Hs | |].
        * apply body_outcome_reported; [exact (He0 ctx in_fn PosIntermediate Hf) |].
          exact (map_reported ctx in_fn PosIntermediate es Hes Hf).
        * apply body_outcome_reported; [exact (Hf0 ctx in_fn PosIntermediate Hf) |].
          exact (map_reported ctx in_fn PosIntermediate fs Hfs Hf).
      + apply with_result_reported; [now constructor |].
        intros _. eexists. split; [now left | exact Et].
    (* [and], [or]. *)
    - intros e1 e2 es IH1 IH2 IHes ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported.
      + constructor; [auto | constructor; [auto | exact (map_reported ctx in_fn _ es IHes Hf)]].
      + apply blames_rule_all; [apply incl_refl | intros; apply blames_some].
    - intros e1 e2 es IH1 IH2 IHes ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported.
      + constructor; [auto | constructor; [auto | exact (map_reported ctx in_fn _ es IHes Hf)]].
      + apply blames_rule_all; [apply incl_refl | intros; apply blames_some].
    (* [return]. *)
    - intros e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported, returned_reported.
      auto.
    (* [some], [ok], [err]. *)
    - intros e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [constructor; auto |].
      apply blames_rule1; [now left | intros; apply blames_some].
    - intros e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [constructor; auto |].
      apply blames_rule1; [now left | intros; apply blames_some].
    - intros e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [constructor; auto |].
      apply blames_rule1; [now left | intros; apply blames_some].
    (* [list]. *)
    - intros es IHes ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [exact (map_reported ctx in_fn _ es IHes Hf) |].
      apply blames_rule_all; [apply incl_refl | intros; apply blames_some].
    (* A tuple. *)
    - intros fs IHfs ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported.
      + apply Forall_map. eapply Forall_impl; [| exact IHfs].
        intros [x e1] H. cbn in H |- *. auto.
      + apply blames_rule_all; [apply incl_refl | intros; apply blames_some].
    (* [get], [merge]. *)
    - intros x e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [constructor; auto |].
      apply blames_rule1; [now left | intros; apply blames_some].
    - intros e1 e2 IH1 IH2 ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported; [repeat constructor; auto |].
      apply blames_rule2; [cbn; tauto | cbn; tauto | intros; apply blames_some].
    (* [contract-call?]. *)
    - intros t f args IHt IHargs ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported;
        [constructor; [auto | exact (map_reported ctx in_fn _ args IHargs Hf)] |].
      apply blames_rule1; [now left |]. intros u.
      apply blames_rule_all; [intros o Ho; now right | intros; apply blames_some].
    (* [contract-call-raw?]. *)
    - intros t f a n IHt IHa ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct (size_term_size ctx n);
        (apply with_result_reported; [repeat constructor; auto |]);
        [apply blames_rule2; [cbn; tauto | cbn; tauto | intros; apply blames_some]
        | apply blames_some].
    (* [as-contract?]. *)
    - intros allows b IHallows IHb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct b as [e0 es]. cbn in IHb. inversion IHb as [| ? ? He0 Hes]; subst.
      assert (Hb : reported (body_outcome (te ctx in_fn PosIntermediate e0)
                                         (map (te ctx in_fn PosIntermediate) es)))
        by (apply body_outcome_reported;
            [exact (He0 ctx in_fn PosIntermediate Hf)
            | exact (map_reported ctx in_fn _ es Hes Hf)]).
      destruct allows as [| l]; cbv beta iota.
      + apply with_result_reported; [now constructor |].
        apply blames_rule1; [now left | intros; apply blames_some].
      + cbn [contract_allowances_list] in IHallows.
        apply with_result_reported.
        * apply Forall_app. split; [| now constructor].
          apply (allowances_reported (te ctx in_fn PosIntermediate)).
          eapply Forall_impl; [| exact IHallows]. intros a Ha.
          eapply Forall_impl; [| exact Ha]. cbv beta. auto.
        * apply blames_allowances; [intros o Ho; apply in_or_app; now left |]. intros las.
          apply blames_rule1; [apply in_or_app; right; now left | intros; apply blames_some].
    (* [restrict-assets?]. *)
    - intros owner l b IHo IHl IHb ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct b as [e0 es]. cbn in IHb. inversion IHb as [| ? ? He0 Hes]; subst.
      apply with_result_reported.
      + constructor; [auto |]. apply Forall_app. split.
        * apply (allowances_reported (te ctx in_fn PosIntermediate)).
          eapply Forall_impl; [| exact IHl]. intros a Ha.
          eapply Forall_impl; [| exact Ha]. cbv beta. auto.
        * constructor; [| constructor]. apply body_outcome_reported;
            [exact (He0 ctx in_fn PosIntermediate Hf)
            | exact (map_reported ctx in_fn _ es Hes Hf)].
      + apply blames_allowances; [intros o Ho; right; apply in_or_app; now left |]. intros las.
        apply blames_rule2; [now left | right; apply in_or_app; right; now left |].
        intros; apply blames_some.
    (* [as]. *)
    - intros t e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply add_errors_reported, with_result_reported;
        [constructor; [apply of_elab_reported | constructor; [auto | constructor]] |].
      apply blames_rule2; [cbn; tauto | cbn; tauto | intros; apply blames_some].
    (* A form with a size argument. *)
    - intros p e1 n IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct (size_term_size ctx n);
        (apply with_result_reported; [constructor; auto |]); [| apply blames_some].
      apply blames_rule1; [now left |]. intros t.
      apply blames_defined, (prim_with_size_defined _ _ _ _ def_result_defined), Hf.
    (* [from-consensus-buff?]. *)
    - intros t e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply add_errors_reported, with_result_reported;
        [constructor; [apply of_elab_reported | constructor; [auto | constructor]] |].
      apply blames_rule2; [cbn; tauto | cbn; tauto |]. intros u v.
      apply blames_defined, (from_consensus_buff_defined _ _ _ _ def_result_defined), Hf.
    (* [map]. *)
    - intros f e1 IH ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      destruct (arg_of_name ctx f).
      + apply with_result_reported; [constructor; auto |].
        apply blames_rule1; [now left |]. intros t.
        apply blames_defined, (call_type_defined _ _ _ _ def_result_defined), Hf.
      + apply with_result_reported;
          [constructor; [apply name_outcome_reported | constructor; [auto | constructor]] |].
        apply blames_rule2; [cbn; tauto | cbn; tauto |]. intros u v.
        apply blames_defined, (call_type_defined _ _ _ _ def_result_defined), Hf.
    (* An application. *)
    - intros f args sp IHargs IHsp ctx in_fn pos Hf. cbn [type_expr]. apply limited_reported.
      apply with_result_reported.
      + apply Forall_app. split.
        * apply (app_args_reported ctx (te ctx in_fn PosIntermediate)).
          eapply Forall_impl; [| exact IHargs]. cbv beta. auto.
        * destruct sp as [e1 |]; cbn in IHsp |- *; [| constructor].
          inversion IHsp; subst. constructor; [auto | constructor].
      + match goal with
        | |- blames _ (match all_some ?h ?ras with _ => _ end) =>
            destruct (all_some h ras) as [cargs |] eqn:Ec
        end.
        * destruct sp as [e1 |]; cbn [option_map].
          -- apply blames_rule1; [apply in_or_app; right; now left |]. intros t.
             apply blames_defined, (call_type_defined _ _ _ _ def_result_defined), Hf.
          -- apply blames_defined, (call_type_defined _ _ _ _ def_result_defined), Hf.
        * intros _. destruct (all_some_none _ _ Ec) as (r & Hr & Er).
          destruct r as [ca | o]; [discriminate |].
          exists o. split; [| destruct (o_type o); [discriminate | reflexivity]].
          apply in_or_app. left. apply in_flat_map. exists (inr o). split; [exact Hr | now left].
  Qed.
End TypeExprReports.
