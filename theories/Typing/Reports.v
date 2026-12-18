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
    A contract function's result is inferred from its body ([def_result],
    a parameter), and is always given: a type or the body's errors. The
    functions a context holds are the contract's, whose results are
    inferred ([def_sig_inferred]). *)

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

(** A contract function's signature infers its result. *)
Lemma def_sig_inferred (f : string) (params : list (param_kind ty)) (rest : option ty)
    (g : signature) :
  def_sig f params rest = Some g -> stated_result g = None.
Proof.
  unfold def_sig. destruct (all_some _ _); [| discriminate].
  destruct rest as [t |]; [destruct (sig_of_ty t); cbn; [| discriminate] |];
    intros [= <-]; reflexivity.
Qed.

(** The functions [ctx] holds infer their results: they are the
    contract's ([def_sig_inferred]). *)
Definition fns_inferred (ctx : tctx) : Prop :=
  forall x gs g, tc_names ctx x = Some (EFunction gs) -> In g gs -> stated_result g = None.

(** Binding a value keeps the functions of a context inferring their
    results. *)
Lemma bind_value_fns_inferred (ctx ctx' : tctx) (x : string) (t : ty) :
  fns_inferred ctx -> bind_value ctx x t = inl ctx' -> fns_inferred ctx'.
Proof.
  unfold bind_value. destruct (prim_named x); [discriminate |].
  destruct (bind ctx x (EValue t)) as [c |] eqn:Eb; [| discriminate]. intros Hf [= <-].
  apply bind_names in Eb as (_ & Hx & Hy). intros y gs g Hg.
  destruct (String.eqb_spec y x) as [-> | Hne]; [congruence |].
  rewrite (Hy y Hne) in Hg. exact (Hf y gs g Hg).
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
    - intros x _ _. discriminate.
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
  Variable def_result : signature -> subst -> typed.

  (** The result of the instance a call resolves to is defined. *)
  Lemma call_result_defined (ctx : tctx) (f : string) (cargs : list call_arg)
      (spread : option ty) (s : signature) (args : list arg) (ra : option rest_args)
      (c : subst) :
    fns_inferred ctx ->
    resolveb defs conforms serialized_size (instance_result serialized_size def_result)
      (call_candidates ctx f) cargs spread = Resolved s args ra c ->
    call_result serialized_size def_result s c ra <> None.
  Proof.
    intros Hf Hres. unfold call_result.
    destruct (sg_result s) as [t | g] eqn:Er; [| discriminate].
    apply resolveb_checked in Hres as [Hs Hc].
    unfold check_inst in Hc. apply andb_prop in Hc as [Hc _].
    apply andb_prop in Hc as [Hc _]. apply andb_prop in Hc as [Hc Hrest].
    apply andb_prop in Hc as [Ha _].
    (* [s] is a primitive's signature: the context's functions infer
       their results. *)
    assert (Hseq : rest_seq s = true).
    { unfold call_candidates in Hs.
      destruct (tc_names ctx f) as [[] |] eqn:En; try contradiction.
      - specialize (Hf f gs s En Hs). unfold stated_result in Hf. now rewrite Er in Hf.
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
    fns_inferred ctx -> call_type defs conforms serialized_size def_result ctx f cargs spread <> None.
  Proof.
    intros Hf. unfold call_type.
    destruct (tc_names ctx f) as [[] |] eqn:En, (prim_named f); try discriminate;
      destruct (resolveb _ _ _ _ _ _ _) as [s args ra c | [] |] eqn:Eres; try discriminate.
    all: unfold resolved_type;
      pose proof (call_result_defined ctx f cargs spread s args ra c Hf Eres) as Hr;
      destruct (call_result _ _ _ _ _) as [[] |]; [| congruence | congruence];
      destruct (fun_arg_errors _ _ _ _ _ _ _); congruence.
  Qed.
End CallDefined.
