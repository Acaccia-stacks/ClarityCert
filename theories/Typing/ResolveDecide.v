(** * Deciding overload resolution

    Overload resolution ([resolves], [Typing.Instantiation]) computed and
    proved equal to the relation: for each candidate, the call's
    arguments split into its fixed arguments and its rest arguments or
    spread, each choice of a definition for the function arguments, and
    the least instantiation of the candidate for them ([leastb]); then
    the one pair of a candidate and a choice that admits the call, or
    none, or two (spec 2.6.2). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastFixpoint
  Typing.LeastSizes
  Typing.LeastDecide.

(** ** Splitting the call, and choosing the definitions

    A candidate splits the call's arguments one way at most
    ([split_call]): with no rest parameter, all of them are fixed; with
    one, the first as many as its parameters are, and the others are its
    rest arguments, which must be values, or a spread follows them.
    [split_callb] computes that split ([split_callb_spec]).

    A function argument is given by every definition of the function it
    names, and one is chosen ([choose]); every other argument is taken
    as it is. [choices] lists every way to choose, one definition per
    function argument ([choices_spec]): as many as the product of the
    numbers of definitions. *)

(** The types of rest arguments that are all values, or [None]. *)
Definition rest_values (cs : list call_arg) : option (list ty) :=
  fold_right (fun c acc =>
                match c, acc with
                | CallValue t, Some ts => Some (t :: ts)
                | _, _ => None
                end) (Some []) cs.

Lemma rest_values_spec (cs : list call_arg) (ts : list ty) :
  rest_values cs = Some ts <-> map CallValue ts = cs.
Proof.
  revert ts. induction cs as [| c cs IH]; intros ts.
  - cbn. split; [intros [= <-]; reflexivity | destruct ts; [reflexivity | discriminate]].
  - change (rest_values (c :: cs))
      with (match c, rest_values cs with
            | CallValue t, Some ts => Some (t :: ts)
            | _, _ => None
            end).
    split.
    + (* A value, and the others are values. *)
      destruct c as [t | | | |]; try (cbn; intros H; discriminate H).
      destruct (rest_values cs) as [us |] eqn:E; [| intros H; discriminate H].
      intros [= <-]. cbn. f_equal. now apply IH.
    + intros H. destruct ts as [| t ts]; [discriminate |]. cbn in H.
      injection H as <- Hts. apply IH in Hts. now rewrite Hts.
Qed.

(** Rest arguments given as values have one list of types. *)
Lemma map_call_value_inj (ts us : list ty) : map CallValue ts = map CallValue us -> ts = us.
Proof.
  revert us. induction ts as [| t ts IH]; intros [| u us] H; try discriminate H; [reflexivity |].
  injection H as -> H. f_equal. now apply IH.
Qed.

(** The candidate's fixed arguments and its rest arguments or spread,
    or [None] when it cannot split the call:
    - no rest parameter and no spread: every argument is fixed;
    - a rest parameter and no spread: more arguments than parameters,
      the extra ones values;
    - a rest parameter and a spread: every argument is fixed, and the
      spread fills the rest parameter;
    - a spread and no rest parameter: no split. *)
Definition split_callb (s : signature) (cargs : list call_arg) (spread : option ty)
    : option (list call_arg * option rest_args) :=
  let k := length (sg_params s) in
  match sg_rest s, spread with
  | None, None => Some (cargs, None)
  | Some _, None =>
      if Nat.ltb k (length cargs) then
        match rest_values (skipn k cargs) with
        | Some ts => Some (firstn k cargs, Some (RestArgs ts))
        | None => None
        end
      else None
  | Some _, Some t => Some (cargs, Some (RestSpread t))
  | None, Some _ => None
  end.

Lemma split_callb_spec (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed : list call_arg) (ra : option rest_args) :
  split_call s cargs spread fixed ra <-> split_callb s cargs spread = Some (fixed, ra).
Proof.
  unfold split_call, split_callb.
  destruct (sg_rest s) as [r |], spread as [t |]; cbv zeta.
  - split; [intros [-> ->]; reflexivity | intros [= <- <-]; split; reflexivity].
  - destruct (Nat.ltb_spec (length (sg_params s)) (length cargs)) as [Hlt | Hge].
    + destruct (rest_values (skipn (length (sg_params s)) cargs)) as [ts |] eqn:E.
      * apply rest_values_spec in E. split.
        -- intros (_ & -> & ts' & Hts' & ->). rewrite <- E in Hts'.
           apply map_call_value_inj in Hts' as ->. reflexivity.
        -- intros [= <- <-]. split; [exact Hlt | split; [reflexivity |]].
           exists ts. split; [exact E | reflexivity].
      * split; [| discriminate]. intros (_ & _ & ts & Hts & _).
        apply rest_values_spec in Hts. congruence.
    + split; [intros (Hlt & _); lia | discriminate].
  - split; [contradiction | discriminate].
  - split; [intros [-> ->]; reflexivity | intros [= <- <-]; split; reflexivity].
Qed.

(** The ways to take one call argument: a function argument by each
    definition of the function it names, any other as it is. *)
Definition arg_choices (c : call_arg) : list arg :=
  match c with
  | CallValue t => [AValue t]
  | CallSize n => [ASize n]
  | CallType t => [AType t]
  | CallRef r => [ARef r]
  | CallFunction gs => map AFunction gs
  end.

Lemma arg_choices_spec (c : call_arg) (a : arg) : choose c a <-> In a (arg_choices c).
Proof.
  split.
  - intros []; cbn; try now left. apply in_map. assumption.
  - destruct c; cbn; try (intros [<- | []]; constructor).
    intros Ha. apply in_map_iff in Ha as (g & <- & Hg). now constructor.
Qed.

(** Every way to take the call arguments [cs], one definition per
    function argument. *)
Fixpoint choices (cs : list call_arg) : list (list arg) :=
  match cs with
  | [] => [[]]
  | c :: cs' => flat_map (fun a => map (cons a) (choices cs')) (arg_choices c)
  end.

Lemma choices_spec (cs : list call_arg) (args : list arg) :
  Forall2 choose cs args <-> In args (choices cs).
Proof.
  revert args. induction cs as [| c cs IH]; intros args; cbn.
  - split; [intros H; inversion H; now left | intros [<- | []]; constructor].
  - rewrite in_flat_map. split.
    + intros H. inversion H as [| ? a ? args' Hc Hcs]; subst.
      exists a. split; [now apply arg_choices_spec |].
      apply in_map. now apply IH.
    + intros (a & Ha & Hin). apply in_map_iff in Hin as (args' & <- & Hin).
      constructor; [now apply arg_choices_spec | now apply IH].
Qed.

Section SplitExamples.
Local Open Scope string_scope.

(** [(+ 1 2 3)] against [+] at [int], [(int int...) -> int]: one fixed
    argument and two rest arguments. *)
Example split_add :
  split_callb (rest_sig [SgInt] SgInt SgInt) [CallValue TInt; CallValue TInt; CallValue TInt] None
  = Some ([CallValue TInt], Some (RestArgs [TInt; TInt])).
Proof. reflexivity. Qed.

(** [(+ 1)]: a rest parameter needs at least one rest argument. *)
Example split_add_one :
  split_callb (rest_sig [SgInt] SgInt SgInt) [CallValue TInt] None = None.
Proof. reflexivity. Qed.

(** [(map f xs)], with [f] defined at [int] and at [uint]: two ways to
    take the arguments, one per definition of [f]. *)
Example choices_map :
  let f_int := fixed_sig [SgInt] SgInt in
  let f_uint := fixed_sig [SgUInt] SgUInt in
  choices [CallFunction [f_int; f_uint]; CallValue (TList (SLit 3) TInt)]
  = [[AFunction f_int; AValue (TList (SLit 3) TInt)];
     [AFunction f_uint; AValue (TList (SLit 3) TInt)]].
Proof. reflexivity. Qed.

End SplitExamples.

(** ** The outcome, computed

    A pair of a candidate and a choice of definitions admits the call
    when the candidate splits the call and has a least instantiation for
    the arguments ([admits_with]). [admitting] lists each such pair, with
    the split's rest arguments and the instantiation [leastb] finds, and
    [resolveb] reads the outcome off the list (2.6.2):
    - no pair: no candidate admits the call, a type error, and an arity
      mismatch too when no candidate accepts that many arguments
      ([arity_ok]);
    - every pair the same candidate with the same arguments: the call
      resolves to it;
    - two different pairs: an ambiguity error.
    The list can hold one pair twice, when a candidate or a definition is
    given twice, so pairs are compared, not counted. *)

Lemma arg_eq_dec (a b : arg) : {a = b} + {a <> b}.
Proof.
  decide equality;
    solve [ apply ty_eq_dec | apply N.eq_dec | apply (ref_kind_eq_dec ty_eq_dec)
          | apply signature_eq_dec ].
Defined.

Section Resolve.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_resultb : signature -> subst -> option ty.

  (** Each candidate of [cands], each choice of definitions for the
      function arguments, that admits the call: the candidate, the
      arguments, the rest arguments or spread, and the instantiation. *)
  Definition admitting (cands : list signature) (cargs : list call_arg) (spread : option ty)
      : list (signature * list arg * option rest_args * subst) :=
    flat_map (fun s =>
                match split_callb s cargs spread with
                | Some (fixed, ra) =>
                    flat_map (fun args =>
                                match leastb defs conforms serialized_size inst_resultb s args ra with
                                | Some c => [(s, args, ra, c)]
                                | None => []
                                end) (choices fixed)
                | None => []
                end) cands.

  (** The admitting pair [p] is the candidate [s] with the arguments
      [args]. *)
  Definition same_choice (s : signature) (args : list arg)
      (p : signature * list arg * option rest_args * subst) : bool :=
    let '(s', args', _, _) := p in
    if signature_eq_dec s s' then if list_eq_dec arg_eq_dec args args' then true else false
    else false.

  (** The outcome of resolving the call against [cands]. *)
  Definition resolveb (cands : list signature) (cargs : list call_arg) (spread : option ty)
      : outcome :=
    match admitting cands cargs spread with
    | [] => NoneAdmits (negb (existsb (fun s => arity_ok s cargs spread) cands))
    | (s, args, ra, c) :: rest =>
        if forallb (same_choice s args) rest then Resolved s args ra c else Ambiguous
    end.
End Resolve.

(** ** The computed outcome is one the relation gives

    [admitting] lists exactly the pairs that admit the call: each pair
    it lists admits it with the instantiation found ([admitting_sound],
    by [leastb_sound]), and each pair that admits it is listed, with an
    instantiation that agrees on the candidate's variables
    ([admitting_complete], by [leastb_complete]). So the outcome
    [resolveb] reads off the list is one [resolves] gives
    ([resolveb_sound]): an empty list means no pair admits the call, and
    a pair different from the first means two do. Both directions are
    needed even for soundness: [Resolved] and [NoneAdmits] each say
    something of every pair, listed or not.

    The premises are those of [leastb]: each candidate's parameters are
    simple and its references bind no kind variable ([cands_ok]), and so
    are the parameters of each definition a function argument names,
    which have no element type values ([fun_args_ok]). *)

(** A candidate's fixed arguments are among the call's. *)
Lemma split_callb_incl (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed : list call_arg) (ra : option rest_args) :
  split_callb s cargs spread = Some (fixed, ra) -> incl fixed cargs.
Proof.
  unfold split_callb. destruct (sg_rest s) as [r |], spread as [t |]; cbv zeta;
    try (intros H; discriminate H); try (intros [= <- _]; apply incl_refl).
  destruct (Nat.ltb _ _); [| intros H; discriminate H].
  destruct (rest_values _); [| intros H; discriminate H].
  intros [= <- _] c Hc. rewrite <- (firstn_skipn (length (sg_params s)) cargs).
  apply in_app_iff. now left.
Qed.

(** A definition chosen for a function argument is one the call gives
    for it. *)
Lemma chosen_function (cs : list call_arg) (args : list arg) (g : signature) :
  Forall2 choose cs args -> In (AFunction g) args ->
  exists gs, In (CallFunction gs) cs /\ In g gs.
Proof.
  induction 1 as [| c a cs args Hc _ IH]; [intros [] |]. intros [-> | Hin].
  - inversion Hc as [| | | | gs g' Hg]; subst. exists gs. split; [now left | exact Hg].
  - destruct (IH Hin) as (gs & Hgs & Hg). exists gs. split; [now right | exact Hg].
Qed.

(** A [false] in [forallb] is some element's. *)
Lemma forallb_false_In {A : Type} (f : A -> bool) (l : list A) :
  forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [| x l IH]; [discriminate |]. cbn. destruct (f x) eqn:Ex; cbn.
  - intros H. destruct (IH H) as (y & Hy & Ey). exists y. split; [now right | exact Ey].
  - intros _. exists x. split; [now left | exact Ex].
Qed.

(** Each candidate's parameters are simple, and its references bind no
    kind variable. *)
Definition cands_ok (cands : list signature) : Prop :=
  forall s, In s cands -> simple_params s = true /\ no_kind_in_refs s = true.

(** Each definition a function argument names has simple parameters and
    no element type values. *)
Definition fun_args_ok (cargs : list call_arg) : Prop :=
  forall gs g, In (CallFunction gs) cargs -> In g gs ->
               simple_params g = true /\ no_elem_values g = true.

Section ResolveSound.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [leastb_sound] and [leastb_complete]: [conforms]
      is a parameter, which the host provides ([Host.Abi]);
      [inst_resultb] computes [inst_result], and an instance's result
      depends only on the definition's variables, grows with its
      substitution, and exists, [≤s]-below, under a substitution
      [≤s]-below: properties of result type inference (2.6.4), which
      typing provides. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.
  Hypothesis inst_result_mono : forall g sb1 sb2 r1 r2,
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g) ->
    inst_result g sb1 r1 -> inst_result g sb2 r2 -> subwb r1 r2 = true.
  Hypothesis inst_result_s : forall g sb1 sb2 r2,
    (forall v, In v (fixed_vars g ++ used_vars g) -> var_below_s sb1 sb2 v) ->
    inst_result g sb2 r2 -> exists r1, inst_result g sb1 r1 /\ subsb r1 r2 = true.

  Local Abbreviation admittingb := (admitting defs conforms serialized_size inst_resultb).
  Local Abbreviation admits_w := (admits_with defs conforms serialized_size inst_result).

  (** A listed pair admits the call, with the instantiation found. *)
  Lemma admitting_sound (cands : list signature) (cargs : list call_arg) (spread : option ty)
      (s : signature) (args : list arg) (ra : option rest_args) (c : subst) :
    cands_ok cands -> fun_args_ok cargs ->
    In (s, args, ra, c) (admittingb cands cargs spread) ->
    In s cands /\ admits_w s cargs spread args ra c.
  Proof.
    intros Hc Hf Hin. unfold admitting in Hin. apply in_flat_map in Hin as (s0 & Hs0 & Hin).
    destruct (split_callb s0 cargs spread) as [[fixed ra0] |] eqn:Es; [| contradiction].
    apply in_flat_map in Hin as (args0 & Hch & Hin).
    destruct (leastb defs conforms serialized_size inst_resultb s0 args0 ra0) as [c0 |] eqn:El;
      [| contradiction].
    destruct Hin as [[= <- <- <- <-] | []].
    apply choices_spec in Hch. destruct (Hc s0 Hs0) as [Hsimple Hk].
    split; [exact Hs0 |]. exists fixed. split; [now apply split_callb_spec |].
    split; [exact Hch |].
    apply (leastb_sound defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
             inst_result_spec inst_result_local inst_result_mono s0 args0 ra0 c0 Hsimple Hk);
      [| exact El].
    intros g Hg. destruct (chosen_function fixed args0 g Hch Hg) as (gs & Hgs & Hgin).
    exact (proj1 (Hf gs g (split_callb_incl s0 cargs spread fixed ra0 Es _ Hgs) Hgin)).
  Qed.

  (** A pair that admits the call is listed, with an instantiation that
      agrees with the pair's on the candidate's variables. *)
  Lemma admitting_complete (cands : list signature) (cargs : list call_arg) (spread : option ty)
      (s : signature) (args : list arg) (ra : option rest_args) (sb : subst) :
    cands_ok cands -> fun_args_ok cargs ->
    In s cands -> admits_w s cargs spread args ra sb ->
    exists c, In (s, args, ra, c) (admittingb cands cargs spread)
              /\ same_on c sb (fixed_vars s ++ used_vars s).
  Proof.
    intros Hc Hf Hs (fixed & Hsplit & Hch & Hl). apply split_callb_spec in Hsplit.
    destruct (Hc s Hs) as [Hsimple Hk].
    destruct (leastb_complete defs conforms serialized_size inst_result inst_resultb
                conforms_sub_trait inst_result_spec inst_result_local inst_result_s
                s args ra sb Hsimple Hk) as (c & E & Hsame); [| exact Hl |].
    { intros g Hg. destruct (chosen_function fixed args g Hch Hg) as (gs & Hgs & Hgin).
      exact (Hf gs g (split_callb_incl s cargs spread fixed ra Hsplit _ Hgs) Hgin). }
    exists c. split; [| exact Hsame].
    unfold admitting. apply in_flat_map. exists s. split; [exact Hs |]. rewrite Hsplit.
    apply in_flat_map. exists args. split; [now apply choices_spec |]. rewrite E. now left.
  Qed.

  (** The computed outcome is one the relation gives. *)
  Theorem resolveb_sound (cands : list signature) (cargs : list call_arg) (spread : option ty) :
    cands_ok cands -> fun_args_ok cargs ->
    resolves defs conforms serialized_size inst_result cands cargs spread
      (resolveb defs conforms serialized_size inst_resultb cands cargs spread).
  Proof.
    intros Hc Hf. unfold resolveb.
    destruct (admittingb cands cargs spread) as [| [[[s args] ra] c] rest] eqn:E.
    - (* No pair is listed, so none admits the call. *)
      apply R_none. intros s args ra sb Hs Hadm.
      destruct (admitting_complete cands cargs spread s args ra sb Hc Hf Hs Hadm) as (c & Hin & _).
      rewrite E in Hin. exact Hin.
    - destruct (admitting_sound cands cargs spread s args ra c Hc Hf) as [Hs Hadm];
        [rewrite E; now left |].
      destruct (forallb (same_choice s args) rest) eqn:Ef.
      + (* Every listed pair is the first, so every pair that admits the
           call is. *)
        apply R_resolved; [exact Hs | exact Hadm |].
        intros s' args' ra' sb' Hs' Hadm'.
        destruct (admitting_complete cands cargs spread s' args' ra' sb' Hc Hf Hs' Hadm')
          as (c' & Hin & _).
        rewrite E in Hin. destruct Hin as [Heq | Hin].
        * injection Heq as -> -> _ _. split; reflexivity.
        * rewrite forallb_forall in Ef. specialize (Ef _ Hin). unfold same_choice in Ef.
          destruct (signature_eq_dec s s') as [-> |]; [| discriminate Ef].
          destruct (list_eq_dec arg_eq_dec args args') as [-> |]; [| discriminate Ef].
          split; reflexivity.
      + (* A listed pair differs from the first: two admit the call. *)
        destruct (forallb_false_In _ _ Ef) as ([[[s' args'] ra'] c'] & Hin & Ep).
        destruct (admitting_sound cands cargs spread s' args' ra' c' Hc Hf) as [Hs' Hadm'];
          [rewrite E; now right |].
        apply (R_ambiguous _ _ _ _ _ _ _ s args ra c s' args' ra' c' Hs Hadm Hs' Hadm').
        intros Heq. injection Heq as <- <-. unfold same_choice in Ep.
        destruct (signature_eq_dec s s) as [_ | Hne]; [| now apply Hne].
        destruct (list_eq_dec arg_eq_dec args args) as [_ | Hne]; [discriminate Ep | now apply Hne].
  Qed.
End ResolveSound.

(** ** The relation gives one outcome

    Two outcomes of [resolves] for the same call agree ([outcome_agree],
    [resolves_agree]):
    - the call resolves to one candidate with one choice of definitions,
      since each outcome says every pair that admits the call is its
      own; the rest arguments are the candidate's one split of the call
      ([split_call_unique]), and the instantiations agree on the
      candidate's variables, both being least ([least_unique]);
    - the arity flag of [NoneAdmits] is computed from the candidates;
    - an outcome that a pair admits the call, or two, excludes one that
      none does, and two pairs exclude one.
    The instantiation is determined only on the candidate's variables:
    a substitution says nothing of the others. With soundness, every
    outcome the relation gives agrees with the computed one
    ([resolveb_complete]). This needs only the hypotheses of
    [least_unique]. *)

(** Two outcomes agree: the same candidate, arguments and rest
    arguments, with instantiations that agree on the candidate's
    variables; the same error. *)
Definition outcome_agree (o1 o2 : outcome) : Prop :=
  match o1, o2 with
  | Resolved s1 args1 ra1 sb1, Resolved s2 args2 ra2 sb2 =>
      s1 = s2 /\ args1 = args2 /\ ra1 = ra2 /\ same_on sb1 sb2 (fixed_vars s1 ++ used_vars s1)
  | NoneAdmits b1, NoneAdmits b2 => b1 = b2
  | Ambiguous, Ambiguous => True
  | _, _ => False
  end.

(** A candidate splits a call one way. *)
Lemma split_call_unique (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed1 fixed2 : list call_arg) (ra1 ra2 : option rest_args) :
  split_call s cargs spread fixed1 ra1 -> split_call s cargs spread fixed2 ra2 ->
  fixed1 = fixed2 /\ ra1 = ra2.
Proof.
  intros H1 H2. apply split_callb_spec in H1, H2. rewrite H1 in H2.
  injection H2 as -> ->. split; reflexivity.
Qed.

(** The definitions chosen for a call's function arguments meet
    [fun_args_ok]'s premises. *)
Lemma chosen_ok (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed : list call_arg) (ra : option rest_args) (args : list arg) :
  fun_args_ok cargs -> split_call s cargs spread fixed ra -> Forall2 choose fixed args ->
  forall g, In (AFunction g) args -> simple_params g = true /\ no_elem_values g = true.
Proof.
  intros Hf Hsplit Hch g Hg. apply split_callb_spec in Hsplit.
  destruct (chosen_function fixed args g Hch Hg) as (gs & Hgs & Hgin).
  exact (Hf gs g (split_callb_incl s cargs spread fixed ra Hsplit _ Hgs) Hgin).
Qed.

Section ResolveUnique.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [least_unique]: [conforms] is a parameter, which
      the host provides ([Host.Abi]); [inst_resultb] computes
      [inst_result], and an instance's result depends only on the
      definition's variables: properties of result type inference
      (2.6.4), which typing provides. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  Theorem resolves_agree (cands : list signature) (cargs : list call_arg) (spread : option ty)
      (o1 o2 : outcome) :
    cands_ok cands -> fun_args_ok cargs ->
    resolves defs conforms serialized_size inst_result cands cargs spread o1 ->
    resolves defs conforms serialized_size inst_result cands cargs spread o2 ->
    outcome_agree o1 o2.
  Proof.
    intros Hc Hf H1 H2.
    destruct H1 as [s1 a1 r1 sb1 Hs1 Ha1 Hu1 | Hn1 | sA aA rA sbA sB aB rB sbB HsA HaA HsB HaB Hne];
      destruct H2 as [s2 a2 r2 sb2 Hs2 Ha2 Hu2 | Hn2 | sC aC rC sbC sD aD rD sbD HsC HaC HsD HaD Hne'];
      cbn [outcome_agree].
    - (* Both resolve: to the same pair, which splits the call one way,
         at instantiations that are both least. *)
      destruct (Hu1 s2 a2 r2 sb2 Hs2 Ha2) as [-> ->].
      destruct Ha1 as (f1 & Sp1 & Ch1 & L1), Ha2 as (f2 & Sp2 & Ch2 & L2).
      destruct (split_call_unique s1 cargs spread f1 f2 r1 r2 Sp1 Sp2) as [<- <-].
      split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
      destruct (Hc s1 Hs1) as [Hsimple Hk].
      apply (least_unique defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
               inst_result_spec inst_result_local s1 a1 r1 sb1 sb2 Hsimple Hk); [| exact L1 | exact L2].
      intros g Hg. exact (proj1 (chosen_ok s1 cargs spread f1 r1 a1 Hf Sp1 Ch1 g Hg)).
    - exact (Hn2 s1 a1 r1 sb1 Hs1 Ha1).
    - (* Two pairs admit the call, and each is the one it resolves to. *)
      apply Hne'. destruct (Hu1 _ _ _ _ HsC HaC) as [-> ->].
      destruct (Hu1 _ _ _ _ HsD HaD) as [-> ->]. reflexivity.
    - exact (Hn1 s2 a2 r2 sb2 Hs2 Ha2).
    - reflexivity.
    - exact (Hn1 sC aC rC sbC HsC HaC).
    - apply Hne. destruct (Hu2 _ _ _ _ HsA HaA) as [-> ->].
      destruct (Hu2 _ _ _ _ HsB HaB) as [-> ->]. reflexivity.
    - exact (Hn2 sA aA rA sbA HsA HaA).
    - exact I.
  Qed.
End ResolveUnique.

Section ResolveComplete.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [resolveb_sound], for the reasons given there. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.
  Hypothesis inst_result_mono : forall g sb1 sb2 r1 r2,
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g) ->
    inst_result g sb1 r1 -> inst_result g sb2 r2 -> subwb r1 r2 = true.
  Hypothesis inst_result_s : forall g sb1 sb2 r2,
    (forall v, In v (fixed_vars g ++ used_vars g) -> var_below_s sb1 sb2 v) ->
    inst_result g sb2 r2 -> exists r1, inst_result g sb1 r1 /\ subsb r1 r2 = true.

  (** Every outcome the relation gives agrees with the computed one. *)
  Corollary resolveb_complete (cands : list signature) (cargs : list call_arg)
      (spread : option ty) (o : outcome) :
    cands_ok cands -> fun_args_ok cargs ->
    resolves defs conforms serialized_size inst_result cands cargs spread o ->
    outcome_agree o (resolveb defs conforms serialized_size inst_resultb cands cargs spread).
  Proof.
    intros Hc Hf H.
    exact (resolves_agree defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
             inst_result_spec inst_result_local cands cargs spread _ _ Hc Hf H
             (resolveb_sound defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
                inst_result_spec inst_result_local inst_result_mono inst_result_s
                cands cargs spread Hc Hf)).
  Qed.
End ResolveComplete.

(** ** The premises, for primitives

    The premises of resolution hold of every primitive: its signatures
    are the candidates of a call of it ([prim_cands_ok]), and they are
    the definitions a function argument naming it gives
    ([prim_fun_args_ok]), as [int-to-ascii] in
    [(map int-to-ascii xs)]: those that can be named at the function
    parameter's number of parameters, some of its signatures (2.6.2).
    Each is checked over every primitive ([prim_sigs_simple_params],
    [prim_sigs_no_kind_in_refs], [prim_sigs_no_elem_values]). *)

(** A boolean check over every primitive holds of each of its
    signatures. *)
Lemma prim_sigs_check (f : signature -> bool) (p : prim) (s : signature) :
  forallb (fun p => forallb f (prim_sigs p)) all_prims = true ->
  In s (prim_sigs p) -> f s = true.
Proof.
  intros H Hs. rewrite forallb_forall in H. specialize (H p (all_prims_complete p)).
  rewrite forallb_forall in H. exact (H s Hs).
Qed.

Lemma prim_cands_ok (p : prim) : cands_ok (prim_sigs p).
Proof.
  intros s Hs. split.
  - exact (prim_sigs_check simple_params p s prim_sigs_simple_params Hs).
  - exact (prim_sigs_check no_kind_in_refs p s prim_sigs_no_kind_in_refs Hs).
Qed.

(** A call whose function arguments each name a primitive, by some of
    its signatures. *)
Lemma prim_fun_args_ok (cargs : list call_arg) :
  (forall gs, In (CallFunction gs) cargs -> exists q, incl gs (prim_sigs q)) ->
  fun_args_ok cargs.
Proof.
  intros H gs g Hgs Hg. destruct (H gs Hgs) as (q & Hq). specialize (Hq g Hg). split.
  - exact (prim_sigs_check simple_params q g prim_sigs_simple_params Hq).
  - exact (prim_sigs_check no_elem_values q g prim_sigs_no_elem_values Hq).
Qed.

Section ResolveExamples.
Local Open Scope string_scope.

#[local] Definition no_defs : trait_defs := fun _ => None.
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.
#[local] Definition no_size : ty -> N := fun _ => 0%N.

(** A primitive's result: its result type under the substitution. *)
#[local] Definition prim_resultb (g : signature) (sb : subst) : option ty :=
  match stated_result g with Some t => apply_ty no_size sb None t | None => None end.

(** A function [f] defined at [int] and at [uint], each returning its
    argument's type. *)
#[local] Definition f_int : signature := fixed_sig [SgInt] SgInt.
#[local] Definition f_uint : signature := fixed_sig [SgUInt] SgUInt.

(** The definition chosen for [f], and [U], when the call resolves. *)
#[local] Definition chosen (o : outcome) : option (list arg * option ty) :=
  match o with
  | Resolved _ args _ c => Some (firstn 1 args, sb_types c "U")
  | _ => None
  end.

(** [(map f xs)] with [xs : (list 3 int)]: [f] is named at [int], which
    only its [int] definition admits, so the call resolves to it, with
    [U := int]. *)
Example resolve_map_int :
  chosen (resolveb no_defs none_conform no_size prim_resultb (seq_sigs SqMap)
            [CallFunction [f_int; f_uint]; CallValue (TList (SLit 3) TInt)] None)
  = Some ([AFunction f_int], Some TInt).
Proof. vm_compute. reflexivity. Qed.

(** [(map f xs)] with [xs : (list 0 never)]: [f] is named at [never],
    which both definitions admit: an ambiguity error, as
    [(map int-to-ascii (list))] is (2.6.2). *)
Example resolve_map_never :
  resolveb no_defs none_conform no_size prim_resultb (seq_sigs SqMap)
    [CallFunction [f_int; f_uint]; CallValue (TList (SLit 0) TNever)] None
  = Ambiguous.
Proof. vm_compute. reflexivity. Qed.

(** [(map g xs)] with [g] defined only at [uint] and [xs : (list 3 int)]:
    no definition admits [int], so no candidate admits the call, a type
    error; [map] accepts two arguments, so it is not an arity
    mismatch. *)
Example resolve_map_none :
  resolveb no_defs none_conform no_size prim_resultb (seq_sigs SqMap)
    [CallFunction [f_uint]; CallValue (TList (SLit 3) TInt)] None
  = NoneAdmits false.
Proof. vm_compute. reflexivity. Qed.

(** [(+ 1 2)]: the [int] member of [+] admits it, and the [uint] member
    does not. *)
Example resolve_add_int :
  match resolveb no_defs none_conform no_size prim_resultb (arith_sigs ArAdd)
          [CallValue TInt; CallValue TInt] None with
  | Resolved s _ _ _ => s = rest_sig [SgInt] SgInt SgInt
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** [(+ (panic) (panic))]: both members admit two [never] arguments,
    an ambiguity error (2.6.2). *)
Example resolve_add_never :
  resolveb no_defs none_conform no_size prim_resultb (arith_sigs ArAdd)
    [CallValue TNever; CallValue TNever] None = Ambiguous.
Proof. vm_compute. reflexivity. Qed.

(** [(+ 1)]: no member accepts one argument, a type error that is also
    an arity mismatch. *)
Example resolve_add_one :
  resolveb no_defs none_conform no_size prim_resultb (arith_sigs ArAdd)
    [CallValue TInt] None = NoneAdmits true.
Proof. vm_compute. reflexivity. Qed.

End ResolveExamples.
