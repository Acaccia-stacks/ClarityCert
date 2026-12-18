(** * Typing judgments

    Typing of expressions and definitions on instances (spec 2.5, 2.6.4):
    [let], [match], [and]/[or], [return], constructors, tuple access,
    [contract-call?] and [contract-call-raw?],
    [as-contract?]/[restrict-assets?], [as]; how [never] operands are
    typed (2.3.3); result type inference; value and intermediate size
    limits. *)

From ClarityCert Require Import
  Common.Base
  Common.Limits
  Syntax.Types
  Syntax.Ast
  Host.Abi
  Syntax.Principals
  Typing.Elaborate
  Typing.Subtyping
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastDecide
  Typing.ResolveDecide
  Typing.Macros
  Primitives.Signatures.

(** ** The signature of a contract function

    A call of a function of the contract is resolved as a call of a
    primitive is, against its definitions' signatures (2.6.2). A
    definition's signature is built from its elaborated parameter types
    ([def_sig]):
    - a type becomes a signature type ([sig_of_ty]): the same
      constructors, a size a numeral or a size variable, a type
      variable a type variable. The internal contract-literal type has
      no signature type: it cannot be written in source (2.3.1), so no
      declared type has it, and a signature with it is not built;
    - each parameter is a value of its type, or a reference of its kind
      (2.3.7), and a rest parameter keeps its type (2.6.5);
    - the result is inferred per instance (2.6.4), named by the
      function ([RInferred]);
    - a contract function has no conditions: those are the primitives'
      (chapter 3).
    A contract function has no sequence kind variable (3.3) and no size
    arithmetic, so its signature meets the premises of the decision
    procedures ([def_sig_premises]): simple parameters
    ([simple_params]) and no kind variable in a reference
    ([no_kind_in_refs]). *)

(** A size: a numeral or a size variable. *)
Definition sig_of_size (n : size) : sig_size :=
  match n with
  | SLit k => SzLit k
  | SVar x => SzVar x
  end.

(** A type, constructor by constructor; [None] when it has the
    contract-literal type. *)
Fixpoint sig_of_ty (t : ty) : option sig_ty :=
  match t with
  | TInt => Some SgInt
  | TUInt => Some SgUInt
  | TBool => Some SgBool
  | TPrincipal => Some SgPrincipal
  | TNever => Some SgNever
  | TBuff n => Some (SgBuff (sig_of_size n))
  | TAscii n => Some (SgAscii (sig_of_size n))
  | TUtf8 n => Some (SgUtf8 (sig_of_size n))
  | TList n u => option_map (SgList (sig_of_size n)) (sig_of_ty u)
  | TOptional u => option_map SgOptional (sig_of_ty u)
  | TResponse u e =>
      match sig_of_ty u, sig_of_ty e with
      | Some a, Some b => Some (SgResponse a b)
      | _, _ => None
      end
  | TTuple fields =>
      option_map SgTuple
        ((fix go (fs : list (string * ty)) : option (list (string * sig_ty)) :=
            match fs with
            | [] => Some []
            | (x, u) :: rest =>
                match sig_of_ty u, go rest with
                | Some a, Some l => Some ((x, a) :: l)
                | _, _ => None
                end
            end) fields)
  | TTrait x => Some (SgTrait x)
  | TContract _ => None
  | TVar x => Some (SgVar x)
  end.

(** [f] of each element, when every one has one. *)
Fixpoint all_some {A B : Type} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | a :: rest =>
      match f a, all_some f rest with
      | Some b, Some bs => Some (b :: bs)
      | _, _ => None
      end
  end.

Lemma all_some_In {A B : Type} (f : A -> option B) (l : list A) (bs : list B) (b : B) :
  all_some f l = Some bs -> In b bs -> exists a, In a l /\ f a = Some b.
Proof.
  revert bs. induction l as [| a l IH]; intros bs H Hb; cbn in H.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [b' |] eqn:Ea; [| discriminate].
    destruct (all_some f l) as [bs' |] eqn:El; [| discriminate].
    injection H as <-. destruct Hb as [<- | Hb].
    + exists a. split; [now left | exact Ea].
    + destruct (IH bs' eq_refl Hb) as (a' & Ha' & E). exists a'. split; [now right | exact E].
Qed.

(** A reference kind, its types translated. *)
Definition sig_of_ref (r : ref_kind ty) : option (ref_kind sig_ty) :=
  match r with
  | RVar t => option_map RVar (sig_of_ty t)
  | RMap k v =>
      match sig_of_ty k, sig_of_ty v with
      | Some a, Some b => Some (RMap a b)
      | _, _ => None
      end
  | RFungibleToken => Some RFungibleToken
  | RNonFungibleToken t => option_map RNonFungibleToken (sig_of_ty t)
  | REvent t => option_map REvent (sig_of_ty t)
  | RFunction qs res =>
      match all_some sig_of_ty qs, sig_of_ty res with
      | Some qs', Some res' => Some (RFunction qs' res')
      | _, _ => None
      end
  end.

(** A parameter: a value of its type, or a reference of its kind. *)
Definition sig_of_param (p : param_kind ty) : option sig_param :=
  match p with
  | PTy t => option_map PValue (sig_of_ty t)
  | PRef r => option_map PReference (sig_of_ref r)
  end.

(** The signature of the contract function [f], with the parameters
    [params] and the rest parameter [rest]. *)
Definition def_sig (f : string) (params : list (param_kind ty)) (rest : option ty)
    : option signature :=
  match all_some sig_of_param params,
        match rest with Some t => option_map Some (sig_of_ty t) | None => Some None end with
  | Some ps, Some r =>
      Some {| sg_params := ps; sg_rest := r; sg_result := RInferred f; sg_conds := [] |}
  | _, _ => None
  end.

(** A signature type a contract function can have: its sizes numerals
    or variables, and no sequence kind variable. *)
Definition plain (u : sig_ty) : Prop :=
  simple_ty u = true /\ forall x, ~ In (VKind x) (ty_vars u).

Lemma sig_of_size_plain (n : size) :
  simple_size (sig_of_size n) = true /\ forall x, ~ In (VKind x) (size_vars (sig_of_size n)).
Proof.
  destruct n; cbn; split; try reflexivity; intros y H;
    [destruct H | destruct H as [H | []]; discriminate].
Qed.

Lemma sig_of_ty_plain (t : ty) (u : sig_ty) : sig_of_ty t = Some u -> plain u.
Proof.
  revert t u. apply (ty_ind (fun t => forall u, sig_of_ty t = Some u -> plain u)).
  (* No component. *)
  1-5: intros u [= <-]; split; [reflexivity | intros x []].
  (* Buffers and strings: as their size. *)
  1-3: intros n u [= <-]; exact (sig_of_size_plain n).
  - (* Lists: the bound and the element type. *)
    intros n t IH u H. cbn in H. destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate].
    injection H as <-. destruct (IH a eq_refl) as (Hs & Hk).
    destruct (sig_of_size_plain n) as [Hsn Hkn].
    split; [cbn; now rewrite Hsn, Hs |].
    intros x Hx. rewrite ty_vars_list in Hx. apply in_app_iff in Hx as [Hx | Hx];
      [exact (Hkn x Hx) | exact (Hk x Hx)].
  - intros t IH u H. cbn in H. destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate].
    injection H as <-. exact (IH a eq_refl).
  - intros t e IHt IHe u H. cbn in H.
    destruct (sig_of_ty t) as [a |] eqn:Et, (sig_of_ty e) as [b |] eqn:Ee; try discriminate.
    injection H as <-. destruct (IHt a eq_refl) as (Hs1 & Hk1).
    destruct (IHe b eq_refl) as (Hs2 & Hk2).
    split; [cbn; now rewrite Hs1, Hs2 |].
    intros x Hx. rewrite ty_vars_response in Hx. apply in_app_iff in Hx as [Hx | Hx];
      [exact (Hk1 x Hx) | exact (Hk2 x Hx)].
  - (* Tuples: field by field, with the induction hypothesis for each
       field type from [Forall]. *)
    intros fields IH u H. cbn [sig_of_ty] in H.
    destruct ((fix go (fs : list (string * ty)) : option (list (string * sig_ty)) :=
                 match fs with
                 | [] => Some []
                 | (x, u) :: rest =>
                     match sig_of_ty u, go rest with
                     | Some a, Some l => Some ((x, a) :: l)
                     | _, _ => None
                     end
                 end) fields) as [fs |] eqn:E; [| discriminate].
    injection H as <-. unfold plain. rewrite simple_ty_tuple, ty_vars_tuple.
    revert fs E. induction IH as [| [x t] fields Ht _ IHf]; intros fs E.
    + injection E as <-. split; [reflexivity | intros y []].
    + cbn [snd] in Ht. destruct (sig_of_ty t) as [a |] eqn:Et; [| discriminate].
      destruct ((fix go (fs : list (string * ty)) : option (list (string * sig_ty)) :=
                   match fs with
                   | [] => Some []
                   | (x, u) :: rest =>
                       match sig_of_ty u, go rest with
                       | Some a, Some l => Some ((x, a) :: l)
                       | _, _ => None
                       end
                   end) fields) as [l |] eqn:El; [| discriminate].
      injection E as <-. destruct (Ht a eq_refl) as (Hs & Hk).
      destruct (IHf l eq_refl) as (Hsl & Hkl).
      split; [cbn; now rewrite Hs, Hsl |].
      intros y Hy. cbn [fields_vars] in Hy. apply in_app_iff in Hy as [Hy | Hy];
        [exact (Hk y Hy) | exact (Hkl y Hy)].
  - intros x u [= <-]. split; [reflexivity | intros y []].
  - intros c u H. discriminate H.
  - intros x u [= <-]. split; [reflexivity |].
    intros y [H | []]. discriminate H.
Qed.

(** Each type of a translated reference kind is plain. *)
Lemma sig_of_ref_plain (r : ref_kind ty) (r' : ref_kind sig_ty) :
  sig_of_ref r = Some r' -> forall u, In u (ref_kind_tys r') -> plain u.
Proof.
  intros H u Hu. destruct r as [t | k v | | t | t | qs res]; cbn in H.
  - destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate]. injection H as <-.
    destruct Hu as [<- | []]. exact (sig_of_ty_plain t a E).
  - destruct (sig_of_ty k) as [a |] eqn:Ek, (sig_of_ty v) as [b |] eqn:Ev; try discriminate.
    injection H as <-. destruct Hu as [<- | [<- | []]];
      [exact (sig_of_ty_plain k a Ek) | exact (sig_of_ty_plain v b Ev)].
  - injection H as <-. destruct Hu.
  - destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate]. injection H as <-.
    destruct Hu as [<- | []]. exact (sig_of_ty_plain t a E).
  - destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate]. injection H as <-.
    destruct Hu as [<- | []]. exact (sig_of_ty_plain t a E).
  - destruct (all_some sig_of_ty qs) as [qs' |] eqn:Eq, (sig_of_ty res) as [b |] eqn:Er;
      try discriminate.
    injection H as <-. cbn [ref_kind_tys] in Hu. apply in_app_iff in Hu as [Hu | [<- | []]].
    + destruct (all_some_In sig_of_ty qs qs' u Eq Hu) as (t & _ & Et).
      exact (sig_of_ty_plain t u Et).
    + exact (sig_of_ty_plain res b Er).
Qed.

(** The signature of a contract function meets the premises of the
    decision procedures. *)
Theorem def_sig_premises (f : string) (params : list (param_kind ty)) (rest : option ty)
    (s : signature) :
  def_sig f params rest = Some s ->
  simple_params s = true /\ no_kind_in_refs s = true.
Proof.
  unfold def_sig. intros H.
  destruct (all_some sig_of_param params) as [ps |] eqn:Ep; [| discriminate].
  destruct (match rest with Some t => option_map Some (sig_of_ty t) | None => Some None end)
    as [r |] eqn:Er; [| discriminate].
  injection H as <-.
  (* Each parameter is a value of a plain type, or a reference whose
     types are plain. *)
  assert (Hq : forall q, In q ps ->
                 (exists u, q = PValue u /\ plain u)
                 \/ (exists r', q = PReference r' /\ forall u, In u (ref_kind_tys r') -> plain u)).
  { intros q Hq. destruct (all_some_In sig_of_param params ps q Ep Hq) as ([t | rk] & _ & E);
      cbn in E.
    - destruct (sig_of_ty t) as [u |] eqn:Et; [| discriminate]. injection E as <-.
      left. exists u. split; [reflexivity | exact (sig_of_ty_plain t u Et)].
    - destruct (sig_of_ref rk) as [r' |] eqn:Ek; [| discriminate]. injection E as <-.
      right. exists r'. split; [reflexivity | exact (sig_of_ref_plain rk r' Ek)]. }
  (* The rest parameter's type is plain. *)
  assert (Hr : forall u, r = Some u -> plain u).
  { intros u ->. destruct rest as [t |]; [| discriminate].
    destruct (sig_of_ty t) as [a |] eqn:Et; [| discriminate]. injection Er as ->.
    exact (sig_of_ty_plain t u Et). }
  (* Every parameter type is plain. *)
  assert (Hp : forall u, In u (param_tys {| sg_params := ps; sg_rest := r;
                                            sg_result := RInferred f; sg_conds := [] |}) ->
                         plain u).
  { intros u Hu. unfold param_tys in Hu. cbn [sg_params sg_rest] in Hu.
    apply in_app_iff in Hu as [Hu | Hu].
    - apply in_flat_map in Hu as (q & Hqin & Hu).
      destruct (Hq q Hqin) as [(u' & -> & Hu') | (r' & -> & Hr')].
      + destruct Hu as [<- | []]. exact Hu'.
      + exact (Hr' u Hu).
    - destruct r as [t |]; [| destruct Hu]. destruct Hu as [<- | []]. now apply Hr. }
  split.
  - unfold simple_params. apply forallb_forall. intros u Hu. exact (proj1 (Hp u Hu)).
  - (* A kind variable would be in the type of a reference. *)
    unfold no_kind_in_refs. apply forallb_forall. intros v Hv.
    destruct v as [x | x | x]; [reflexivity | reflexivity | exfalso].
    cbn [sg_params ref_vars] in Hv. apply in_app_iff in Hv as [Hv | Hv];
      apply in_flat_map in Hv as (q & Hqin & Hv);
      destruct (Hq q Hqin) as [(u & -> & _) | (r' & -> & Hr')];
      try (cbn in Hv; contradiction).
    + destruct r' as [t | k w | | t | t | qs res]; cbn in Hv; try contradiction.
      * exact (proj2 (Hr' t (or_introl eq_refl)) x Hv).
      * apply in_app_iff in Hv as [Hv | Hv].
        -- exact (proj2 (Hr' k (or_introl eq_refl)) x Hv).
        -- exact (proj2 (Hr' w (or_intror (or_introl eq_refl))) x Hv).
      * exact (proj2 (Hr' t (or_introl eq_refl)) x Hv).
    + destruct r' as [| | | | | qs res]; cbn in Hv; try contradiction.
      assert (Hres : In res (ref_kind_tys (RFunction qs res)))
        by (cbn; apply in_app_iff; right; now left).
      exact (proj2 (Hr' res Hres) x Hv).
Qed.

(** The candidates of a call of a contract function are its
    definitions' signatures, which meet resolution's premises. *)
Lemma def_cands_ok (cands : list signature) :
  (forall s, In s cands -> exists f params rest, def_sig f params rest = Some s) ->
  cands_ok cands.
Proof.
  intros H s Hs. destruct (H s Hs) as (f & params & rest & E).
  exact (def_sig_premises f params rest s E).
Qed.

(** A function argument names a primitive, by some of its signatures, or
    a contract function, by some of its definitions' signatures: either
    way, resolution's premises hold. *)
Lemma call_fun_args_ok (cargs : list call_arg) :
  (forall gs, In (CallFunction gs) cargs ->
     (exists q, incl gs (prim_sigs q))
     \/ (forall g, In g gs -> exists f params rest, def_sig f params rest = Some g)) ->
  fun_args_ok cargs.
Proof.
  intros H gs g Hgs Hg. destruct (H gs Hgs) as [Hp | Hd].
  - refine (prim_fun_args_ok [CallFunction gs] _ gs g (or_introl eq_refl) Hg).
    intros gs' [[= <-] | []]. exact Hp.
  - destruct (Hd g Hg) as (f & params & rest & E).
    exact (proj1 (def_sig_premises f params rest g E)).
Qed.

Section DefSigExamples.
Local Open Scope string_scope.

(** [(define-private (apply-buf (f (function ((buff N)) bool)) (x (buff N))) (f x))]:
    a function reference and a value, both at the size variable [N]. *)
Example def_sig_apply_buf :
  def_sig "apply-buf"
    [PRef (RFunction [TBuff (SVar "N")] TBool); PTy (TBuff (SVar "N"))] None
  = Some {| sg_params := [PReference (RFunction [SgBuff (SzVar "N")] SgBool);
                          PValue (SgBuff (SzVar "N"))];
            sg_rest := None; sg_result := RInferred "apply-buf"; sg_conds := [] |}.
Proof. reflexivity. Qed.

(** [(define-private (f (x int)) ...)] and [(define-private (g (x int)) ...)]:
    the same parameters, two signatures. *)
Example def_sig_named :
  def_sig "f" [PTy TInt] None <> def_sig "g" [PTy TInt] None.
Proof. discriminate. Qed.

End DefSigExamples.

(** ** The typing context

    An expression is typed in an instance body, with the instance's
    substitution applied (2.6.2): every type in the context is a type
    of the instance, not of the generic definition. A bare name denotes
    one thing at each point, since nothing is shadowed (2.5.2), so the
    context maps each name in scope to one entry ([entry]):
    - a value: a [let]- or [match]-bound variable, a value or rest
      parameter, or a constant (2.5.1);
    - a data variable, a map, a token or an event, by its declared
      types: a definition of the contract, or a reference parameter of
      the instance, which denotes the definition its argument names
      (2.3.7);
    - a function, by the signatures of its definitions: a function of
      the contract, or a function reference parameter of the instance,
      which denotes the one definition its argument was resolved to
      (2.6.2).
    Only values are values: the other entries may be named only in
    application or reference-argument position (2.5.1). Binding a name
    that is in scope is a static error ([bind]); a primitive's name is
    reserved (2.2), so it is never in the context, and a call names a
    primitive's signatures when it names no function of the context
    ([call_candidates]).

    A call's type depends on the result of the callee's instance, which
    is typed from its own body (2.6.4). The definition graph is acyclic
    (2.4.3), so that is a well-founded recursion over it, and the
    judgments take the results of instances as a parameter,
    [inst_result], as instantiation does. *)

(** What a name in scope denotes. *)
Inductive entry :=
| EValue (t : ty)
| EDataVar (t : ty)
| EMap (k v : ty)
| EFungibleToken
| ENonFungibleToken (t : ty)
| EEvent (t : ty)
| EFunction (gs : list signature).

(** The contract being typed, which a relative contract literal [.c]
    is read against (2.2); the names in scope; and the sizes the names
    of size terms stand for (2.3.1): each static [uint] constant's value
    (2.4.1), computed at analysis time, and each size variable's size
    under the instance's substitution (2.6.2). *)
Record tctx := {
  tc_contract : contract_id;
  tc_names : string -> option entry;
  tc_sizes : string -> option N;
}.

(** The type of the value [x] denotes, if it denotes a value. *)
Definition value_type (ctx : tctx) (x : string) : option ty :=
  match tc_names ctx x with
  | Some (EValue t) => Some t
  | _ => None
  end.

(** [ctx] with [x] bound to [e], or [None] when [x] is in scope: no
    shadowing (2.5.2). *)
Definition bind (ctx : tctx) (x : string) (e : entry) : option tctx :=
  match tc_names ctx x with
  | Some _ => None
  | None =>
      Some {| tc_contract := tc_contract ctx;
              tc_names := fun y => if String.eqb y x then Some e else tc_names ctx y;
              tc_sizes := tc_sizes ctx |}
  end.

(** Binding fails exactly when the name is in scope. *)
Lemma bind_none (ctx : tctx) (x : string) (e : entry) :
  bind ctx x e = None <-> tc_names ctx x <> None.
Proof.
  unfold bind. destruct (tc_names ctx x); split; intros H; try discriminate; try reflexivity.
  now destruct H.
Qed.

(** A binding adds the name, and changes no other. *)
Lemma bind_names (ctx ctx' : tctx) (x : string) (e : entry) :
  bind ctx x e = Some ctx' ->
  tc_names ctx x = None
  /\ tc_names ctx' x = Some e /\ forall y, y <> x -> tc_names ctx' y = tc_names ctx y.
Proof.
  unfold bind. destruct (tc_names ctx x) as [e' |] eqn:E; [discriminate |].
  intros [= <-]. cbn. rewrite String.eqb_refl.
  split; [reflexivity | split; [reflexivity |]].
  intros y Hy. apply String.eqb_neq in Hy. now rewrite Hy.
Qed.

(** The primitive named [x], if one is. *)
Definition prim_named (x : string) : option prim :=
  find (fun p => String.eqb (prim_name p) x) all_prims.

(** Two members of a list with distinct images are equal when their
    images are. *)
Lemma NoDup_map_eq {A B : Type} (f : A -> B) (l : list A) (a b : A) :
  NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  induction l as [| c l IH]; [intros _ [] |]. cbn. intros Hn Ha Hb E.
  inversion Hn as [| ? ? Hc Hl]; subst.
  destruct Ha as [<- | Ha], Hb as [<- | Hb]; [reflexivity | | | exact (IH Hl Ha Hb E)];
    exfalso; apply Hc; [rewrite E | rewrite <- E]; now apply in_map.
Qed.

Lemma prim_named_spec (x : string) (p : prim) : prim_named x = Some p <-> prim_name p = x.
Proof.
  split.
  - intros H. apply find_some in H as [_ H]. now apply String.eqb_eq.
  - intros <-. unfold prim_named.
    destruct (find (fun q => String.eqb (prim_name q) (prim_name p)) all_prims) as [q |] eqn:E.
    + apply find_some in E as [Hq Eq]. apply String.eqb_eq in Eq. f_equal.
      exact (NoDup_map_eq prim_name all_prims q p prim_names_distinct Hq
               (all_prims_complete p) Eq).
    + pose proof (find_none _ _ E p (all_prims_complete p)) as H. cbn in H.
      now rewrite String.eqb_refl in H.
Qed.

(** The candidates of a call of [f] (2.6.2): the definitions of the
    function [f] names in the context, or the signatures of the
    primitive named [f]. *)
Definition call_candidates (ctx : tctx) (f : string) : list signature :=
  match tc_names ctx f with
  | Some (EFunction gs) => gs
  | Some _ => []
  | None =>
      match prim_named f with
      | Some p => prim_sigs p
      | None => []
      end
  end.

Section ContextExamples.
Local Open Scope string_scope.

(** A context of [example_contract] with the parameter [x : int]. *)
#[local] Definition ctx_x : tctx :=
  {| tc_contract := example_contract;
     tc_names := fun y => if String.eqb y "x" then Some (EValue TInt) else None;
     tc_sizes := fun _ => None |}.

(** [(let ((y u1)) ...)] in it binds [y]; [(let ((x u1)) ...)] would
    shadow [x], a static error (2.5.2). *)
Example bind_examples :
  option_map (fun ctx => value_type ctx "y") (bind ctx_x "y" (EValue TUInt))
  = Some (Some TUInt)
  /\ bind ctx_x "x" (EValue TUInt) = None.
Proof. split; reflexivity. Qed.

(** [(map f xs)] names the primitive [map]. *)
Example call_candidates_map : call_candidates ctx_x "map" = seq_sigs SqMap.
Proof. vm_compute. reflexivity. Qed.

End ContextExamples.

(** ** Type errors

    A rule that rejects its operands reports the static errors it finds,
    each of a compile-error class (2.4.6), and the contract's errors
    form a set (5.4): a fault that breaks two rules reports both. A
    rule that cannot apply because an operand could not be typed
    reports no error of its own: the error is the operand's (5.4). *)

Inductive type_error :=
(* [undefined-name]: a name that names nothing in scope (2.5.1). *)
| TUndefinedName (x : string)
(* [not-a-function]: the head of an application names something other
   than a function (2.5.5). *)
| TNotAFunction (f : string)
(* [type-mismatch]: an operand whose type is not one its position
   admits (2.3.2), such as an operand of [get] or [merge] that is not a
   tuple (2.5.7). *)
| TTypeMismatch
(* [no-such-field]: [(get f e)] where the tuple type of [e] has no
   field [f] (2.5.7). *)
| TNoSuchField (f : string)
(* [incompatible-types]: types that must have a lub and do not, such as
   the elements of a [list] (2.3.2, 2.5.6). *)
| TIncompatibleTypes
(* [duplicate-field]: two fields named [x] in one tuple constructor
   (2.5.6, C15). *)
| TDuplicateField (x : string)
(* [arity-mismatch]: no candidate of [f] takes the call's number of
   arguments (2.6.2, 2.6.5). *)
| TArityMismatch (f : string)
(* [no-matching-candidate]: no candidate of [f] admits the call
   (2.6.2). *)
| TNoMatchingCandidate (f : string)
(* [ambiguous-call]: more than one candidate of [f] admits the call
   (2.6.2). *)
| TAmbiguousCall (f : string)
(* [wrong-match-arms]: a [match] whose scrutinee does not have the type
   its pair of arms requires, [never] included (2.5.3, C9). *)
| TWrongMatchArms
(* [misplaced-return]: [return] outside a function body (2.5.4, C2). *)
| TMisplacedReturn
(* [rebound-name]: binding [x] where it is in scope or reserved (2.5.2,
   C1). *)
| TReboundName (x : string)
(* [unhandled-response]: an expression of a body other than the last
   with a [response] type (2.4.1, C3). *)
| TUnhandledResponse
(* [undeclared-function]: a [contract-call?] of [f], which its target
   does not declare (2.5.8). *)
| TUndeclaredFunction (f : string)
(* [self-call]: a [contract-call?] or [contract-call-raw?] whose target
   is the current contract (2.5.8). *)
| TSelfCall
(* [not-storable]: a type that is not storable where a storable type is
   required (2.3.4, C4). *)
| TNotStorable
(* [too-many-allowances]: more allowances in one [as-contract?] or
   [restrict-assets?] than the limit (2.8, C8). *)
| TTooManyAllowances
(* [int-as-size]: a bare [int] literal where a size term is expected
   (2.3.1, C11). *)
| TIntAsSize
(* [non-static-size]: a name [x] in a size term that is not a size
   variable or a static [uint] constant (2.3.1, C12). *)
| TNonStaticSize (x : string)
(* [size-out-of-range]: a size term above the bound its primitive
   states (3.4). *)
| TSizeOutOfRange
(* [value-too-large]: a type over the value size limit where that limit
   applies (2.3.1, 2.8). *)
| TValueTooLarge
(* [intermediate-too-large]: a type over the intermediate size limit
   where that limit applies (2.3.1, 2.8). *)
| TIntermediateTooLarge
(* [type-too-deep]: a type nested deeper than the type depth limit
   (2.3.1, 2.8). *)
| TTypeTooDeep
(* [not-a-value]: a name of a function, map, variable, token or event
   where a value is expected (2.5.1). *)
| TNotAValue (x : string)
(* [public-result-not-response]: a [define-public] whose result type
   is not a [response] type (2.4.1, 2.6.4). *)
| TPublicResultNotResponse
(* An error of a type written in an expression, by its own class
   ([elab_error_class]). *)
| TElab (e : elab_error).

Section ErrorClasses.
Local Open Scope string_scope.

(** The class of a type error, as a compile-error vector names it
    (2.4.6). *)
Definition type_error_class (e : type_error) : string :=
  match e with
  | TUndefinedName _ => "undefined-name"
  | TNotAFunction _ => "not-a-function"
  | TTypeMismatch => "type-mismatch"
  | TNoSuchField _ => "no-such-field"
  | TIncompatibleTypes => "incompatible-types"
  | TDuplicateField _ => "duplicate-field"
  | TArityMismatch _ => "arity-mismatch"
  | TNoMatchingCandidate _ => "no-matching-candidate"
  | TAmbiguousCall _ => "ambiguous-call"
  | TWrongMatchArms => "wrong-match-arms"
  | TMisplacedReturn => "misplaced-return"
  | TReboundName _ => "rebound-name"
  | TUnhandledResponse => "unhandled-response"
  | TUndeclaredFunction _ => "undeclared-function"
  | TSelfCall => "self-call"
  | TNotStorable => "not-storable"
  | TTooManyAllowances => "too-many-allowances"
  | TIntAsSize => "int-as-size"
  | TNonStaticSize _ => "non-static-size"
  | TSizeOutOfRange => "size-out-of-range"
  | TValueTooLarge => "value-too-large"
  | TIntermediateTooLarge => "intermediate-too-large"
  | TTypeTooDeep => "type-too-deep"
  | TNotAValue _ => "not-a-value"
  | TPublicResultNotResponse => "public-result-not-response"
  | TElab e => elab_error_class e
  end.

End ErrorClasses.

(** A type, or the errors that prevent one: at least one, so a rule
    never rejects with nothing to report (5.4). *)
Inductive typed :=
| Typed (t : ty)
| Untyped (e : type_error) (es : list type_error).

(** The errors of a rejection, or none. *)
Definition typed_errors (r : typed) : list type_error :=
  match r with
  | Typed _ => []
  | Untyped e es => e :: es
  end.

(** ** The rules of the base forms

    The type of each base form, from the types of its operands. Typing
    an expression ([type_expr], a later section) types the operands,
    then applies the form's rule, so each rule here is one case of it.
    - A literal (2.2): the spec states the type of [none] only,
      [(optional never)]. Every other literal has the least type that
      holds its value, by the table of 2.3.1: [int], [uint], [bool],
      [principal] for a standard principal, the contract-literal type
      of the contract a contract literal names (relative to the
      contract being typed, 2.2), and for a buffer or a string the
      sequence type of its length, in bytes, or in code points for
      [string-utf8].
    - [(some e)], [(ok e)], [(err e)] (2.5.6): the side no value
      reaches is [never].
    - [(list e1 ... en)] (2.5.6): [(list n lub(T1, ..., Tn))], and
      [(list 0 never)] for [(list)]; no lub is a type error.
    - A tuple (2.5.6): the field names MUST be distinct; the tuple type
      lists its fields sorted by name, as every tuple type does
      ([Syntax.Types]).
    - [(get f e)] (2.5.7): [e] has a tuple type with a field [f], and
      [(get f e)] has that field's type.
    - [(merge e1 e2)] (2.5.7): both have tuple types, and the result has
      the fields of both, with [e2]'s type for a field of both.
    Each rule gives a sorted tuple type when its operands have them
    ([tuple_type_sorted], [merge_type_sorted]). *)

(** The type of a literal in a contract deployed by [deployer]. *)
Definition literal_type (deployer : standard_principal) (l : literal) : ty :=
  match l with
  | LInt _ => TInt
  | LUInt _ => TUInt
  | LBool _ => TBool
  | LBuff bs => TBuff (SLit (N.of_nat (length bs)))
  | LAscii s => TAscii (SLit (N.of_nat (length s)))
  | LUtf8 s => TUtf8 (SLit (N.of_nat (length s)))
  | LPrincipal _ => TPrincipal
  | LContract c => TContract (resolve_contract deployer c)
  | LNone => TOptional TNever
  end.

(** [(some e)], [(ok e)] and [(err e)], with [e : t]. *)
Definition some_type (t : ty) : ty := TOptional t.
Definition ok_type (t : ty) : ty := TResponse t TNever.
Definition err_type (t : ty) : ty := TResponse TNever t.

Section BaseRules.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** [(list e1 ... en)], with [ei : ti]: [incompatible-types] when
      they have no lub. *)
  Definition list_type (ts : list ty) : typed :=
    match join_list defs conforms ts with
    | Some u => Typed (TList (SLit (N.of_nat (length ts))) u)
    | None => Untyped TIncompatibleTypes []
    end.
End BaseRules.

(** A tuple with the fields [fs], each with its operand's type:
    [duplicate-field] for each repeated name. *)
Definition tuple_type (fs : list (string * ty)) : typed :=
  match duplicates (map fst fs) with
  | [] => Typed (TTuple (sort_fields fs))
  | x :: xs => Untyped (TDuplicateField x) (map TDuplicateField xs)
  end.

(** [(get f e)], with [e : t]: [type-mismatch] when [t] is not a tuple
    type, [never] included (2.3.3), and [no-such-field] when it has no
    field [f]. *)
Definition get_type (f : string) (t : ty) : typed :=
  match t with
  | TTuple fs =>
      match find (fun g => String.eqb (fst g) f) fs with
      | Some (_, u) => Typed u
      | None => Untyped (TNoSuchField f) []
      end
  | _ => Untyped TTypeMismatch []
  end.

(** The fields of [fs1] that [fs2] does not have, then those of
    [fs2]. *)
Definition merge_fields (fs1 fs2 : list (string * ty)) : list (string * ty) :=
  filter (fun g => negb (existsb (String.eqb (fst g)) (map fst fs2))) fs1 ++ fs2.

(** [(merge e1 e2)], with [e1 : t1] and [e2 : t2]: [type-mismatch] when
    an operand is not a tuple type. *)
Definition merge_type (t1 t2 : ty) : typed :=
  match t1, t2 with
  | TTuple fs1, TTuple fs2 => Typed (TTuple (sort_fields (merge_fields fs1 fs2)))
  | _, _ => Untyped TTypeMismatch []
  end.

Lemma tuple_type_sorted (fs fs' : list (string * ty)) :
  tuple_type fs = Typed (TTuple fs') -> fields_sorted fs' = true.
Proof.
  unfold tuple_type. destruct (duplicates (map fst fs)) eqn:E; [| discriminate].
  intros [= <-]. apply sort_fields_sorted, duplicates_nil, E.
Qed.

(** Filtering keeps names distinct. *)
Lemma nodup_fst_filter (p : string * ty -> bool) (fs : list (string * ty)) :
  NoDup (map fst fs) -> NoDup (map fst (filter p fs)).
Proof.
  induction fs as [| g fs IH]; intros H; [constructor |]. cbn in H |- *.
  inversion H as [| ? ? Hg Hfs]; subst. destruct (p g); cbn; [| now apply IH].
  constructor; [| now apply IH]. intros Hin. apply Hg.
  apply in_map_iff in Hin as (h & <- & Hh). apply filter_In in Hh as [Hh _].
  now apply in_map.
Qed.

Lemma merge_type_sorted (fs1 fs2 fs : list (string * ty)) :
  fields_sorted fs1 = true -> fields_sorted fs2 = true ->
  merge_type (TTuple fs1) (TTuple fs2) = Typed (TTuple fs) -> fields_sorted fs = true.
Proof.
  intros H1 H2 [= <-]. apply sort_fields_sorted. unfold merge_fields. rewrite map_app.
  apply NoDup_app.
  - apply nodup_fst_filter, fields_sorted_nodup, H1.
  - apply fields_sorted_nodup, H2.
  - (* A name kept from [fs1] is not one of [fs2]'s. *)
    intros x Hx Hx2. apply in_map_iff in Hx as (g & <- & Hg).
    apply filter_In in Hg as [_ Hg]. apply negb_true_iff in Hg.
    assert (existsb (String.eqb (fst g)) (map fst fs2) = true)
      by (apply existsb_exists; exists (fst g); split; [exact Hx2 | apply String.eqb_refl]).
    congruence.
Qed.

Section BaseExamples.
Local Open Scope string_scope.

(** [0x0102] is a [(buff 2)], and [none] an [(optional never)]. *)
Example literal_type_examples :
  literal_type example_principal (LBuff [Byte.x01; Byte.x02]) = TBuff (SLit 2)
  /\ literal_type example_principal LNone = TOptional TNever.
Proof. split; reflexivity. Qed.

(** [(list 1 2)] is a [(list 2 int)], [(list)] a [(list 0 never)], and
    [(list 1 u2)] is [incompatible-types]. *)
Example list_type_examples :
  list_type (fun _ => None) (fun _ _ => false) [TInt; TInt] = Typed (TList (SLit 2) TInt)
  /\ list_type (fun _ => None) (fun _ _ => false) [] = Typed (TList (SLit 0) TNever)
  /\ list_type (fun _ => None) (fun _ _ => false) [TInt; TUInt]
     = Untyped TIncompatibleTypes [].
Proof. vm_compute. split; [| split]; reflexivity. Qed.

(** [{ b: 1, a: u2 }] is [{ a: uint, b: int }]; [{ a: 1, a: 2 }] is
    [duplicate-field]. *)
Example tuple_type_examples :
  tuple_type [("b", TInt); ("a", TUInt)] = Typed (TTuple [("a", TUInt); ("b", TInt)])
  /\ tuple_type [("a", TInt); ("a", TInt)] = Untyped (TDuplicateField "a") [].
Proof. vm_compute. split; reflexivity. Qed.

(** [(merge { a: 1, b: 2 } { b: u3, c: true })] is
    [{ a: int, b: uint, c: bool }], and [(get b ...)] of it a [uint];
    [(get d ...)] of it is [no-such-field], and [(get a (panic))]
    [type-mismatch]. *)
Example merge_get_examples :
  merge_type (TTuple [("a", TInt); ("b", TInt)]) (TTuple [("b", TUInt); ("c", TBool)])
  = Typed (TTuple [("a", TInt); ("b", TUInt); ("c", TBool)])
  /\ get_type "b" (TTuple [("a", TInt); ("b", TUInt); ("c", TBool)]) = Typed TUInt
  /\ get_type "d" (TTuple [("a", TInt); ("b", TUInt); ("c", TBool)])
     = Untyped (TNoSuchField "d") []
  /\ get_type "a" TNever = Untyped TTypeMismatch [].
Proof. vm_compute. repeat split; reflexivity. Qed.

End BaseExamples.

(** ** The rule of calls

    A call [(f a1 ... an)], perhaps with a spread [e...] last (2.5.5,
    2.6.5), is resolved against the candidates of [f]
    ([call_candidates]) by overload resolution, computed ([resolveb],
    2.6.2); the call has the result type of the instance it resolves to
    (2.6.2), and resolution's errors are type errors.

    Each argument is taken as the call writes it ([arg_of_name]): a name
    of a storage definition, a token or an event is a reference argument
    of its kind and declared types, and a name of a function, of the
    contract or a primitive, is a function argument with that function's
    definitions (2.3.7, 2.5.1); every other argument is a value, of the
    type typing gives it.

    An instance's result type (2.6.2):
    - a primitive's is its stated result type under the substitution,
      with its size arithmetic evaluated ([instance_result]). For
      [concat], whose result bound is [N] plus the bounds of its rest
      arguments, the sum is the exact one, or [K × M] for a spread of
      [(list K S[M])] (3.3) ([rest_sum]). A rest argument of type
      [never] has the bound [0]: [never] is below every sequence type,
      [S[0]] included (2.3.3); so has a spread of type [never], below
      [(list 0 S[0])];
    - a contract function's is inferred from its instance's body
      (2.6.4), a parameter here, [def_result], which typing the
      contract's definitions provides. An instance is the definition
      under the substitution and, for a rest-parameter definition, the
      number of its rest arguments: inside the body, the rest parameter
      is a [(list N T)] with [N] that number (2.6.5), the bound of the
      spread's list type for a spread ([rest_count]). An error in the
      instance's body is reported at the call (2.6.2), so [def_result]
      gives those errors; it gives no outcome ([None]) only where
      typing the body would report no error, which it never does
      ([Typing.Reports]).
    A function argument's instance is a function's, named at [k]
    parameters, so it has no rest arguments of its own beyond the one
    that fills its rest parameter, a one-element list (2.6.2);
    [instance_result] is its result as well, and resolution reads it.
    A function argument's instance is
    its least instantiation at the types the call names it at, decided
    by the arguments alone (2.6.2): an error in its body is an error at
    the call, not a reason to reject the candidate. So, for resolution,
    an instance whose body has a type error has the result [never],
    which every result type is above, and constrains nothing; its
    errors are gathered at the instance the call resolves to
    ([fun_arg_errors]) and reported at the call.

    The errors of a call:
    - [undefined-name] when [f] names nothing, and [not-a-function]
      when it names something other than a function;
    - when no candidate admits the call, [no-matching-candidate], and
      also [arity-mismatch] when no candidate takes its number of
      arguments: [(+ n)] breaks both rules (5.4);
    - [ambiguous-call] when several admit it;
    - the errors of the instance's body, for a contract function, and of
      the body of each function argument's instance.
    A primitive's stated result is defined at the instance resolution
    picks, when the context's functions are the contract's
    ([Typing.Reports]); the call has no outcome ([None]) otherwise. *)

(** The value a name denotes as a reference or function argument, or
    [None] when it is a value. *)
Definition arg_of_name (ctx : tctx) (x : string) : option call_arg :=
  match tc_names ctx x with
  | Some (EValue _) => None
  | Some (EDataVar t) => Some (CallRef (RVar t))
  | Some (EMap k v) => Some (CallRef (RMap k v))
  | Some EFungibleToken => Some (CallRef RFungibleToken)
  | Some (ENonFungibleToken t) => Some (CallRef (RNonFungibleToken t))
  | Some (EEvent t) => Some (CallRef (REvent t))
  | Some (EFunction gs) => Some (CallFunction gs)
  | None => option_map (fun p => CallFunction (prim_sigs p)) (prim_named x)
  end.

(** The bound of a sequence type of an instance, and [0] for [never]. *)
Definition seq_bound (t : ty) : option N :=
  match t with
  | TNever => Some 0%N
  | TBuff (SLit n) | TAscii (SLit n) | TUtf8 (SLit n) | TList (SLit n) _ => Some n
  | _ => None
  end.

(** The exact sum of the bounds of the rest arguments, or of the
    elements of a spread. *)
Definition rest_sum (ra : option rest_args) : option N :=
  match ra with
  | Some (RestArgs ts) =>
      fold_right (fun t acc =>
                    match seq_bound t, acc with
                    | Some a, Some b => Some (a + b)%N
                    | _, _ => None
                    end) (Some 0%N) ts
  | Some (RestSpread (TList (SLit k) e)) => option_map (N.mul k) (seq_bound e)
  | Some (RestSpread TNever) => Some 0%N
  | _ => None
  end.

(** The number of rest arguments of an instance, the bound of the list
    type for a spread, or none when the definition has no rest
    parameter. *)
Definition rest_count (ra : option rest_args) : option N :=
  match ra with
  | Some (RestArgs ts) => Some (N.of_nat (length ts))
  | Some (RestSpread l) => Some (spread_bound l)
  | None => None
  end.

(** The rest arguments of a function argument's instance: one when the
    definition has a rest parameter. *)
Definition fun_arg_rest_count (s : signature) : option N :=
  match sg_rest s with
  | Some _ => Some 1%N
  | None => None
  end.

Section CallRule.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  (** The outcome of typing a contract function's instance: its
      definition, the substitution, and the number of its rest
      arguments. *)
  Variable def_result : signature -> subst -> option N -> option typed.

  (** The result type of a function argument's instance: a primitive's
      stated result, a contract function's inferred one, and [never]
      when its body has a type error, reported at the call instead. *)
  Definition instance_result (s : signature) (sb : subst) : option ty :=
    match sg_result s with
    | RStated t => apply_ty serialized_size sb None t
    | RInferred _ =>
        match def_result s sb (fun_arg_rest_count s) with
        | Some (Typed t) => Some t
        | Some (Untyped _ _) => Some TNever
        | None => None
        end
    end.

  (** The body errors of the instance a function argument names: [g]
      named at [Q] under [σ], at its least instantiation. A primitive
      has no body; a function argument whose instance does not exist is
      not one resolution admits. *)
  Definition fun_arg_error (sb : subst) (p : sig_param) (a : arg) : list type_error :=
    match p, a with
    | PReference (RFunction qs _), AFunction g =>
        match sg_result g, apply_tys serialized_size sb qs with
        | RInferred _, Some qs' =>
            match named_args g qs' with
            | Some (fixed, ra) =>
                match least_valueb defs conforms serialized_size g (map AValue fixed) ra with
                | Some sb' =>
                    match def_result g sb' (rest_count ra) with
                    | Some r => typed_errors r
                    | None => []
                    end
                | None => []
                end
            | None => []
            end
        | _, _ => []
        end
    | _, _ => []
    end.

  (** The body errors of the instances every function argument of a
      resolved call names. *)
  Definition fun_arg_errors (s : signature) (args : list arg) (sb : subst) : list type_error :=
    flat_map (fun pa => fun_arg_error sb (fst pa) (snd pa)) (combine (sg_params s) args).

  (** The result type of the instance a call resolves to: with the
      call's rest arguments, for a primitive's size arithmetic and a
      contract function's rest parameter; [None] when a primitive's
      stated result is undefined there, or [def_result] gives none. *)
  Definition call_result (s : signature) (sb : subst) (ra : option rest_args)
      : option typed :=
    match sg_result s with
    | RStated t => option_map Typed (apply_ty serialized_size sb (rest_sum ra) t)
    | RInferred _ => def_result s sb (rest_count ra)
    end.

  (** The type of a resolved call, or the errors of its instance's body
      and of its function arguments' instances' bodies. *)
  Definition resolved_type (s : signature) (args : list arg) (ra : option rest_args) (sb : subst)
      : option typed :=
    match call_result s sb ra, fun_arg_errors s args sb with
    | None, _ => None
    | Some (Typed t), [] => Some (Typed t)
    | Some (Typed _), e :: es => Some (Untyped e es)
    | Some (Untyped e es), es' => Some (Untyped e (es ++ es'))
    end.

  (** The type of a call of [f] with the arguments [cargs] and the
      spread [spread]; [None] when the instance it resolves to has an
      undefined result. *)
  Definition call_type (ctx : tctx) (f : string) (cargs : list call_arg) (spread : option ty)
      : option typed :=
    match tc_names ctx f, prim_named f with
    | None, None => Some (Untyped (TUndefinedName f) [])
    | Some (EFunction _), _ | None, Some _ =>
        match resolveb defs conforms serialized_size instance_result (call_candidates ctx f)
                cargs spread with
        | Resolved s args ra sb => resolved_type s args ra sb
        | NoneAdmits true => Some (Untyped (TArityMismatch f) [TNoMatchingCandidate f])
        | NoneAdmits false => Some (Untyped (TNoMatchingCandidate f) [])
        | Ambiguous => Some (Untyped (TAmbiguousCall f) [])
        end
    | Some _, _ => Some (Untyped (TNotAFunction f) [])
    end.
End CallRule.

Section CallExamples.
Local Open Scope string_scope.

#[local] Definition no_defs : trait_defs := fun _ => None.
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.
#[local] Definition no_size : ty -> N := fun _ => 0%N.
(** The results of contract functions, where there is none: never
    called, since no candidate infers its result. *)
#[local] Definition no_results : signature -> subst -> option N -> option typed :=
  fun _ _ _ => Some (Typed TNever).

(** The type of a call in [ctx_x], with no contract function. *)
#[local] Definition call_in (f : string) (cargs : list call_arg) (spread : option ty) :=
  call_type no_defs none_conform no_size no_results ctx_x f cargs spread.

(** [(+ 1 2)] is an [int]; [(+ 1 u2)] is [no-matching-candidate], and
    [(+ 1)] also [arity-mismatch]. *)
Example call_add :
  call_in "+" [CallValue TInt; CallValue TInt] None = Some (Typed TInt)
  /\ call_in "+" [CallValue TInt; CallValue TUInt] None
     = Some (Untyped (TNoMatchingCandidate "+") [])
  /\ call_in "+" [CallValue TInt] None
     = Some (Untyped (TArityMismatch "+") [TNoMatchingCandidate "+"]).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(+ (panic) (panic))] is [ambiguous-call]; [(f 1)] with no [f] is
    [undefined-name], and [(x 1)], with [x] an [int] parameter,
    [not-a-function]. *)
Example call_errors :
  call_in "+" [CallValue TNever; CallValue TNever] None = Some (Untyped (TAmbiguousCall "+") [])
  /\ call_in "f" [CallValue TInt] None = Some (Untyped (TUndefinedName "f") [])
  /\ call_in "x" [CallValue TInt] None = Some (Untyped (TNotAFunction "x") []).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(concat 0x01 0x0203 0x040506)] is a [(buff 6)]: [N := 1], and the
    rest arguments' bounds, [2 + 3], summed exactly. *)
Example call_concat :
  call_in "concat" [CallValue (TBuff (SLit 1)); CallValue (TBuff (SLit 2));
                    CallValue (TBuff (SLit 3))] None
  = Some (Typed (TBuff (SLit 6))).
Proof. vm_compute. reflexivity. Qed.

(** [(concat 0x01 xs...)] with [xs : (list 4 (buff 2))] is a
    [(buff 9)]: [1 + 4 × 2]. *)
Example call_concat_spread :
  call_in "concat" [CallValue (TBuff (SLit 1))] (Some (TList (SLit 4) (TBuff (SLit 2))))
  = Some (Typed (TBuff (SLit 9))).
Proof. vm_compute. reflexivity. Qed.

(** [(map to-int xs)] with [xs : (list 3 uint)]: [to-int] is a function
    argument, named by the primitive's name, and the call is a
    [(list 3 int)]. *)
Example call_map_to_int :
  match arg_of_name ctx_x "to-int" with
  | Some f => call_in "map" [f; CallValue (TList (SLit 3) TUInt)] None
  | None => None
  end
  = Some (Typed (TList (SLit 3) TInt)).
Proof. vm_compute. reflexivity. Qed.

(** [(define-private (h (b (buff M))) (begin (as (buff M) 0x0102) true))]:
    its body type-checks only at [M := 2]. *)
#[local] Definition h_sig : signature :=
  {| sg_params := [PValue (SgBuff (SzVar "M"))]; sg_rest := None;
     sg_result := RInferred "h"; sg_conds := [] |}.

(** [(define-private (app (f (function ((buff N)) bool)) (x (buff N))) (f x))]. *)
#[local] Definition app_sig : signature :=
  {| sg_params := [PReference (RFunction [SgBuff (SzVar "N")] SgBool);
                   PValue (SgBuff (SzVar "N"))];
     sg_rest := None; sg_result := RInferred "app"; sg_conds := [] |}.

(** What typing the bodies of [h] and [app] gives each instance. *)
#[local] Definition h_app_results (s : signature) (sb : subst) (_ : option N)
    : option typed :=
  match sg_result s with
  | RInferred "h" =>
      match sb_sizes sb "M" with
      | Some 2%N => Some (Typed TBool)
      | _ => Some (Untyped TTypeMismatch [])
      end
  | _ => Some (Typed TBool)
  end.

(** A context with [h] and [app]. *)
#[local] Definition ctx_h_app : tctx :=
  {| tc_contract := example_contract;
     tc_names := fun y => if String.eqb y "h" then Some (EFunction [h_sig])
                          else if String.eqb y "app" then Some (EFunction [app_sig])
                          else None;
     tc_sizes := fun _ => None |}.

(** [(app h 0x0102)] is a [bool]: [N := 2], and [h] at [(buff 2)]
    type-checks. [(app h 0x)] is a type error at the call: [N := 0], the
    largest of its lower bounds, and [h] at [(buff 0)] does not
    type-check; a larger [N] is not tried. *)
Example call_fun_arg_body :
  let call x := call_type no_defs none_conform no_size h_app_results ctx_h_app "app"
                  [CallFunction [h_sig]; CallValue (TBuff (SLit x))] None in
  call 2%N = Some (Typed TBool)
  /\ call 0%N = Some (Untyped TTypeMismatch []).
Proof. vm_compute. split; reflexivity. Qed.

End CallExamples.

(** ** The rules of [match], [and], [or] and [return]

    - [match] (2.5.3): the form fixes the pair of arms, so the scrutinee
      MUST have the type that pair requires, [(optional T)] for [some]
      and [none], [(response T E)] for [ok] and [err], [bool] for
      [true] and [false]. Any other scrutinee type is
      [wrong-match-arms] (C9): another type of the table, [never],
      which has no shape to select on (2.3.3), and a type not in the
      table alike, since the table is what requires a pair; typing
      ([type_expr]) selects on the scrutinee type. The pattern
      binds [x : T] or [e : E], read off the scrutinee type where the
      arms are typed ([type_expr]); as every bound name, it is subject
      to the value size limit (2.3.1) and may not shadow (C1), both
      checked there. The [match] has the lub of the arm types, and
      every arm is typed, reachable or not: one that binds a name of
      type [never] contributes its type like any other (2.3.3).
    - [and], [or] (2.5.3): each operand MUST be a [bool], which a
      [never] operand is by subtyping, and the form is a [bool].
    - [return] (2.5.4): [(return e)] has type [never], and the type of
      [e] is one of the types the enclosing function returns (2.6.4),
      which [type_expr] gathers. Outside a function body it is
      [misplaced-return] (C2).
    No rule treats [never] apart: an operand of type [never] is admitted
    wherever its type is admitted by subtyping (2.3.3), so the rules
    above and those of the base forms and calls already give
    [(some (panic)) : (optional never)] and [(+ 1 (return u0)) : int]. *)

(** [(return e)], in a function body or not. *)
Definition return_type (in_function : bool) : typed :=
  if in_function then Typed TNever else Untyped TMisplacedReturn [].

Section ControlRules.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** A [match] whose arms have the types [t1] and [t2]: their lub,
      [incompatible-types] when there is none. *)
  Definition arms_type (t1 t2 : ty) : typed :=
    match join_list defs conforms [t1; t2] with
    | Some u => Typed u
    | None => Untyped TIncompatibleTypes []
    end.

  (** [(and e1 e2 ...)] or [(or e1 e2 ...)], with [ei : ti]:
      [type-mismatch] when an operand is not a [bool]. *)
  Definition bool_operands_type (ts : list ty) : typed :=
    if forallb (fun t => subtypeb defs conforms t TBool) ts
    then Typed TBool
    else Untyped TTypeMismatch [].
End ControlRules.

Section ControlExamples.
Local Open Scope string_scope.

(** On [o : (optional uint)], [(match o ((some v) v) (none u0))] has
    the arms' lub, [uint]; on [r : (response int never)],
    [(match r ((ok v) v) ((err e) e))] is an [int], [lub(int, never)]. *)
Example match_examples :
  arms_type no_defs none_conform TUInt TUInt = Typed TUInt
  /\ arms_type no_defs none_conform TInt TNever = Typed TInt.
Proof. vm_compute. split; reflexivity. Qed.

(** [(match o ((some v) v) (none 0))] on [o : (optional uint)] is
    [incompatible-types], and so is [(if (panic) 1 "hello")] (2.3.3),
    whose [match] has arms [int] and [(string-ascii 5)]. *)
Example match_errors :
  arms_type no_defs none_conform TUInt TInt = Untyped TIncompatibleTypes []
  /\ arms_type no_defs none_conform TInt (TAscii (SLit 5)) = Untyped TIncompatibleTypes [].
Proof. vm_compute. split; reflexivity. Qed.

(** [(and (panic) b)] with [b : bool] is a [bool]; [(or 1 true)] is
    [type-mismatch]. *)
Example bool_operands_examples :
  bool_operands_type no_defs none_conform [TNever; TBool] = Typed TBool
  /\ bool_operands_type no_defs none_conform [TInt; TBool] = Untyped TTypeMismatch [].
Proof. vm_compute. split; reflexivity. Qed.

(** [(return u0)] in a function body is a [never]; as a top-level
    expression, [misplaced-return]. *)
Example return_examples :
  return_type true = Typed TNever /\ return_type false = Untyped TMisplacedReturn [].
Proof. split; reflexivity. Qed.

(** [(some (panic))] is an [(optional never)], and [(+ 1 (return u0))]
    an [int]: [never] is admitted as an [int] by subtyping. *)
Example never_operand_examples :
  some_type TNever = TOptional TNever
  /\ call_in "+" [CallValue TInt; CallValue TNever] None = Some (Typed TInt).
Proof. vm_compute. split; reflexivity. Qed.

End ControlExamples.

(** ** The rules of bodies, [let], [begin] and [as]

    - A body, of a function, a [let] or [begin], or a [match] arm
      (2.4.1): its expressions are typed in order, and it has the type
      of the last. No other one may have a [response] type, since it
      would drop the response: [unhandled-response] (C3). An expression
      of type [never] does not have one, since [never] has no shape
      (2.3.3): [(begin (panic) u1)] is a [uint].
    - [(let ((x1 e1) ... (xn en)) body)] (2.5.2): each [ei] is typed in
      the context of the bindings before it, and binds [xi] to its
      type; the body is typed in the context of all of them. A name in
      scope or reserved may not be bound again: [rebound-name] (C1).
      That is a local, a parameter or a definition of the contract,
      which the context holds, and the prelude's definitions with
      them, as the contract's own (2.2); or a primitive, which it does
      not ([prim_named]). The same rule binds a [match] arm's name and
      a function's parameters. A keyword cannot be bound at all: that
      is a parse error (2.5.2).
    - [(begin body)] is [(let () body)] (2.5.2).
    - [(as T e)] (2.5.10): [T] is elaborated, with the instance's
      substitution applied to its type and size variables, and the type
      of [e] MUST be a subtype of it, or [type-mismatch]; the form has
      type [T], and a [never] operand is admitted by subtyping.
    A bound name and a type written in source are also subject to the
    value size limit (2.3.1), checked with the other size limits. *)

(** [ctx] with the value [x : t] bound, or [rebound-name] when [x] is
    in scope or names a primitive. *)
Definition bind_value (ctx : tctx) (x : string) (t : ty) : tctx + type_error :=
  match prim_named x, bind ctx x (EValue t) with
  | None, Some ctx' => inl ctx'
  | _, _ => inr (TReboundName x)
  end.

(** A body whose expressions have the types [t :: ts]: the type of the
    last, or [unhandled-response] when another has a [response]
    type. *)
Definition body_type (t : ty) (ts : list ty) : typed :=
  if existsb is_response (removelast (t :: ts))
  then Untyped TUnhandledResponse []
  else Typed (last ts t).

Section AsRule.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** [(as T e)], with [T] elaborated to [u] and [e : t]:
      [type-mismatch] when [t] is not a subtype of [u]. *)
  Definition as_type (u t : ty) : typed :=
    if subtypeb defs conforms t u then Typed u else Untyped TTypeMismatch [].
End AsRule.

Section LetExamples.
Local Open Scope string_scope.

(** In [ctx_x], [(let ((y u1)) ...)] binds [y : uint];
    [(let ((x u1)) ...)] rebinds the parameter [x], and
    [(let ((len u1)) ...)] the primitive [len]: both are
    [rebound-name]. *)
Example bind_value_examples :
  match bind_value ctx_x "y" TUInt with inl ctx => value_type ctx "y" | inr _ => None end
  = Some TUInt
  /\ bind_value ctx_x "x" TUInt = inr (TReboundName "x")
  /\ bind_value ctx_x "len" TUInt = inr (TReboundName "len").
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(begin (panic) u1)] is a [uint], and [(begin u1 (ok u2))] a
    [(response uint never)]; [(begin (ok u1) u2)] drops [(ok u1)]:
    [unhandled-response]. *)
Example body_type_examples :
  body_type TNever [TUInt] = Typed TUInt
  /\ body_type TUInt [TResponse TUInt TNever] = Typed (TResponse TUInt TNever)
  /\ body_type (TResponse TUInt TNever) [TUInt] = Untyped TUnhandledResponse [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(as (list 10 uint) (list))] is a [(list 10 uint)], and
    [(as int (panic))] an [int]; [(as uint 1)] is [type-mismatch]: [as]
    only widens. *)
Example as_type_examples :
  as_type no_defs none_conform (TList (SLit 10) TUInt) (TList (SLit 0) TNever)
  = Typed (TList (SLit 10) TUInt)
  /\ as_type no_defs none_conform TInt TNever = Typed TInt
  /\ as_type no_defs none_conform TUInt TInt = Untyped TTypeMismatch [].
Proof. vm_compute. repeat split; reflexivity. Qed.

End LetExamples.

(** ** The rules of cross-contract calls

    - [(contract-call? e f a1 ... an)] (2.5.8): the target [e] is read
      by its type.
      - A contract-literal type (2.3.1): the target is a contract
        principal literal or a static constant holding one, or any
        other expression of that type, such as a [let]-bound name or a
        tuple field holding the literal. The type has one value, so
        the target is known statically either way, and an expression
        that loses the literal, as [(if c .a .b) : principal] (2.3.2),
        has another type. The callee is [f] as the target's
        [abi.types] declares it, which the host provides
        ([fn_decls]). A function it does not declare, or a contract
        with no usable [abi.types], is [undeclared-function]; such a
        function can only be called with [contract-call-raw?]. The
        target MUST NOT be the current contract: [self-call].
      - A trait type [(trait X)]: the callee is [f] as [X] requires
        it, [undeclared-function] when [X] does not. Which contract the
        call reaches is known only at runtime, where a call into the
        current contract is rejected as reentrant (2.7.5).
      - Any other type, [never] included, which names no trait (2.3.3),
        is [type-mismatch].
      The callee's declarations are those of a public or read-only
      function, the only ones [abi.types] and traits declare. The call
      MUST have as many arguments as the callee has parameters, or
      [arity-mismatch], and each argument's type MUST be a subtype of
      its parameter's, or [type-mismatch]. The call has the declared
      result type.
    - [(contract-call-raw? e f a M)] (2.5.8): the target is as for
      [contract-call?], [self-call] included, except that [f] is not
      checked against any declaration. The argument MUST be a buffer,
      [(buff N)], or [type-mismatch]. [M] is a size term (2.3.1), which
      gives the size [m], and the call has type
      [(response (buff m) (buff m))].
    A value passed to [contract-call?] is passed at the callee's
    declared parameter type (2.5.8), which its [abi.types] keeps within
    the value size limit (08-value-interpretation 5.1); the argument is
    an expression like any other for the size limits (2.3.1). *)

(** The functions other contracts declare in the [functions] of their
    [abi.types] (08-value-interpretation 5.1), which the host provides:
    [None] for a function a contract does not declare, and for every
    function of a contract with no usable section, or of a principal
    with no contract deployed (5.3). *)
Definition fn_decls : Type := contract_id -> string -> option fn_sig.

Section ContractCallRules.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable decls : fn_decls.

  (** The callee of [(contract-call? e f ...)] in the contract [here],
      with [e : t]: the declaration of [f] its target gives, or the
      error of the target. *)
  Definition callee_sig (here : contract_id) (t : ty) (f : string)
      : fn_sig + type_error :=
    match t with
    | TContract c =>
        if contract_id_eq_dec c here then inr TSelfCall
        else match decls c f with
             | Some s => inl s
             | None => inr (TUndeclaredFunction f)
             end
    | TTrait x =>
        match defs x with
        | Some sigs =>
            match find (fun s => String.eqb (fs_name s) f) sigs with
            | Some s => inl s
            | None => inr (TUndeclaredFunction f)
            end
        | None => inr (TUndeclaredFunction f)
        end
    | _ => inr TTypeMismatch
    end.

  (** [(contract-call? e f a1 ... an)] in [here], with [e : t] and
      [ai : ti]: the callee's result type, [arity-mismatch] when the
      number of arguments is not its number of parameters, and
      [type-mismatch] when an argument is not a subtype of its
      parameter. *)
  Definition contract_call_type (here : contract_id) (t : ty) (f : string) (ts : list ty)
      : typed :=
    match callee_sig here t f with
    | inr e => Untyped e []
    | inl s =>
        if negb (Nat.eqb (length ts) (length (fs_params s))) then Untyped (TArityMismatch f) []
        else if forallb (fun p => subtypeb defs conforms (fst p) (snd p))
                  (combine ts (fs_params s))
        then Typed (fs_result s)
        else Untyped TTypeMismatch []
    end.
End ContractCallRules.

(** The errors of the target of [(contract-call-raw? e ...)] in [here],
    with [e : t]: as for [contract-call?], without a declaration. *)
Definition raw_target_errors (here : contract_id) (t : ty) : list type_error :=
  match t with
  | TContract c => if contract_id_eq_dec c here then [TSelfCall] else []
  | TTrait _ => []
  | _ => [TTypeMismatch]
  end.

(** The errors of the argument of [contract-call-raw?], of type [t]:
    none for a buffer, or [never], which is one by subtyping. *)
Definition raw_arg_errors (t : ty) : list type_error :=
  match t with
  | TBuff _ | TNever => []
  | _ => [TTypeMismatch]
  end.

(** [(contract-call-raw? e f a M)] in [here], with [e : t], [a : u] and
    [M] the size [m]: [(response (buff m) (buff m))]. *)
Definition contract_call_raw_type (here : contract_id) (t u : ty) (m : N) : typed :=
  match raw_target_errors here t ++ raw_arg_errors u with
  | [] => Typed (TResponse (TBuff (SLit m)) (TBuff (SLit m)))
  | e :: es => Untyped e es
  end.

Section ContractCallExamples.
Local Open Scope string_scope.

(** The contract [.registry] of the example deployer. *)
#[local] Definition registry : contract_id :=
  {| ci_issuer := example_principal; ci_name := "registry"; ci_wf := eq_refl |}.

(** [(define-read-only (get (id uint)) (ok (as principal .registry)))],
    with the result type [(response principal uint)]. *)
#[local] Definition get_sig : fn_sig :=
  {| fs_name := "get"; fs_kind := IfReadOnly; fs_params := [TUInt];
     fs_result := TResponse TPrincipal TUInt |}.

(** [.registry] declares [get], and the trait [lookup] of [.registry]
    requires it. *)
#[local] Definition ex_decls : fn_decls := fun c f =>
  if contract_id_eq_dec c registry then if String.eqb f "get" then Some get_sig else None
  else None.

#[local] Definition lookup : trait_id := {| ti_contract := registry; ti_name := "lookup" |}.

#[local] Definition lookup_defs : trait_defs := fun x =>
  if trait_id_eq_dec x lookup then Some [get_sig] else None.

#[local] Definition cc (t : ty) (f : string) (ts : list ty) : typed :=
  contract_call_type lookup_defs none_conform ex_decls example_contract t f ts.

(** In [.counter]: [(contract-call? .registry get u1)] is a
    [(response principal uint)], and so is [(contract-call? r get u1)]
    with [r : (trait .registry.lookup)]. [(contract-call? .registry get)]
    is [arity-mismatch], [(contract-call? .registry get 1)]
    [type-mismatch], [(contract-call? .registry put u1)] and
    [(contract-call? r put u1)] [undeclared-function],
    [(contract-call? .counter get u1)] [self-call], and
    [(contract-call? (panic) get u1)] [type-mismatch]. *)
Example contract_call_examples :
  cc (TContract registry) "get" [TUInt] = Typed (TResponse TPrincipal TUInt)
  /\ cc (TTrait lookup) "get" [TUInt] = Typed (TResponse TPrincipal TUInt)
  /\ cc (TContract registry) "get" [] = Untyped (TArityMismatch "get") []
  /\ cc (TContract registry) "get" [TInt] = Untyped TTypeMismatch []
  /\ cc (TContract registry) "put" [TUInt] = Untyped (TUndeclaredFunction "put") []
  /\ cc (TTrait lookup) "put" [TUInt] = Untyped (TUndeclaredFunction "put") []
  /\ cc (TContract example_contract) "get" [TUInt] = Untyped TSelfCall []
  /\ cc TNever "get" [TUInt] = Untyped TTypeMismatch [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** In [.counter]: [(contract-call-raw? .registry put 0x01 u8)] is a
    [(response (buff 8) (buff 8))], whatever [.registry] declares;
    [(contract-call-raw? .registry put u1 u8)] is [type-mismatch], and
    [(contract-call-raw? .counter put 0x01 u8)] [self-call]. *)
Example contract_call_raw_examples :
  contract_call_raw_type example_contract (TContract registry) (TBuff (SLit 1)) 8
  = Typed (TResponse (TBuff (SLit 8)) (TBuff (SLit 8)))
  /\ contract_call_raw_type example_contract (TContract registry) TUInt 8
     = Untyped TTypeMismatch []
  /\ contract_call_raw_type example_contract (TContract example_contract) (TBuff (SLit 1)) 8
     = Untyped TSelfCall [].
Proof. vm_compute. repeat split; reflexivity. Qed.

End ContractCallExamples.

(** ** The rules of [as-contract?] and [restrict-assets?]

    [(as-contract? (allowance ...) body)] and
    [(restrict-assets? owner (allowance ...) body)] (2.5.9):
    - each allowance argument has the type the table of 2.5.9 gives it,
      by subtyping, or [type-mismatch]: an [amount] a [uint], a
      [contract] a [principal], a [token-name] a [(string-ascii N)] with
      [N] at most the identifier limit (2.8), so a subtype of
      [(string-ascii L)], [L] that limit ([max_identifier_length]);
    - [identifiers] is a [(list N T)] with [T] storable: a list type, or
      [type-mismatch], whose element type is storable, or [not-storable]
      (C4). As for a primitive whose type variable must be storable
      (chapter 3), [T] is the element type of the argument, the least
      one it admits: a list of trait values is not storable, though
      [principal] is above its elements;
    - [owner] is a [principal], or [type-mismatch];
    - there are at most as many allowances as the allowance limit
      ([max_allowances], 2.8), or [too-many-allowances]
      (C8). [(with-all-assets-unsafe)] is the only allowance of its
      list and only in [as-contract?], which the grammar encodes;
    - the form has type [(response T uint)], with [T] the type of the
      body ([body_type]). A [return] that crosses the form does not
      change its type: it is one of the function's result types, as
      any [return] (2.5.4).
    Allowance arguments and the owner are typed in the enclosing
    context, and the body in it too: [as-contract?] changes the
    context's [sender] and [caller] fields (3.9), not the names in
    scope. *)

Section AllowanceRules.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** [type-mismatch] when [t] is not a subtype of [u]. *)
  Definition sub_errors (t u : ty) : list type_error :=
    if subtypeb defs conforms t u then [] else [TTypeMismatch].

  (** An [identifiers] argument of type [t]: a list of a storable
      element type, or [never], which is any list. *)
  Definition identifiers_errors (t : ty) : list type_error :=
    match t with
    | TList _ e => if storable e then [] else [TNotStorable]
    | TNever => []
    | _ => [TTypeMismatch]
    end.

  (** An allowance whose arguments have the types it holds. *)
  Definition allowance_errors (a : allowance ty) : list type_error :=
    match a with
    | WithStx x | WithStaking x => sub_errors x TUInt
    | WithFt c n x =>
        sub_errors c TPrincipal ++ sub_errors n (TAscii (SLit max_identifier_length))
        ++ sub_errors x TUInt
    | WithNft c n ids =>
        sub_errors c TPrincipal ++ sub_errors n (TAscii (SLit max_identifier_length))
        ++ identifiers_errors ids
    | WithPox => []
    end.

  (** A list of allowances: [too-many-allowances] beyond the limit, and
      the errors of each. *)
  Definition allowances_errors (l : list (allowance ty)) : list type_error :=
    (if (max_allowances <? N.of_nat (length l))%N then [TTooManyAllowances] else [])
    ++ flat_map allowance_errors l.

  (** The type of a form with errors [es] and body type [t]:
      [(response t uint)] when there is none. *)
  Definition allowance_form_type (es : list type_error) (t : ty) : typed :=
    match es with
    | [] => Typed (TResponse t TUInt)
    | e :: es' => Untyped e es'
    end.

  (** [(as-contract? allows body)], with the body of type [t]. *)
  Definition as_contract_type (allows : contract_allowances ty) (t : ty) : typed :=
    match allows with
    | AllAssetsUnsafe => allowance_form_type [] t
    | Allowances l => allowance_form_type (allowances_errors l) t
    end.

  (** [(restrict-assets? owner allows body)], with [owner : o] and the
      body of type [t]. *)
  Definition restrict_assets_type (o : ty) (l : list (allowance ty)) (t : ty) : typed :=
    allowance_form_type (sub_errors o TPrincipal ++ allowances_errors l) t.
End AllowanceRules.

Section AllowanceExamples.
Local Open Scope string_scope.

#[local] Definition ac := as_contract_type no_defs none_conform.
#[local] Definition ra := restrict_assets_type no_defs none_conform.

(** [(as-contract? ((with-stx u100)) u1)] is a [(response uint uint)],
    and so is [(as-contract? ((with-all-assets-unsafe)) u1)];
    [(as-contract? ((with-stx 100)) u1)] is [type-mismatch], and one
    [(with-pox)] more than the allowance limit is
    [too-many-allowances]. *)
Example as_contract_examples :
  ac (Allowances [WithStx TUInt]) TUInt = Typed (TResponse TUInt TUInt)
  /\ ac AllAssetsUnsafe TUInt = Typed (TResponse TUInt TUInt)
  /\ ac (Allowances [WithStx TInt]) TUInt = Untyped TTypeMismatch []
  /\ ac (Allowances (repeat WithPox (S (N.to_nat max_allowances)))) TUInt
     = Untyped TTooManyAllowances [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** With [token] the contract [.token], [p : principal] and
    [r : (trait extension)]:
    [(restrict-assets? p ((with-ft .token "coin" u10)) u1)] and
    [(restrict-assets? p ((with-nft .token "item" (list u1 u2))) u1)]
    are [(response uint uint)]; [(restrict-assets? 1 () u1)] is
    [type-mismatch], so is a token name one character longer than the
    identifier limit, and
    [(with-nft .token "item" (list r))] is [not-storable]. *)
Example restrict_assets_examples :
  let token := TContract {| ci_issuer := example_principal; ci_name := "token";
                            ci_wf := eq_refl |} in
  ra TPrincipal [WithFt token (TAscii (SLit 4)) TUInt] TUInt = Typed (TResponse TUInt TUInt)
  /\ ra TPrincipal [WithNft token (TAscii (SLit 4)) (TList (SLit 2) TUInt)] TUInt
     = Typed (TResponse TUInt TUInt)
  /\ ra TInt [] TUInt = Untyped TTypeMismatch []
  /\ ra TPrincipal [WithFt token (TAscii (SLit (N.succ max_identifier_length))) TUInt] TUInt
     = Untyped TTypeMismatch []
  /\ ra TPrincipal [WithNft token (TAscii (SLit 4)) (TList (SLit 1) (TTrait example_trait))]
       TUInt
     = Untyped TNotStorable [].
Proof. vm_compute. repeat split; reflexivity. Qed.

End AllowanceExamples.

(** ** The rules of the dedicated primitive forms

    Six primitives take a size or a type argument, and [map] has a
    keyword for its name, so their calls have their own forms (2.5.5,
    3.3, 3.4). Each is a call of the primitive, resolved as any call
    ([call_type]), with the size or type as an argument
    ([CallSize], [CallType]):
    - [(as-max-len? e M)] and [(uint-to-buff-be e W)] and the three
      other [*-to-buff-*] forms take a size term (2.3.1), which gives a
      size ([size_term_size]): a [uint] literal its value, a name the
      value of the static [uint] constant or the size of the size
      variable it names ([tc_sizes]). A bare [int] literal there is
      [int-as-size] (C11), and another name [non-static-size] (C12). A
      size above the bound the primitive states, 16 for the width of
      the [*-to-buff-*] forms (3.4), is [size-out-of-range]: the
      signatures state the bound as a condition ([CSizeAtMost]), and
      the form reports it instead of resolution's
      [no-matching-candidate].
    - [(from-consensus-buff? T e)] takes a type, [T] elaborated with the
      instance's substitution applied, which MUST be storable (3.4), or
      [not-storable] (C4): the signature states it as a condition
      ([CStorable]), and the form reports it instead of resolution's.
    - [(map f xs)] is the call of [map] with the arguments [f] and
      [xs], as an application writes them ([arg_of_name]): the form
      only fixes their number (3.3), so it needs no rule of its own.
    The type written in [from-consensus-buff?] is also subject to the
    value size limit (2.3.1), checked with the other size limits. *)

(** The size a size term gives in [ctx], or its error. *)
Definition size_term_size (ctx : tctx) (n : size_term) : N + type_error :=
  match n with
  | SizeTermUInt u => inl (Z.to_N (rval u))
  | SizeTermInt _ => inr TIntAsSize
  | SizeTermName x =>
      match tc_sizes ctx x with
      | Some k => inl k
      | None => inr (TNonStaticSize x)
      end
  end.

(** The primitive a form with a size argument calls. *)
Definition prim_with_size_name (p : prim_with_size) : string :=
  match p with
  | AsMaxLen => "as-max-len?"
  | UIntToBuffBE => "uint-to-buff-be"
  | UIntToBuffLE => "uint-to-buff-le"
  | IntToBuffBE => "int-to-buff-be"
  | IntToBuffLE => "int-to-buff-le"
  end.

(** [size-out-of-range] when a candidate bounds a size below [n]: the
    primitives with a size argument bound that size only. *)
Definition size_bound_errors (gs : list signature) (n : N) : list type_error :=
  if existsb (fun s => existsb (fun c => match c with
                                         | CSizeAtMost _ b => (b <? n)%N
                                         | CStorable _ => false
                                         end) (sg_conds s)) gs
  then [TSizeOutOfRange] else [].

Section DedicatedRules.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable def_result : signature -> subst -> option N -> option typed.

  Local Abbreviation call := (call_type defs conforms serialized_size def_result).

  (** [(p e n)] in [ctx], with [e : t] and the size term [n]; [None] as
      for a call ([call_type]). *)
  Definition prim_with_size_type (ctx : tctx) (p : prim_with_size) (t : ty) (n : size_term)
      : option typed :=
    let f := prim_with_size_name p in
    match size_term_size ctx n with
    | inr e => Some (Untyped e [])
    | inl k =>
        match size_bound_errors (call_candidates ctx f) k with
        | [] => call ctx f [CallValue t; CallSize k] None
        | e :: es => Some (Untyped e es)
        end
    end.

  (** [(from-consensus-buff? T e)] in [ctx], with [T] elaborated to [u]
      and [e : t]; [None] as for a call ([call_type]). *)
  Definition from_consensus_buff_type (ctx : tctx) (u t : ty) : option typed :=
    if storable u
    then call ctx "from-consensus-buff?" [CallType u; CallValue t] None
    else Some (Untyped TNotStorable []).
End DedicatedRules.

Section DedicatedExamples.
Local Open Scope string_scope.

(** A context with the static constant [WIDTH], of [u8], and the size
    variable [N] of the instance at [4]. *)
#[local] Definition ctx_sizes : tctx :=
  {| tc_contract := example_contract;
     tc_names := tc_names ctx_x;
     tc_sizes := fun y => if String.eqb y "WIDTH" then Some 8%N
                          else if String.eqb y "N" then Some 4%N else None |}.

#[local] Definition pws := prim_with_size_type no_defs none_conform no_size no_results ctx_sizes.

(** With [s : (buff 10)]: [(as-max-len? s u4)] is an
    [(optional (buff 4))], and so is [(as-max-len? s N)];
    [(uint-to-buff-be u1 WIDTH)] is a [(buff 8)];
    [(as-max-len? s 4)] is [int-as-size], [(as-max-len? s x)], [x] a
    parameter, [non-static-size], and [(uint-to-buff-be u1 u17)]
    [size-out-of-range]. *)
Example prim_with_size_examples :
  pws AsMaxLen (TBuff (SLit 10)) (SizeTermUInt {| rval := 4%Z; rwf := eq_refl |})
  = Some (Typed (TOptional (TBuff (SLit 4))))
  /\ pws AsMaxLen (TBuff (SLit 10)) (SizeTermName "N")
     = Some (Typed (TOptional (TBuff (SLit 4))))
  /\ pws UIntToBuffBE TUInt (SizeTermName "WIDTH") = Some (Typed (TBuff (SLit 8)))
  /\ pws AsMaxLen (TBuff (SLit 10)) (SizeTermInt {| rval := 4%Z; rwf := eq_refl |})
     = Some (Untyped TIntAsSize [])
  /\ pws AsMaxLen (TBuff (SLit 10)) (SizeTermName "x")
     = Some (Untyped (TNonStaticSize "x") [])
  /\ pws UIntToBuffBE TUInt (SizeTermUInt {| rval := 17%Z; rwf := eq_refl |})
     = Some (Untyped TSizeOutOfRange []).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** With [b : (buff 9)]: [(from-consensus-buff? int b)] is an
    [(optional int)]; [(from-consensus-buff? (trait extension) b)] is
    [not-storable]. *)
Example from_consensus_buff_examples :
  from_consensus_buff_type no_defs none_conform no_size no_results ctx_sizes TInt
    (TBuff (SLit 9))
  = Some (Typed (TOptional TInt))
  /\ from_consensus_buff_type no_defs none_conform no_size no_results ctx_sizes
       (TTrait example_trait) (TBuff (SLit 9))
     = Some (Untyped TNotStorable []).
Proof. vm_compute. split; reflexivity. Qed.

End DedicatedExamples.

(** ** The size limits

    Two limits apply to a type's [serialized-size], by where the type
    occurs (2.3.1, 2.8):
    - the value size limit, to the type of every name, a [let] or
      [match] binding or a parameter of a function, not of a macro; to
      every function result; and to every type written in source;
    - the intermediate size limit, to the type of every other
      expression: a primitive's argument, a list or tuple under
      construction, or a macro's argument, checked where it lands after
      expansion.
    A value written to storage, emitted in an event or passed to
    [contract-call?] is so at a declared type: the storage definition's
    or the event's, written in source and so within the value size
    limit (3.10), or the callee's parameter type, which its [abi.types]
    keeps within it (2.5.8; 08-value-interpretation 5.1). The argument
    that gives the value is an expression like any other.

    Every type is also nested at most as deep as the type depth limit
    (2.3.1, 2.8). Nesting depth is counted the same way everywhere
    (08-value-interpretation 3): it is the height of the type
    ([ty_height]), [0] for a type with no component, as [never], [int],
    [uint], [bool], a buffer or a string, and one more than its deepest
    component for a list, an optional, a response or a tuple.

    A type over the limit of its position is [value-too-large] or
    [intermediate-too-large], and one nested too deep is
    [type-too-deep]. Typing an expression ([type_expr]) decides each
    type's position; this section gives the check ([limit_errors]). *)

(** Where a type occurs, for the size limits. *)
Inductive size_position := PosValue | PosIntermediate.

(** The size limit of a position. *)
Definition position_limit (p : size_position) : N :=
  match p with
  | PosValue => max_value_size
  | PosIntermediate => max_intermediate_size
  end.

(** The error of a type over the size limit of a position. *)
Definition too_large (p : size_position) : type_error :=
  match p with
  | PosValue => TValueTooLarge
  | PosIntermediate => TIntermediateTooLarge
  end.

Section SizeLimits.
  Variable serialized_size : ty -> N.

  (** The errors of a type at a position: [type-too-deep] beyond the
      depth limit, and the position's error beyond its size limit. *)
  Definition limit_errors (p : size_position) (t : ty) : list type_error :=
    (if (max_type_depth <? N.of_nat (ty_height t))%N then [TTypeTooDeep] else [])
    ++ (if (position_limit p <? serialized_size t)%N then [too_large p] else []).
End SizeLimits.

Section SizeLimitExamples.

(** For the examples, a size that is a buffer's bound and [1] for any
    other type. *)
#[local] Definition buff_size (t : ty) : N :=
  match t with TBuff (SLit n) => n | _ => 1%N end.

#[local] Definition lim := limit_errors buff_size.

(** With [V] the value size limit and [I] the intermediate one:
    a [(buff V)] is within both limits, and a [(buff V+1)] within the
    intermediate one only: it may be a primitive's argument, not a
    [let] binding. A [(buff I+1)] is within neither. [int] has depth
    [0], so as many [optional]s around it as the depth limit are within
    it, and one more is [type-too-deep] at any position. *)
Example limit_examples :
  lim PosValue (TBuff (SLit max_value_size)) = []
  /\ lim PosValue (TBuff (SLit (N.succ max_value_size))) = [TValueTooLarge]
  /\ lim PosIntermediate (TBuff (SLit (N.succ max_value_size))) = []
  /\ lim PosIntermediate (TBuff (SLit (N.succ max_intermediate_size)))
     = [TIntermediateTooLarge]
  /\ lim PosIntermediate (Nat.iter (N.to_nat max_type_depth) TOptional TInt) = []
  /\ lim PosIntermediate (Nat.iter (S (N.to_nat max_type_depth)) TOptional TInt)
     = [TTypeTooDeep].
Proof. vm_compute. repeat split; reflexivity. Qed.

End SizeLimitExamples.

(** ** Typing an expression

    [type_expr] types an expression of an instance body: it types the
    operands, then applies the rule of the form, as the sections above
    state them. Macros are expanded before typing (2.6.3), so no call
    names one. Its outcome ([outcome]) is
    - the expression's type, when it has one;
    - the errors found in it: those of its operands, and those of its
      own rule when every operand has a type. A rule whose operand has
      no type reports nothing of its own: the error is the operand's
      (5.4);
    - the types of the [return]s in it, which the enclosing function's
      result gathers (2.6.4).
    Every error reported is one the expression has, but not every one:
    where a name cannot be bound, as a [let] binding that has no type or
    rebinds a name, what follows in its scope is not typed, since every
    use of the name would report an error that is not where a rule is
    broken (5.4).

    What each form adds to its rule:
    - a name (2.5.1) has the type of the value it denotes. A name of a
      function, a storage definition, a token, an event or a primitive
      is [not-a-value], and one that names nothing [undefined-name];
    - in an application (2.5.5), and in [(map f xs)], an argument that
      names a function, a storage definition, a token or an event is a
      reference or function argument ([arg_of_name]); every other
      argument is a value, of its type;
    - the expression a [let] binds and the name a [match] arm binds are
      at the value size limit, and every expression at the intermediate
      one (2.3.1), except a [let]-bound expression, which is the name's;
      a type written in [as] or [from-consensus-buff?] is at the value
      size limit, as every type written in source. The written type is
      elaborated with the instance's substitution applied
      ([elab_src]), and its errors are reported as they are
      ([TElab]);
    - a [match] arm that binds a name is typed in the context with it,
      the scrutinee's component its type. An arm is typed only when the
      scrutinee has the type its pair of arms requires, since it is the
      scrutinee that gives the bound name its type;
    - [(return e)] adds the type of [e] to the returns. *)

(** What typing an expression gives. *)
Record outcome := {
  o_type : option ty;
  o_errors : list type_error;
  o_returns : list ty;
}.

(** The outcome of a form whose operands have the outcomes [os] and
    whose rule gives [r]: the operands' errors and returns, and the
    rule's type or errors. [r] is [None] when the rule does not apply:
    an operand has no type, and its errors are the form's, or a call's
    instance has an undefined result, which [Typing.Reports] shows does
    not happen. *)
Definition with_result (os : list outcome) (r : option typed) : outcome :=
  let es := flat_map o_errors os in
  let rs := flat_map o_returns os in
  match r with
  | Some (Typed t) => {| o_type := Some t; o_errors := es; o_returns := rs |}
  | Some (Untyped e es') => {| o_type := None; o_errors := es ++ e :: es'; o_returns := rs |}
  | None => {| o_type := None; o_errors := es; o_returns := rs |}
  end.

(** A rule of the type of the operand [o], applied when it has one. *)
Definition rule1 (o : outcome) (f : ty -> option typed) : option typed :=
  match o_type o with
  | Some t => f t
  | None => None
  end.

(** A rule of the types of the operands [o1] and [o2], applied when
    both have one. *)
Definition rule2 (o1 o2 : outcome) (f : ty -> ty -> option typed) : option typed :=
  match o_type o1, o_type o2 with
  | Some t1, Some t2 => f t1 t2
  | _, _ => None
  end.

(** A rule of the types of the operands [os], applied when every one
    has one. *)
Definition rule_all (os : list outcome) (f : list ty -> option typed) : option typed :=
  match all_some o_type os with
  | Some ts => f ts
  | None => None
  end.

(** [o] with the errors [es] added. *)
Definition add_errors (es : list type_error) (o : outcome) : outcome :=
  {| o_type := o_type o; o_errors := o_errors o ++ es; o_returns := o_returns o |}.

(** The errors [es], with no type. *)
Definition errors_only (es : list type_error) : outcome :=
  {| o_type := None; o_errors := es; o_returns := [] |}.

(** [o], after the outcomes [os] of what precedes it in its scope: their
    errors and returns too. *)
Definition after (os : list outcome) (o : outcome) : outcome :=
  {| o_type := o_type o; o_errors := flat_map o_errors os ++ o_errors o;
     o_returns := flat_map o_returns os ++ o_returns o |}.

(** [o] with the type of [(return e)], [e] of outcome [o]: [never] in a
    function body, and the type of [e] added to the returns. *)
Definition returned (in_function : bool) (o : outcome) : outcome :=
  let r := with_result [o] (rule1 o (fun _ => Some (return_type in_function))) in
  {| o_type := o_type r; o_errors := o_errors r;
     o_returns := o_returns r ++ match o_type o with Some t => [t] | None => [] end |}.

(** The outcome of an elaborated type. *)
Definition of_elab (r : elab ty) : outcome :=
  match r with
  | Ok t => {| o_type := Some t; o_errors := []; o_returns := [] |}
  | Err e es => errors_only (map TElab (e :: es))
  end.

(** The type of a name in value position. *)
Definition name_type (ctx : tctx) (x : string) : typed :=
  match tc_names ctx x with
  | Some (EValue t) => Typed t
  | Some _ => Untyped (TNotAValue x) []
  | None =>
      match prim_named x with
      | Some _ => Untyped (TNotAValue x) []
      | None => Untyped (TUndefinedName x) []
      end
  end.

(** The outcome of a name in value position. *)
Definition name_outcome (ctx : tctx) (x : string) : outcome :=
  with_result [] (Some (name_type ctx x)).

(** The outcome of a body whose expressions have the outcomes
    [o :: os]. *)
Definition body_outcome (o : outcome) (os : list outcome) : outcome :=
  with_result (o :: os) (rule1 o (fun t => rule_all os (fun ts => Some (body_type t ts)))).

(** The outcome of a [match] with the scrutinee's outcome [o], of the
    type its arms require, and the arms' outcomes [o1] and [o2]. *)
Definition arms_outcome (defs : trait_defs) (conforms : contract_id -> trait_id -> bool)
    (o o1 o2 : outcome) : outcome :=
  with_result [o; o1; o2] (rule2 o1 o2 (fun t1 t2 => Some (arms_type defs conforms t1 t2))).

(** The outcome of a [match] whose scrutinee, of outcome [o], has a
    type other than the one its arms require. *)
Definition wrong_arms (o : outcome) : outcome :=
  with_result [o] (Some (Untyped TWrongMatchArms [])).

(** The types of an allowance's arguments, when each has one. *)
Definition allowance_types (a : allowance outcome) : option (allowance ty) :=
  match a with
  | WithStx x => option_map WithStx (o_type x)
  | WithStaking x => option_map WithStaking (o_type x)
  | WithFt c n x =>
      match o_type c, o_type n, o_type x with
      | Some c', Some n', Some x' => Some (WithFt c' n' x')
      | _, _, _ => None
      end
  | WithNft c n ids =>
      match o_type c, o_type n, o_type ids with
      | Some c', Some n', Some ids' => Some (WithNft c' n' ids')
      | _, _, _ => None
      end
  | WithPox => Some WithPox
  end.

Section TypeExpr.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable def_result : signature -> subst -> option N -> option typed.
  Variable decls : fn_decls.
  (** The elaboration of a type written in the body, with the
      instance's substitution applied. *)
  Variable elab_src : src_ty -> elab ty.

  Local Abbreviation call := (call_type defs conforms serialized_size def_result).

  (** [o] with the errors of its type at the position [p]. *)
  Definition limited (p : size_position) (o : outcome) : outcome :=
    add_errors (match o_type o with
                | Some t => limit_errors serialized_size p t
                | None => []
                end) o.

  (** The outcome of an arm whose body is typed in [ctx] with [x : t]
      bound, as the outcome [o'] the typing [k] gives in the extended
      context. *)
  Definition bound_arm (ctx : tctx) (x : string) (t : ty) (k : tctx -> outcome) : outcome :=
    match bind_value ctx x t with
    | inl ctx' => add_errors (limit_errors serialized_size PosValue t) (k ctx')
    | inr err => errors_only [err]
    end.

  Fixpoint type_expr (ctx : tctx) (in_fn : bool) (pos : size_position) (e : expr) {struct e}
      : outcome :=
    limited pos
    match e with
    | ELit l =>
        {| o_type := Some (literal_type (ci_issuer (tc_contract ctx)) l);
           o_errors := []; o_returns := [] |}
    | EName x => name_outcome ctx x
    | ELet bs b =>
        let '(c, os) :=
          fold_left
            (fun acc xe =>
               match acc, xe with
               | (Some c, os), (x, e1) =>
                   let o := type_expr c in_fn PosValue e1 in
                   match o_type o with
                   | Some t =>
                       match bind_value c x t with
                       | inl c' => (Some c', os ++ [o])
                       | inr err => (None, os ++ [o; errors_only [err]])
                       end
                   | None => (None, os ++ [o])
                   end
               | (None, os), _ => (None, os)
               end) bs (Some ctx, []) in
        match c with
        | Some c' =>
            after os
              match b with
              | Body e0 es =>
                  body_outcome (type_expr c' in_fn PosIntermediate e0)
                    (map (type_expr c' in_fn PosIntermediate) es)
              end
        | None => with_result os None
        end
    | EBegin b =>
        match b with
        | Body e0 es =>
            body_outcome (type_expr ctx in_fn PosIntermediate e0)
              (map (type_expr ctx in_fn PosIntermediate) es)
        end
    | EMatchOptional s x sb nb =>
        let o := type_expr ctx in_fn PosIntermediate s in
        match o_type o with
        | Some (TOptional u) =>
            let o1 := bound_arm ctx x u (fun c =>
                        match sb with
                        | Body e0 es =>
                            body_outcome (type_expr c in_fn PosIntermediate e0)
                              (map (type_expr c in_fn PosIntermediate) es)
                        end) in
            let o2 := match nb with
                      | Body e0 es =>
                          body_outcome (type_expr ctx in_fn PosIntermediate e0)
                            (map (type_expr ctx in_fn PosIntermediate) es)
                      end in
            arms_outcome defs conforms o o1 o2
        | Some _ => wrong_arms o
        | None => with_result [o] None
        end
    | EMatchResponse s x ob y eb =>
        let o := type_expr ctx in_fn PosIntermediate s in
        match o_type o with
        | Some (TResponse a b') =>
            let o1 := bound_arm ctx x a (fun c =>
                        match ob with
                        | Body e0 es =>
                            body_outcome (type_expr c in_fn PosIntermediate e0)
                              (map (type_expr c in_fn PosIntermediate) es)
                        end) in
            let o2 := bound_arm ctx y b' (fun c =>
                        match eb with
                        | Body e0 es =>
                            body_outcome (type_expr c in_fn PosIntermediate e0)
                              (map (type_expr c in_fn PosIntermediate) es)
                        end) in
            arms_outcome defs conforms o o1 o2
        | Some _ => wrong_arms o
        | None => with_result [o] None
        end
    | EMatchBool s tb fb =>
        let o := type_expr ctx in_fn PosIntermediate s in
        match o_type o with
        | Some TBool =>
            let o1 := match tb with
                      | Body e0 es =>
                          body_outcome (type_expr ctx in_fn PosIntermediate e0)
                            (map (type_expr ctx in_fn PosIntermediate) es)
                      end in
            let o2 := match fb with
                      | Body e0 es =>
                          body_outcome (type_expr ctx in_fn PosIntermediate e0)
                            (map (type_expr ctx in_fn PosIntermediate) es)
                      end in
            arms_outcome defs conforms o o1 o2
        | Some _ => wrong_arms o
        | None => with_result [o] None
        end
    | EAnd e1 e2 es | EOr e1 e2 es =>
        let os := type_expr ctx in_fn PosIntermediate e1 :: type_expr ctx in_fn PosIntermediate e2
                    :: map (type_expr ctx in_fn PosIntermediate) es in
        with_result os (rule_all os (fun ts => Some (bool_operands_type defs conforms ts)))
    | EReturn e1 => returned in_fn (type_expr ctx in_fn PosIntermediate e1)
    | ESome e1 =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        with_result [o] (rule1 o (fun t => Some (Typed (some_type t))))
    | EOk e1 =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        with_result [o] (rule1 o (fun t => Some (Typed (ok_type t))))
    | EErr e1 =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        with_result [o] (rule1 o (fun t => Some (Typed (err_type t))))
    | EList es =>
        let os := map (type_expr ctx in_fn PosIntermediate) es in
        with_result os (rule_all os (fun ts => Some (list_type defs conforms ts)))
    | ETuple fs =>
        let os := map (fun xe => let '(_, e1) := xe in type_expr ctx in_fn PosIntermediate e1) fs in
        with_result os (rule_all os (fun ts => Some (tuple_type (combine (map fst fs) ts))))
    | EGet x e1 =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        with_result [o] (rule1 o (fun t => Some (get_type x t)))
    | EMerge e1 e2 =>
        let o1 := type_expr ctx in_fn PosIntermediate e1 in
        let o2 := type_expr ctx in_fn PosIntermediate e2 in
        with_result [o1; o2] (rule2 o1 o2 (fun t1 t2 => Some (merge_type t1 t2)))
    | EContractCall t f args =>
        let o := type_expr ctx in_fn PosIntermediate t in
        let os := map (type_expr ctx in_fn PosIntermediate) args in
        with_result (o :: os)
          (rule1 o (fun u => rule_all os (fun us =>
             Some (contract_call_type defs conforms decls (tc_contract ctx) u f us))))
    | EContractCallRaw t _ a n =>
        let o1 := type_expr ctx in_fn PosIntermediate t in
        let o2 := type_expr ctx in_fn PosIntermediate a in
        match size_term_size ctx n with
        | inl m =>
            with_result [o1; o2]
              (rule2 o1 o2 (fun u v => Some (contract_call_raw_type (tc_contract ctx) u v m)))
        | inr err => with_result [o1; o2] (Some (Untyped err []))
        end
    | EAsContract allows b =>
        let ob := match b with
                  | Body e0 es =>
                      body_outcome (type_expr ctx in_fn PosIntermediate e0)
                        (map (type_expr ctx in_fn PosIntermediate) es)
                  end in
        match allows with
        | AllAssetsUnsafe =>
            with_result [ob]
              (rule1 ob (fun t => Some (as_contract_type defs conforms AllAssetsUnsafe t)))
        | Allowances l =>
            let oas :=
              map (fun a => match a with
                            | WithStx x => WithStx (type_expr ctx in_fn PosIntermediate x)
                            | WithStaking x => WithStaking (type_expr ctx in_fn PosIntermediate x)
                            | WithFt c n x =>
                                WithFt (type_expr ctx in_fn PosIntermediate c)
                                  (type_expr ctx in_fn PosIntermediate n)
                                  (type_expr ctx in_fn PosIntermediate x)
                            | WithNft c n ids =>
                                WithNft (type_expr ctx in_fn PosIntermediate c)
                                  (type_expr ctx in_fn PosIntermediate n)
                                  (type_expr ctx in_fn PosIntermediate ids)
                            | WithPox => WithPox
                            end) l in
            with_result (flat_map allowance_args oas ++ [ob])
              (match all_some allowance_types oas with
               | Some las =>
                   rule1 ob (fun t => Some (as_contract_type defs conforms (Allowances las) t))
               | None => None
               end)
        end
    | ERestrictAssets owner l b =>
        let oo := type_expr ctx in_fn PosIntermediate owner in
        let ob := match b with
                  | Body e0 es =>
                      body_outcome (type_expr ctx in_fn PosIntermediate e0)
                        (map (type_expr ctx in_fn PosIntermediate) es)
                  end in
        let oas :=
          map (fun a => match a with
                        | WithStx x => WithStx (type_expr ctx in_fn PosIntermediate x)
                        | WithStaking x => WithStaking (type_expr ctx in_fn PosIntermediate x)
                        | WithFt c n x =>
                            WithFt (type_expr ctx in_fn PosIntermediate c)
                              (type_expr ctx in_fn PosIntermediate n)
                              (type_expr ctx in_fn PosIntermediate x)
                        | WithNft c n ids =>
                            WithNft (type_expr ctx in_fn PosIntermediate c)
                              (type_expr ctx in_fn PosIntermediate n)
                              (type_expr ctx in_fn PosIntermediate ids)
                        | WithPox => WithPox
                        end) l in
        with_result (oo :: flat_map allowance_args oas ++ [ob])
          (match all_some allowance_types oas with
           | Some las =>
               rule2 oo ob (fun u t => Some (restrict_assets_type defs conforms u las t))
           | None => None
           end)
    | EAs t e1 =>
        let ou := of_elab (elab_src t) in
        let o := type_expr ctx in_fn PosIntermediate e1 in
        add_errors (match o_type ou with
                    | Some u => limit_errors serialized_size PosValue u
                    | None => []
                    end)
          (with_result [ou; o] (rule2 ou o (fun u t => Some (as_type defs conforms u t))))
    | EPrimWithSize p e1 n =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        match size_term_size ctx n with
        | inl _ =>
            with_result [o]
              (rule1 o (fun t => prim_with_size_type defs conforms serialized_size
                                   def_result ctx p t n))
        | inr err => with_result [o] (Some (Untyped err []))
        end
    | EFromConsensusBuff t e1 =>
        let ou := of_elab (elab_src t) in
        let o := type_expr ctx in_fn PosIntermediate e1 in
        add_errors (match o_type ou with
                    | Some u => limit_errors serialized_size PosValue u
                    | None => []
                    end)
          (with_result [ou; o]
             (rule2 ou o (from_consensus_buff_type defs conforms serialized_size def_result ctx)))
    | Ast.EMap f e1 =>
        let o := type_expr ctx in_fn PosIntermediate e1 in
        match arg_of_name ctx f with
        | Some ca => with_result [o] (rule1 o (fun t => call ctx "map" [ca; CallValue t] None))
        | None =>
            let ofn := name_outcome ctx f in
            with_result [ofn; o]
              (rule2 ofn o (fun tf t => call ctx "map" [CallValue tf; CallValue t] None))
        end
    | EApp f args sp =>
        let ras := map (fun a => match a with
                                 | EName x =>
                                     match arg_of_name ctx x with
                                     | Some ca => inl ca
                                     | None => inr (type_expr ctx in_fn PosIntermediate a)
                                     end
                                 | _ => inr (type_expr ctx in_fn PosIntermediate a)
                                 end) args in
        let osp := option_map (type_expr ctx in_fn PosIntermediate) sp in
        let os := flat_map (fun r => match r with inl _ => [] | inr o => [o] end) ras
                  ++ option_exprs osp in
        with_result os
          (match all_some (fun r => match r with
                                    | inl ca => Some ca
                                    | inr o => option_map CallValue (o_type o)
                                    end) ras with
           | Some cargs =>
               match osp with
               | Some o => rule1 o (fun t => call ctx f cargs (Some t))
               | None => call ctx f cargs None
               end
           | None => None
           end)
    end.
End TypeExpr.

Section TypeExprExamples.
Local Open Scope string_scope.

(** An elaboration context with no definitions, for [example_contract]. *)
#[local] Definition empty_elab : elab_ctx :=
  {| ec_contract := example_contract; ec_aliases := fun _ => None; ec_traits := fun _ => false;
     ec_external := fun _ => None; ec_values := fun _ => false;
     ec_static_sizes := fun _ => None |}.

(** Typing in [ctx_x], with [x : int], in a function body or not. *)
#[local] Definition te (in_fn : bool) : expr -> outcome :=
  type_expr no_defs none_conform no_size no_results (fun _ _ => None) (elab_ty empty_elab)
    ctx_x in_fn PosIntermediate.

#[local] Definition int0 : expr := ELit (LInt {| rval := 0%Z; rwf := eq_refl |}).
#[local] Definition int1 : expr := ELit (LInt {| rval := 1%Z; rwf := eq_refl |}).
#[local] Definition uint1 : expr := ELit (LUInt {| rval := 1%Z; rwf := eq_refl |}).
#[local] Definition uint2 : expr := ELit (LUInt {| rval := 2%Z; rwf := eq_refl |}).

(** A type, with no error and no return. *)
#[local] Definition typed_as (t : ty) : outcome :=
  {| o_type := Some t; o_errors := []; o_returns := [] |}.

(** [(let ((y (+ x 1))) (some y))] is an [(optional int)], and
    [(match (some x) ((some v) v) (none 0))] an [int]. *)
Example type_expr_examples :
  te true (ELet [("y", EApp "+" [EName "x"; int1] None)] (Body (ESome (EName "y")) []))
  = typed_as (TOptional TInt)
  /\ te true (EMatchOptional (ESome (EName "x")) "v" (Body (EName "v") []) (Body int0 []))
     = typed_as TInt.
Proof. vm_compute. split; reflexivity. Qed.

(** [(begin (return u1) 2)] in a function body is an [int], and its
    returns are [uint]; outside one, [(return u1)] is
    [misplaced-return], and the [begin] has no type. *)
Example type_expr_returns :
  te true (EBegin (Body (EReturn uint1) [int1]))
  = {| o_type := Some TInt; o_errors := []; o_returns := [TUInt] |}
  /\ te false (EBegin (Body (EReturn uint1) [int1]))
     = {| o_type := None; o_errors := [TMisplacedReturn]; o_returns := [TUInt] |}.
Proof. vm_compute. split; reflexivity. Qed.

(** [(let ((x u1)) x)] rebinds [x], and its body is not typed;
    [(begin (ok u1) u2)] drops a response; [(some +)] names a primitive
    as a value, and [(some z)] names nothing. *)
Example type_expr_errors :
  te true (ELet [("x", uint1)] (Body (EName "x") []))
  = errors_only [TReboundName "x"]
  /\ te true (EBegin (Body (EOk uint1) [uint2])) = errors_only [TUnhandledResponse]
  /\ te true (ESome (EName "+")) = errors_only [TNotAValue "+"]
  /\ te true (ESome (EName "z")) = errors_only [TUndefinedName "z"].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(list (+ x u1) z)] has an error in each element, and both are
    reported; the [list] rule adds none of its own. *)
Example type_expr_both_errors :
  te true (EList [EApp "+" [EName "x"; uint1] None; EName "z"])
  = errors_only [TNoMatchingCandidate "+"; TUndefinedName "z"].
Proof. vm_compute. reflexivity. Qed.

(** [(as (list 10 uint) (list))] is a [(list 10 uint)]. *)
Example type_expr_as :
  te true (EAs (SrcList (SizeLit 10) SrcUInt) (EList []))
  = typed_as (TList (SLit 10) TUInt).
Proof. vm_compute. reflexivity. Qed.

End TypeExprExamples.

(** ** Coverage of [type_expr]

    One example at least for each expression form and for each error
    [type_expr] reports, in a context with a name of each kind. *)

Section TypeExprCoverage.
Local Open Scope string_scope.

(** The contract [.counter] with the values [x : int],
    [r : (trait .registry.lookup)], [b : (buff 9)], [p : principal],
    [o : (optional uint)], [rs : (response int uint)],
    [t : { a: int }], [n : (string-ascii 4)] and
    [bs : (list 4 (buff 2))], the data variable [count] of type [uint],
    the static constant [WIDTH] of [u8] and the size variable [N] at
    [4]. *)
#[local] Definition ctx_cov : tctx :=
  {| tc_contract := example_contract;
     tc_names := fun y =>
       if String.eqb y "x" then Some (EValue TInt)
       else if String.eqb y "r" then Some (EValue (TTrait lookup))
       else if String.eqb y "b" then Some (EValue (TBuff (SLit 9)))
       else if String.eqb y "p" then Some (EValue TPrincipal)
       else if String.eqb y "o" then Some (EValue (TOptional TUInt))
       else if String.eqb y "rs" then Some (EValue (TResponse TInt TUInt))
       else if String.eqb y "t" then Some (EValue (TTuple [("a", TInt)]))
       else if String.eqb y "n" then Some (EValue (TAscii (SLit 4)))
       else if String.eqb y "bs" then Some (EValue (TList (SLit 4) (TBuff (SLit 2))))
       else if String.eqb y "count" then Some (EDataVar TUInt)
       else None;
     tc_sizes := fun y => if String.eqb y "WIDTH" then Some 8%N
                          else if String.eqb y "N" then Some 4%N else None |}.

(** Elaboration in [.counter], where the host has the trait [lookup] of
    [.registry]. *)
#[local] Definition cov_elab : elab_ctx :=
  {| ec_contract := example_contract; ec_aliases := fun _ => None; ec_traits := fun _ => false;
     ec_external := lookup_defs; ec_values := fun _ => false;
     ec_static_sizes := fun _ => None |}.

(** Typing in [ctx_cov] in a function body, with the sizes [sz]. *)
#[local] Definition tc (sz : ty -> N) : expr -> outcome :=
  type_expr lookup_defs none_conform sz no_results ex_decls (elab_ty cov_elab) ctx_cov true
    PosIntermediate.

#[local] Definition tcv : expr -> outcome := tc no_size.

#[local] Definition true_lit : expr := ELit (LBool true).
#[local] Definition uint100 : expr := ELit (LUInt {| rval := 100%Z; rwf := eq_refl |}).
#[local] Definition panic : expr := EApp "panic" [] None.
#[local] Definition dot_registry : expr :=
  ELit (LContract (ContractRel {| rval := "registry"; rwf := eq_refl |})).
#[local] Definition dot_counter : expr :=
  ELit (LContract (ContractRel {| rval := "counter"; rwf := eq_refl |})).

(** [(match rs ((ok v) v) ((err e) 0))] is an [int];
    [(match true (true 1) (false 0))] an [int];
    [(and true (panic))] a [bool]; [(or 1 true)] is [type-mismatch];
    [(err u1)] is a [(response never uint)]. *)
Example coverage_control :
  tcv (EMatchResponse (EName "rs") "v" (Body (EName "v") []) "e" (Body int0 []))
  = typed_as TInt
  /\ tcv (EMatchBool true_lit (Body int1 []) (Body int0 [])) = typed_as TInt
  /\ tcv (EAnd true_lit panic []) = typed_as TBool
  /\ tcv (EOr int1 true_lit []) = errors_only [TTypeMismatch]
  /\ tcv (EErr uint1) = typed_as (TResponse TNever TUInt).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(match x ((some v) v) (none 0))], [(match (panic) ((some v) v)
    (none 0))], [(match rs ((some v) v) (none 0))] and
    [(match 1 (true 1) (false 0))] are [wrong-match-arms]: an [int],
    [never], which has no shape, and a type of another pair of arms;
    [(match o ((some v) v) (none 0))] and [(list 1 u1)] are
    [incompatible-types]. *)
Example coverage_match_errors :
  tcv (EMatchOptional (EName "x") "v" (Body (EName "v") []) (Body int0 []))
  = errors_only [TWrongMatchArms]
  /\ tcv (EMatchOptional panic "v" (Body (EName "v") []) (Body int0 []))
     = errors_only [TWrongMatchArms]
  /\ tcv (EMatchOptional (EName "rs") "v" (Body (EName "v") []) (Body int0 []))
     = errors_only [TWrongMatchArms]
  /\ tcv (EMatchBool int1 (Body int1 []) (Body int0 [])) = errors_only [TWrongMatchArms]
  /\ tcv (EMatchOptional (EName "o") "v" (Body (EName "v") []) (Body int0 []))
     = errors_only [TIncompatibleTypes]
  /\ tcv (EList [int1; uint1]) = errors_only [TIncompatibleTypes].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(get a (merge { a: 1 } { b: u1 }))] is an [int];
    [{ a: 1, a: 2 }] is [duplicate-field], [(get c t)]
    [no-such-field], and [(get a x)] [type-mismatch]. *)
Example coverage_tuples :
  tcv (EGet "a" (EMerge (ETuple [("a", int1)]) (ETuple [("b", uint1)]))) = typed_as TInt
  /\ tcv (ETuple [("a", int1); ("a", int0)]) = errors_only [TDuplicateField "a"]
  /\ tcv (EGet "c" (EName "t")) = errors_only [TNoSuchField "c"]
  /\ tcv (EGet "a" (EName "x")) = errors_only [TTypeMismatch].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(var-get count)] passes the data variable as a reference and is a
    [uint]; [(concat b bs...)] is a [(buff 17)]; [(map to-int (list u1 u2))]
    a [(list 2 int)]. [(x 1)] is [not-a-function], [(+ 1)]
    [arity-mismatch] and [no-matching-candidate], and
    [(+ (panic) (panic))] [ambiguous-call]. *)
Example coverage_calls :
  tcv (EApp "var-get" [EName "count"] None) = typed_as TUInt
  /\ tcv (EApp "concat" [EName "b"] (Some (EName "bs"))) = typed_as (TBuff (SLit 17))
  /\ tcv (Ast.EMap "to-int" (EList [uint1; uint2])) = typed_as (TList (SLit 2) TInt)
  /\ tcv (EApp "x" [int1] None) = errors_only [TNotAFunction "x"]
  /\ tcv (EApp "+" [int1] None) = errors_only [TArityMismatch "+"; TNoMatchingCandidate "+"]
  /\ tcv (EApp "+" [panic; panic] None) = errors_only [TAmbiguousCall "+"].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(contract-call? .registry get u1)] is a
    [(response principal uint)]; [(contract-call? .registry get)] is
    [arity-mismatch], [(contract-call? r put u1)]
    [undeclared-function], and [(contract-call? .counter get u1)]
    [self-call]. [(contract-call-raw? .registry put b u8)] is a
    [(response (buff 8) (buff 8))]. *)
Example coverage_contract_calls :
  tcv (EContractCall dot_registry "get" [uint1]) = typed_as (TResponse TPrincipal TUInt)
  /\ tcv (EContractCall dot_registry "get" []) = errors_only [TArityMismatch "get"]
  /\ tcv (EContractCall (EName "r") "put" [uint1]) = errors_only [TUndeclaredFunction "put"]
  /\ tcv (EContractCall dot_counter "get" [uint1]) = errors_only [TSelfCall]
  /\ tcv (EContractCallRaw dot_registry "put" (EName "b")
            (SizeTermUInt {| rval := 8%Z; rwf := eq_refl |}))
     = typed_as (TResponse (TBuff (SLit 8)) (TBuff (SLit 8))).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(as-contract? ((with-stx u100)) u1)] is a [(response uint uint)];
    one [(with-pox)] more than the allowance limit is
    [too-many-allowances]; [(restrict-assets? 1 () u1)] is
    [type-mismatch], and
    [(restrict-assets? p ((with-nft .registry n (list r))) u1)]
    [not-storable]. *)
Example coverage_allowances :
  tcv (EAsContract (Allowances [WithStx uint100]) (Body uint1 []))
  = typed_as (TResponse TUInt TUInt)
  /\ tcv (EAsContract (Allowances (repeat WithPox (S (N.to_nat max_allowances))))
            (Body uint1 []))
     = errors_only [TTooManyAllowances]
  /\ tcv (ERestrictAssets int1 [] (Body uint1 [])) = errors_only [TTypeMismatch]
  /\ tcv (ERestrictAssets (EName "p") [WithNft dot_registry (EName "n") (EList [EName "r"])]
            (Body uint1 []))
     = errors_only [TNotStorable].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(as-max-len? b N)] is an [(optional (buff 4))];
    [(as-max-len? b 4)] is [int-as-size], [(as-max-len? b x)]
    [non-static-size], and [(uint-to-buff-be u1 u17)]
    [size-out-of-range]. [(from-consensus-buff? int b)] is an
    [(optional int)]; [(from-consensus-buff? (trait .registry.lookup) b)]
    is [not-storable], and [(from-consensus-buff? (trait missing) b)]
    [undefined-trait]. *)
Example coverage_dedicated :
  tcv (EPrimWithSize AsMaxLen (EName "b") (SizeTermName "N"))
  = typed_as (TOptional (TBuff (SLit 4)))
  /\ tcv (EPrimWithSize AsMaxLen (EName "b") (SizeTermInt {| rval := 4%Z; rwf := eq_refl |}))
     = errors_only [TIntAsSize]
  /\ tcv (EPrimWithSize AsMaxLen (EName "b") (SizeTermName "x"))
     = errors_only [TNonStaticSize "x"]
  /\ tcv (EPrimWithSize UIntToBuffBE uint1 (SizeTermUInt {| rval := 17%Z; rwf := eq_refl |}))
     = errors_only [TSizeOutOfRange]
  /\ tcv (EFromConsensusBuff SrcInt (EName "b")) = typed_as (TOptional TInt)
  /\ tcv (EFromConsensusBuff
            (SrcTrait (TraitLit (ContractRel {| rval := "registry"; rwf := eq_refl |}) "lookup"))
            (EName "b"))
     = errors_only [TNotStorable]
  /\ tcv (EFromConsensusBuff (SrcTrait (TraitName "missing")) (EName "b"))
     = errors_only [TElab (EUnknownTrait {| ti_contract := example_contract;
                                            ti_name := "missing" |})].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** With a size of [int] one above the value size limit,
    [(let ((y 1)) y)] binds a name too large: [value-too-large]; with
    one above the intermediate limit, [1] itself is
    [intermediate-too-large]. One [some] more than the depth limit
    around [0] is [type-too-deep], at the outermost [some] only. *)
Example coverage_limits :
  tc (fun t => match t with TInt => N.succ max_value_size | _ => 1%N end)
    (ELet [("y", int1)] (Body (EName "y") []))
  = {| o_type := Some TInt; o_errors := [TValueTooLarge]; o_returns := [] |}
  /\ tc (fun t => match t with TInt => N.succ max_intermediate_size | _ => 1%N end) int1
     = {| o_type := Some TInt; o_errors := [TIntermediateTooLarge]; o_returns := [] |}
  /\ tcv (Nat.iter (S (N.to_nat max_type_depth)) ESome int0)
     = {| o_type := Some (Nat.iter (S (N.to_nat max_type_depth)) TOptional TInt);
          o_errors := [TTypeTooDeep]; o_returns := [] |}.
Proof. vm_compute. repeat split; reflexivity. Qed.

End TypeExprCoverage.

(** ** Result type inference

    A function's result type is not written in source: it is inferred
    for each instance from its body (2.6.4). The result type of an
    instance whose body has the type [t], and whose [return]s have the
    operand types [rs] ([type_expr]'s returns), is [lub(t, rs...)]:
    - every [return] counts, reachable or not, and one whose operand is
      a [never] contributes [never], which the lub absorbs (2.3.3);
    - no lub is [incompatible-types];
    - a [define-public]'s result type MUST be a [response] type, or
      [public-result-not-response]; [never] is not one, so a public
      function whose every path aborts states its interface with [as]
      (2.5.10). A read-only or private function's result may be any
      type, [never] included;
    - the result type is subject to the value size limit, as every
      function result, and to the type depth limit (2.3.1).
    The result type may contain [never] (2.3.4): a function with no
    [err] path has the error type [never]. *)

Section ResultRule.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** [public-result-not-response] when the function is public and its
      result type [r] is not a [response] type. *)
  Definition public_errors (public : bool) (r : ty) : list type_error :=
    if public && negb (is_response r) then [TPublicResultNotResponse] else [].

  (** The result type of an instance, public or not, whose body has the
      type [t] and whose [return]s have the operand types [rs]. *)
  Definition result_type (public : bool) (t : ty) (rs : list ty) : typed :=
    match join_list defs conforms (t :: rs) with
    | None => Untyped TIncompatibleTypes []
    | Some r =>
        match public_errors public r ++ limit_errors serialized_size PosValue r with
        | [] => Typed r
        | e :: es => Untyped e es
        end
    end.
End ResultRule.

Section ResultExamples.

(** The result type of an instance of a public function or not, with
    no trait, no conformance and every size [0]. *)
#[local] Definition result (public : bool) : ty -> list ty -> typed :=
  result_type no_defs none_conform no_size public.

(** [(define-public (f) (begin (if c (return (err u1)) false) (ok true)))]:
    the body is a [(response bool never)], the [return] a
    [(response never uint)], and the result their lub,
    [(response bool uint)]. Without the [return], the result is
    [(response bool never)]: [f] has no [err] path. *)
Example result_examples :
  result true (TResponse TBool TNever) [TResponse TNever TUInt]
  = Typed (TResponse TBool TUInt)
  /\ result true (TResponse TBool TNever) [] = Typed (TResponse TBool TNever).
Proof. vm_compute. split; reflexivity. Qed.

(** [(define-public (f) (panic))] is [public-result-not-response]: its
    result is [never]. [(define-read-only (f) (panic))] has the result
    [never], and [(define-public (f) (as (response bool uint) (panic)))]
    the result [(response bool uint)]. *)
Example result_never :
  result true TNever [] = Untyped TPublicResultNotResponse []
  /\ result false TNever [] = Typed TNever
  /\ result true (TResponse TBool TUInt) [] = Typed (TResponse TBool TUInt).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [(define-private (f) (begin (if c (return u1) false) 1))] is
    [incompatible-types]: [int] and [uint] have no lub. A [return] of
    [(panic)] contributes [never], and [(define-private (g)
    (begin (if c (return (panic)) false) 1))] has the result [int]. *)
Example result_lub :
  result false TInt [TUInt] = Untyped TIncompatibleTypes []
  /\ result false TInt [TNever] = Typed TInt.
Proof. vm_compute. split; reflexivity. Qed.

(** With a size of [int] one above the value size limit, a function
    returning [1] is [value-too-large]; one [optional] more than the
    depth limit around [int] is [type-too-deep]. *)
Example result_limits :
  result_type no_defs none_conform
    (fun t => match t with TInt => N.succ max_value_size | _ => 1%N end) false TInt []
  = Untyped TValueTooLarge []
  /\ result false (Nat.iter (S (N.to_nat max_type_depth)) TOptional TInt) []
     = Untyped TTypeTooDeep [].
Proof. vm_compute. split; reflexivity. Qed.

End ResultExamples.
