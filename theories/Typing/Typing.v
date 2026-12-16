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
  Typing.Subtyping
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastFixpoint
  Typing.LeastSizes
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
    ([simple_params]), no kind variable in a reference
    ([no_kind_in_refs]), and no element type in a value parameter
    ([no_elem_values]). *)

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
    or variables, no [elem(S)], and no sequence kind variable. *)
Definition plain (u : sig_ty) : Prop :=
  simple_ty u = true /\ elem_free u = true /\ forall x, ~ In (VKind x) (ty_vars u).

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
  1-5: intros u [= <-]; split; [reflexivity | split; [reflexivity | intros x []]].
  (* Buffers and strings: as their size. *)
  1-3: intros n u [= <-]; destruct (sig_of_size_plain n) as [Hs Hk];
       split; [exact Hs | split; [reflexivity | exact Hk]].
  - (* Lists: the bound and the element type. *)
    intros n t IH u H. cbn in H. destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate].
    injection H as <-. destruct (IH a eq_refl) as (Hs & He & Hk).
    destruct (sig_of_size_plain n) as [Hsn Hkn].
    split; [cbn; now rewrite Hsn, Hs | split; [exact He |]].
    intros x Hx. rewrite ty_vars_list in Hx. apply in_app_iff in Hx as [Hx | Hx];
      [exact (Hkn x Hx) | exact (Hk x Hx)].
  - intros t IH u H. cbn in H. destruct (sig_of_ty t) as [a |] eqn:E; [| discriminate].
    injection H as <-. exact (IH a eq_refl).
  - intros t e IHt IHe u H. cbn in H.
    destruct (sig_of_ty t) as [a |] eqn:Et, (sig_of_ty e) as [b |] eqn:Ee; try discriminate.
    injection H as <-. destruct (IHt a eq_refl) as (Hs1 & He1 & Hk1).
    destruct (IHe b eq_refl) as (Hs2 & He2 & Hk2).
    split; [cbn; now rewrite Hs1, Hs2 | split; [cbn; now rewrite He1, He2 |]].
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
    injection H as <-. unfold plain. rewrite simple_ty_tuple, elem_free_tuple, ty_vars_tuple.
    revert fs E. induction IH as [| [x t] fields Ht _ IHf]; intros fs E.
    + injection E as <-. split; [reflexivity | split; [reflexivity | intros y []]].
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
      injection E as <-. destruct (Ht a eq_refl) as (Hs & He & Hk).
      destruct (IHf l eq_refl) as (Hsl & Hel & Hkl).
      split; [cbn; now rewrite Hs, Hsl | split; [cbn; now rewrite He, Hel |]].
      intros y Hy. cbn [fields_vars] in Hy. apply in_app_iff in Hy as [Hy | Hy];
        [exact (Hk y Hy) | exact (Hkl y Hy)].
  - intros x u [= <-]. split; [reflexivity | split; [reflexivity | intros y []]].
  - intros c u H. discriminate H.
  - intros x u [= <-]. split; [reflexivity | split; [reflexivity |]].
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
  simple_params s = true /\ no_kind_in_refs s = true /\ no_elem_values s = true.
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
  split; [| split].
  - unfold simple_params. apply forallb_forall. intros u Hu. exact (proj1 (Hp u Hu)).
  - (* A kind variable would be in the type of a reference. *)
    unfold no_kind_in_refs. apply forallb_forall. intros v Hv.
    destruct v as [x | x | x]; [reflexivity | reflexivity | exfalso].
    cbn [sg_params ref_vars] in Hv. apply in_app_iff in Hv as [Hv | Hv];
      apply in_flat_map in Hv as (q & Hqin & Hv);
      destruct (Hq q Hqin) as [(u & -> & _) | (r' & -> & Hr')];
      try (cbn in Hv; contradiction).
    + destruct r' as [t | k w | | t | t | qs res]; cbn in Hv; try contradiction.
      * exact (proj2 (proj2 (Hr' t (or_introl eq_refl))) x Hv).
      * apply in_app_iff in Hv as [Hv | Hv].
        -- exact (proj2 (proj2 (Hr' k (or_introl eq_refl))) x Hv).
        -- exact (proj2 (proj2 (Hr' w (or_intror (or_introl eq_refl)))) x Hv).
      * exact (proj2 (proj2 (Hr' t (or_introl eq_refl))) x Hv).
    + destruct r' as [| | | | | qs res]; cbn in Hv; try contradiction.
      assert (Hres : In res (ref_kind_tys (RFunction qs res)))
        by (cbn; apply in_app_iff; right; now left).
      exact (proj2 (proj2 (Hr' res Hres)) x Hv).
  - (* A value parameter's type is plain. *)
    unfold no_elem_values. apply forallb_forall. intros u Hu.
    unfold value_tys in Hu. cbn [sg_params sg_rest] in Hu. apply in_app_iff in Hu as [Hu | Hu].
    + apply in_flat_map in Hu as (q & Hqin & Hu).
      destruct (Hq q Hqin) as [(u' & -> & Hu') | (r' & -> & _)]; cbn in Hu; [| contradiction].
      destruct Hu as [<- | []]. exact (proj1 (proj2 Hu')).
    + destruct r as [t |]; [| destruct Hu]. destruct Hu as [<- | []].
      exact (proj1 (proj2 (Hr t eq_refl))).
Qed.

(** The candidates of a call of a contract function are its
    definitions' signatures, which meet resolution's premises. *)
Lemma def_cands_ok (cands : list signature) :
  (forall s, In s cands -> exists f params rest, def_sig f params rest = Some s) ->
  cands_ok cands.
Proof.
  intros H s Hs. destruct (H s Hs) as (f & params & rest & E).
  destruct (def_sig_premises f params rest s E) as (Hsimple & Hk & _). split; assumption.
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
    destruct (def_sig_premises f params rest g E) as (Hsimple & _ & He). split; assumption.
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
