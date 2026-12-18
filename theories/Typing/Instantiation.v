(** * Instantiation and overload resolution

    Instantiations as substitutions over type, size and reference
    variables; reference arguments matched by kind, with identical types
    except for [(event T)], whose declared type may be a supertype
    (2.3.7); least instantiation, read through the join; the capped
    fixpoint of the type variables of function results, with the
    referenced definitions fixed for the whole fixpoint; and overload
    resolution for calls and for function references (spec 2.6.2).
    Instances are what typing and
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
    | SgContract c => Some (TContract c)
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
  map (fun s => option_map (apply_ty no_size concat_sigma (Some 5%N)) (stated_result s))
      (seq_sigs SqConcat)
  = [Some (Some (TBuff (SLit 7)))].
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
  map (fun s => option_map (apply_ty no_size map_sigma None) (stated_result s)) (seq_sigs SqMap)
  = [Some (Some (TList (SLit 4) TBool))].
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

(** ** Instantiations

    A candidate is checked against a call through its arguments (2.6.2):
    - a value argument, by its type ([AValue]);
    - a size term, by its value ([ASize], as for [as-max-len?]);
    - a type expression, by the type it denotes ([AType], for
      [from-consensus-buff?]);
    - the rest arguments, by their types ([RestArgs]), or a spread
      argument, by its type ([RestSpread]);
    - a reference argument, by the declared kind of the definition or
      reference parameter it names ([ARef]), and a function argument by
      the one definition of the named function it is taken at
      ([AFunction]). Their rules are the next section's.

    A substitution [σ] is an instantiation of a candidate for a call
    with no reference argument ([is_value_instantiation]) when:
    - it assigns every variable of the candidate;
    - each value argument's type is a subtype of its parameter type
      under [σ]: [type(ai) <: Pi[σ]];
    - a size or type argument is what [σ] assigns the variable its
      parameter names: the argument fixes it;
    - the rest arguments, one or more, are subtypes of the rest
      parameter's type under [σ], all under the one instantiation
      (2.6.5); a spread argument is a subtype of a list of that type,
      of any bound, since the spread list is the rest parameter;
    - the conditions of the signature hold of [σ]: a type that must be
      storable is, and a bounded size is within its bound.

    The fixed arguments are as many as the fixed parameters, and a
    candidate with a rest parameter takes rest arguments or a spread,
    one without takes neither. That is the arity of 2.6.2: a candidate
    accepts [n] arguments with exactly [n] fixed parameters, or with
    fewer and a rest parameter, and a spread only with [n - 1] fixed
    parameters and a rest parameter. *)

Inductive arg :=
| AValue (t : ty)
| ASize (n : N)
| AType (t : ty)
| ARef (r : ref_kind ty)
| AFunction (g : signature).

Inductive rest_args :=
| RestArgs (ts : list ty)
| RestSpread (t : ty).

(** [σ] assigns the variable [v]. *)
Definition assigned (sb : subst) (v : sig_var) : Prop :=
  match v with
  | VType x => sb_types sb x <> None
  | VSize x => sb_sizes sb x <> None
  | VKind x => sb_kinds sb x <> None
  end.

Section Instantiate.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable sb : subst.

  (** One parameter and its argument. *)
  Inductive param_ok : sig_param -> arg -> Prop :=
  | PO_value t a u :
      apply_ty serialized_size sb None t = Some u ->
      subtype defs conforms a u -> param_ok (PValue t) (AValue a)
  | PO_size n k : sb_sizes sb n = Some k -> param_ok (PSize n) (ASize k)
  | PO_type x u : sb_types sb x = Some u -> param_ok (PType x) (AType u).

  (** The rest parameter and the rest arguments, or the spread. *)
  Definition rest_ok (rest : option sig_ty) (ra : option rest_args) : Prop :=
    match rest, ra with
    | None, None => True
    | Some t, Some (RestArgs ts) =>
        ts <> []
        /\ exists u, apply_ty serialized_size sb None t = Some u
                     /\ Forall (fun a => subtype defs conforms a u) ts
    | Some t, Some (RestSpread l) =>
        exists u k, apply_ty serialized_size sb None t = Some u
                    /\ subtype defs conforms l (TList (SLit k) u)
    | _, _ => False
    end.

  Definition cond_ok (c : sig_cond) : Prop :=
    match c with
    | CStorable x => exists u, sb_types sb x = Some u /\ storable u = true
    | CSizeAtMost x b => exists k, sb_sizes sb x = Some k /\ (k <= b)%N
    end.

  (** An instantiation, given what a parameter and its argument must
      satisfy: [param_ok] with no reference argument, and with the
      rules of reference parameters in the next section. *)
  Definition instantiation_with (pok : sig_param -> arg -> Prop) (s : signature)
      (args : list arg) (ra : option rest_args) : Prop :=
    Forall (assigned sb) (fixed_vars s ++ used_vars s)
    /\ Forall2 pok (sg_params s) args
    /\ rest_ok (sg_rest s) ra
    /\ Forall cond_ok (sg_conds s).

  Definition is_value_instantiation := instantiation_with param_ok.
End Instantiate.

Section InstantiationExamples.
Local Open Scope string_scope.

#[local] Definition concat_sig : signature :=
  rest_sig [SgSeq "S" (SzVar "N")] (SgSeq "S" (SzVar "M"))
    (SgSeq "S" (SzAdd (SzVar "N") SzRestSum)).

#[local] Definition uint_to_buff_sig : signature := to_buff_sig SgUInt.

(** The signatures are those of chapter 3. *)
Example instantiation_sigs :
  seq_sigs SqConcat = [concat_sig] /\ conv_sigs CvUIntToBuffBE = [uint_to_buff_sig].
Proof. split; reflexivity. Qed.

#[local] Definition buff (n : N) : ty := TBuff (SLit n).

(** [(concat 0x01 0x0203 0x040506)]: [(S[N] S[M]...)] with [S := buff],
    [N := 1], [M := 3] admits [((buff 1) (buff 2) (buff 3))]: the rest
    arguments are both below [(buff 3)]. *)
Example concat_instantiation defs conforms :
  let sb := {| sb_types := fun _ => None;
               sb_sizes := only_size [("N", 1%N); ("M", 3%N)];
               sb_kinds := fun s => if String.eqb s "S" then Some KBuff else None |} in
  is_value_instantiation defs conforms no_size sb concat_sig
    [AValue (buff 1)] (Some (RestArgs [buff 2; buff 3])).
Proof.
  intros sb. split; [| split; [| split]].
  - repeat constructor; cbn; discriminate.
  - repeat constructor. econstructor; [reflexivity | apply ST_refl].
  - cbn. split; [discriminate |]. exists (buff 3). split; [reflexivity |].
    constructor; [apply ST_buff; lia | constructor; [apply ST_refl | constructor]].
  - constructor.
Qed.

(** [(concat 0x01 xs...)] with [xs : (list 4 (buff 2))]: the spread
    list is the rest parameter, [(list 4 (buff 2))] below [(list K S[M])]
    with [S := buff], [M := 2], [K := 4]. *)
Example concat_spread_instantiation defs conforms :
  let sb := {| sb_types := fun _ => None;
               sb_sizes := only_size [("N", 1%N); ("M", 2%N)];
               sb_kinds := fun s => if String.eqb s "S" then Some KBuff else None |} in
  is_value_instantiation defs conforms no_size sb concat_sig
    [AValue (buff 1)] (Some (RestSpread (TList (SLit 4) (buff 2)))).
Proof.
  intros sb. split; [| split; [| split]].
  - repeat constructor; cbn; discriminate.
  - repeat constructor. econstructor; [reflexivity | apply ST_refl].
  - exists (buff 2), 4%N. split; [reflexivity | apply ST_refl].
  - constructor.
Qed.

(** [(uint-to-buff-be u5 u4)]: [(uint size)] with [W := 4], within the
    bound of 16. *)
Example to_buff_instantiation defs conforms :
  let sb := {| sb_types := fun _ => None; sb_sizes := only_size [("W", 4%N)];
               sb_kinds := fun _ => None |} in
  is_value_instantiation defs conforms no_size sb uint_to_buff_sig
    [AValue TUInt; ASize 4] None.
Proof.
  intros sb. split; [| split; [| split]].
  - repeat constructor; cbn; discriminate.
  - constructor; [econstructor; [reflexivity | apply ST_refl] |].
    constructor; [constructor; reflexivity | constructor].
  - exact I.
  - repeat constructor. exists 4%N. split; [reflexivity | lia].
Qed.

(** [(uint-to-buff-be u5 u20)]: [W := 20] is above the bound of 16, so
    no substitution that the size argument fixes is an instantiation. *)
Example to_buff_too_wide defs conforms :
  let sb := {| sb_types := fun _ => None; sb_sizes := only_size [("W", 20%N)];
               sb_kinds := fun _ => None |} in
  ~ is_value_instantiation defs conforms no_size sb uint_to_buff_sig
      [AValue TUInt; ASize 20] None.
Proof.
  intros sb (_ & _ & _ & Hc). cbn in Hc.
  inversion Hc as [| ? ? Hk _]; subst. destruct Hk as (k & Hk & Hle).
  cbn in Hk. injection Hk as <-. lia.
Qed.

End InstantiationExamples.

(** ** Reference parameters

    An argument in a reference-kind position names a definition of the
    matching kind, or a reference parameter of the enclosing function
    (2.3.7); it is given by that definition's declared kind ([ARef]).
    Its types relate to the parameter's by kind (2.3.7, 2.6.2):
    - [(var T)], [(map K V)], [(non-fungible-token T)]: identical under
      [σ], neither widened nor narrowed, since the storage is both read
      and written;
    - [(fungible-token)]: no types to match;
    - [(event T)]: the declared type [D] is a supertype of [T[σ]], since
      the reference is only emitted to. That bounds [T]'s variables only
      from above, so a variable that occurs nowhere but in event
      references takes the type or size [D] has at its position
      ([event_only], [positions]), as in [(var T)]; if two references
      place it at different types, there is no instantiation. A variable
      that occurs elsewhere is instantiated there, and [D] only bounds
      it;
    - [(function (Q1 ... Qk) R)]: the argument names a function, taken
      at one of its definitions [g] ([AFunction]). [g] is taken at its
      least instantiation for [Q1[σ] ... Qk[σ]] as value arguments
      ([least_value]), whose parameter types are then supertypes of the
      [Qi[σ]], and its result type must be a subtype of [R[σ]]. A
      definition with a rest parameter and [k - 1] fixed parameters is
      named at [k], its last argument filling the rest parameter as a
      one-element list ([named_at]).

      Why the least instantiation: 2.6.2 only asks for "an
      instantiation" with these properties, but with equivalent traits
      that can be more than one. Take
      [(define-private (pick (x T) (y T)) x)], named at
      [((trait a) (trait b))] where [a] and [b] are equivalent, against
      the result type [(trait a)]:
      - [T := (trait a)] fits, and so does [T := (trait b)];
      - the least instantiation is [T := principal], the join of the two
        traits, and its result [principal] does not fit.
      Picking one of the two traits is the choice the join refuses to
      make. So, as at a call, the definition is taken at its least
      instantiation, and here the argument does not fit
      ([use_pick_rejected]).

    Which definition [g] a function argument is taken at is not part of
    the instantiation: overload resolution tries each, and exactly one
    must fit (2.6.2, a later section).

    The result type of [g]'s instance is a parameter, [inst_result]: for
    a primitive it is its result type under the substitution, and for a
    function of the contract it is inferred from the instance's body
    (2.6.4), which typing provides. Nothing is assumed of it here. *)

(** What a type has at a position of a parameter type: a type, a size or
    a sequence kind; or, at an [elem(S)] position, a type that the
    element type of [S] must be above ([CElem]). *)
Inductive comp :=
| CTy (u : ty)
| CSize (n : N)
| CKind (k : seq_kind)
| CElem (u : ty).

Definition size_positions (n : sig_size) (k : N) : list (sig_var * comp) :=
  match n with SzVar x => [(VSize x, CSize k)] | _ => [] end.

(** The variables of [t], each with what [d] has at its position; a
    position where [d] has another shape gives nothing. *)
Fixpoint positions (t : sig_ty) (d : ty) {struct t} : list (sig_var * comp) :=
  match t, d with
  | SgVar x, _ => [(VType x, CTy d)]
  | SgBuff n, TBuff (SLit k) | SgAscii n, TAscii (SLit k)
  | SgUtf8 n, TUtf8 (SLit k) => size_positions n k
  | SgList n u, TList (SLit k) e => size_positions n k ++ positions u e
  | SgOptional u, TOptional e => positions u e
  | SgResponse u v, TResponse e f => positions u e ++ positions v f
  | SgTuple fs, TTuple gs =>
      (fix go (fs : list (string * sig_ty)) (gs : list (string * ty))
         : list (sig_var * comp) :=
         match fs, gs with
         | (_, u) :: fs', (_, e) :: gs' => positions u e ++ go fs' gs'
         | _, _ => []
         end) fs gs
  | SgSeq s n, _ =>
      match as_seq d with
      | Some (k, SLit m) => (VKind s, CKind k) :: size_positions n m
      | _ => []
      end
  | SgElem s, _ => [(VKind s, CElem d)]
  | _, _ => []
  end.

(** The variables that occur in event references only. *)
Definition event_tys (s : signature) : list sig_ty :=
  flat_map (fun q => match q with PReference (REvent t) => [t] | _ => [] end)
    (sg_params s).

Definition other_vars (s : signature) : list sig_var :=
  flat_map (fun q => match q with
                     | PValue t => ty_vars t
                     | PReference (REvent _) => []
                     | PReference r => flat_map ty_vars (ref_kind_tys r)
                     | PSize n => [VSize n]
                     | PType t => [VType t]
                     end) (sg_params s)
  ++ match sg_rest s with Some t => ty_vars t | None => [] end.

Definition event_only (s : signature) (v : sig_var) : bool :=
  existsb (sig_var_eqb v) (flat_map ty_vars (event_tys s))
  && negb (existsb (sig_var_eqb v) (other_vars s)).

(** The variables of the [(var T)], [(map K V)] and
    [(non-fungible-token T)] references, which each instantiation gives
    the declared types at their positions. *)
Definition ref_vars (s : signature) : list sig_var :=
  flat_map (fun q => match q with
                     | PReference (RVar t) | PReference (RNonFungibleToken t) => ty_vars t
                     | PReference (RMap k v) => ty_vars k ++ ty_vars v
                     | _ => []
                     end) (sg_params s).

(** [σ] gives [v] exactly [c]. *)
Definition sigma_has (sb : subst) (v : sig_var) (c : comp) : Prop :=
  match v, c with
  | VType x, CTy u => sb_types sb x = Some u
  | VSize x, CSize k => sb_sizes sb x = Some k
  | VKind x, CKind k => sb_kinds sb x = Some k
  | VKind x, CElem u => exists k, sb_kinds sb x = Some k /\ elem_ty k = u
  | _, _ => False
  end.

(** *** The least value instantiation

    The least instantiation of a definition for value arguments only
    ([least_value]) is what a function argument names: the definition is
    taken at it, and its result is checked against the function
    parameter's result type. It is defined here, before the rules of
    reference parameters that use it; how "least" is read, the join of
    the lower bounds, is explained with the least instantiation below. *)

Section LeastValue.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** [t] is the join of the types [L] holds of, or [never] if none. *)
  Definition join_of (L : ty -> Prop) (t : ty) : Prop :=
    exists l, (forall u, In u l <-> L u)
              /\ ((l = [] /\ t = TNever) \/ (l <> [] /\ is_join defs conforms l t)).

  (** A variable is fixed by a type argument or by a reference: it
      occurs in a [(var T)], [(map K V)] or [(non-fungible-token T)]
      reference, or only in event references. *)
  Definition type_fixed (s : signature) (x : string) : Prop :=
    In (PType x) (sg_params s) \/ In (VType x) (ref_vars s)
    \/ event_only s (VType x) = true.

  (** A size variable is fixed by a size argument or by a reference: it
      occurs in a [(var T)], [(map K V)] or [(non-fungible-token T)]
      reference, or only in event references. *)
  Definition size_fixed (s : signature) (n : string) : Prop :=
    In (PSize n) (sg_params s) \/ In (VSize n) (ref_vars s)
    \/ event_only s (VSize n) = true.

  (** [k] is the largest of the sizes [L] holds of, or [0] if none. *)
  Definition max_of (L : N -> Prop) (k : N) : Prop :=
    (forall j, L j -> (j <= k)%N) /\ (k = 0%N \/ L k).

  (** [k] is the least kind above the kinds [L] holds of, whose element
      type is above the types [E] holds of, read through the join:
      - kinds that are all list kinds: the list kind of the join of
        their element types and of [E];
      - kinds that are all the same other kind: that kind, whose element
        type is fixed; that [E] fits it is the instantiation's to check;
      - no kind: the list kind of the join of [E], when no other kind's
        element type is above all of [E]. When one is, both it and a
        list kind fit and neither is below the other; and with [E]
        empty too, no kind is below every other ([(len (panic))]).
      Otherwise, as for [buff] and [string-ascii], there is none. *)
  Definition kind_join_of (L : seq_kind -> Prop) (E : ty -> Prop) (k : seq_kind) : Prop :=
    exists l le, (forall k', In k' l <-> L k') /\ (forall u, In u le <-> E u)
      /\ ((exists ts e, l = map KList ts /\ ts ++ le <> []
                        /\ is_join defs conforms (ts ++ le) e /\ k = KList e
                        /\ (ts = [] -> ~ exists f, (forall e', f <> KList e')
                                                   /\ Forall (fun u => subtype defs conforms u
                                                                         (elem_ty f)) le))
          \/ (l <> [] /\ Forall (fun k' => k' = k) l /\ forall e, k <> KList e)).

  (** [c] is a lower bound of [v]: what a value or rest argument has at a
      position of [v], a type for a type variable and a kind for a kind
      variable. *)
  Definition value_lower (s : signature) (args : list arg) (ra : option rest_args)
      (v : sig_var) (c : comp) : Prop :=
    (exists t a, In (PValue t, AValue a) (combine (sg_params s) args)
                 /\ In (v, c) (positions t a))
    \/ match sg_rest s, ra with
       | Some t, Some (RestArgs ts) =>
           exists a, In a ts /\ In (v, c) (positions t a)
       | Some t, Some (RestSpread (TList _ e)) => In (v, c) (positions t e)
       | _, _ => False
       end.

  (** A least instantiation, given what each type variable and each size
      variable not fixed by an argument must be ([type_ok], [size_ok]),
      and the lower bounds of each kind variable ([kind_lower]) and of its
      element type ([elem_lower]). *)
  Definition least_with (inst : subst -> Prop) (type_ok : string -> ty -> Prop)
      (size_ok : string -> N -> Prop)
      (kind_lower : string -> seq_kind -> Prop) (elem_lower : string -> ty -> Prop)
      (s : signature) (sb : subst) : Prop :=
    inst sb
    /\ (forall x, In (VType x) (fixed_vars s ++ used_vars s) -> ~ type_fixed s x ->
                  exists t, sb_types sb x = Some t /\ type_ok x t)
    /\ (forall n, In (VSize n) (fixed_vars s ++ used_vars s) -> ~ size_fixed s n ->
                  exists k, sb_sizes sb n = Some k /\ size_ok n k)
    /\ (forall v, In (VKind v) (fixed_vars s ++ used_vars s) -> ~ In (VKind v) (ref_vars s) ->
                  exists k, sb_kinds sb v = Some k
                            /\ kind_join_of (kind_lower v) (elem_lower v) k).

  (** The least instantiation for value arguments only. *)
  Definition least_value (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) : Prop :=
    least_with (fun sb' => is_value_instantiation defs conforms serialized_size sb' s args ra)
      (fun x t => join_of (fun u => value_lower s args ra (VType x) (CTy u)) t)
      (fun n k => max_of (fun j => value_lower s args ra (VSize n) (CSize j)) k)
      (fun v k => value_lower s args ra (VKind v) (CKind k))
      (fun v u => value_lower s args ra (VKind v) (CElem u)) s sb.
End LeastValue.

Section RefParams.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  Definition apply_tys (sb : subst) (ts : list sig_ty) : option (list ty) :=
    fold_right (fun t acc =>
                  match apply_ty serialized_size sb None t, acc with
                  | Some u, Some us => Some (u :: us)
                  | _, _ => None
                  end) (Some []) ts.

  (** [k] argument types for a definition: all of them for its fixed
      parameters, or all but the last, which fills its rest parameter. *)
  Definition named_at (qs fixed : list ty) (ra : option rest_args) : Prop :=
    (fixed = qs /\ ra = None)
    \/ (exists q, fixed ++ [q] = qs /\ ra = Some (RestArgs [q])).

  Definition ref_ok (sb : subst) (p : sig_param) (a : arg) : Prop :=
    let app t := apply_ty serialized_size sb None t in
    match p, a with
    | PReference (RVar t), ARef (RVar d) => app t = Some d
    | PReference (RMap k v), ARef (RMap dk dv) => app k = Some dk /\ app v = Some dv
    | PReference RFungibleToken, ARef RFungibleToken => True
    | PReference (RNonFungibleToken t), ARef (RNonFungibleToken d) => app t = Some d
    | PReference (REvent t), ARef (REvent d) =>
        exists u, app t = Some u /\ subtype defs conforms u d
    | PReference (RFunction qs r), AFunction g =>
        exists qs' r' fixed ra sb' rt,
          apply_tys sb qs = Some qs' /\ app r = Some r' /\ named_at qs' fixed ra
          /\ least_value defs conforms serialized_size sb' g (map AValue fixed) ra
          /\ inst_result g sb' rt /\ subtype defs conforms rt r'
    | _, _ => False
    end.

  (** A variable that occurs only in event references takes what the
      declared types have at its positions. *)
  Definition events_ok (sb : subst) (s : signature) (args : list arg) : Prop :=
    Forall2 (fun p a =>
               match p, a with
               | PReference (REvent t), ARef (REvent d) =>
                   Forall (fun vc => event_only s (fst vc) = true -> sigma_has sb (fst vc) (snd vc))
                     (positions t d)
               | _, _ => True
               end) (sg_params s) args.

  (** An instantiation of a candidate for a call, reference arguments
      included. *)
  Definition is_instantiation (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) : Prop :=
    instantiation_with defs conforms serialized_size sb
      (fun p a => param_ok defs conforms serialized_size sb p a \/ ref_ok sb p a) s args ra
    /\ events_ok sb s args.
End RefParams.

Section RefExamples.
Local Open Scope string_scope.

(** A primitive's result under a substitution, for the examples. *)
#[local] Definition prim_result (g : signature) (sb : subst) (r : ty) : Prop :=
  match stated_result g with
  | Some t => apply_ty no_size sb None t = Some r
  | None => False
  end.

(** [(define-private (note (e (event X))) true)], called as [(note logged)]
    with [(define-event logged (buff 8))]: [X] occurs only in the event
    reference, so it takes the declared type, [X := (buff 8)]. *)
#[local] Definition note_sig : signature :=
  {| sg_params := [PReference (REvent (SgVar "X"))]; sg_rest := None;
     sg_result := RStated SgBool; sg_conds := [] |}.

#[local] Definition with_x (u : ty) : subst :=
  {| sb_types := fun x => if String.eqb x "X" then Some u else None;
     sb_sizes := fun _ => None; sb_kinds := fun _ => None |}.

Example note_instantiation defs conforms :
  is_instantiation defs conforms no_size prim_result (with_x (TBuff (SLit 8)))
    note_sig [ARef (REvent (TBuff (SLit 8)))] None.
Proof.
  split; [split; [| split; [| split]] |].
  - repeat constructor; cbn; discriminate.
  - constructor; [right; exists (TBuff (SLit 8)); split; [reflexivity | apply ST_refl] |].
    constructor.
  - exact I.
  - constructor.
  - repeat constructor.
Qed.

(** [(note logged)] again: [X := (buff 4)] is below the declared
    [(buff 8)], but [X] occurs only in the event reference, so it must
    be the declared type: no instantiation. *)
Example note_narrower defs conforms :
  ~ is_instantiation defs conforms no_size prim_result (with_x (TBuff (SLit 4)))
      note_sig [ARef (REvent (TBuff (SLit 8)))] None.
Proof.
  intros [_ He]. inversion He as [| ? ? ? ? Hp _]; subst. cbn in Hp.
  inversion Hp as [| ? ? Hx _]; subst. specialize (Hx eq_refl). cbn in Hx. discriminate.
Qed.

(** [(map to-int xs)] with [xs : (list 3 uint)]: [map]'s
    [((function (elem(S)) U) S[N])] with [S := (list _ uint)], [N := 3],
    [U := int]. [to-int], [(uint) -> int], admits [uint], the element
    type, and its result [int] is below [U]. *)
#[local] Definition map_sig : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := RStated (SgList (SzVar "N") (SgVar "U")); sg_conds := [] |}.

#[local] Definition to_int_sig : signature := fixed_sig [SgUInt] SgInt.

(** The signatures are those of chapter 3. *)
Example ref_sigs : seq_sigs SqMap = [map_sig] /\ arith_sigs ArToInt = [to_int_sig].
Proof. split; reflexivity. Qed.

#[local] Definition empty_subst : subst :=
  {| sb_types := fun _ => None; sb_sizes := fun _ => None; sb_kinds := fun _ => None |}.

Example map_to_int_instantiation defs conforms :
  let sb := {| sb_types := fun x => if String.eqb x "U" then Some TInt else None;
               sb_sizes := only_size [("N", 3%N)];
               sb_kinds := fun s => if String.eqb s "S" then Some (KList TUInt) else None |} in
  is_instantiation defs conforms no_size prim_result sb map_sig
    [AFunction to_int_sig; AValue (TList (SLit 3) TUInt)] None.
Proof.
  intros sb. split; [split; [| split; [| split]] |].
  - repeat constructor; cbn; discriminate.
  - constructor.
    + (* [to-int] at [(function (uint) int)]. *)
      right. exists [TUInt], TInt, [TUInt], None, empty_subst, TInt.
      split; [reflexivity | split; [reflexivity | split; [now left |]]].
      split; [| split; [reflexivity | apply ST_refl]].
      (* [to-int]'s least instantiation: it has no variable, so the
         empty substitution, an instantiation for [uint]. *)
      split; [| split; [| split]].
      * split; [constructor | split; [| split; [exact I | constructor]]].
        constructor; [econstructor; [reflexivity | apply ST_refl] | constructor].
      * intros x Hx. cbn in Hx. contradiction.
      * intros n Hn. cbn in Hn. contradiction.
      * intros v Hv. cbn in Hv. contradiction.
    + constructor; [left; econstructor; [reflexivity | apply ST_refl] | constructor].
  - exact I.
  - constructor.
  - repeat constructor.
Qed.

End RefExamples.

(** ** The least instantiation

    "Among the instantiations that exist, the least one (pointwise under
    [<:], and smallest size values) is chosen; if no least instantiation
    exists the candidate does not admit the call" (2.6.2). "Least" is
    read "the way [lub] is, not as any minimal type in the preorder": a
    type variable whose lower bounds are the argument types
    [S1 ... Sk] is instantiated to [lub(S1, ..., Sk)]. Read pointwise in
    the preorder, the first sentence would reject the spec's own
    example: arguments of two distinct equivalent traits instantiate the
    variable to [principal], which is not below either trait. So, for a
    substitution that is an instantiation ([least_with]):
    - a type variable is the join of its lower bounds, or [never] when
      it has none ([join_of]). A lower bound is what an argument's type
      has at the variable's position in its parameter
      ([value_lower]): [T] in [(list N T)] against [(list 3 int)] has
      the lower bound [int]. The result type of a function argument's
      instance also gives lower bounds, at the variable's positions in
      the reference's result type [R] ([fun_lower]);
    - a size variable is the largest of its lower bounds, the sizes the
      arguments' types have at its positions, or [0] when it has none
      ([max_of]): the smallest size each argument allows. This is
      "smallest size values" computed as a type variable's lub is, from
      the arguments alone: whether the instance body of a function
      argument type-checks at a size does not enter, since a type error
      there is an error at the call (2.6.2), not a reason to try a larger
      size;
    - a kind variable is the join of its lower bounds ([kind_join_of]):
      the kinds the arguments, and function arguments' results, have at
      its [S[N]] positions, and the types they have at its [elem(S)]
      positions, which its element type must be above. Kinds are
      ordered as their sequences are at one bound: [buff], [string-ascii]
      and [string-utf8] each only below itself, and [(list _ T)] below
      [(list _ U)] when [T <: U]. A kind variable has no least
      instantiation when it has no lower bound, since no kind is below
      all the others: [(len (panic))] is a type error (2.6.2). Read as
      "the same kind in every instantiation" instead, [S] in
      [(len (list 0x01 0x0203))] would have none either, since
      [(list _ (buff 5))] fits as well as [(list _ (buff 2))];
    - a variable a size or type argument fixes, or that occurs in a
      [(var T)], [(map K V)] or [(non-fungible-token T)] reference, or
      only in event references, is fixed already: every instantiation
      agrees on it ([type_fixed], [ref_vars]). [T] in
      [var-get : ((var T)) -> T] has no lower bound, and is the
      variable's declared type, not [never].
    A candidate admits a call when it has a least instantiation
    ([admits]).

    A function argument's result is that of the least instantiation of
    the definition it names, for value arguments only
    ([least_value]); so the definitions come in two layers, as
    instantiations do. The lower bounds a function argument's result
    gives depend on the instantiation itself, through the types the
    definition is named at: the variables of function results are a
    capped least fixpoint instead ([joint_least], below). *)

Section Least.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** [c] is a lower bound of [v] from a function argument: what the
      result of its instance has at a position of [v] in [R]. *)
  Definition fun_lower (sb : subst) (s : signature) (args : list arg)
      (v : sig_var) (c : comp) : Prop :=
    exists qs r g, In (PReference (RFunction qs r), AFunction g) (combine (sg_params s) args)
    /\ exists qs' fixed ra' sb' rt,
         apply_tys serialized_size sb qs = Some qs' /\ named_at qs' fixed ra'
         /\ least_value defs conforms serialized_size sb' g (map AValue fixed) ra'
         /\ inst_result g sb' rt
         /\ In (v, c) (positions r rt).

  (** *** The joint fixpoint

      A type variable that occurs in the result type [R] of a function
      parameter is a result variable ([result_vars]): the result of the
      function argument's instance gives it lower bounds ([fun_lower]).
      Those depend on the instantiation, since the definition is named
      at [Q[σ]], [Q] the function parameter's parameter types, and [Q]
      may mention result variables: the accumulator [A] of [fold-left]
      is in its own [Q], and in [(f (function (T) T))] so is [T]. Every
      type is then the join of the lower bounds it gives itself, as
      [T := never] and [T := int] both are for [(f keep)] with [keep]
      returning its argument, while the least instantiation (2.6.2) is
      [never]. Two function parameters can feed each other the same
      way, each result variable in the other's [Q].

      A size variable of a function result is bounded the same way, as
      [N] in [(f (function ((buff N)) (buff N)))], and its bound depends
      on the instantiation the same way when [Q] mentions it.

      So the result variables and the size variables of function
      results are computed together, as the least fixpoint of a step,
      capped (2.6.2):
      - at the start, each result variable is the join of its lower
        bounds from the value and rest arguments, [never] when it has
        none, and each size variable the largest of its lower bounds,
        [0] when it has none ([joint_start]): for [fold-left]'s [A],
        the initial value's type;
      - a step takes each result variable from its current type [A] to
        the join of [A] and of the lower bounds the function arguments'
        results give under the current types and sizes, and each size
        variable to the largest of its current size and of those the
        results give ([joint_step]);
      - the fixpoint is reached when a step gives back every type and
        size it is given. It must be reached within the fixpoint step
        limit of 2.8 ([fixpoint_step_limit]), or the candidate does not
        admit the call ([joint_fix]).
      Iterating the sizes with the types is what makes the step limit
      count the steps the fixpoint needs: with the sizes held at their
      final values, the types could settle in fewer steps than a
      computation that has to find the sizes too.
      With one result variable that occurs in its function parameter's
      [Q], this is the iteration 2.6.2 states for a fold. A result
      variable that no [Q] mentions, as [U] in [map], takes the join of
      its lower bounds at the first step, and the second gives it back.
      A result variable that an argument or a reference fixes
      ([type_fixed]) keeps its fixed type throughout.

      The definition a function argument names is fixed for the whole
      fixpoint: it is part of the arguments, [AFunction g], and
      overload resolution tries each definition with its own fixpoint
      (2.6.2). *)

  (** The type variables of the result types of the function parameters
      of [s]. *)
  Definition result_vars (s : signature) : list string :=
    flat_map (fun q => match q with
                       | PReference (RFunction _ r) =>
                           flat_map (fun v => match v with VType x => [x] | _ => [] end)
                             (ty_vars r)
                       | _ => []
                       end) (sg_params s).

  (** The size variables of the result types of the function
      parameters of [s]: a function argument's result bounds them too,
      as [N] in [(f (function ((buff N)) (buff N)))]. *)
  Definition size_result_vars (s : signature) : list string :=
    flat_map (fun q => match q with
                       | PReference (RFunction _ r) =>
                           flat_map (fun v => match v with VSize n => [n] | _ => [] end)
                             (ty_vars r)
                       | _ => []
                       end) (sg_params s).

  (** [σ] with the result variables of [s] at the types [g] gives, and
      the size variables of its function results at the sizes [z]
      gives. *)
  Definition with_results (sb : subst) (s : signature) (g : string -> ty) (z : string -> N)
      : subst :=
    {| sb_types := fun y => if existsb (String.eqb y) (result_vars s) then Some (g y)
                            else sb_types sb y;
       sb_sizes := fun n => if existsb (String.eqb n) (size_result_vars s) then Some (z n)
                            else sb_sizes sb n;
       sb_kinds := sb_kinds sb |}.

  (** The start: each result variable at the join of its lower bounds
      from the value and rest arguments, each size variable of a
      function result at the largest of them, or either at its fixed
      value. *)
  Definition joint_start (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (g : string -> ty) (z : string -> N) : Prop :=
    (forall x, In x (result_vars s) ->
       (type_fixed s x /\ sb_types sb x = Some (g x))
       \/ (~ type_fixed s x
           /\ join_of defs conforms (fun u => value_lower s args ra (VType x) (CTy u)) (g x)))
    /\ (forall n, In n (size_result_vars s) ->
          (size_fixed s n /\ sb_sizes sb n = Some (z n))
          \/ (~ size_fixed s n
              /\ max_of (fun j => value_lower s args ra (VSize n) (CSize j)) (z n))).

  (** One step, from [g] and [z] to [g'] and [z']: each result variable
      at the join of its type and of the lower bounds the function
      arguments' results give under [g] and [z]; each size variable of a
      function result at the largest of its size and of those the
      results give; or either at its fixed value. *)
  Definition joint_step (sb : subst) (s : signature) (args : list arg)
      (g : string -> ty) (z : string -> N) (g' : string -> ty) (z' : string -> N) : Prop :=
    (forall x, In x (result_vars s) ->
       (type_fixed s x /\ g' x = g x)
       \/ (~ type_fixed s x
           /\ join_of defs conforms
                (fun u => u = g x \/ fun_lower (with_results sb s g z) s args (VType x) (CTy u))
                (g' x)))
    /\ (forall n, In n (size_result_vars s) ->
          (size_fixed s n /\ z' n = z n)
          \/ (~ size_fixed s n
              /\ max_of (fun j => j = z n
                                  \/ fun_lower (with_results sb s g z) s args (VSize n) (CSize j))
                   (z' n))).

  (** From [g] and [z], [n] steps, then one that gives back the types of
      [xs] and the sizes of [ns] it is given, ending at [h] and [hz]. *)
  Fixpoint joint_chain
      (step : (string -> ty) -> (string -> N) -> (string -> ty) -> (string -> N) -> Prop)
      (xs ns : list string) (n : nat) (g : string -> ty) (z : string -> N)
      (h : string -> ty) (hz : string -> N) : Prop :=
    match n with
    | O => step g z g z /\ (forall x, In x xs -> h x = g x) /\ (forall m, In m ns -> hz m = z m)
    | S n' => exists g' z', step g z g' z' /\ joint_chain step xs ns n' g' z' h hz
    end.

  (** [h] and [hz] are the types and sizes at the fixpoint, reached
      within the step limit. *)
  Definition joint_fix (sb : subst) (s : signature) (args : list arg) (ra : option rest_args)
      (h : string -> ty) (hz : string -> N) : Prop :=
    exists g0 z0 n, joint_start sb s args ra g0 z0
                    /\ (N.of_nat (S n) <= fixpoint_step_limit)%N
                    /\ joint_chain (joint_step sb s args) (result_vars s) (size_result_vars s)
                         n g0 z0 h hz.

  (** [t] is the type of the result variable [x] at the fixpoint. *)
  Definition joint_least (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (x : string) (t : ty) : Prop :=
    exists h hz, joint_fix sb s args ra h hz /\ h x = t.

  (** [k] is the size of the size variable [n] at the fixpoint. *)
  Definition joint_size (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (n : string) (k : N) : Prop :=
    exists h hz, joint_fix sb s args ra h hz /\ hz n = k.

  (** A least instantiation: the result variables at the fixpoint, each
      other type variable at the join of its lower bounds, each other
      size variable at the largest of them, and the kinds as
      [least_with] says. *)
  Definition least (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) : Prop :=
    least_with defs conforms
      (fun sb' => is_instantiation defs conforms serialized_size inst_result sb' s args ra)
      (fun x t =>
         (In x (result_vars s) /\ joint_least sb s args ra x t)
         \/ (~ In x (result_vars s)
             /\ join_of defs conforms (fun u => value_lower s args ra (VType x) (CTy u)) t))
      (fun n k =>
         (In n (size_result_vars s) /\ joint_size sb s args ra n k)
         \/ (~ In n (size_result_vars s)
             /\ max_of (fun j => value_lower s args ra (VSize n) (CSize j)) k))
      (fun v k => value_lower s args ra (VKind v) (CKind k)
                  \/ fun_lower sb s args (VKind v) (CKind k))
      (fun v u => value_lower s args ra (VKind v) (CElem u)
                  \/ fun_lower sb s args (VKind v) (CElem u))
      s sb.

  Definition admits (s : signature) (args : list arg) (ra : option rest_args) : Prop :=
    exists sb, least sb s args ra.
End Least.

Section LeastExamples.
Local Open Scope string_scope.

(** With no conformance, subtyping is decided by [subtypeb]. *)
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.

#[local] Lemma none_conform_sub defs :
  forall c x y, none_conform c x = true -> sub_trait defs x y = true ->
                none_conform c y = true.
Proof. discriminate. Qed.

#[local] Definition sha256_sig : signature := fixed_sig [SgBuff (SzVar "N")] (SgBuff (SzLit 32)).

(** [(sha256 0x0102)]: [((buff N)) -> (buff 32)] with [N := 2], the
    size of the argument, its only lower bound. *)
Example sha256_least defs :
  least defs none_conform no_size prim_result
    {| sb_types := fun _ => None; sb_sizes := only_size [("N", 2%N)];
       sb_kinds := fun _ => None |}
    sha256_sig [AValue (TBuff (SLit 2))] None.
Proof.
  split; [| split; [| split]].
  - split; [split; [| split; [| split]] |].
    + repeat constructor; cbn; discriminate.
    + constructor; [left; econstructor; [reflexivity | apply ST_refl] | constructor].
    + exact I.
    + constructor.
    + repeat constructor.
  - (* No type variable. *)
    intros x Hx. cbn in Hx. destruct Hx as [Hx | []]. discriminate.
  - (* [N] is the size of [(buff 2)] at its position, its only lower
       bound; there is no function parameter, so it is no result
       variable. *)
    intros n Hn _. cbn in Hn. destruct Hn as [Hn | []]. injection Hn as <-.
    exists 2%N. split; [reflexivity |]. right. split; [cbn; intros [] |].
    assert (Hlow : forall j, value_lower sha256_sig [AValue (TBuff (SLit 2))] None
                               (VSize "N") (CSize j) <-> j = 2%N).
    { intros j. split.
      - intros [(t & a & Hin & Hp) | []]. cbn in Hin. destruct Hin as [[= <- <-] | []].
        cbn in Hp. destruct Hp as [[= <-] | []]. reflexivity.
      - intros ->. left. exists (SgBuff (SzVar "N")), (TBuff (SLit 2)).
        split; [now left | now left]. }
    split; [intros j Hj; apply Hlow in Hj; lia | right; now apply Hlow].
  - (* No kind variable. *)
    intros v Hv. cbn in Hv. destruct Hv as [Hv | []]. discriminate.
Qed.

#[local] Definition len_sig : signature := fixed_sig [SgSeq "S" (SzVar "N")] SgUInt.

(** [(len (panic))]: the argument has type [never], which has no kind,
    so [S] has no lower bound and no least instantiation: the call is a
    type error (2.6.2). *)
Example len_panic_not_admitted defs conforms :
  ~ admits defs conforms no_size prim_result len_sig [AValue TNever] None.
Proof.
  intros [sb (_ & _ & _ & Hkinds)].
  assert (HS : In (VKind "S") (fixed_vars len_sig ++ used_vars len_sig)) by (cbn; auto).
  destruct (Hkinds "S" HS ltac:(cbn; tauto)) as (k & _ & l & le & Hl & Hle & Hk).
  (* A lower bound, of the kind or of its element type, would come from
     the argument, at [S]'s position: [never] has none. *)
  assert (Hnl : l = []).
  { destruct l as [| k' l]; [reflexivity | exfalso].
    destruct (proj1 (Hl k') (or_introl eq_refl))
      as [[(t & a & Hin & Hpos) | Hr] | (qs & r & g & Hin & _)];
      [| cbn in Hr; contradiction | destruct Hin as [Hin | []]; discriminate].
    destruct Hin as [Hin | []]. injection Hin as <- <-. cbn in Hpos. contradiction. }
  assert (Hnle : le = []).
  { destruct le as [| u le]; [reflexivity | exfalso].
    destruct (proj1 (Hle u) (or_introl eq_refl))
      as [[(t & a & Hin & Hpos) | Hr] | (qs & r & g & Hin & _)];
      [| cbn in Hr; contradiction | destruct Hin as [Hin | []]; discriminate].
    destruct Hin as [Hin | []]. injection Hin as <- <-. cbn in Hpos. contradiction. }
  subst l le. destruct Hk as [(ts & e & El & Hne & _) | (Hne & _)]; [| now apply Hne].
  destruct ts; [now apply Hne | discriminate El].
Qed.

(** [(len (list 0x01 0x0203))]: [(S[N]) -> uint] with
    [S := (list _ (buff 2))] and [N := 2]. The kind [(list _ (buff 5))]
    fits too, but [(list _ (buff 2))] is the join of [S]'s one lower
    bound, the argument's kind. *)
Example len_buffers_least defs :
  least defs none_conform no_size prim_result
    {| sb_types := fun _ => None; sb_sizes := only_size [("N", 2%N)];
       sb_kinds := fun s => if String.eqb s "S" then Some (KList (TBuff (SLit 2))) else None |}
    len_sig [AValue (TList (SLit 2) (TBuff (SLit 2)))] None.
Proof.
  split; [| split; [| split]].
  - split; [split; [| split; [| split]] |].
    + repeat constructor; cbn; discriminate.
    + constructor; [left; econstructor; [reflexivity | apply ST_refl] | constructor].
    + exact I.
    + constructor.
    + repeat constructor.
  - (* No type variable. *)
    intros x Hx. cbn in Hx. destruct Hx as [Hx | [Hx | []]]; discriminate.
  - (* [N] is the bound of the argument, a list of bound 2, its only
       lower bound. *)
    intros n Hn _. cbn in Hn. destruct Hn as [Hn | [Hn | []]]; [discriminate |].
    injection Hn as <-. exists 2%N. split; [reflexivity |]. right. split; [cbn; intros [] |].
    assert (Hlow : forall j, value_lower len_sig [AValue (TList (SLit 2) (TBuff (SLit 2)))] None
                               (VSize "N") (CSize j) <-> j = 2%N).
    { intros j. split.
      - intros [(t & a & Hin & Hp) | []]. cbn in Hin. destruct Hin as [[= <- <-] | []].
        cbn in Hp. destruct Hp as [Hp | [[= <-] | []]]; [discriminate | reflexivity].
      - intros ->. left. exists (SgSeq "S" (SzVar "N")), (TList (SLit 2) (TBuff (SLit 2))).
        split; [now left | right; now left]. }
    split; [intros j Hj; apply Hlow in Hj; lia | right; now apply Hlow].
  - (* [S]: the argument's kind is its one lower bound. *)
    intros v Hv _. cbn in Hv. destruct Hv as [Hv | [Hv | []]]; [| discriminate].
    injection Hv as <-. exists (KList (TBuff (SLit 2))). split; [reflexivity |].
    exists [KList (TBuff (SLit 2))], []. split; [| split].
    + intros k. split.
      * intros [<- | []]. left. left.
        exists (SgSeq "S" (SzVar "N")), (TList (SLit 2) (TBuff (SLit 2))). split; now left.
      * intros [[(t & a & Hin & Hpos) | Hr] | (qs & r & g & Hin & _)];
          [| cbn in Hr; contradiction | destruct Hin as [Hin | []]; discriminate].
        destruct Hin as [Hin | []]. injection Hin as <- <-.
        destruct Hpos as [Hpos | Hpos]; [injection Hpos as <-; now left |].
        destruct Hpos as [Hpos | []]. discriminate.
    + (* No [elem(S)] position: no bound on the element type. *)
      intros u. split; [intros [] |].
      intros [[(t & a & Hin & Hpos) | Hr] | (qs & r & g & Hin & _)];
        [| cbn in Hr; contradiction | destruct Hin as [Hin | []]; discriminate].
      destruct Hin as [Hin | []]. injection Hin as <- <-.
      destruct Hpos as [Hpos | Hpos]; [discriminate |].
      destruct Hpos as [Hpos | []]. discriminate.
    + left. exists [TBuff (SLit 2)], (TBuff (SLit 2)).
      split; [reflexivity | split; [discriminate | split; [| split; [reflexivity | discriminate]]]].
      apply (join_spec defs none_conform (none_conform_sub defs)). vm_compute. reflexivity.
Qed.

#[local] Definition var_get_sig : signature := ref_sig var_ref [] (SgVar "T").

(** The signature is that of chapter 3. *)
Example var_get_sigs : storage_sigs StVarGet = [var_get_sig].
Proof. reflexivity. Qed.

(** [(var-get counter)] with [(define-data-var counter int 0)]:
    [((var T)) -> T] with [T := int], the declared type. [T] has no
    lower bound, but the reference fixes it. *)
Example var_get_least defs conforms :
  least defs conforms no_size prim_result
    {| sb_types := fun x => if String.eqb x "T" then Some TInt else None;
       sb_sizes := fun _ => None; sb_kinds := fun _ => None |}
    var_get_sig [ARef (RVar TInt)] None.
Proof.
  split; [| split; [| split]].
  - split; [split; [| split; [| split]] |].
    + repeat constructor; cbn; discriminate.
    + constructor; [right; reflexivity | constructor].
    + exact I.
    + constructor.
    + repeat constructor.
  - (* [T] is fixed by the reference. *)
    intros x Hx Hnf. exfalso. apply Hnf.
    assert (x = "T") as -> by (cbn in Hx; repeat (destruct Hx as [Hx | Hx]; [now injection Hx |]);
                                contradiction).
    right. left. cbn. now left.
  - intros n Hn _. exfalso. cbn in Hn.
    repeat (destruct Hn as [Hn | Hn]; [discriminate |]). contradiction.
  - intros v Hv. cbn in Hv. repeat (destruct Hv as [Hv | Hv]; [discriminate |]). contradiction.
Qed.

(** Two equivalent traits [a] and [b], each requiring [f]. *)
#[local] Definition ab_defs : trait_defs := fun x =>
  if String.eqb (ti_name x) "a" || String.eqb (ti_name x) "b"
  then Some [{| fs_name := "f"; fs_kind := IfPublic; fs_params := [];
                fs_result := TResponse TBool TUInt |}]
  else None.

#[local] Definition tr (name : string) : ty :=
  TTrait {| ti_contract := example_contract; ti_name := name |}.

#[local] Definition pick_sig : signature := fixed_sig [SgVar "T"; SgVar "T"] (SgVar "T").

(** [(pick x y)] with [(define-private (pick (x T) (y T)) ...)],
    [x : (trait a)] and [y : (trait b)], [a] and [b] equivalent: [T] has
    the lower bounds [(trait a)] and [(trait b)], whose join is
    [principal], so [T := principal], as 2.6.2 says. [(trait a)] is
    above both too, but it is not their join. *)
Example pick_equivalent_least :
  least ab_defs none_conform no_size prim_result
    {| sb_types := fun x => if String.eqb x "T" then Some TPrincipal else None;
       sb_sizes := fun _ => None; sb_kinds := fun _ => None |}
    pick_sig [AValue (tr "a"); AValue (tr "b")] None.
Proof.
  split; [| split; [| split]].
  - split; [split; [| split; [| split]] |].
    + repeat constructor; cbn; discriminate.
    + constructor; [left; econstructor; [reflexivity | apply ST_trait_principal] |].
      constructor; [left; econstructor; [reflexivity | apply ST_trait_principal] |].
      constructor.
    + exact I.
    + constructor.
    + repeat constructor.
  - intros x Hx _. cbn in Hx.
    assert (x = "T") as -> by (repeat (destruct Hx as [Hx | Hx]; [now injection Hx |]);
                                contradiction).
    exists TPrincipal. split; [reflexivity |].
    (* Not a result variable: [pick] has no function parameter. *)
    right. split; [cbn; tauto |].
    exists [tr "a"; tr "b"]. split.
    + (* The lower bounds are the two argument types. *)
      intros u. split.
      * intros [<- | [<- | []]]; left.
        -- exists (SgVar "T"), (tr "a"). split; [now left | now left].
        -- exists (SgVar "T"), (tr "b"). split; [right; now left | now left].
      * intros [(t & a & Hin & Hpos) | []].
        destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-;
          destruct Hpos as [Hpos | []]; injection Hpos as <-; [now left | right; now left].
    + right. split; [discriminate |].
      apply (join_spec ab_defs none_conform (none_conform_sub ab_defs)).
      vm_compute. reflexivity.
  - intros n Hn _. exfalso. cbn in Hn.
    repeat (destruct Hn as [Hn | Hn]; [discriminate |]). contradiction.
  - intros v Hv. cbn in Hv. repeat (destruct Hv as [Hv | Hv]; [discriminate |]). contradiction.
Qed.

#[local] Definition trait_id_of (name : string) : trait_id :=
  {| ti_contract := example_contract; ti_name := name |}.

(** [(use pick)] with
    [(define-private (use (h (function ((trait a) (trait b)) (trait a)))) ...)]:
    [pick] is taken at its least instantiation for
    [((trait a) (trait b))], [T := principal], whose result [principal]
    is not below [(trait a)]. [T := (trait a)] and [T := (trait b)] are
    instantiations whose results are, but nothing chooses between the two
    equivalent traits: the function argument does not fit. *)
Example use_pick_rejected (sb : subst) :
  ~ ref_ok ab_defs none_conform no_size prim_result sb
      (PReference (RFunction [SgTrait (trait_id_of "a"); SgTrait (trait_id_of "b")]
                             (SgTrait (trait_id_of "a"))))
      (AFunction pick_sig).
Proof.
  intros (qs' & r' & fixed & ra & sb' & rt & Hq & Hr & Hn & Hl & Hrt & Hsub).
  cbn in Hq, Hr. injection Hq as <-. injection Hr as <-.
  destruct Hn as [[-> ->] | (q & _ & ->)];
    [| destruct Hl as ((_ & _ & Hra & _) & _); cbn in Hra; contradiction].
  destruct Hl as (_ & Htypes & _).
  destruct (Htypes "T") as (t & Ht & l & Hl & Hj); [cbn; now left | |].
  { intros [H | [H | H]].
    - cbn in H. repeat (destruct H as [H | H]; [discriminate |]). contradiction.
    - cbn in H. contradiction.
    - vm_compute in H. discriminate. }
  (* The lower bounds of [T] are the two trait types, whose join is
     [principal]. *)
  assert (Hs : same_members l [tr "a"; tr "b"]).
  { intros u. rewrite Hl. split.
    - intros [(t' & a & Hin & Hpos) | []].
      destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-;
        destruct Hpos as [Hpos | []]; injection Hpos as <-; [now left | right; now left].
    - intros [<- | [<- | []]]; left.
      + exists (SgVar "T"), (tr "a"). split; now left.
      + exists (SgVar "T"), (tr "b"). split; [right; now left | now left]. }
  destruct Hj as [[-> _] | [_ Hj]]; [destruct (proj2 (Hs (tr "a")) (or_introl eq_refl)) |].
  apply (is_join_members ab_defs none_conform l _ t Hs) in Hj.
  apply (join_spec ab_defs none_conform (none_conform_sub ab_defs)) in Hj.
  vm_compute in Hj. injection Hj as <-.
  (* [pick]'s result is [principal], not below [(trait a)]. *)
  unfold prim_result in Hrt. cbn in Hrt. rewrite Ht in Hrt. injection Hrt as <-.
  apply (subtypeb_complete ab_defs none_conform (none_conform_sub ab_defs)) in Hsub.
  vm_compute in Hsub. discriminate.
Qed.

End LeastExamples.

Section FoldExamples.
Local Open Scope string_scope.

#[local] Definition fold_left_sig : signature :=
  {| sg_params := [PReference (RFunction [SgVar "A"; SgElem "S"] (SgVar "A"));
                   PValue (SgVar "A"); PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := RStated (SgVar "A"); sg_conds := [] |}.

(** [+] at [int], [(int int...) -> int]. *)
#[local] Definition add_int_sig : signature := rest_sig [SgInt] SgInt SgInt.

(** The signatures are those of chapter 3. *)
Example fold_sigs :
  seq_sigs SqFoldLeft = [fold_left_sig] /\ In add_int_sig (arith_sigs ArAdd).
Proof. split; [reflexivity | now left]. Qed.

#[local] Definition fold_args : list arg :=
  [AFunction add_int_sig; AValue TInt; AValue (TList (SLit 3) TInt)].

#[local] Definition fold_sigma : subst :=
  {| sb_types := fun x => if String.eqb x "A" then Some TInt else None;
     sb_sizes := only_size [("N", 3%N)];
     sb_kinds := fun s => if String.eqb s "S" then Some (KList TInt) else None |}.

(** In [fold-left], [A] is the one result variable: it occurs in the
    function's result. *)
Example fold_left_accumulator : result_vars fold_left_sig = ["A"].
Proof. reflexivity. Qed.

(** Neither an argument nor a reference fixes [A]. *)
#[local] Lemma fold_left_not_fixed : ~ type_fixed fold_left_sig "A".
Proof.
  intros [H | [H | H]].
  - cbn in H. repeat (destruct H as [H | H]; [discriminate |]). contradiction.
  - cbn in H. contradiction.
  - vm_compute in H. discriminate.
Qed.

(** [(fold-left + 0 xs)] with [xs : (list 3 int)]: [A] starts at [int],
    the initial value's type; [+] at [int] returns [int], so the first
    step gives back [int], and the fixpoint is reached in one step. *)
Example fold_left_add_fixpoint defs :
  joint_least defs none_conform no_size prim_result fold_sigma fold_left_sig
    fold_args None "A" TInt.
Proof.
  (* No size variable in [+]'s result: only [A] is iterated. *)
  exists (fun _ => TInt), (fun _ => 0%N). split; [| reflexivity].
  exists (fun _ => TInt), (fun _ => 0%N), O.
  split; [| split; [vm_compute; discriminate |]].
  - (* The start: the initial value's type is the only lower bound. *)
    split; [| intros n Hn; cbn in Hn; contradiction].
    intros x Hx. cbn in Hx. destruct Hx as [<- | []].
    right. split; [exact fold_left_not_fixed |].
    exists [TInt]. split.
    + intros u. split.
      * intros [<- | []]. left. exists (SgVar "A"), TInt.
        split; [right; now left | now left].
      * intros [(t & a & Hin & Hpos) | []].
        destruct Hin as [Hin | [Hin | [Hin | []]]]; try discriminate;
          injection Hin as <- <-.
        -- destruct Hpos as [Hpos | []]. injection Hpos as <-. now left.
        -- cbn in Hpos. destruct Hpos as [Hpos | [Hpos | []]]; discriminate.
    + right. split; [discriminate |].
      apply (join_spec defs none_conform (none_conform_sub defs)).
      vm_compute. reflexivity.
  - (* The step from [int]: [+]'s result is [int] again. *)
    split; [| split; intros; reflexivity].
    split; [| intros n Hn; cbn in Hn; contradiction].
    intros x Hx. cbn in Hx. destruct Hx as [<- | []].
    right. split; [exact fold_left_not_fixed |].
    exists [TInt]. split.
    + intros u. split.
      * intros [<- | []]. now left.
      * intros [<- | (qs & r & g & Hin & H)]; [now left |].
        destruct Hin as [Hin | [Hin | [Hin | []]]]; try discriminate.
        injection Hin as <- <- <-.
        destruct H as (qs' & fixed & ra' & sb' & rt & _ & _ & _ & Hrt & Hpos).
        unfold prim_result in Hrt. cbn in Hrt. injection Hrt as <-.
        destruct Hpos as [Hpos | []]. injection Hpos as <-. now left.
    + right. split; [discriminate |].
      apply (join_spec defs none_conform (none_conform_sub defs)).
      vm_compute. reflexivity.
Qed.

(** [(define-private (on-none (f (function ((optional T)) (optional T))))
    (f none))]: [T] occurs only in [f]'s kind, in its parameter type and
    its result. *)
#[local] Definition on_none_sig : signature :=
  {| sg_params := [PReference (RFunction [SgOptional (SgVar "T")] (SgOptional (SgVar "T")))];
     sg_rest := None; sg_result := RStated (SgOptional (SgVar "T")); sg_conds := [] |}.

(** [(define-private (keep (x (optional U))) x)]. *)
#[local] Definition keep_sig : signature :=
  fixed_sig [SgOptional (SgVar "U")] (SgOptional (SgVar "U")).

#[local] Definition no_types : subst :=
  {| sb_types := fun _ => None; sb_sizes := fun _ => None; sb_kinds := fun _ => None |}.

(** The join of a set whose only member is [never] is [never]. *)
#[local] Lemma join_of_never defs (L : ty -> Prop) (t : ty) :
  (forall u, L u <-> u = TNever) -> join_of defs none_conform L t -> t = TNever.
Proof.
  intros HL (l & Hl & [[_ ->] | [Hne Hj]]); [reflexivity |].
  assert (Hs : same_members l [TNever]).
  { intros w. rewrite Hl, HL. split; [intros ->; now left | intros [<- | []]; reflexivity]. }
  apply (is_join_members defs none_conform l [TNever] t Hs) in Hj.
  apply (join_spec defs none_conform (none_conform_sub defs)) in Hj.
  vm_compute in Hj. now injection Hj as <-.
Qed.

(** [(on-none keep)]: [keep] returns its argument, so every type for [T]
    gives itself as its only lower bound. The fixpoint starts at
    [never], since no value argument bounds [T], and [keep] named at
    [(optional never)] returns [(optional never)]: [T := never], the
    least instantiation (2.6.2). *)
Example on_none_least defs :
  joint_least defs none_conform no_size prim_result no_types on_none_sig
    [AFunction keep_sig] None "T" TNever.
Proof.
  assert (Hnf : ~ type_fixed on_none_sig "T").
  { intros [H | [H | H]].
    - cbn in H. destruct H as [H | []]. discriminate.
    - cbn in H. contradiction.
    - vm_compute in H. discriminate. }
  (* No size variable in [f]'s result: only [T] is iterated. *)
  exists (fun _ => TNever), (fun _ => 0%N). split; [| reflexivity].
  exists (fun _ => TNever), (fun _ => 0%N), O.
  split; [| split; [vm_compute; discriminate |]].
  - (* The start: no value argument, so [never]. *)
    split; [| intros n Hn; cbn in Hn; contradiction].
    intros x Hx. cbn in Hx. destruct Hx as [<- | []].
    right. split; [exact Hnf |].
    exists []. split; [| left; split; reflexivity].
    intros u. split; [intros [] |].
    intros [(t & a & Hin & _) | Hr]; [| cbn in Hr; contradiction].
    destruct Hin as [Hin | []]. discriminate.
  - (* The step from [never]: [keep] at [(optional never)] returns
       [(optional never)]. *)
    split; [| split; intros; reflexivity].
    split; [| intros n Hn; cbn in Hn; contradiction].
    intros x Hx. cbn in Hx. destruct Hx as [<- | []].
    right. split; [exact Hnf |].
    exists [TNever].
    split; [| right; split; [discriminate | apply J_never; [discriminate | repeat constructor]]].
    intros u. split; [intros [<- | []]; now left |].
    intros [<- | (qs & r & g & Hin & H)]; [now left |].
    destruct Hin as [Hin | []]. injection Hin as <- <- <-.
    destruct H as (qs' & fixed & ra' & sb' & rt & Hq & Hn & Hl & Hrt & Hpos).
    cbn in Hq. injection Hq as <-.
    destruct Hn as [[-> ->] | (q & _ & ->)];
      [| destruct Hl as ((_ & _ & Hr & _) & _); cbn in Hr; contradiction].
    (* [keep]'s least instantiation gives [U] the join of [never]. *)
    destruct Hl as (_ & Htypes & _).
    destruct (Htypes "U") as (t & Ht & Hj); [cbn; now left | |].
    { intros [H | [H | H]].
      - cbn in H. destruct H as [H | []]. discriminate.
      - cbn in H. contradiction.
      - vm_compute in H. discriminate. }
    assert (t = TNever) as ->.
    { refine (join_of_never defs _ t _ Hj). intros w. split.
      - intros [(t' & a & Hin & Hpos') | Hr]; [| cbn in Hr; contradiction].
        destruct Hin as [Hin | []]. injection Hin as <- <-.
        destruct Hpos' as [Hpos' | []]. now injection Hpos' as <-.
      - intros ->. left. exists (SgOptional (SgVar "U")), (TOptional TNever).
        split; now left. }
    unfold prim_result in Hrt. cbn in Hrt. rewrite Ht in Hrt. injection Hrt as <-.
    destruct Hpos as [Hpos | []]. injection Hpos as <-. now left.
Qed.

End FoldExamples.

(** ** Overload resolution

    A call [(f a1 ... an)], perhaps with a spread [e...] last, is
    checked against the candidates of [f]: its definitions, or the
    signatures of a primitive family (2.6.2, 3). Its arguments are
    given as the call writes them ([call_arg]): a function argument by
    every definition of the function it names, [CallFunction gs].

    A candidate admits the call ([admits_with]) when:
    - it accepts that many arguments ([split_call]): with no rest
      parameter, exactly as many as its parameters; with one, more
      arguments than parameters, the extra ones being its rest
      arguments, or as many plus a spread;
    - for each function argument, one definition [g] is chosen
      ([choose]);
    - it has a least instantiation for those arguments ([least]).

    Overload resolution ([resolves]) requires exactly one candidate to
    admit the call, and exactly one definition of each function argument
    to appear in an instantiation (2.6.2). The two are one condition
    here: exactly one pair of a candidate and a choice of definitions
    admits the call. Otherwise:
    - none admits it: a type error. When no candidate even accepts that
      many arguments, the call is also an arity mismatch
      ([NoneAdmits true]);
    - two admit it: an ambiguity error, whether they differ in the
      candidate or in a definition chosen for a function argument. An
      argument of type [never] is admitted by every candidate, so a
      call to an overloaded name with one is ambiguous when two
      candidates otherwise fit. *)

Inductive call_arg :=
| CallValue (t : ty)
| CallSize (n : N)
| CallType (t : ty)
| CallRef (r : ref_kind ty)
| CallFunction (gs : list signature).

(** A call argument, with a definition chosen if it names a function. *)
Inductive choose : call_arg -> arg -> Prop :=
| Ch_value t : choose (CallValue t) (AValue t)
| Ch_size n : choose (CallSize n) (ASize n)
| Ch_type t : choose (CallType t) (AType t)
| Ch_ref r : choose (CallRef r) (ARef r)
| Ch_function gs g : In g gs -> choose (CallFunction gs) (AFunction g).

(** The call's arguments, split into the candidate's fixed arguments
    and its rest arguments or spread. *)
Definition split_call (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed : list call_arg) (ra : option rest_args) : Prop :=
  let k := length (sg_params s) in
  match sg_rest s, spread with
  | None, None => fixed = cargs /\ ra = None
  | Some _, None =>
      k < length cargs /\ fixed = firstn k cargs
      /\ exists ts, map CallValue ts = skipn k cargs /\ ra = Some (RestArgs ts)
  | Some _, Some t => fixed = cargs /\ ra = Some (RestSpread t)
  | None, Some _ => False
  end.

(** The candidate accepts that many arguments (2.6.2). *)
Definition arity_ok (s : signature) (cargs : list call_arg) (spread : option ty) : bool :=
  let k := length (sg_params s) in
  match sg_rest s, spread with
  | None, None => Nat.eqb k (length cargs)
  | Some _, None => Nat.ltb k (length cargs)
  | Some _, Some _ => Nat.eqb k (length cargs)
  | None, Some _ => false
  end.

Inductive outcome :=
| Resolved (s : signature) (args : list arg) (ra : option rest_args) (sb : subst)
| NoneAdmits (arity_mismatch : bool)
| Ambiguous.

Section Resolve.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  Definition admits_with (s : signature) (cargs : list call_arg) (spread : option ty)
      (args : list arg) (ra : option rest_args) (sb : subst) : Prop :=
    exists fixed, split_call s cargs spread fixed ra /\ Forall2 choose fixed args
                  /\ least defs conforms serialized_size inst_result sb s args ra.

  Inductive resolves (cands : list signature) (cargs : list call_arg)
      (spread : option ty) : outcome -> Prop :=
  | R_resolved s args ra sb :
      In s cands -> admits_with s cargs spread args ra sb ->
      (forall s' args' ra' sb', In s' cands -> admits_with s' cargs spread args' ra' sb' ->
                                s' = s /\ args' = args) ->
      resolves cands cargs spread (Resolved s args ra sb)
  | R_none :
      (forall s args ra sb, In s cands -> ~ admits_with s cargs spread args ra sb) ->
      resolves cands cargs spread
        (NoneAdmits (negb (existsb (fun s => arity_ok s cargs spread) cands)))
  | R_ambiguous s1 args1 ra1 sb1 s2 args2 ra2 sb2 :
      In s1 cands -> admits_with s1 cargs spread args1 ra1 sb1 ->
      In s2 cands -> admits_with s2 cargs spread args2 ra2 sb2 ->
      (s1, args1) <> (s2, args2) ->
      resolves cands cargs spread Ambiguous.
End Resolve.

Section ResolveExamples.
Local Open Scope string_scope.

#[local] Definition add_uint_sig : signature := rest_sig [SgUInt] SgUInt SgUInt.

(** [+] is the family of these two. *)
Example add_family : arith_sigs ArAdd = [add_int_sig; add_uint_sig].
Proof. reflexivity. Qed.

#[local] Definition no_subst : subst :=
  {| sb_types := fun _ => None; sb_sizes := fun _ => None; sb_kinds := fun _ => None |}.

(** A member of [+] admits two arguments of types below its integer
    type, with nothing to instantiate. *)
#[local] Lemma add_least defs conforms (i a b : ty) :
  subtype defs conforms a i -> subtype defs conforms b i ->
  (i = TInt \/ i = TUInt) ->
  least defs conforms no_size prim_result no_subst
    (match i with TInt => add_int_sig | _ => add_uint_sig end)
    [AValue a] (Some (RestArgs [b])).
Proof.
  intros Ha Hb [-> | ->].
  (* The same proof for both members: no variable, and each argument
     below the member's type. *)
  all: split; [| split; [| split]];
    [ split; [split; [| split; [| split]] |];
      [ cbn; constructor
      | constructor; [left; econstructor; [reflexivity | exact Ha] | constructor]
      | split; [discriminate |]; eexists; split;
        [reflexivity | constructor; [exact Hb | constructor]]
      | constructor
      | repeat constructor ]
    | intros x Hx; cbn in Hx; contradiction
    | intros n Hn; cbn in Hn; contradiction
    | intros v Hv; cbn in Hv; contradiction ].
Qed.

(** A call of [+] that a member admits uses that member's type. *)
#[local] Lemma add_admits_inv defs (s : signature) cargs args ra sb :
  In s [add_int_sig; add_uint_sig] ->
  admits_with defs none_conform no_size prim_result s cargs None args ra sb ->
  exists i, (s = add_int_sig /\ i = TInt \/ s = add_uint_sig /\ i = TUInt)
            /\ exists fixed, split_call s cargs None fixed ra /\ Forall2 choose fixed args
            /\ Forall2 (fun p a => param_ok defs none_conform no_size sb p a
                                   \/ ref_ok defs none_conform no_size prim_result sb p a)
                 (sg_params s) args
            /\ rest_ok defs none_conform no_size sb (sg_rest s) ra.
Proof.
  intros Hs (fixed & Hsplit & Hch & ((_ & Hp & Hr & _) & _) & _).
  destruct Hs as [<- | [<- | []]];
    [exists TInt; split; [now left |] | exists TUInt; split; [now right |]];
    exists fixed; auto.
Qed.

(** [(+ 1 2)]: the [int] member admits it, and the [uint] member does
    not, since [int] is not below [uint]. *)
Example add_int_resolved defs :
  resolves defs none_conform no_size prim_result [add_int_sig; add_uint_sig]
    [CallValue TInt; CallValue TInt] None
    (Resolved add_int_sig [AValue TInt] (Some (RestArgs [TInt])) no_subst).
Proof.
  apply R_resolved; [now left | |].
  - exists [CallValue TInt]. split; [| split].
    + cbn. split; [lia | split; [reflexivity |]]. exists [TInt]. split; reflexivity.
    + repeat constructor.
    + apply (add_least defs none_conform TInt); [apply ST_refl | apply ST_refl | now left].
  - intros s' args' ra' sb' Hs' Hadm.
    destruct (add_admits_inv defs s' _ _ _ _ Hs' Hadm)
      as (i & [[-> ->] | [-> ->]] & fixed & Hsplit & Hch & Hp & _).
    + (* The [int] member: the arguments are the call's. *)
      cbn in Hsplit. destruct Hsplit as (_ & -> & _).
      inversion Hch as [| ? ? ? ? Hc Hrest]; subst. inversion Hc; subst.
      inversion Hrest; subst. split; reflexivity.
    + (* The [uint] member: [int] is not below [uint]. *)
      exfalso. cbn in Hsplit. destruct Hsplit as (_ & -> & _).
      inversion Hch as [| ? ? ? ? Hc _]; subst. inversion Hc; subst.
      inversion Hp as [| ? ? ? ? [Hv | Hr] _]; subst; [| contradiction].
      inversion Hv as [t a u Ha Hsub | |]; subst. cbn in Ha. injection Ha as <-.
      apply (subtypeb_complete defs none_conform (none_conform_sub defs)) in Hsub.
      discriminate.
Qed.

(** [(+ (panic) (panic))]: both arguments have type [never], which both
    members admit, so the call is ambiguous (2.6.2). *)
Example add_never_ambiguous defs conforms :
  resolves defs conforms no_size prim_result [add_int_sig; add_uint_sig]
    [CallValue TNever; CallValue TNever] None Ambiguous.
Proof.
  apply R_ambiguous with
    (s1 := add_int_sig) (args1 := [AValue TNever]) (ra1 := Some (RestArgs [TNever]))
    (sb1 := no_subst) (s2 := add_uint_sig) (args2 := [AValue TNever])
    (ra2 := Some (RestArgs [TNever])) (sb2 := no_subst).
  - now left.
  - exists [CallValue TNever]. split; [| split].
    + cbn. split; [lia | split; [reflexivity |]]. exists [TNever]. split; reflexivity.
    + repeat constructor.
    + apply (add_least defs conforms TInt); [apply ST_never | apply ST_never | now left].
  - right. now left.
  - exists [CallValue TNever]. split; [| split].
    + cbn. split; [lia | split; [reflexivity |]]. exists [TNever]. split; reflexivity.
    + repeat constructor.
    + apply (add_least defs conforms TUInt); [apply ST_never | apply ST_never | now right].
  - discriminate.
Qed.

(** [(+ 1)]: a rest parameter needs at least one rest argument, so
    neither member accepts one argument: a type error, which is also an
    arity mismatch. *)
Example add_one_arity defs conforms :
  resolves defs conforms no_size prim_result [add_int_sig; add_uint_sig]
    [CallValue TInt] None (NoneAdmits true).
Proof.
  apply R_none. intros s args ra sb Hs (fixed & Hsplit & _).
  destruct Hs as [<- | [<- | []]]; cbn in Hsplit; destruct Hsplit as [Hlt _]; lia.
Qed.

End ResolveExamples.
