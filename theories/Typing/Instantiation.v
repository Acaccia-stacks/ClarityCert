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
      at one of its definitions [g] ([AFunction]). [g] must admit an
      instantiation whose parameter types are supertypes of the [Qi[σ]],
      that is, admit [Q1[σ] ... Qk[σ]] as value arguments, and whose
      result type is a subtype of [R[σ]]. A definition with a rest
      parameter and [k - 1] fixed parameters is named at [k], its last
      argument filling the rest parameter as a one-element list
      ([named_at]).

    Which definition [g] a function argument is taken at is not part of
    the instantiation: overload resolution tries each, and exactly one
    must fit (2.6.2, a later section).

    The result type of [g]'s instance is a parameter, [inst_result]: for
    a primitive it is its result type under the substitution, and for a
    function of the contract it is inferred from the instance's body
    (2.6.4), which typing provides. Nothing is assumed of it here. *)

(** What a declared type has at a position of a parameter type: a type,
    a size or a sequence kind. *)
Inductive comp :=
| CTy (u : ty)
| CSize (n : N)
| CKind (k : seq_kind).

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

(** [σ] gives [v] exactly [c]. *)
Definition sigma_has (sb : subst) (v : sig_var) (c : comp) : Prop :=
  match v, c with
  | VType x, CTy u => sb_types sb x = Some u
  | VSize x, CSize k => sb_sizes sb x = Some k
  | VKind x, CKind k => sb_kinds sb x = Some k
  | _, _ => False
  end.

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
          /\ is_value_instantiation defs conforms serialized_size sb' g (map AValue fixed) ra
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
  apply_ty no_size sb None (sg_result g) = Some r.

(** [(define-private (note (e (event X))) true)], called as [(note logged)]
    with [(define-event logged (buff 8))]: [X] occurs only in the event
    reference, so it takes the declared type, [X := (buff 8)]. *)
#[local] Definition note_sig : signature :=
  {| sg_params := [PReference (REvent (SgVar "X"))]; sg_rest := None;
     sg_result := SgBool; sg_conds := [] |}.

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
     sg_rest := None; sg_result := SgList (SzVar "N") (SgVar "U"); sg_conds := [] |}.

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
      (* The equalities compute; what remains: [named_at], [to-int]'s
         instantiation (variables, parameter, conditions), and the
         result below [U]. *)
      repeat split;
        [ now left | constructor
        | constructor; [econstructor; [reflexivity | apply ST_refl] | constructor]
        | constructor | apply ST_refl ].
    + constructor; [left; econstructor; [reflexivity | apply ST_refl] | constructor].
  - exact I.
  - constructor.
  - repeat constructor.
Qed.

End RefExamples.
