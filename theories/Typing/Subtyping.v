(** * Subtyping

    The subtyping preorder and the join (spec 2.3.2): contract-literal
    types, structural sub-traits and equivalent traits, the join among
    principal-like types (two distinct equivalent traits join to
    [principal]), the join of a set taken as a whole rather than as a
    pairwise fold, and the "meet" relation used by overload checks. With
    equivalent traits, the join is not a least upper bound in the
    order-theoretic sense. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types.

(** ** Sub-traits

    [(trait X) <: (trait Y)] when every function required by [Y] is
    present in [X] with an identical signature (spec 2.3.2): name, kind
    and types. Two distinct traits that require the same functions are
    equivalent: each is a sub-trait of the other, and they stay distinct
    types. Which functions a trait requires is read from the trait
    definitions ([trait_defs], [Syntax.Types]); a sub-trait relation
    involving a trait with no definition is false. *)

(** [sigs] has the signature [s]. *)
Definition has_sig (sigs : list fn_sig) (s : fn_sig) : bool :=
  existsb (fun s' => if fn_sig_eq_dec s s' then true else false) sigs.

Lemma has_sig_In (sigs : list fn_sig) (s : fn_sig) :
  has_sig sigs s = true <-> In s sigs.
Proof.
  unfold has_sig. rewrite existsb_exists. split.
  - intros [s' [Hin Heq]]. destruct (fn_sig_eq_dec s s'); congruence.
  - intros Hin. exists s. split; [exact Hin |].
    destruct (fn_sig_eq_dec s s); congruence.
Qed.

Definition sub_trait (defs : trait_defs) (x y : trait_id) : bool :=
  match defs x, defs y with
  | Some sx, Some sy => forallb (has_sig sx) sy
  | _, _ => false
  end.

Definition equivalent_traits (defs : trait_defs) (x y : trait_id) : bool :=
  sub_trait defs x y && sub_trait defs y x.

(** [x] is a sub-trait of [y] when every signature of [y] is one of
    [x]. *)
Lemma sub_trait_spec (defs : trait_defs) (x y : trait_id) :
  sub_trait defs x y = true <->
  exists sx sy, defs x = Some sx /\ defs y = Some sy /\
                (forall s, In s sy -> In s sx).
Proof.
  unfold sub_trait. destruct (defs x) as [sx |], (defs y) as [sy |];
    split; try discriminate; try (intros (? & ? & H & H' & _); discriminate).
  - rewrite forallb_forall. intros H. exists sx, sy.
    split; [reflexivity | split; [reflexivity |]].
    intros s Hs. apply has_sig_In, H, Hs.
  - intros (sx' & sy' & Hx & Hy & H). injection Hx as <-. injection Hy as <-.
    apply forallb_forall. intros s Hs. apply has_sig_In, H, Hs.
Qed.

Lemma sub_trait_refl (defs : trait_defs) (x : trait_id) (sx : list fn_sig) :
  defs x = Some sx -> sub_trait defs x x = true.
Proof.
  intros Hx. apply sub_trait_spec. exists sx, sx. auto.
Qed.

Lemma sub_trait_trans (defs : trait_defs) (x y z : trait_id) :
  sub_trait defs x y = true -> sub_trait defs y z = true -> sub_trait defs x z = true.
Proof.
  rewrite !sub_trait_spec.
  intros (sx & sy & Hx & Hy & Hxy) (sy' & sz & Hy' & Hz & Hyz).
  rewrite Hy in Hy'. injection Hy' as <-.
  exists sx, sz. auto.
Qed.

(** The traits of 2.3.2: [p] requires [f] and [g], [q] requires [f]
    and [h], [r] requires only [f]; [a] and [b] both require [f] and
    [g]. [p] and [q] are sub-traits of [r] and not of each other; [a]
    and [b] are equivalent. *)
#[local] Definition ex_sig (name : string) : fn_sig :=
  {| fs_name := name; fs_kind := IfPublic; fs_params := [];
     fs_result := TResponse TBool TUInt |}.

#[local] Definition ex_trait (name : string) : trait_id :=
  {| ti_contract := example_contract; ti_name := name |}.

#[local] Definition ex_trait_defs : trait_defs := fun x =>
  match ti_name x with
  | "p" | "a" | "b" => Some [ex_sig "f"; ex_sig "g"]
  | "q" => Some [ex_sig "f"; ex_sig "h"]
  | "r" => Some [ex_sig "f"]
  | _ => None
  end%string.

Example trait_examples :
  sub_trait ex_trait_defs (ex_trait "p") (ex_trait "r") = true
  /\ sub_trait ex_trait_defs (ex_trait "q") (ex_trait "r") = true
  /\ sub_trait ex_trait_defs (ex_trait "p") (ex_trait "q") = false
  /\ sub_trait ex_trait_defs (ex_trait "r") (ex_trait "p") = false
  /\ equivalent_traits ex_trait_defs (ex_trait "a") (ex_trait "b") = true
  /\ sub_trait ex_trait_defs (ex_trait "z") (ex_trait "z") = false.
Proof. repeat split. Qed.

(** ** The subtyping relation

    Subtyping is "the smallest reflexive, transitive relation" closed
    under the rules of spec 2.3.2. [subtype] states it as written: one
    constructor per rule, and two for reflexivity and transitivity. It
    is the reference definition; a structural decision procedure is
    proved equivalent to it in a later section.

    Two rules depend on facts outside the type: [(trait X) <: (trait Y)]
    on the trait definitions ([defs], [sub_trait]), and the contract
    literal type of [c] [<: (trait X)] on whether [c] conforms to [X]
    ([conforms]). Conformance is the rule of [impl-trait] applied to
    [c]'s declared signatures in [abi.types] (value layer 5.2), so it
    is a parameter here, provided by the host ([Host.Abi]).

    The size rules compare numerals, [N <= M], as the spec states them.
    Subtyping compares closed types: instantiation substitutes before it
    compares (2.6.2), and typing works on instances. So the rules have
    no case for a size variable, and a type with one is related only
    through the rules that do not look at sizes: reflexivity, [never],
    and the components of [optional], [response] and tuples.

    Two tuple types are related when they have the same field names, in
    the same order, and related field types: [fields_subtype]. On
    sorted tuples ([sorted_tuples]), which elaboration produces, "the
    same field names" in order is the same as the same set of field
    names (2.3.2). As the tuple rule needs a relation on field lists,
    [subtype] and [fields_subtype] are mutually inductive, and [Scheme]
    generates their joint induction principle. *)

Section Subtype.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  Inductive subtype : ty -> ty -> Prop :=
  | ST_refl t : subtype t t
  | ST_trans s t u : subtype s t -> subtype t u -> subtype s u
  | ST_never t : subtype TNever t
  | ST_buff (n m : N) :
      (n <= m)%N -> subtype (TBuff (SLit n)) (TBuff (SLit m))
  | ST_ascii (n m : N) :
      (n <= m)%N -> subtype (TAscii (SLit n)) (TAscii (SLit m))
  | ST_utf8 (n m : N) :
      (n <= m)%N -> subtype (TUtf8 (SLit n)) (TUtf8 (SLit m))
  | ST_list (n m : N) s t :
      (n <= m)%N -> subtype s t ->
      subtype (TList (SLit n) s) (TList (SLit m) t)
  | ST_optional s t : subtype s t -> subtype (TOptional s) (TOptional t)
  | ST_response s1 s2 t1 t2 :
      subtype s1 t1 -> subtype s2 t2 ->
      subtype (TResponse s1 s2) (TResponse t1 t2)
  | ST_tuple fs gs : fields_subtype fs gs -> subtype (TTuple fs) (TTuple gs)
  | ST_contract_trait c x :
      conforms c x = true -> subtype (TContract c) (TTrait x)
  | ST_contract_principal c : subtype (TContract c) TPrincipal
  | ST_trait_trait x y :
      sub_trait defs x y = true -> subtype (TTrait x) (TTrait y)
  | ST_trait_principal x : subtype (TTrait x) TPrincipal

  with fields_subtype : list (string * ty) -> list (string * ty) -> Prop :=
  | FS_nil : fields_subtype [] []
  | FS_cons x s t fs gs :
      subtype s t -> fields_subtype fs gs ->
      fields_subtype ((x, s) :: fs) ((x, t) :: gs).

End Subtype.

Scheme subtype_mut := Induction for subtype Sort Prop
  with fields_subtype_mut := Induction for fields_subtype Sort Prop.

(** The two lubs of 2.3.2 rest on [(response int never) <: (response int
    uint)] and [(list 0 never) <: (list 1 int)]; a contract literal is
    a [principal]. A negative example, such as [(buff 32)] not below
    [(buff 20)], needs the decision procedure: transitivity makes it
    hard to refute directly. *)
Example subtype_examples (defs : trait_defs) conforms :
  subtype defs conforms (TResponse TInt TNever) (TResponse TInt TUInt)
  /\ subtype defs conforms (TList (SLit 0) TNever) (TList (SLit 1) TInt)
  /\ subtype defs conforms (TContract example_contract) TPrincipal.
Proof.
  repeat split.
  - apply ST_response; [apply ST_refl | apply ST_never].
  - apply ST_list; [lia | apply ST_never].
  - apply ST_contract_principal.
Qed.

(** ** Deciding subtyping

    [subtypeb] decides [subtype]: it is [true] when the two types are
    equal (reflexivity), or when one rule applies at the head with its
    premises decided recursively. It has no transitivity case: the
    rules compose, so a chain of steps is always one step
    ([subtypeb_trans]). Where no rule applies, a size variable included,
    the answer is [false], as [subtypeb_spec] proves it must be.

    Transitivity through a trait needs one fact from the host: a
    contract that conforms to [X] conforms to every sub-trait [Y] of
    [X] ([conforms_sub_trait]). It holds of the conformance rule of
    value layer 5.2: [Y]'s functions are among [X]'s, with identical
    signatures. Only completeness depends on it.

    [fields_forall2b R] compares two field lists with [R], names equal
    and in order. It takes [R] as a parameter so that the tuple case of
    [subtypeb] has a name in proofs. *)

Definition fields_forall2b (R : ty -> ty -> bool) :=
  fix go (fs gs : list (string * ty)) : bool :=
    match fs, gs with
    | [], [] => true
    | (x, s) :: fs', (y, t) :: gs' => String.eqb x y && R s t && go fs' gs'
    | _, _ => false
    end.

(** Field lists compose when their types do. *)
Lemma fields_forall2b_trans (R : ty -> ty -> bool) fs :
  Forall (fun f => forall t u,
            R (snd f) t = true -> R t u = true -> R (snd f) u = true) fs ->
  forall gs hs, fields_forall2b R fs gs = true ->
                fields_forall2b R gs hs = true ->
                fields_forall2b R fs hs = true.
Proof.
  induction 1 as [| [x s] fs Hs _ IH];
    intros [| [y t] gs] [| [z u] hs]; simpl; try discriminate; auto.
  intros H1 H2.
  apply andb_prop in H1 as [H1 Hr1]. apply andb_prop in H1 as [Hxy Hst].
  apply andb_prop in H2 as [H2 Hr2]. apply andb_prop in H2 as [Hyz Htu].
  apply String.eqb_eq in Hxy as ->. apply String.eqb_eq in Hyz as ->.
  simpl in Hs. rewrite String.eqb_refl, (Hs t u Hst Htu). simpl.
  eapply IH; eassumption.
Qed.

Section SubtypeB.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  Fixpoint subtypeb (s t : ty) {struct s} : bool :=
    ty_eqb s t ||
    match s, t with
    | TNever, _ => true
    | TBuff (SLit n), TBuff (SLit m)
    | TAscii (SLit n), TAscii (SLit m)
    | TUtf8 (SLit n), TUtf8 (SLit m) => (n <=? m)%N
    | TList (SLit n) s', TList (SLit m) t' => (n <=? m)%N && subtypeb s' t'
    | TOptional s', TOptional t' => subtypeb s' t'
    | TResponse s1 s2, TResponse t1 t2 => subtypeb s1 t1 && subtypeb s2 t2
    | TTuple fs, TTuple gs => fields_forall2b subtypeb fs gs
    | TContract c, TTrait x => conforms c x
    | TContract _, TPrincipal | TTrait _, TPrincipal => true
    | TTrait x, TTrait y => sub_trait defs x y
    | _, _ => false
    end.

  Lemma subtypeb_refl (t : ty) : subtypeb t t = true.
  Proof. destruct t; cbn [subtypeb]; now rewrite ty_eqb_refl. Qed.

  Lemma subtypeb_sound (s : ty) :
    forall t, subtypeb s t = true -> subtype defs conforms s t.
  Proof.
    induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                    | fs IH | x | c | x];
      intros t H; cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      (* Equal types: reflexivity. *)
      try (apply ty_eqb_true in H as <-; apply ST_refl);
      (* Otherwise one rule, chosen by both heads; a size bound selects
         a rule only when it is a numeral. *)
      destruct t; repeat match goal with n : size |- _ => destruct n end;
      try discriminate.
    (* The rule, by the shape of the goal. [constructor] is not used:
       it would pick transitivity, which applies to every goal. *)
    all: lazymatch goal with
         | |- subtype _ _ TNever _ => apply ST_never
         | |- subtype _ _ (TBuff _) _ => apply ST_buff, N.leb_le, H
         | |- subtype _ _ (TAscii _) _ => apply ST_ascii, N.leb_le, H
         | |- subtype _ _ (TUtf8 _) _ => apply ST_utf8, N.leb_le, H
         | |- subtype _ _ (TList _ _) _ =>
             apply andb_prop in H as [Hn H];
             apply ST_list; [now apply N.leb_le | now apply IH]
         | |- subtype _ _ (TOptional _) _ => apply ST_optional; now apply IH
         | |- subtype _ _ (TResponse _ _) _ =>
             apply andb_prop in H as [H1 H2];
             apply ST_response; [now apply IH1 | now apply IH2]
         | |- subtype _ _ (TTuple _) (TTuple ?gs) =>
             (* Field by field, with equal names. *)
             apply ST_tuple; revert gs H;
             induction IH as [| [x s] fs' Hs _ IHfs];
             intros [| [y t] gs] H; try discriminate;
             [ apply FS_nil
             | cbn [fields_forall2b] in H;
               apply andb_prop in H as [H Hrest];
               apply andb_prop in H as [Hxy Hst];
               apply String.eqb_eq in Hxy as ->;
               apply FS_cons; [apply Hs, Hst | apply IHfs, Hrest] ]
         | |- subtype _ _ (TContract _) (TTrait _) => now apply ST_contract_trait
         | |- subtype _ _ (TContract _) TPrincipal => apply ST_contract_principal
         | |- subtype _ _ (TTrait _) (TTrait _) => now apply ST_trait_trait
         | |- subtype _ _ (TTrait _) TPrincipal => apply ST_trait_principal
         end.
  Qed.

  (** A contract that conforms to [X] conforms to every sub-trait [Y] of
      [X]. Transitivity needs it: the contract literal type of [c] is
      below [(trait X)], which is below [(trait Y)], so it must be below
      [(trait Y)] in one step, which is [conforms c Y].

      It is a hypothesis because [conforms] is a parameter: conformance
      is the rule of value layer 5.2 applied to [c]'s declared
      signatures in [abi.types], which the host provides ([Host.Abi]).
      Nothing here says what [conforms] computes, so nothing here can
      prove this property of it. It holds of the rule of 5.2: [Y]'s
      functions are among [X]'s, with identical signatures, so a
      contract that has [X]'s has [Y]'s. Once [Host.Abi] defines
      conformance, it becomes a lemma there, and these results apply
      without the hypothesis. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Lemma subtypeb_trans (s : ty) :
    forall t u, subtypeb s t = true -> subtypeb t u = true ->
                subtypeb s u = true.
  Proof.
    induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                    | fs IH | x | c | x];
      intros t u Hst Htu.
    (* If [s = t] or [t = u], one of the hypotheses is the goal. *)
    all: lazymatch type of Hst with
         | subtypeb ?s0 _ = true => destruct (ty_eqb s0 t) eqn:Est
         end; [apply ty_eqb_true in Est as <-; exact Htu |].
    all: destruct (ty_eqb t u) eqn:Etu;
      [apply ty_eqb_true in Etu as <-; exact Hst |].
    (* Otherwise both steps are rules; so is their composition. *)
    all: cbn [subtypeb] in Hst |- *; rewrite Est, orb_false_l in Hst;
      apply orb_true_iff; right.
    (* The rule of the first step, by the head of [t]. *)
    all: destruct t; repeat match goal with n : size |- _ => destruct n end;
      try discriminate.
    (* The rule of the second step, by the head of [u]. *)
    all: cbn [subtypeb] in Htu; rewrite Etu, orb_false_l in Htu;
      destruct u; repeat match goal with n : size |- _ => destruct n end;
      try discriminate; try reflexivity.
    (* Compose: bounds by [lia], components by induction, tuples field
       by field, traits by [sub_trait_trans] and [conforms_sub_trait]. *)
    all: repeat match goal with H : _ && _ = true |- _ =>
                  apply andb_prop in H as [? ?] end;
      try (apply andb_true_intro; split);
      try (rewrite N.leb_le in *; lia);
      first [ eapply IH; eassumption
            | eapply IH1; eassumption
            | eapply IH2; eassumption
            | eapply fields_forall2b_trans; eassumption
            | eapply sub_trait_trans; eassumption
            | eapply conforms_sub_trait; eassumption ].
  Qed.

  Lemma subtypeb_complete (s t : ty) :
    subtype defs conforms s t -> subtypeb s t = true.
  Proof.
    (* By the joint induction principle; a list of fields decides to
       [fields_forall2b]. *)
    revert s t.
    apply (subtype_mut defs conforms
             (fun s t _ => subtypeb s t = true)
             (fun fs gs _ => fields_forall2b subtypeb fs gs = true));
      intros.
    (* Reflexivity and transitivity. *)
    1: apply subtypeb_refl.
    1: eapply subtypeb_trans; eassumption.
    (* One rule: its premises decide to [true]. *)
    all: cbn [subtypeb fields_forall2b]; rewrite ?String.eqb_refl;
      repeat match goal with H : _ = true |- _ => rewrite H; clear H end;
      rewrite ?orb_true_r; try reflexivity.
    (* The size bounds. *)
    all: apply orb_true_iff; right; rewrite ?andb_true_r; now apply N.leb_le.
  Qed.

  Lemma subtypeb_spec (s t : ty) :
    subtypeb s t = true <-> subtype defs conforms s t.
  Proof. split; [apply subtypeb_sound | apply subtypeb_complete]. Qed.

End SubtypeB.

(** With no conformance, which [conforms_sub_trait] admits: [(buff 32)]
    is not below [(buff 20)]; [(list N int)] is below itself, but
    [(list N never)] is not below [(list N int)], since no size rule
    applies to a size variable. *)
Example subtypeb_examples (defs : trait_defs) :
  let none_conform := fun (_ : contract_id) (_ : trait_id) => false in
  ~ subtype defs none_conform (TBuff (SLit 32)) (TBuff (SLit 20))
  /\ subtype defs none_conform (TList (SVar "N") TInt) (TList (SVar "N") TInt)
  /\ ~ subtype defs none_conform
         (TList (SVar "N") TNever) (TList (SVar "N") TInt).
Proof.
  intros none_conform.
  assert (Hc : forall c x y, none_conform c x = true ->
                 sub_trait defs x y = true -> none_conform c y = true)
    by discriminate.
  repeat split.
  - intros H. apply (subtypeb_complete _ _ Hc) in H. discriminate.
  - apply ST_refl.
  - intros H. apply (subtypeb_complete _ _ Hc) in H. discriminate.
Qed.

(** ** The join

    The join of a set of types, [lub(T1, ..., Tn)] (spec 2.3.2), taken
    over the whole set rather than as a pairwise fold; [lub(S, T)] is
    the set of two. The set is never empty: [(list)] has its own type
    (2.5.6). [is_join ts t] states the rules as a relation, the
    reference definition:
    - [never] is absorbed ([lub(never, T) = T]): the join is that of the
      members other than [never] ([drop_never]), or [never] when every
      member is [never];
    - members of the same shape join pointwise: the larger bound
      ([max_bound]), the join of the components, the same field names
      in the same order for tuples ([fields_join]);
    - among principal-like types ([principal], contract literals,
      traits), the join is the member that every member is a subtype
      of, when there is exactly one ([upper_member]); otherwise, with
      none or with two distinct equivalent traits, it is [principal];
    - with members of different shapes, no rule applies: the join is
      undefined, a type error where one is required.
    As for subtyping, the size rules take numerals: the join compares
    closed types, the argument types of an instance (2.6.2).

    [join_shape] states the rules on a non-empty set with no [never],
    and [fields_join] the join of a set of field lists, position by
    position; the three relations are mutually inductive.

    The join is not a least upper bound: two distinct equivalent traits
    are each an upper bound of the set of both, and the join is
    [principal]. It is an upper bound ([join_upper_bound]). *)

Definition is_never (t : ty) : bool :=
  match t with TNever => true | _ => false end.

Definition drop_never (ts : list ty) : list ty :=
  filter (fun t => negb (is_never t)) ts.

Definition max_bound (ns : list N) : N := fold_right N.max 0%N ns.

(** The largest of a list is [0], for an empty list, or one of its
    members. *)
Lemma max_bound_cases (l : list N) : max_bound l = 0%N \/ In (max_bound l) l.
Proof.
  induction l as [| a l IH]; [now left |].
  change (max_bound (a :: l)) with (N.max a (max_bound l)).
  destruct (N.max_spec a (max_bound l)) as [[_ ->] | [_ ->]].
  - destruct IH as [-> | IH]; [now left | right; now right].
  - right. now left.
Qed.

Definition principal_like (t : ty) : bool :=
  match t with
  | TPrincipal | TContract _ | TTrait _ => true
  | _ => false
  end.

Section Join.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** [m] is a member of [ts] that every member is a subtype of. *)
  Definition upper_member (ts : list ty) (m : ty) : Prop :=
    In m ts /\ Forall (fun x => subtype defs conforms x m) ts.

  (** *** How to read the three relations

      [is_join ts t] reads "[t] is the join of the set [ts]". Each
      constructor is an inference rule: if its premises (before the last
      arrow) hold, its conclusion (after it) holds. A join exists only
      when a derivation can be built from these rules; when no rule
      fits, there is none, and the join is undefined.

      - [is_join ts t] is the entry point, and handles [never];
      - [join_shape ts t] is the same on a non-empty set with no
        [never], with one rule per shape;
      - [fields_join fss gs] reads "[gs] is the join of the field lists
        [fss], position by position".
      They are mutually inductive because the premises of each call the
      others: the rule for lists needs the join of the element types.

      In [join_shape], read the conclusion first: its first argument is
      the set the rule accepts. A set written [map f ps] is one whose
      every member has the shape [f p], for some list [ps] of the
      members' parts. That is how a rule says "every member is a list"
      without a separate premise. *)

  Inductive is_join : list ty -> ty -> Prop :=
  (* A non-empty set of [never] joins to [never]. *)
  | J_never ts :
      ts <> [] -> Forall (fun t => t = TNever) ts -> is_join ts TNever
  (* Otherwise drop the [never] members, and the join is that of the
     rest: [lub(never, T) = T]. *)
  | J_shape ts t : join_shape (drop_never ts) t -> is_join ts t

  with join_shape : list ty -> ty -> Prop :=
  (* A set of [int] joins to [int]; the same for [uint] and [bool]. *)
  | JS_int ts : ts <> [] -> Forall (fun t => t = TInt) ts -> join_shape ts TInt
  | JS_uint ts :
      ts <> [] -> Forall (fun t => t = TUInt) ts -> join_shape ts TUInt
  | JS_bool ts :
      ts <> [] -> Forall (fun t => t = TBool) ts -> join_shape ts TBool
  (* A set of buffers with numeral bounds [ns] joins to the buffer with
     the largest bound; the same for the two string types. *)
  | JS_buff ns :
      ns <> [] ->
      join_shape (map (fun n => TBuff (SLit n)) ns) (TBuff (SLit (max_bound ns)))
  | JS_ascii ns :
      ns <> [] ->
      join_shape (map (fun n => TAscii (SLit n)) ns)
        (TAscii (SLit (max_bound ns)))
  | JS_utf8 ns :
      ns <> [] ->
      join_shape (map (fun n => TUtf8 (SLit n)) ns) (TUtf8 (SLit (max_bound ns)))
  (* Each member is a list, given by a pair [p]: its bound [fst p] and
     its element type [snd p]. If the element types join to [e], the set
     joins to the list with the largest bound and element type [e]. *)
  | JS_list (ps : list (N * ty)) e :
      ps <> [] -> is_join (map snd ps) e ->
      join_shape (map (fun p => TList (SLit (fst p)) (snd p)) ps)
        (TList (SLit (max_bound (map fst ps))) e)
  (* Optionals join to the optional of the join of their contents. *)
  | JS_optional ts e :
      ts <> [] -> is_join ts e -> join_shape (map TOptional ts) (TOptional e)
  (* Responses, each a pair [p] of its [ok] and [err] types, join to the
     response of the two joins. *)
  | JS_response (ps : list (ty * ty)) a b :
      ps <> [] -> is_join (map fst ps) a -> is_join (map snd ps) b ->
      join_shape (map (fun p => TResponse (fst p) (snd p)) ps) (TResponse a b)
  (* Tuples, each given by its field list, join field by field. *)
  | JS_tuple fss gs :
      fss <> [] -> fields_join fss gs -> join_shape (map TTuple fss) (TTuple gs)
  (* Principal-like members: if [m] is a member every member is a
     subtype of, and the only one, the join is [m]. *)
  | JS_member ts m :
      Forall (fun t => principal_like t = true) ts -> upper_member ts m ->
      (forall m', upper_member ts m' -> m' = m) -> join_shape ts m
  (* Otherwise, with no such member or with two (distinct equivalent
     traits), the join is [principal]. *)
  | JS_principal ts :
      ts <> [] -> Forall (fun t => principal_like t = true) ts ->
      ~ (exists m, upper_member ts m /\ forall m', upper_member ts m' -> m' = m) ->
      join_shape ts TPrincipal

  with fields_join : list (list (string * ty)) -> list (string * ty) -> Prop :=
  (* Every field list is empty: the joined list is empty. *)
  | FJ_nil fss : Forall (fun fs => fs = []) fss -> fields_join fss []
  (* Every field list starts with the same name [x], each given by a
     pair [p]: its first field type [fst p] and its remaining fields
     [snd p]. The first field types join to [u], and the remaining
     fields join position by position to [gs]. *)
  | FJ_cons x (ps : list (ty * list (string * ty))) u gs :
      is_join (map fst ps) u -> fields_join (map snd ps) gs ->
      fields_join (map (fun p => (x, fst p) :: snd p) ps) ((x, u) :: gs).

End Join.

Scheme is_join_mut := Induction for is_join Sort Prop
  with join_shape_mut := Induction for join_shape Sort Prop
  with fields_join_mut := Induction for fields_join Sort Prop.

(** A property of every member other than [never] holds of every member
    when it holds of [never]: [never] can be put back. *)
Lemma Forall_undrop_never (P : ty -> Prop) (ts : list ty) :
  P TNever -> Forall P (drop_never ts) -> Forall P ts.
Proof.
  intros Hn H. induction ts as [| t ts IH]; [constructor |].
  unfold drop_never in *; simpl in H.
  destruct (is_never t) eqn:Ht; simpl in H.
  - (* [t] is [never], dropped. *)
    destruct t; try discriminate. constructor; auto.
  - (* [t] is kept: its property is the head of [H]. *)
    inversion H; subst. constructor; auto.
Qed.

Lemma max_bound_ge (n : N) (ns : list N) : In n ns -> (n <= max_bound ns)%N.
Proof.
  induction ns as [| m ns IH]; simpl; [contradiction |].
  intros [-> | H]; [lia | specialize (IH H); lia].
Qed.

Lemma principal_like_principal defs conforms (t : ty) :
  principal_like t = true -> subtype defs conforms t TPrincipal.
Proof.
  destruct t; try discriminate; intros _.
  - apply ST_refl.
  - apply ST_trait_principal.
  - apply ST_contract_principal.
Qed.

(** Every member is a subtype of the join. *)
Theorem join_upper_bound defs conforms (ts : list ty) (t : ty) :
  is_join defs conforms ts t -> Forall (fun m => subtype defs conforms m t) ts.
Proof.
  revert ts t.
  apply (is_join_mut defs conforms
           (fun ts t _ => Forall (fun m => subtype defs conforms m t) ts)
           (fun ts t _ => Forall (fun m => subtype defs conforms m t) ts)
           (fun fss gs _ =>
              Forall (fun fs => fields_subtype defs conforms fs gs) fss));
    intros.
  (* All [never]: [never] is below itself. *)
  - eapply Forall_impl; [| eassumption]. intros m ->. apply ST_never.
  (* [never] is below every type; the others by their join. *)
  - apply Forall_undrop_never; [apply ST_never | assumption].
  (* [int], [uint], [bool]: every member is the join. *)
  - eapply Forall_impl; [| eassumption]. intros m ->. apply ST_refl.
  - eapply Forall_impl; [| eassumption]. intros m ->. apply ST_refl.
  - eapply Forall_impl; [| eassumption]. intros m ->. apply ST_refl.
  (* Buffers and strings: every bound is at most the largest. *)
  - apply Forall_map, Forall_forall. intros m Hm.
    apply ST_buff. now apply max_bound_ge.
  - apply Forall_map, Forall_forall. intros m Hm.
    apply ST_ascii. now apply max_bound_ge.
  - apply Forall_map, Forall_forall. intros m Hm.
    apply ST_utf8. now apply max_bound_ge.
  (* Lists: the bound, and the element type by its join. *)
  - apply Forall_map, Forall_forall. intros p Hp.
    rewrite Forall_map, Forall_forall in H.
    apply ST_list; [apply max_bound_ge, in_map, Hp | apply H, Hp].
  (* Options and responses: the components by their joins. *)
  - apply Forall_map. eapply Forall_impl; [| eassumption].
    intros m Hm. now apply ST_optional.
  - apply Forall_map, Forall_forall. intros p Hp.
    rewrite Forall_map, Forall_forall in H, H0.
    apply ST_response; [apply H, Hp | apply H0, Hp].
  (* Tuples: field by field. *)
  - apply Forall_map. eapply Forall_impl; [| eassumption].
    intros fs Hfs. now apply ST_tuple.
  (* Principal-like: the unique upper member, or [principal]. *)
  - destruct u as [_ Hall]. exact Hall.
  - eapply Forall_impl; [| eassumption].
    intros m Hm. now apply principal_like_principal.
  (* Field lists: empty, or a first field joined and the rest. *)
  - eapply Forall_impl; [| eassumption]. intros fs ->. apply FS_nil.
  - apply Forall_map, Forall_forall. intros p Hp.
    rewrite Forall_map, Forall_forall in H, H0.
    apply FS_cons; [apply H, Hp | apply H0, Hp].
Qed.

(** The joins of 2.3.2, with no conformance:
    [lub((response int never), (response never uint))] is
    [(response int uint)]; [lub((list 0 never), (list 1 int))] is
    [(list 1 int)]; with [p], [q], [r] the traits of the sub-trait
    examples, [(list x y z)] joins to [(trait r)]; two distinct
    equivalent traits [a] and [b] join to [principal].

    The second is this derivation, read from the bottom up: each line is
    the conclusion of the rule named on its right, from the premises
    above it.
<<
           JS_int: [int] is all int
           ---------------------------- J_shape (drop_never [never; int] = [int])
           is_join [never; int] int
    ------------------------------------------------ JS_list, ps = [(0, never); (1, int)]
    join_shape [list 0 never; list 1 int] (list 1 int)    max_bound [0; 1] = 1
    ------------------------------------------------ J_shape (no member is never)
    is_join [list 0 never; list 1 int] (list 1 int)
>>
    A set such as [{int, uint}] has no derivation: [JS_int] needs every
    member to be [int], [JS_uint] every member to be [uint], and no
    other rule's conclusion has a set of that shape. Its join is
    undefined. *)
Section JoinExamples.
  Let none_conform := fun (_ : contract_id) (_ : trait_id) => false.
  Let Hc : forall c x y, none_conform c x = true ->
             sub_trait ex_trait_defs x y = true -> none_conform c y = true.
  Proof. discriminate. Qed.
  Let tr (name : string) : ty := TTrait (ex_trait name).

  (** [t] is not a subtype of [u], by the decision procedure. *)
  Let not_sub (t u : ty) :
    subtypeb ex_trait_defs none_conform t u = false ->
    ~ subtype ex_trait_defs none_conform t u.
  Proof.
    intros Hb H. apply (subtypeb_complete _ _ Hc) in H. congruence.
  Qed.

  Example join_examples :
    is_join ex_trait_defs none_conform
      [TResponse TInt TNever; TResponse TNever TUInt] (TResponse TInt TUInt)
    /\ is_join ex_trait_defs none_conform
         [TList (SLit 0) TNever; TList (SLit 1) TInt] (TList (SLit 1) TInt)
    /\ is_join ex_trait_defs none_conform [tr "p"; tr "q"; tr "r"] (tr "r")
    /\ is_join ex_trait_defs none_conform [tr "a"; tr "b"] TPrincipal.
  Proof.
    repeat split.
    - apply J_shape.
      apply (JS_response _ _ [(TInt, TNever); (TNever, TUInt)]);
        [discriminate | |];
        apply J_shape; cbn; [apply JS_int | apply JS_uint];
        solve [discriminate | repeat constructor].
    - apply J_shape.
      apply (JS_list _ _ [(0%N, TNever); (1%N, TInt)]); [discriminate |].
      apply J_shape; cbn. apply JS_int; [discriminate | repeat constructor].
    - apply J_shape. cbn. apply JS_member.
      + repeat constructor.
      + split; [simpl; auto |].
        apply Forall_cons; [apply ST_trait_trait; reflexivity |].
        apply Forall_cons; [apply ST_trait_trait; reflexivity |].
        apply Forall_cons; [apply ST_refl | apply Forall_nil].
      + (* [p] and [q] are not upper members: neither is below the
           other. *)
        intros m' [Hin Hall]. simpl in Hin.
        destruct Hin as [<- | [<- | [<- | []]]]; [| | reflexivity].
        * inversion Hall as [| ? ? _ Hall']. inversion Hall' as [| ? ? Hqp _].
          exfalso. revert Hqp. apply not_sub. vm_compute. reflexivity.
        * inversion Hall as [| ? ? Hpq _].
          exfalso. revert Hpq. apply not_sub. vm_compute. reflexivity.
    - apply J_shape. cbn. apply JS_principal; [discriminate | repeat constructor |].
      (* [a] and [b] are both upper members, and distinct. *)
      intros [m [_ Huniq]].
      assert (Ha : upper_member ex_trait_defs none_conform
                     [tr "a"; tr "b"] (tr "a")).
      { split; [simpl; auto |].
        apply Forall_cons; [apply ST_refl |].
        apply Forall_cons; [apply ST_trait_trait; reflexivity | apply Forall_nil]. }
      assert (Hb : upper_member ex_trait_defs none_conform
                     [tr "a"; tr "b"] (tr "b")).
      { split; [simpl; auto |].
        apply Forall_cons; [apply ST_trait_trait; reflexivity |].
        apply Forall_cons; [apply ST_refl | apply Forall_nil]. }
      apply Huniq in Ha, Hb. rewrite <- Hb in Ha.
      unfold tr, ex_trait in Ha. congruence.
  Qed.
End JoinExamples.

(** ** Computing the join

    [join ts] computes the join of [ts], [None] when it is undefined.
    It follows the rules of [is_join]: drop [never]; if nothing is left,
    [never]; otherwise the shape of the first member selects the rule,
    every member must have that shape, and the components are joined
    recursively.

    The recursion is on the components of all the members at once (the
    element types of every list in the set, for instance), which are not
    subterms of one type, so it is not structural. [join_depth d]
    recurses on a number [d] instead, one level of the types per call,
    and [join] calls it with one more than the height of the tallest
    member ([max_height]): enough for the recursion to reach the
    leaves, as the equivalence with [is_join] shows ([join_spec]). The
    depth is internal: [join] takes the set alone.

    The principal-like case lists the candidates, the members every
    member is a subtype of ([subtypeb]): the join is the candidate if
    there is exactly one, up to repetition, and [principal] otherwise. *)

(** The largest [h] of the field types of [fs]. *)
Definition fields_max (h : ty -> nat) :=
  fix go (fs : list (string * ty)) : nat :=
    match fs with
    | [] => 0
    | (_, u) :: rest => Nat.max (h u) (go rest)
    end.

(** The height of a type: [0] for a type with no component. *)
Fixpoint ty_height (t : ty) : nat :=
  match t with
  | TList _ u | TOptional u => S (ty_height u)
  | TResponse a b => S (Nat.max (ty_height a) (ty_height b))
  | TTuple fs => S (fields_max ty_height fs)
  | _ => 0
  end.

Definition max_height (ts : list ty) : nat :=
  fold_right (fun t h => Nat.max (ty_height t) h) 0 ts.

(** [f] succeeds on every element: the list of its results. *)
Fixpoint all_some {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | a :: l' =>
      match f a, all_some f l' with
      | Some b, Some bs => Some (b :: bs)
      | _, _ => None
      end
  end.

(** The parts of a type of each shape, [None] for another shape. *)
Definition as_buff (t : ty) : option N :=
  match t with TBuff (SLit n) => Some n | _ => None end.
Definition as_ascii (t : ty) : option N :=
  match t with TAscii (SLit n) => Some n | _ => None end.
Definition as_utf8 (t : ty) : option N :=
  match t with TUtf8 (SLit n) => Some n | _ => None end.
Definition as_list (t : ty) : option (N * ty) :=
  match t with TList (SLit n) u => Some (n, u) | _ => None end.
Definition as_optional (t : ty) : option ty :=
  match t with TOptional u => Some u | _ => None end.
Definition as_response (t : ty) : option (ty * ty) :=
  match t with TResponse a b => Some (a, b) | _ => None end.
Definition as_tuple (t : ty) : option (list (string * ty)) :=
  match t with TTuple fs => Some fs | _ => None end.

(** The first field of a field list, if it is named [x]: its type and
    the remaining fields. *)
Definition as_field (x : string) (fs : list (string * ty))
    : option (ty * list (string * ty)) :=
  match fs with
  | (y, u) :: rest => if String.eqb x y then Some (u, rest) else None
  | [] => None
  end.

Definition is_nil {A} (l : list A) : bool :=
  match l with [] => true | _ => false end.

(** The join of field lists, position by position, with names [xs]:
    every list must start with the next name, and [rec] joins the field
    types at each position. *)
Fixpoint fields_join_step (rec : list ty -> option ty) (xs : list string)
    (fss : list (list (string * ty))) : option (list (string * ty)) :=
    match xs with
    | [] => if forallb is_nil fss then Some [] else None
    | x :: xs' =>
        match all_some (as_field x) fss with
        | Some ps =>
            match rec (map fst ps), fields_join_step rec xs' (map snd ps) with
            | Some u, Some gs => Some ((x, u) :: gs)
            | _, _ => None
            end
        | None => None
        end
    end.

Section JoinFn.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** The candidates: the members every member is a subtype of. *)
  Definition candidates (rs : list ty) : list ty :=
    filter (fun m => forallb (fun x => subtypeb defs conforms x m) rs) rs.

  (** The join of principal-like types: the candidate if there is
      exactly one, up to repetition, and [principal] otherwise. *)
  Definition principal_join (rs : list ty) : option ty :=
    if forallb principal_like rs then
      match candidates rs with
      | c :: cs => if forallb (ty_eqb c) cs then Some c else Some TPrincipal
      | [] => Some TPrincipal
      end
    else None.

  (** One step of the join, on a set with no [never]: the first
      member's shape selects the rule, and [rec] joins the components. *)
  Definition join_step (rec : list ty -> option ty) (rs : list ty)
      : option ty :=
    match rs with
    | [] => None
    | r :: _ =>
        match r with
        | TInt => if forallb (ty_eqb TInt) rs then Some TInt else None
        | TUInt => if forallb (ty_eqb TUInt) rs then Some TUInt else None
        | TBool => if forallb (ty_eqb TBool) rs then Some TBool else None
        | TBuff _ =>
            option_map (fun ns => TBuff (SLit (max_bound ns)))
              (all_some as_buff rs)
        | TAscii _ =>
            option_map (fun ns => TAscii (SLit (max_bound ns)))
              (all_some as_ascii rs)
        | TUtf8 _ =>
            option_map (fun ns => TUtf8 (SLit (max_bound ns)))
              (all_some as_utf8 rs)
        | TList _ _ =>
            match all_some as_list rs with
            | Some ps =>
                option_map (TList (SLit (max_bound (map fst ps))))
                  (rec (map snd ps))
            | None => None
            end
        | TOptional _ =>
            match all_some as_optional rs with
            | Some us => option_map TOptional (rec us)
            | None => None
            end
        | TResponse _ _ =>
            match all_some as_response rs with
            | Some ps =>
                match rec (map fst ps), rec (map snd ps) with
                | Some a, Some b => Some (TResponse a b)
                | _, _ => None
                end
            | None => None
            end
        | TTuple fs0 =>
            (* Field by field, with the first member's names. *)
            match all_some as_tuple rs with
            | Some fss => option_map TTuple (fields_join_step rec (map fst fs0) fss)
            | None => None
            end
        | TPrincipal | TContract _ | TTrait _ => principal_join rs
        | _ => None
        end
    end.

  (** Drop [never], then one step, with the depth one lower for the
      components. *)
  Fixpoint join_depth (d : nat) (ts : list ty) : option ty :=
    match d with
    | O => None
    | S d' =>
        match ts with
        | [] => None
        | _ :: _ =>
            match drop_never ts with
            | [] => Some TNever
            | rs => join_step (join_depth d') rs
            end
        end
    end.

  Definition join (ts : list ty) : option ty :=
    join_depth (S (max_height ts)) ts.

End JoinFn.

(** The joins of 2.3.2, computed: the four of [join_examples]; adding
    [r], which requires a subset of the functions of [a] and [b], makes
    the join of [a] and [b] more specific, in any order; the empty set
    and [{int, uint}] have no join. *)
Section JoinFnExamples.
Local Open Scope string_scope.

Example join_fn_examples :
  let j := join ex_trait_defs (fun _ _ => false) in
  let tr (name : string) := TTrait (ex_trait name) in
  j [TResponse TInt TNever; TResponse TNever TUInt] = Some (TResponse TInt TUInt)
  /\ j [TList (SLit 0) TNever; TList (SLit 1) TInt] = Some (TList (SLit 1) TInt)
  /\ j [tr "p"; tr "q"; tr "r"] = Some (tr "r")
  /\ j [tr "p"; tr "r"; tr "q"] = Some (tr "r")
  /\ j [tr "a"; tr "b"] = Some TPrincipal
  /\ j [tr "a"; tr "b"; tr "r"] = Some (tr "r")
  /\ j [tr "a"; tr "r"; tr "b"] = Some (tr "r")
  /\ j [] = None
  /\ j [TInt; TUInt] = None.
Proof. vm_compute. repeat split. Qed.

End JoinFnExamples.

(** ** The join function computes the join

    [join_spec]: [join ts = Some t] exactly when [is_join ts t], so
    [join] is [None] exactly when the join is undefined ([join_none]).
    Soundness, [join_depth_sound], holds at every depth. Completeness,
    [join_depth_complete], holds at every depth above the height of the
    members, which [join] provides: each step goes down one level of
    the types, so that is where the recursion reaches the leaves.

    The principal-like case decides subtyping with [subtypeb], so the
    proof uses its equivalence with [subtype], under the same
    assumption on conformance ([conforms_sub_trait]). *)

(** *** Lists, shapes and heights *)

(** A list built by [all_some f] is the image of its results, when [f]
    inverts [g]; and [all_some f] inverts the image. *)
Lemma all_some_inv {A B} (f : A -> option B) (g : B -> A) :
  (forall a b, f a = Some b -> a = g b) ->
  forall l bs, all_some f l = Some bs -> l = map g bs.
Proof.
  intros Hf. induction l as [| a l IH]; intros bs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (f a) as [b |] eqn:Ea; [| discriminate].
    destruct (all_some f l) as [bs' |] eqn:El; [| discriminate].
    injection H as <-. simpl. rewrite (Hf _ _ Ea), (IH _ eq_refl). reflexivity.
Qed.

Lemma all_some_map {A B} (f : A -> option B) (g : B -> A) :
  (forall b, f (g b) = Some b) -> forall bs, all_some f (map g bs) = Some bs.
Proof.
  intros Hf. induction bs as [| b bs IH]; simpl; [reflexivity |].
  rewrite Hf, IH. reflexivity.
Qed.

(** Each [as_] function inverts its constructor. *)
Local Ltac as_inv := intros t p; destruct t; try discriminate;
  repeat match goal with s : size |- _ => destruct s end; try discriminate;
  simpl; intros H; injection H as <-; reflexivity.

Lemma as_buff_inv : forall t n, as_buff t = Some n -> t = TBuff (SLit n).
Proof. as_inv. Qed.
Lemma as_ascii_inv : forall t n, as_ascii t = Some n -> t = TAscii (SLit n).
Proof. as_inv. Qed.
Lemma as_utf8_inv : forall t n, as_utf8 t = Some n -> t = TUtf8 (SLit n).
Proof. as_inv. Qed.
Lemma as_list_inv :
  forall t p, as_list t = Some p -> t = TList (SLit (fst p)) (snd p).
Proof. as_inv. Qed.
Lemma as_optional_inv : forall t u, as_optional t = Some u -> t = TOptional u.
Proof. as_inv. Qed.
Lemma as_response_inv :
  forall t p, as_response t = Some p -> t = TResponse (fst p) (snd p).
Proof. as_inv. Qed.
Lemma as_tuple_inv : forall t fs, as_tuple t = Some fs -> t = TTuple fs.
Proof. as_inv. Qed.

Lemma as_field_inv (x : string) :
  forall fs p, as_field x fs = Some p -> fs = (x, fst p) :: snd p.
Proof.
  intros [| [y u] rest] p; simpl; [discriminate |].
  destruct (String.eqb x y) eqn:E; [| discriminate].
  apply String.eqb_eq in E as ->. intros H. injection H as <-. reflexivity.
Qed.

Lemma as_field_cons (x : string) (p : ty * list (string * ty)) :
  as_field x ((x, fst p) :: snd p) = Some p.
Proof. destruct p. simpl. now rewrite String.eqb_refl. Qed.

Lemma forallb_ty_eqb (a : ty) (l : list ty) :
  forallb (ty_eqb a) l = true <-> Forall (fun t => t = a) l.
Proof.
  rewrite forallb_forall, Forall_forall.
  split; intros H x Hx; specialize (H x Hx).
  - symmetry. now apply ty_eqb_true.
  - subst. apply ty_eqb_refl.
Qed.

Lemma forallb_principal_like (l : list ty) :
  forallb principal_like l = true <-> Forall (fun t => principal_like t = true) l.
Proof. now rewrite forallb_forall, Forall_forall. Qed.

Lemma forallb_is_nil (fss : list (list (string * ty))) :
  forallb is_nil fss = true <-> Forall (fun fs => fs = []) fss.
Proof.
  rewrite forallb_forall, Forall_forall.
  split; intros H fs Hfs; specialize (H fs Hfs); destruct fs; easy.
Qed.

Lemma drop_never_nil (ts : list ty) :
  drop_never ts = [] <-> Forall (fun t => t = TNever) ts.
Proof.
  unfold drop_never. induction ts as [| t ts IH]; simpl.
  - split; [constructor | reflexivity].
  - destruct (is_never t) eqn:Et; simpl.
    + destruct t; try discriminate. rewrite IH.
      split; [constructor; auto | intros H; now inversion H].
    + split; [discriminate |].
      intros H. inversion H; subst. discriminate.
Qed.

(** A property of every member holds of the members other than
    [never]: dropping keeps a subset. *)
Lemma Forall_drop_never (P : ty -> Prop) (ts : list ty) :
  Forall P ts -> Forall P (drop_never ts).
Proof.
  rewrite !Forall_forall. intros H x Hx.
  unfold drop_never in Hx. apply filter_In in Hx. now apply H.
Qed.

Lemma max_height_le (ts : list ty) (k : nat) :
  max_height ts <= k <-> Forall (fun t => ty_height t <= k) ts.
Proof.
  induction ts as [| t ts IH]; simpl.
  - split; [constructor | lia].
  - rewrite Nat.max_lub_iff, IH.
    split; [intros [H1 H2]; now constructor | intros H; now inversion H].
Qed.

Lemma fields_max_le (h : ty -> nat) (fs : list (string * ty)) (k : nat) :
  fields_max h fs <= k <-> Forall (fun f => h (snd f) <= k) fs.
Proof.
  induction fs as [| [x u] fs IH].
  - simpl. split; [constructor | lia].
  - change (fields_max h ((x, u) :: fs)) with (Nat.max (h u) (fields_max h fs)).
    rewrite Nat.max_lub_iff, IH.
    split; [intros [H1 H2]; now constructor | intros H; now inversion H].
Qed.

(** Going down one level. In the completeness proof, [l] lists the
    members of a set, and [g a] is the height of a component of member
    [a] (its element type, for a list): the member's height is
    [S (g a)]. If every member has height at most [k], and there is at
    least one member, then [k] is not [0]: it is [S k'] for some [k'],
    and every component has height at most [k']. The recursive call on
    the components gets [k = S k'] as its budget, and the induction
    hypothesis needs exactly this bound [k'] on their heights. *)
Lemma bound_succ {A} (g : A -> nat) (l : list A) (k : nat) :
  l <> [] -> Forall (fun a => S (g a) <= k) l ->
  exists k', k = S k' /\ Forall (fun a => g a <= k') l.
Proof.
  intros Hne H. destruct k as [| k'].
  - destruct l as [| a l]; [contradiction |]. inversion H. lia.
  - exists k'. split; [reflexivity |].
    eapply Forall_impl; [| exact H]. simpl. lia.
Qed.

Section JoinSpec.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** The same hypothesis as for deciding subtyping
      ([subtypeb_complete]): a contract that conforms to [X] conforms
      to every sub-trait of [X]. The principal-like case of [join]
      decides subtyping with [subtypeb], and the proofs here need
      [subtypeb_spec] to relate it to [subtype]; that is the only reason
      they need this hypothesis. It is a hypothesis because [conforms]
      is a parameter, provided by the host ([Host.Abi]), where it will
      become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** *** One step, by shape *)

  Lemma join_shape_nonempty (rs : list ty) (t : ty) :
    join_shape defs conforms rs t -> rs <> [].
  Proof.
    destruct 1; intros E; try (apply map_eq_nil in E); subst; try contradiction.
    (* [JS_member]: the upper member is in the set. *)
    match goal with Hu : upper_member _ _ [] _ |- _ => destruct Hu as [[] _] end.
  Qed.

  (** What one step computes on a set of each shape. *)
  Lemma join_step_buff rec (ns : list N) :
    ns <> [] ->
    join_step defs conforms rec (map (fun n => TBuff (SLit n)) ns)
    = Some (TBuff (SLit (max_bound ns))).
  Proof.
    destruct ns as [| n ns]; [contradiction |]. intros _.
    assert (E : all_some as_buff (TBuff (SLit n) :: map (fun n => TBuff (SLit n)) ns)
                = Some (n :: ns))
      by exact (all_some_map _ (fun n => TBuff (SLit n)) (fun _ => eq_refl)
                  (n :: ns)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_ascii rec (ns : list N) :
    ns <> [] ->
    join_step defs conforms rec (map (fun n => TAscii (SLit n)) ns)
    = Some (TAscii (SLit (max_bound ns))).
  Proof.
    destruct ns as [| n ns]; [contradiction |]. intros _.
    assert (E : all_some as_ascii
                  (TAscii (SLit n) :: map (fun n => TAscii (SLit n)) ns)
                = Some (n :: ns))
      by exact (all_some_map _ (fun n => TAscii (SLit n)) (fun _ => eq_refl)
                  (n :: ns)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_utf8 rec (ns : list N) :
    ns <> [] ->
    join_step defs conforms rec (map (fun n => TUtf8 (SLit n)) ns)
    = Some (TUtf8 (SLit (max_bound ns))).
  Proof.
    destruct ns as [| n ns]; [contradiction |]. intros _.
    assert (E : all_some as_utf8 (TUtf8 (SLit n) :: map (fun n => TUtf8 (SLit n)) ns)
                = Some (n :: ns))
      by exact (all_some_map _ (fun n => TUtf8 (SLit n)) (fun _ => eq_refl)
                  (n :: ns)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_list rec (ps : list (N * ty)) :
    ps <> [] ->
    join_step defs conforms rec (map (fun p => TList (SLit (fst p)) (snd p)) ps)
    = option_map (TList (SLit (max_bound (map fst ps)))) (rec (map snd ps)).
  Proof.
    destruct ps as [| p ps]; [contradiction |]. intros _.
    assert (E : all_some as_list
                  (TList (SLit (fst p)) (snd p)
                   :: map (fun p => TList (SLit (fst p)) (snd p)) ps)
                = Some (p :: ps))
      by exact (all_some_map as_list (fun p => TList (SLit (fst p)) (snd p))
                  (fun '(_, _) => eq_refl) (p :: ps)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_optional rec (us : list ty) :
    us <> [] ->
    join_step defs conforms rec (map TOptional us)
    = option_map TOptional (rec us).
  Proof.
    destruct us as [| u us]; [contradiction |]. intros _.
    assert (E : all_some as_optional (TOptional u :: map TOptional us)
                = Some (u :: us))
      by exact (all_some_map _ TOptional (fun _ => eq_refl) (u :: us)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_response rec (ps : list (ty * ty)) :
    ps <> [] ->
    join_step defs conforms rec (map (fun p => TResponse (fst p) (snd p)) ps)
    = match rec (map fst ps), rec (map snd ps) with
      | Some a, Some b => Some (TResponse a b)
      | _, _ => None
      end.
  Proof.
    destruct ps as [| p ps]; [contradiction |]. intros _.
    assert (E : all_some as_response
                  (TResponse (fst p) (snd p)
                   :: map (fun p => TResponse (fst p) (snd p)) ps)
                = Some (p :: ps))
      by exact (all_some_map as_response (fun p => TResponse (fst p) (snd p))
                  (fun '(_, _) => eq_refl) (p :: ps)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_tuple rec (fs0 : list (string * ty)) fss :
    join_step defs conforms rec (map TTuple (fs0 :: fss))
    = option_map TTuple (fields_join_step rec (map fst fs0) (fs0 :: fss)).
  Proof.
    assert (E : all_some as_tuple (TTuple fs0 :: map TTuple fss)
                = Some (fs0 :: fss))
      by exact (all_some_map _ TTuple (fun _ => eq_refl) (fs0 :: fss)).
    unfold join_step. simpl map. rewrite E. reflexivity.
  Qed.

  Lemma join_step_principal rec (r : ty) (rs : list ty) :
    principal_like r = true ->
    join_step defs conforms rec (r :: rs) = principal_join defs conforms (r :: rs).
  Proof. destruct r; try discriminate; reflexivity. Qed.

  (** *** The principal-like case *)

  Lemma candidates_spec (rs : list ty) (m : ty) :
    In m (candidates defs conforms rs) <-> upper_member defs conforms rs m.
  Proof.
    unfold candidates, upper_member.
    rewrite filter_In, forallb_forall, Forall_forall.
    split; intros [Hin H]; split; auto; intros x Hx;
      apply (subtypeb_spec defs conforms conforms_sub_trait), H, Hx.
  Qed.

  Lemma principal_join_sound (rs : list ty) (t : ty) :
    rs <> [] -> principal_join defs conforms rs = Some t ->
    join_shape defs conforms rs t.
  Proof.
    intros Hne H. unfold principal_join in H.
    destruct (forallb principal_like rs) eqn:Ep; [| discriminate].
    rewrite forallb_principal_like in Ep.
    destruct (candidates defs conforms rs) as [| c cs] eqn:Ec.
    - (* No candidate: [principal]. *)
      injection H as <-. apply JS_principal; auto.
      intros [m [Hm _]]. apply candidates_spec in Hm. rewrite Ec in Hm.
      contradiction.
    - destruct (forallb (ty_eqb c) cs) eqn:Eu; injection H as <-.
      + (* One candidate, [c]: every upper member is [c]. *)
        apply JS_member; [exact Ep | |].
        * apply candidates_spec. rewrite Ec. now left.
        * intros m' Hm'. apply candidates_spec in Hm'. rewrite Ec in Hm'.
          destruct Hm' as [-> | Hin]; [reflexivity |].
          rewrite forallb_ty_eqb, Forall_forall in Eu. now apply Eu.
      + (* Two distinct candidates: none is the only one. *)
        apply JS_principal; auto. intros [m [Hm Huniq]].
        assert (Hcm : c = m)
          by (apply Huniq, candidates_spec; rewrite Ec; now left).
        assert (Ht : forallb (ty_eqb c) cs = true).
        { apply forallb_ty_eqb, Forall_forall. intros x Hx.
          rewrite Hcm. apply Huniq, candidates_spec. rewrite Ec. now right. }
        congruence.
  Qed.

  Lemma principal_join_member (rs : list ty) (m : ty) :
    Forall (fun t => principal_like t = true) rs ->
    upper_member defs conforms rs m ->
    (forall m', upper_member defs conforms rs m' -> m' = m) ->
    principal_join defs conforms rs = Some m.
  Proof.
    intros Hp Hm Huniq. unfold principal_join.
    rewrite (proj2 (forallb_principal_like rs) Hp).
    apply candidates_spec in Hm.
    destruct (candidates defs conforms rs) as [| c cs] eqn:Ec; [contradiction |].
    (* Every candidate is [m]. *)
    assert (Hcand : forall x, In x (c :: cs) -> x = m)
      by (intros x Hx; apply Huniq, candidates_spec; now rewrite Ec).
    rewrite (proj2 (forallb_ty_eqb c cs)).
    - f_equal. apply Hcand. now left.
    - apply Forall_forall. intros x Hx.
      rewrite (Hcand x (or_intror Hx)). symmetry. apply Hcand. now left.
  Qed.

  Lemma principal_join_principal (rs : list ty) :
    Forall (fun t => principal_like t = true) rs ->
    ~ (exists m, upper_member defs conforms rs m /\
                 forall m', upper_member defs conforms rs m' -> m' = m) ->
    principal_join defs conforms rs = Some TPrincipal.
  Proof.
    intros Hp Hnot. unfold principal_join.
    rewrite (proj2 (forallb_principal_like rs) Hp).
    destruct (candidates defs conforms rs) as [| c cs] eqn:Ec; [reflexivity |].
    destruct (forallb (ty_eqb c) cs) eqn:Eu; [| reflexivity].
    (* Every candidate is [c], so [c] is the only upper member. *)
    exfalso. apply Hnot. exists c. split.
    - apply candidates_spec. rewrite Ec. now left.
    - intros m' Hm'. apply candidates_spec in Hm'. rewrite Ec in Hm'.
      destruct Hm' as [-> | Hin]; [reflexivity |].
      rewrite forallb_ty_eqb, Forall_forall in Eu. now apply Eu.
  Qed.

  (** *** Soundness *)

  Lemma fields_join_step_sound (rec : list ty -> option ty) :
    (forall xs u, rec xs = Some u -> is_join defs conforms xs u) ->
    forall xs fss gs, fields_join_step rec xs fss = Some gs ->
                      fields_join defs conforms fss gs.
  Proof.
    intros Hrec. induction xs as [| x xs IH]; intros fss gs H; simpl in H.
    - destruct (forallb is_nil fss) eqn:E; [| discriminate].
      injection H as <-. apply FJ_nil, forallb_is_nil, E.
    - destruct (all_some (as_field x) fss) as [ps |] eqn:Eps; [| discriminate].
      destruct (rec (map fst ps)) as [u |] eqn:Eu; [| discriminate].
      destruct (fields_join_step rec xs (map snd ps)) as [gs' |] eqn:Egs;
        [| discriminate].
      injection H as <-.
      apply (all_some_inv _ (fun p => (x, fst p) :: snd p) (as_field_inv x))
        in Eps.
      subst fss. apply FJ_cons; [apply Hrec, Eu | apply IH, Egs].
  Qed.

  Lemma join_step_sound (rec : list ty -> option ty) :
    (forall xs u, rec xs = Some u -> is_join defs conforms xs u) ->
    forall rs t, join_step defs conforms rec rs = Some t ->
                 join_shape defs conforms rs t.
  Proof.
    intros Hrec rs t H. destruct rs as [| r rs]; [discriminate |].
    assert (Hne : r :: rs <> []) by discriminate.
    unfold join_step in H.
    (* One case per shape of the first member. *)
    destruct r; cbv beta iota in H; try discriminate.
    (* [int], [uint], [bool]: every member is that type. *)
    1-3: destruct (forallb _ _) eqn:E; [| discriminate];
         injection H as <-; constructor; [exact Hne | now apply forallb_ty_eqb].
    (* Principal-like members. *)
    1, 9, 10: now apply principal_join_sound.
    (* Buffers and strings. *)
    1-3: lazymatch type of H with
         | option_map _ (all_some ?f _) = _ =>
             destruct (all_some f _) as [ns |] eqn:E; [| discriminate];
             simpl in H; injection H as <-
         end.
    - apply (all_some_inv _ _ as_buff_inv) in E. rewrite E.
      apply JS_buff. intros ->. discriminate.
    - apply (all_some_inv _ _ as_ascii_inv) in E. rewrite E.
      apply JS_ascii. intros ->. discriminate.
    - apply (all_some_inv _ _ as_utf8_inv) in E. rewrite E.
      apply JS_utf8. intros ->. discriminate.
    (* Lists, optionals, responses: the components by [rec]. *)
    - destruct (all_some as_list _) as [ps |] eqn:E; [| discriminate].
      destruct (rec (map snd ps)) as [e |] eqn:Ee; [| discriminate].
      simpl in H. injection H as <-.
      apply (all_some_inv _ _ as_list_inv) in E. rewrite E.
      apply JS_list; [intros ->; discriminate | now apply Hrec].
    - destruct (all_some as_optional _) as [us |] eqn:E; [| discriminate].
      destruct (rec us) as [e |] eqn:Ee; [| discriminate].
      simpl in H. injection H as <-.
      apply (all_some_inv _ _ as_optional_inv) in E. rewrite E.
      apply JS_optional; [intros ->; discriminate | now apply Hrec].
    - destruct (all_some as_response _) as [ps |] eqn:E; [| discriminate].
      destruct (rec (map fst ps)) as [a |] eqn:Ea; [| discriminate].
      destruct (rec (map snd ps)) as [b |] eqn:Eb; [| discriminate].
      injection H as <-.
      apply (all_some_inv _ _ as_response_inv) in E. rewrite E.
      apply JS_response; [intros ->; discriminate | now apply Hrec | now apply Hrec].
    (* Tuples: field by field. *)
    - destruct (all_some as_tuple _) as [fss |] eqn:E; [| discriminate].
      destruct (fields_join_step rec _ fss) as [gs |] eqn:Eg; [| discriminate].
      simpl in H. injection H as <-.
      apply (all_some_inv _ _ as_tuple_inv) in E. rewrite E.
      apply JS_tuple; [intros ->; discriminate |].
      eapply fields_join_step_sound; eassumption.
  Qed.

  Lemma join_depth_sound (d : nat) :
    forall ts t, join_depth defs conforms d ts = Some t ->
                 is_join defs conforms ts t.
  Proof.
    induction d as [| d IH]; intros ts t H; [discriminate |].
    destruct ts as [| t0 ts0]; [discriminate |].
    cbn [join_depth] in H.
    destruct (drop_never (t0 :: ts0)) as [| r rs] eqn:E.
    - (* Only [never]. *)
      injection H as <-. apply J_never; [discriminate | now apply drop_never_nil].
    - (* One step on the rest. *)
      apply J_shape. rewrite E. eapply join_step_sound; eassumption.
  Qed.

  (** *** Completeness *)

  Theorem join_depth_complete (ts : list ty) (t : ty) :
    is_join defs conforms ts t ->
    forall k, max_height ts <= k -> join_depth defs conforms (S k) ts = Some t.
  Proof.
    revert ts t.
    apply (is_join_mut defs conforms
      (fun ts t _ => forall k, max_height ts <= k ->
                       join_depth defs conforms (S k) ts = Some t)
      (fun rs t _ => forall k, max_height rs <= k ->
                       join_step defs conforms (join_depth defs conforms k) rs
                       = Some t)
      (fun fss gs _ => forall k,
         Forall (fun fs => Forall (fun f => ty_height (snd f) <= k) fs) fss ->
         fields_join_step (join_depth defs conforms (S k)) (map fst gs) fss
         = Some gs
         /\ Forall (fun fs => map fst fs = map fst gs) fss)).
    (* [J_never]: only [never]. *)
    - intros ts Hne Hall k Hk. destruct ts as [| t0 ts0]; [contradiction |].
      cbn [join_depth]. now rewrite (proj2 (drop_never_nil _) Hall).
    (* [J_shape]: one step on the members other than [never]. *)
    - intros ts t Hs IH k Hk.
      pose proof (join_shape_nonempty _ _ Hs) as Hne.
      destruct ts as [| t0 ts0]; [contradiction |].
      cbn [join_depth].
      destruct (drop_never (t0 :: ts0)) as [| r rs] eqn:E; [contradiction |].
      apply IH. rewrite <- E.
      apply max_height_le, Forall_drop_never, max_height_le, Hk.
    (* [int], [uint], [bool]. *)
    - intros ts Hne Hall k Hk. destruct ts as [| t0 ts0]; [contradiction |].
      inversion Hall; subst t0. unfold join_step. cbv beta iota.
      now rewrite (proj2 (forallb_ty_eqb _ _) Hall).
    - intros ts Hne Hall k Hk. destruct ts as [| t0 ts0]; [contradiction |].
      inversion Hall; subst t0. unfold join_step. cbv beta iota.
      now rewrite (proj2 (forallb_ty_eqb _ _) Hall).
    - intros ts Hne Hall k Hk. destruct ts as [| t0 ts0]; [contradiction |].
      inversion Hall; subst t0. unfold join_step. cbv beta iota.
      now rewrite (proj2 (forallb_ty_eqb _ _) Hall).
    (* Buffers and strings. *)
    - intros ns Hne k _. now apply join_step_buff.
    - intros ns Hne k _. now apply join_step_ascii.
    - intros ns Hne k _. now apply join_step_utf8.
    (* Lists: the element types one level down. *)
    - intros ps e Hne He IH k Hk. rewrite join_step_list by exact Hne.
      rewrite max_height_le, Forall_map in Hk.
      destruct (bound_succ (fun p => ty_height (snd p)) ps k Hne Hk)
        as [k' [-> Hk']].
      rewrite IH; [reflexivity |].
      apply max_height_le, Forall_map, Hk'.
    (* Optionals. *)
    - intros us e Hne He IH k Hk. rewrite join_step_optional by exact Hne.
      rewrite max_height_le, Forall_map in Hk.
      destruct (bound_succ ty_height us k Hne Hk) as [k' [-> Hk']].
      rewrite IH; [reflexivity |]. apply max_height_le, Hk'.
    (* Responses: both sides one level down. *)
    - intros ps a b Hne Ha IHa Hb IHb k Hk. rewrite join_step_response by exact Hne.
      rewrite max_height_le, Forall_map in Hk.
      assert (Hk2 : Forall (fun p => S (Nat.max (ty_height (fst p))
                                                (ty_height (snd p))) <= k) ps)
        by exact Hk.
      destruct (bound_succ (fun p => Nat.max (ty_height (fst p))
                                             (ty_height (snd p))) ps k Hne Hk2)
        as [k' [-> Hk']].
      rewrite IHa, IHb; [reflexivity | |];
        apply max_height_le, Forall_map; eapply Forall_impl; try exact Hk';
        simpl; lia.
    (* Tuples: the field types one level down, with the names of the
       first member. *)
    - intros fss gs Hne Hf IH k Hk.
      destruct fss as [| fs0 fss]; [contradiction |].
      rewrite join_step_tuple.
      rewrite max_height_le, Forall_map in Hk.
      assert (Hk2 : Forall (fun fs => S (fields_max ty_height fs) <= k)
                      (fs0 :: fss)) by exact Hk.
      destruct (bound_succ (fields_max ty_height) _ k Hne Hk2) as [k' [-> Hk']].
      destruct (IH k') as [Hgs Hnames].
      { eapply Forall_impl; [| exact Hk']. intros fs Hfs.
        now apply fields_max_le. }
      inversion Hnames as [| ? ? Hn0 _]. rewrite Hn0, Hgs. reflexivity.
    (* Principal-like members. *)
    - intros ts m Hp Hm Huniq k _.
      destruct ts as [| t0 ts0]; [destruct Hm as [[] _] |].
      inversion Hp as [| ? ? Ht0 _].
      rewrite (join_step_principal _ _ _ Ht0).
      now apply principal_join_member.
    - intros ts Hne Hp Hnot k _.
      destruct ts as [| t0 ts0]; [contradiction |].
      inversion Hp as [| ? ? Ht0 _].
      rewrite (join_step_principal _ _ _ Ht0).
      now apply principal_join_principal.
    (* Field lists: empty. *)
    - intros fss Hall k _. split.
      + simpl. now rewrite (proj2 (forallb_is_nil fss) Hall).
      + eapply Forall_impl; [| exact Hall]. intros fs ->. reflexivity.
    (* Field lists: a first field, then the rest. *)
    - intros x ps u gs Hu IHu Hgs IHgs k Hk.
      rewrite Forall_map in Hk.
      assert (Hfirst : max_height (map fst ps) <= k).
      { apply max_height_le, Forall_map. eapply Forall_impl; [| exact Hk].
        intros p Hp. now inversion Hp. }
      assert (Hrest : Forall (fun fs => Forall (fun f => ty_height (snd f) <= k) fs)
                        (map snd ps)).
      { apply Forall_map. eapply Forall_impl; [| exact Hk].
        intros p Hp. now inversion Hp. }
      destruct (IHgs k Hrest) as [Hgs' Hnames].
      split.
      + cbn [map fst fields_join_step].
        rewrite (all_some_map _ (fun p => (x, fst p) :: snd p) (as_field_cons x)).
        now rewrite (IHu k Hfirst), Hgs'.
      + apply Forall_map. rewrite Forall_map in Hnames.
        eapply Forall_impl; [| exact Hnames]. intros p Hp. simpl. now rewrite Hp.
  Qed.

  (** *** The function and the relation agree *)

  Theorem join_spec (ts : list ty) (t : ty) :
    join defs conforms ts = Some t <-> is_join defs conforms ts t.
  Proof.
    split.
    - apply join_depth_sound.
    - intros H. unfold join. now apply join_depth_complete.
  Qed.

  (** [join] is [None] exactly when the join is undefined. *)
  Corollary join_none (ts : list ty) :
    join defs conforms ts = None <-> forall t, ~ is_join defs conforms ts t.
  Proof.
    split.
    - intros H t Ht. apply join_spec in Ht. congruence.
    - intros H. destruct (join defs conforms ts) as [t |] eqn:E; [| reflexivity].
      exfalso. apply (H t), join_spec, E.
  Qed.

End JoinSpec.

(** ** The join of a set

    The join is of a set of types (2.3.2): two lists with the same
    members, in any order and with any repetitions, have the same join
    ([is_join_members]). Where the members are given by a property, as
    the lower bounds of a variable are (2.6.2), any list of them can be
    taken. *)

Definition same_members {A} (l l' : list A) : Prop := forall a, In a l <-> In a l'.

Lemma same_members_sym {A} (l l' : list A) : same_members l l' -> same_members l' l.
Proof. intros H a. symmetry. apply H. Qed.

Lemma same_members_nonempty {A} (l l' : list A) :
  same_members l l' -> l <> [] -> l' <> [].
Proof.
  intros H Hne ->. destruct l as [| a l]; [contradiction |].
  apply (proj1 (H a)). now left.
Qed.

Lemma same_members_Forall {A} (P : A -> Prop) (l l' : list A) :
  same_members l l' -> Forall P l -> Forall P l'.
Proof. rewrite !Forall_forall. intros H HP a Ha. apply HP, H, Ha. Qed.

Lemma same_members_map {A B} (f : A -> B) (l l' : list A) :
  same_members l l' -> same_members (map f l) (map f l').
Proof.
  intros H b. rewrite !in_map_iff.
  split; intros (a & <- & Ha); exists a; split; auto; apply H, Ha.
Qed.

Lemma same_members_drop_never (ts ts' : list ty) :
  same_members ts ts' -> same_members (drop_never ts) (drop_never ts').
Proof. intros H t. unfold drop_never. rewrite !filter_In, (H t). reflexivity. Qed.

(** A list with the same members as an image is an image too, of a list
    with the same members, when [g] inverts [f]. *)
Lemma same_members_image {A B} (f : A -> B) (g : B -> option A) :
  (forall a, g (f a) = Some a) -> (forall b a, g b = Some a -> b = f a) ->
  forall ps l', same_members (map f ps) l' ->
  exists ps', l' = map f ps' /\ same_members ps ps'.
Proof.
  intros Hgf Hfg ps l' H.
  assert (Hinj : forall a a', f a = f a' -> a = a').
  { intros a a' E. apply (f_equal g) in E. rewrite !Hgf in E. now injection E. }
  assert (HF : Forall (fun b => exists a, g b = Some a) l').
  { apply Forall_forall. intros b Hb. apply H, in_map_iff in Hb as (a & <- & _).
    now exists a. }
  assert (Hps' : exists ps', all_some g l' = Some ps').
  { clear H. induction HF as [| b l'' [a Ha] _ [ps'' IH]]; [now exists [] |].
    exists (a :: ps''). cbn. now rewrite Ha, IH. }
  destruct Hps' as [ps' Hps'].
  pose proof (all_some_inv g f Hfg l' ps' Hps') as ->.
  exists ps'. split; [reflexivity |].
  intros a. split; intros Ha.
  - apply (in_map f), H, in_map_iff in Ha as (a' & E & Ha'). now rewrite <- (Hinj _ _ E).
  - apply (in_map f), H, in_map_iff in Ha as (a' & E & Ha'). now rewrite <- (Hinj _ _ E).
Qed.

Lemma max_bound_le (k : N) (ns : list N) :
  Forall (fun n => (n <= k)%N) ns -> (max_bound ns <= k)%N.
Proof. induction 1; simpl; lia. Qed.

Lemma max_bound_members (ns ns' : list N) :
  same_members ns ns' -> max_bound ns = max_bound ns'.
Proof.
  intros H. apply N.le_antisymm; apply max_bound_le, Forall_forall; intros n Hn;
    apply max_bound_ge, H, Hn.
Qed.

Lemma upper_member_members defs conforms (ts ts' : list ty) (m : ty) :
  same_members ts ts' -> upper_member defs conforms ts m -> upper_member defs conforms ts' m.
Proof.
  intros H [Hm Hall]. split; [apply H, Hm | exact (same_members_Forall _ _ _ H Hall)].
Qed.

Theorem is_join_members defs conforms (ts ts' : list ty) (t : ty) :
  same_members ts ts' -> is_join defs conforms ts t -> is_join defs conforms ts' t.
Proof.
  intros H Hj. revert ts' H. revert ts t Hj.
  apply (is_join_mut defs conforms
           (fun ts t _ => forall ts', same_members ts ts' -> is_join defs conforms ts' t)
           (fun ts t _ => forall ts', same_members ts ts' -> join_shape defs conforms ts' t)
           (fun fss gs _ => forall fss', same_members fss fss' ->
                                         fields_join defs conforms fss' gs));
    intros.
  (* [never]. *)
  - apply J_never; [exact (same_members_nonempty _ _ H n) |].
    exact (same_members_Forall _ _ _ H f).
  - apply J_shape, H, same_members_drop_never, H0.
  (* [int], [uint], [bool]. *)
  - apply JS_int; [exact (same_members_nonempty _ _ H n) | exact (same_members_Forall _ _ _ H f)].
  - apply JS_uint; [exact (same_members_nonempty _ _ H n) | exact (same_members_Forall _ _ _ H f)].
  - apply JS_bool; [exact (same_members_nonempty _ _ H n) | exact (same_members_Forall _ _ _ H f)].
  (* Buffers and strings: the largest bound is that of the same set. *)
  - destruct (same_members_image (fun n => TBuff (SLit n)) as_buff (fun _ => eq_refl)
                as_buff_inv ns ts' H) as (ns' & -> & Hns).
    rewrite (max_bound_members _ _ Hns). apply JS_buff, (same_members_nonempty _ _ Hns n).
  - destruct (same_members_image (fun n => TAscii (SLit n)) as_ascii (fun _ => eq_refl)
                as_ascii_inv ns ts' H) as (ns' & -> & Hns).
    rewrite (max_bound_members _ _ Hns). apply JS_ascii, (same_members_nonempty _ _ Hns n).
  - destruct (same_members_image (fun n => TUtf8 (SLit n)) as_utf8 (fun _ => eq_refl)
                as_utf8_inv ns ts' H) as (ns' & -> & Hns).
    rewrite (max_bound_members _ _ Hns). apply JS_utf8, (same_members_nonempty _ _ Hns n).
  (* Shapes with components: the components of the same set. *)
  - destruct (same_members_image (fun p => TList (SLit (fst p)) (snd p)) as_list
                (fun p => match p with (_, _) => eq_refl end) as_list_inv ps ts' H0)
      as (ps' & -> & Hps).
    rewrite (max_bound_members _ _ (same_members_map fst _ _ Hps)).
    apply JS_list; [exact (same_members_nonempty _ _ Hps n) |].
    apply H, same_members_map, Hps.
  - destruct (same_members_image TOptional as_optional (fun _ => eq_refl)
                as_optional_inv ts ts' H0) as (us & -> & Hus).
    apply JS_optional; [exact (same_members_nonempty _ _ Hus n) | apply H, Hus].
  - destruct (same_members_image (fun p => TResponse (fst p) (snd p)) as_response
                (fun p => match p with (_, _) => eq_refl end) as_response_inv ps ts' H1)
      as (ps' & -> & Hps).
    apply JS_response; [exact (same_members_nonempty _ _ Hps n) | |].
    + apply H, same_members_map, Hps.
    + apply H0, same_members_map, Hps.
  - destruct (same_members_image TTuple as_tuple (fun _ => eq_refl)
                as_tuple_inv fss ts' H0) as (fss' & -> & Hfss).
    apply JS_tuple; [exact (same_members_nonempty _ _ Hfss n) | apply H, Hfss].
  (* Principal-like members: the upper members are those of the same set. *)
  - apply JS_member.
    + exact (same_members_Forall _ _ _ H f).
    + exact (upper_member_members _ _ _ _ _ H u).
    + intros m' Hm'. apply e, (upper_member_members _ _ _ _ _ (same_members_sym _ _ H) Hm').
  - apply JS_principal.
    + exact (same_members_nonempty _ _ H n).
    + exact (same_members_Forall _ _ _ H f).
    + intros (m & Hm & Hu). apply n0. exists m. split.
      * exact (upper_member_members _ _ _ _ _ (same_members_sym _ _ H) Hm).
      * intros m' Hm'. apply Hu, (upper_member_members _ _ _ _ _ H Hm').
  (* Field lists. *)
  - apply FJ_nil, (same_members_Forall _ _ _ H f).
  - destruct (same_members_image (fun p => (x, fst p) :: snd p) (as_field x)
                (as_field_cons x) (as_field_inv x) ps fss' H1) as (ps' & -> & Hps).
    apply FJ_cons.
    + apply H, same_members_map, Hps.
    + apply H0, same_members_map, Hps.
Qed.

(** ** Meet

    Overloads of a name are required not to meet at every parameter
    position, so that two of them admit the same call only when an
    argument's type mentions [never] (spec 2.3.2, 2.6.2). [meets] states
    the rules of 2.3.2, one constructor per rule, applied at any depth.

    - Two trait types meet when one contract could conform to both
      (value layer 5.2). Conformance is variant: each parameter type of
      the trait is a subtype of the contract's, and the contract's
      result type is a subtype of the trait's. So a function required by
      both traits, with parameter types [P1 ... Pn] in one and
      [Q1 ... Qn] in the other, can be implemented once when each pair
      [Pi], [Qi] has a join: the contract takes the join at position [i]
      ([traits_meet]). Kinds and results do not prevent it: a read-only
      implementation satisfies both kinds, and [(response never never)]
      is below the result of any trait function, which is a response.
    - [never] meets every type, and types of the same shape meet when
      their components do: [(list 0 never)] meets [(list 3 int)],
      although every type below both mentions [never]. Meet is not the
      same as having a common subtype that does not mention [never]:
      overloads on [(response int never)] and [(response int uint)] are
      rejected where they are written, since every call with [(ok 1)]
      would be admitted by both. A later section proves the direction
      that holds: two types that do not meet have no common subtype
      that does not mention [never].

    The rules go down through the shapes as the join does, and apply the
    rules of the principal-like types where they are found, at any
    depth: [(optional (trait X))] and [(optional (trait Y))] meet when
    [(trait X)] and [(trait Y)] do, although their join,
    [(optional principal)], is defined. For types that contain no
    principal-like type at any depth, meet holds exactly when the join
    is defined (section Meet and the join).

    As for subtyping and the join, the rules compare closed types, with
    numeral sizes: overlap is checked under each instantiation of the
    two definitions (2.6.2). A size variable or a type variable meets
    only [never]. Within one shape the bounds do not matter: [(buff 0)]
    is below every buffer type, and [(list 0 T)] below every list of
    [T]. *)

Section Meet.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** Two lists of parameter types have the same length and a join
      position by position: some contract parameter types are above
      both. *)
  Definition params_join (ps qs : list ty) : Prop :=
    Forall2 (fun p q => exists u, is_join defs conforms [p; q] u) ps qs.

  (** Every function required by both [x] and [y], by name, has
      parameter types that a single implementation can take. *)
  Definition traits_meet (x y : trait_id) : Prop :=
    exists sx sy, defs x = Some sx /\ defs y = Some sy /\
      forall f g, In f sx -> In g sy -> fs_name f = fs_name g ->
                  params_join (fs_params f) (fs_params g).

  (** [meets s t] and [fields_meet fs gs] are read as [is_join]: one
      inference rule per constructor, and two types meet only when a
      derivation exists. The rules are stated in both orders where the
      two sides differ, so that no rule needs a symmetric closure. *)
  Inductive meets : ty -> ty -> Prop :=
  (* [never] meets every type: their join is that type. *)
  | M_never_l t : meets TNever t
  | M_never_r t : meets t TNever
  (* The shapes with no components meet themselves. *)
  | M_int : meets TInt TInt
  | M_uint : meets TUInt TUInt
  | M_bool : meets TBool TBool
  (* Buffers and strings meet whatever their bounds: the type with bound
     0 is below both. *)
  | M_buff (n m : N) : meets (TBuff (SLit n)) (TBuff (SLit m))
  | M_ascii (n m : N) : meets (TAscii (SLit n)) (TAscii (SLit m))
  | M_utf8 (n m : N) : meets (TUtf8 (SLit n)) (TUtf8 (SLit m))
  (* Lists, optionals and responses meet when their components do. *)
  | M_list (n m : N) s t :
      meets s t -> meets (TList (SLit n) s) (TList (SLit m) t)
  | M_optional s t : meets s t -> meets (TOptional s) (TOptional t)
  | M_response s1 s2 t1 t2 :
      meets s1 t1 -> meets s2 t2 -> meets (TResponse s1 s2) (TResponse t1 t2)
  (* Tuples meet field by field, with the same names in the same
     order. *)
  | M_tuple fs gs : fields_meet fs gs -> meets (TTuple fs) (TTuple gs)
  (* [principal] meets every principal-like type. *)
  | M_principal_l t : principal_like t = true -> meets TPrincipal t
  | M_principal_r t : principal_like t = true -> meets t TPrincipal
  (* A contract literal meets itself, and every trait it conforms to;
     two different contract literals do not meet. *)
  | M_contract c : meets (TContract c) (TContract c)
  | M_contract_trait c x : conforms c x = true -> meets (TContract c) (TTrait x)
  | M_trait_contract x c : conforms c x = true -> meets (TTrait x) (TContract c)
  (* Two traits meet when one contract can conform to both. *)
  | M_trait_trait x y : traits_meet x y -> meets (TTrait x) (TTrait y)

  with fields_meet : list (string * ty) -> list (string * ty) -> Prop :=
  | FM_nil : fields_meet [] []
  | FM_cons x s t fs gs :
      meets s t -> fields_meet fs gs -> fields_meet ((x, s) :: fs) ((x, t) :: gs).

End Meet.

Scheme meets_mut := Induction for meets Sort Prop
  with fields_meet_mut := Induction for fields_meet Sort Prop.

(** The cases of 2.3.2 and 2.6.2. Traits [narrow] and [wide] require
    [read] on [(buff 4)] and on [(buff 8)]: they meet, since a contract
    whose [read] takes [(buff 8)] conforms to both, and so do optionals
    of them. [(list 0 never)] meets [(list 3 int)], and
    [(response int never)] meets [(response int uint)]. [principal]
    meets a contract literal. Examples that do not meet need the
    decision procedure, as for subtyping. *)
Section MeetExamples.
Local Open Scope string_scope.

#[local] Definition ex_read (n : N) : fn_sig :=
  {| fs_name := "read"; fs_kind := IfPublic; fs_params := [TBuff (SLit n)];
     fs_result := TResponse TBool TUInt |}.

#[local] Definition ex_meet_defs : trait_defs := fun x =>
  match ti_name x with
  | "narrow" => Some [ex_read 4]
  | "wide" => Some [ex_read 8]
  | _ => None
  end.

Example meet_examples conforms :
  let m := meets ex_meet_defs conforms in
  let tr (name : string) := TTrait (ex_trait name) in
  m (tr "narrow") (tr "wide")
  /\ m (TOptional (tr "narrow")) (TOptional (tr "wide"))
  /\ m (TList (SLit 0) TNever) (TList (SLit 3) TInt)
  /\ m (TResponse TInt TNever) (TResponse TInt TUInt)
  /\ m TPrincipal (TContract example_contract).
Proof.
  intros m tr.
  (* [narrow] and [wide] meet: [read] takes [(buff 4)] in one and
     [(buff 8)] in the other, whose join is [(buff 8)]. *)
  assert (Htr : m (tr "narrow") (tr "wide")).
  { apply M_trait_trait. exists [ex_read 4], [ex_read 8].
    split; [reflexivity | split; [reflexivity |]].
    intros f g [<- | []] [<- | []] _.
    constructor; [| constructor].
    exists (TBuff (SLit 8)). apply J_shape.
    exact (JS_buff ex_meet_defs conforms [4; 8]%N ltac:(discriminate)). }
  repeat split.
  - exact Htr.
  - now apply M_optional.
  - apply M_list, M_never_l.
  - apply M_response; [apply M_int | apply M_never_l].
  - now apply M_principal_l.
Qed.

End MeetExamples.

(** ** Deciding meet

    [meetb] decides [meets]: one case per rule, chosen by the heads of
    the two types, with the premises decided recursively. Where no rule
    applies, a size or type variable included, the answer is [false].
    The trait case decides [traits_meet] with [traits_meetb], which
    asks [join] whether each pair of parameter types has a join
    ([has_join]); [join_spec] relates it to [is_join]. *)

Section MeetB.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  Definition has_join (ts : list ty) : bool :=
    match join defs conforms ts with Some _ => true | None => false end.

  Fixpoint params_joinb (ps qs : list ty) : bool :=
    match ps, qs with
    | [], [] => true
    | p :: ps', q :: qs' => has_join [p; q] && params_joinb ps' qs'
    | _, _ => false
    end.

  Definition traits_meetb (x y : trait_id) : bool :=
    match defs x, defs y with
    | Some sx, Some sy =>
        forallb (fun f => forallb (fun g =>
          negb (String.eqb (fs_name f) (fs_name g))
          || params_joinb (fs_params f) (fs_params g)) sy) sx
    | _, _ => false
    end.

  Fixpoint meetb (s t : ty) {struct s} : bool :=
    match s, t with
    | TNever, _ | _, TNever => true
    | TInt, TInt | TUInt, TUInt | TBool, TBool => true
    | TBuff (SLit _), TBuff (SLit _)
    | TAscii (SLit _), TAscii (SLit _)
    | TUtf8 (SLit _), TUtf8 (SLit _) => true
    | TList (SLit _) s', TList (SLit _) t' => meetb s' t'
    | TOptional s', TOptional t' => meetb s' t'
    | TResponse s1 s2, TResponse t1 t2 => meetb s1 t1 && meetb s2 t2
    | TTuple fs, TTuple gs => fields_forall2b meetb fs gs
    | TPrincipal, _ => principal_like t
    | _, TPrincipal => principal_like s
    | TContract c, TContract d => if contract_id_eq_dec c d then true else false
    | TContract c, TTrait x | TTrait x, TContract c => conforms c x
    | TTrait x, TTrait y => traits_meetb x y
    | _, _ => false
    end.

  (** The hypothesis of [JoinSpec] ([conforms_sub_trait]): [join_spec]
      needs it, because the principal-like case of [join] decides
      subtyping with [subtypeb]. It is a hypothesis because [conforms]
      is a parameter, provided by the host ([Host.Abi]), where it will
      become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Lemma has_join_spec (ts : list ty) :
    has_join ts = true <-> exists u, is_join defs conforms ts u.
  Proof.
    unfold has_join. destruct (join defs conforms ts) as [u |] eqn:E; split.
    - intros _. exists u. now apply (join_spec defs conforms conforms_sub_trait).
    - reflexivity.
    - discriminate.
    - intros [u Hu]. apply (join_spec defs conforms conforms_sub_trait) in Hu.
      congruence.
  Qed.

  Lemma params_joinb_spec (ps : list ty) :
    forall qs, params_joinb ps qs = true <-> params_join defs conforms ps qs.
  Proof.
    unfold params_join.
    induction ps as [| p ps IH]; intros [| q qs]; cbn [params_joinb];
      split; intros H; try discriminate; try (inversion H; fail).
    - constructor.
    - reflexivity.
    - apply andb_prop in H as [Hpq H].
      constructor; [now apply has_join_spec | now apply IH].
    - inversion H as [| ? ? ? ? Hpq Hrest]; subst.
      apply andb_true_intro. split; [now apply has_join_spec | now apply IH].
  Qed.

  Lemma traits_meetb_spec (x y : trait_id) :
    traits_meetb x y = true <-> traits_meet defs conforms x y.
  Proof.
    unfold traits_meetb, traits_meet.
    destruct (defs x) as [sx |], (defs y) as [sy |];
      split; try discriminate; try (intros (? & ? & H & H' & _); discriminate).
    - rewrite forallb_forall. intros H. exists sx, sy.
      split; [reflexivity | split; [reflexivity |]].
      intros f g Hf Hg Hname.
      specialize (H f Hf). rewrite forallb_forall in H. specialize (H g Hg).
      rewrite Hname, String.eqb_refl in H. now apply params_joinb_spec.
    - intros (sx' & sy' & Hx & Hy & H). injection Hx as <-. injection Hy as <-.
      apply forallb_forall. intros f Hf. apply forallb_forall. intros g Hg.
      destruct (String.eqb (fs_name f) (fs_name g)) eqn:E; [| reflexivity].
      apply String.eqb_eq in E. now apply params_joinb_spec, H.
  Qed.

  Lemma meetb_sound (s : ty) :
    forall t, meetb s t = true -> meets defs conforms s t.
  Proof.
    induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                    | fs IH | x | c | x];
      intros t H; destruct t;
      repeat match goal with n : size |- _ => destruct n end;
      cbn [meetb principal_like] in H; try discriminate.
    (* The rule, by the shape of the goal. *)
    all: first
      [ apply M_never_l | apply M_never_r
      | apply M_int | apply M_uint | apply M_bool
      | apply M_buff | apply M_ascii | apply M_utf8
      | apply M_principal_l; reflexivity | apply M_principal_r; reflexivity
      | apply M_list; now apply IH
      | apply M_optional; now apply IH
      | apply andb_prop in H as [H1 H2];
        apply M_response; [now apply IH1 | now apply IH2]
      | apply M_contract_trait, H | apply M_trait_contract, H
      | apply M_trait_trait, traits_meetb_spec, H
      | destruct (contract_id_eq_dec c c0) as [<- |]; [apply M_contract | discriminate]
      | idtac ].
    (* Tuples, field by field, with equal names. *)
    lazymatch goal with |- meets _ _ (TTuple _) (TTuple ?gs) => revert gs H end.
    intros gs H. apply M_tuple. revert gs H.
    induction IH as [| [x s] fs' Hs _ IHfs];
      intros [| [y t] gs] H; try discriminate.
    - apply FM_nil.
    - cbn [fields_forall2b] in H.
      apply andb_prop in H as [H Hrest]. apply andb_prop in H as [Hxy Hst].
      apply String.eqb_eq in Hxy as ->.
      apply FM_cons; [apply Hs, Hst | apply IHfs, Hrest].
  Qed.

  Lemma meetb_complete (s t : ty) :
    meets defs conforms s t -> meetb s t = true.
  Proof.
    (* By the joint induction principle; a list of fields decides to
       [fields_forall2b]. *)
    revert s t.
    apply (meets_mut defs conforms
             (fun s t _ => meetb s t = true)
             (fun fs gs _ => fields_forall2b meetb fs gs = true));
      intros.
    (* [never] on the right, and [principal] on either side: the case
       depends on the head of the other type. *)
    all: lazymatch goal with
         | |- meetb _ TNever = true => destruct t
         | |- meetb TPrincipal _ = true => destruct t
         | |- meetb _ TPrincipal = true => destruct t
         | _ => idtac
         end;
      repeat match goal with n : size |- _ => destruct n end;
      try discriminate; try reflexivity.
    (* A contract literal and itself. *)
    all: lazymatch goal with
         | |- meetb (TContract ?c) _ = true =>
             cbn [meetb]; now destruct (contract_id_eq_dec c c)
         | |- meetb (TTrait _) (TTrait _) = true => now apply traits_meetb_spec
         | _ => idtac
         end.
    (* Otherwise the premises decide to [true]. *)
    all: cbn [meetb fields_forall2b]; rewrite ?String.eqb_refl;
      repeat match goal with H : _ = true |- _ => rewrite H; clear H end;
      reflexivity.
  Qed.

  Lemma meetb_spec (s t : ty) :
    meetb s t = true <-> meets defs conforms s t.
  Proof. split; [apply meetb_sound | apply meetb_complete]. Qed.

End MeetB.

(** The cases of 2.3.2 and 2.6.2, decided, with no conformance, which
    [conforms_sub_trait] admits. Traits [ti] and [tu] require [read] on
    [int] and on [uint], which have no join, so no contract implements
    both: they do not meet, and neither do optionals of them, although
    the join of those is [(optional principal)]. [narrow] and [wide]
    meet. [int] and [uint] do not meet, nor two different contract
    literals, nor [(list 3 int)] and [(list 2 uint)]; [(list 0 never)]
    meets [(list 3 int)]. A size variable meets only [never]. *)
Section MeetBExamples.
Local Open Scope string_scope.

#[local] Definition ex_read_ty (t : ty) : fn_sig :=
  {| fs_name := "read"; fs_kind := IfPublic; fs_params := [t];
     fs_result := TResponse TBool TUInt |}.

#[local] Definition ex_meetb_defs : trait_defs := fun x =>
  match ti_name x with
  | "narrow" => Some [ex_read_ty (TBuff (SLit 4))]
  | "wide" => Some [ex_read_ty (TBuff (SLit 8))]
  | "ti" => Some [ex_read_ty TInt]
  | "tu" => Some [ex_read_ty TUInt]
  | _ => None
  end.

#[local] Definition ex_other_contract : contract_id :=
  {| ci_issuer := example_principal; ci_name := "store"; ci_wf := eq_refl |}.

Example meetb_examples :
  let m := meetb ex_meetb_defs (fun _ _ => false) in
  let tr (name : string) := TTrait (ex_trait name) in
  m (tr "ti") (tr "tu") = false
  /\ m (TOptional (tr "ti")) (TOptional (tr "tu")) = false
  /\ m (tr "narrow") (tr "wide") = true
  /\ m TInt TUInt = false
  /\ m (TContract example_contract) (TContract ex_other_contract) = false
  /\ m (TList (SLit 3) TInt) (TList (SLit 2) TUInt) = false
  /\ m (TList (SLit 0) TNever) (TList (SLit 3) TInt) = true
  /\ m (TBuff (SVar "N")) (TBuff (SLit 4)) = false
  /\ m (TBuff (SVar "N")) TNever = true.
Proof. vm_compute. repeat split. Qed.

End MeetBExamples.

(** ** A set with an upper bound has a join

    [join_of_upper_bound]: a non-empty set of types that are all
    subtypes of one closed type [P] has a join. With [join_upper_bound]
    (the join is an upper bound), the join is defined exactly when the
    set has a closed upper bound. Meet needs this: when a contract's
    parameter type is above the parameter types two traits require,
    those types have a join, so the traits meet ([traits_meet]).

    [P] must be closed, with no type or size variable ([has_var]): a
    variable is below only itself and [never], and the join, like
    subtyping, compares closed types, so [{(buff N)}] has no join.

    The proof is by induction on [P]. The members other than [never]
    have the shape of [P] (the [below_] lemmas), so their components
    are below the components of [P], and have a join by induction. Among
    principal-like types the join always exists
    ([principal_join_exists]). *)

(** [all_some f] succeeds when [f] succeeds on every element, and a
    property of each result holds of the list of results. *)
Lemma all_some_forall {A B} (f : A -> option B) (C : B -> Prop) (l : list A) :
  Forall (fun a => exists b, f a = Some b /\ C b) l ->
  exists bs, all_some f l = Some bs /\ Forall C bs.
Proof.
  induction 1 as [| a l [b [Hb Hc]] _ [bs [Hbs Hcs]]]; [now exists [] |].
  exists (b :: bs). simpl. rewrite Hb, Hbs. auto.
Qed.

Lemma drop_never_not_never (ts : list ty) :
  Forall (fun t => is_never t = false) (drop_never ts).
Proof.
  apply Forall_forall. intros t Ht.
  unfold drop_never in Ht. apply filter_In in Ht as [_ Ht].
  now apply negb_true_iff.
Qed.

Lemma fields_forall2b_refl (R : ty -> ty -> bool) (fs : list (string * ty)) :
  (forall t, R t t = true) -> fields_forall2b R fs fs = true.
Proof.
  intros H. induction fs as [| [x t] fs IH]; [reflexivity |].
  cbn [fields_forall2b]. now rewrite String.eqb_refl, H, IH.
Qed.

(** The members of a type with a component are closed when it is. *)
Lemma has_var_fields (fs : list (string * ty)) :
  has_var (TTuple fs) = false -> Forall (fun f => has_var (snd f) = false) fs.
Proof.
  unfold has_var. simpl. intros H.
  apply Forall_forall. intros f Hf. apply not_true_iff_false. intros Ht.
  apply (proj2 (not_true_iff_false _) H). apply existsb_exists. now exists f.
Qed.

Section UpperBound.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** The hypothesis of [JoinSpec] ([conforms_sub_trait]): the
      principal-like case uses [principal_join_sound], which needs it.
      It is a hypothesis because [conforms] is a parameter, provided by
      the host ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation sub := (subtypeb defs conforms).

  (** *** Below a type, the shape of that type

      A type other than [never] below [P] has the shape of [P], and its
      components are below those of [P]: either it is [P] itself, or one
      rule of [subtypeb] applies at the head. *)

  Local Ltac below :=
    intros r Hn Hs; destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subtypeb] in Hs;
    (apply orb_true_iff in Hs as [Hs | Hs];
     [ apply ty_eqb_true in Hs; inversion Hs; subst | ]);
    try discriminate Hs.

  Lemma below_never : forall r, is_never r = false -> sub r TNever = true -> False.
  Proof. below. Qed.

  Lemma below_int : forall r, is_never r = false -> sub r TInt = true -> r = TInt.
  Proof. below. reflexivity. Qed.

  Lemma below_uint : forall r, is_never r = false -> sub r TUInt = true -> r = TUInt.
  Proof. below. reflexivity. Qed.

  Lemma below_bool : forall r, is_never r = false -> sub r TBool = true -> r = TBool.
  Proof. below. reflexivity. Qed.

  Lemma below_buff (m : N) : forall r, is_never r = false ->
    sub r (TBuff (SLit m)) = true -> exists n, as_buff r = Some n /\ True.
  Proof. below; eexists; split; reflexivity. Qed.

  Lemma below_ascii (m : N) : forall r, is_never r = false ->
    sub r (TAscii (SLit m)) = true -> exists n, as_ascii r = Some n /\ True.
  Proof. below; eexists; split; reflexivity. Qed.

  Lemma below_utf8 (m : N) : forall r, is_never r = false ->
    sub r (TUtf8 (SLit m)) = true -> exists n, as_utf8 r = Some n /\ True.
  Proof. below; eexists; split; reflexivity. Qed.

  Lemma below_list (m : N) (E : ty) : forall r, is_never r = false ->
    sub r (TList (SLit m) E) = true ->
    exists p, as_list r = Some p /\ sub (snd p) E = true.
  Proof.
    below; eexists; split; try reflexivity; cbn [snd].
    - apply subtypeb_refl.
    - now apply andb_prop in Hs as [_ Hs].
  Qed.

  Lemma below_optional (E : ty) : forall r, is_never r = false ->
    sub r (TOptional E) = true -> exists u, as_optional r = Some u /\ sub u E = true.
  Proof.
    below; eexists; split; try reflexivity; [apply subtypeb_refl | exact Hs].
  Qed.

  Lemma below_response (E1 E2 : ty) : forall r, is_never r = false ->
    sub r (TResponse E1 E2) = true ->
    exists p, as_response r = Some p /\ sub (fst p) E1 = true /\ sub (snd p) E2 = true.
  Proof.
    below; eexists; split; try reflexivity; cbn [fst snd].
    - split; apply subtypeb_refl.
    - now apply andb_prop in Hs.
  Qed.

  Lemma below_tuple (Fs : list (string * ty)) : forall r, is_never r = false ->
    sub r (TTuple Fs) = true ->
    exists fs, as_tuple r = Some fs /\ fields_forall2b sub fs Fs = true.
  Proof.
    below; eexists; split; try reflexivity.
    - apply fields_forall2b_refl, subtypeb_refl.
    - exact Hs.
  Qed.

  Lemma below_principal_like (P : ty) : principal_like P = true ->
    forall r, is_never r = false -> sub r P = true -> principal_like r = true.
  Proof. intros HP. destruct P; try discriminate HP; below; reflexivity. Qed.

  (** *** The join exists *)

  (** A set of principal-like types has a join: [principal_join] always
      answers. *)
  Lemma principal_join_exists (rs : list ty) :
    rs <> [] -> Forall (fun t => principal_like t = true) rs ->
    exists u, join_shape defs conforms rs u.
  Proof.
    intros Hne Hp.
    destruct (principal_join defs conforms rs) as [u |] eqn:E.
    - exists u. now apply (principal_join_sound defs conforms conforms_sub_trait).
    - unfold principal_join in E.
      rewrite (proj2 (forallb_principal_like rs) Hp) in E.
      destruct (candidates defs conforms rs) as [| c cs]; [discriminate |].
      destruct (forallb (ty_eqb c) cs); discriminate.
  Qed.

  (** The [never] step: a set has a join when the members other than
      [never], with a property [Q] of every member, have one. *)
  Lemma is_join_intro (Q : ty -> Prop) (ts : list ty) :
    ts <> [] -> Forall Q ts ->
    (forall rs, rs <> [] -> Forall (fun t => is_never t = false /\ Q t) rs ->
                exists u, join_shape defs conforms rs u) ->
    exists u, is_join defs conforms ts u.
  Proof.
    intros Hne HQ H.
    destruct (drop_never ts) as [| r rs] eqn:E.
    - exists TNever. apply J_never; [exact Hne | now apply drop_never_nil].
    - destruct (H (r :: rs)) as [u Hu]; [discriminate | | exists u; apply J_shape; now rewrite E].
      rewrite <- E. apply Forall_forall. intros t Ht. split.
      + exact (proj1 (Forall_forall _ _) (drop_never_not_never ts) t Ht).
      + exact (proj1 (Forall_forall _ _) (Forall_drop_never Q ts HQ) t Ht).
  Qed.

  (** Field lists below the field list [Fs], where each field type of
      [Fs] has the property of the induction ([IH]), have a join. *)
  Lemma fields_join_of_upper_bound (Fs : list (string * ty)) :
    Forall (fun F => has_var (snd F) = false ->
                     forall ts, ts <> [] -> Forall (fun t => sub t (snd F) = true) ts ->
                     exists u, is_join defs conforms ts u) Fs ->
    Forall (fun F => has_var (snd F) = false) Fs ->
    forall fss, fss <> [] -> Forall (fun fs => fields_forall2b sub fs Fs = true) fss ->
    exists gs, fields_join defs conforms fss gs.
  Proof.
    induction 1 as [| [x E] Fs IHE _ IH]; intros HFs fss Hne Hfss.
    - (* Below the empty field list, every field list is empty. *)
      exists []. apply FJ_nil. eapply Forall_impl; [| exact Hfss].
      intros [| [y s] fs] H; [reflexivity | discriminate H].
    - inversion HFs as [| ? ? HE HFs']; subst.
      (* Every field list starts with [x], at a type below [E]. *)
      destruct (all_some_forall (as_field x)
                  (fun p => sub (fst p) E = true /\ fields_forall2b sub (snd p) Fs = true)
                  fss) as [ps [Hps HC]].
      { eapply Forall_impl; [| exact Hfss].
        intros [| [y s] fs] H; cbn [fields_forall2b] in H; [discriminate |].
        apply andb_prop in H as [H Hrest]. apply andb_prop in H as [Hxy Hs].
        apply String.eqb_eq in Hxy as ->.
        exists (s, fs). split; [exact (as_field_cons x (s, fs)) | auto]. }
      pose proof (all_some_inv (as_field x) (fun p => (x, fst p) :: snd p)
                    (as_field_inv x) fss ps Hps) as ->.
      assert (Hps' : ps <> []) by (intros ->; now apply Hne).
      destruct (IHE HE (map fst ps)) as [u Hu].
      { intros Hm. apply map_eq_nil in Hm. contradiction. }
      { apply Forall_map. eapply Forall_impl; [| exact HC]. now intros p [Hp _]. }
      destruct (IH HFs' (map snd ps)) as [gs Hgs].
      { intros Hm. apply map_eq_nil in Hm. contradiction. }
      { apply Forall_map. eapply Forall_impl; [| exact HC]. now intros p [_ Hp]. }
      exists ((x, u) :: gs). now apply FJ_cons.
  Qed.

  Theorem join_of_upper_bound (P : ty) :
    has_var P = false ->
    forall ts, ts <> [] -> Forall (fun t => sub t P = true) ts ->
    exists u, is_join defs conforms ts u.
  Proof.
    induction P as [| | | | | n | n | n | n E IH | E IH | E1 E2 IH1 IH2
                    | Fs IH | x | c | x];
      intros HP ts Hne Hts;
      (* No variable: a size is a numeral. *)
      repeat match goal with n : size |- _ =>
               destruct n as [n | v]; [| unfold has_var in HP; simpl in HP;
                                         try discriminate HP;
                                         rewrite orb_true_r in HP; discriminate HP]
             end;
      try (unfold has_var in HP; simpl in HP; discriminate HP);
      apply (is_join_intro _ ts Hne Hts); intros rs Hne' Hrs.
    (* [int], [uint], [bool]: every member is that type. *)
    1: exists TInt; apply JS_int; [exact Hne' |];
       eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; cbv beta;
       now apply below_int.
    1: exists TUInt; apply JS_uint; [exact Hne' |];
       eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; cbv beta;
       now apply below_uint.
    1: exists TBool; apply JS_bool; [exact Hne' |];
       eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; cbv beta;
       now apply below_bool.
    (* [never]: no member other than [never] is below it. *)
    2: destruct rs as [| r rs]; [contradiction |];
       inversion Hrs as [| ? ? [Hn Hs] _]; exfalso; exact (below_never r Hn Hs).
    (* Principal-like: the join always exists. *)
    1, 9, 10: apply principal_join_exists; [exact Hne' |];
      eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs];
      (eapply below_principal_like; [| exact Hn | exact Hs]); reflexivity.
    (* Buffers and strings: the largest bound. *)
    1: destruct (all_some_forall as_buff (fun _ => True) rs) as [ns [Hns _]];
       [ eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; now apply (below_buff n)
       | pose proof (all_some_inv as_buff (fun n => TBuff (SLit n)) as_buff_inv
                       rs ns Hns) as ->;
         exists (TBuff (SLit (max_bound ns))); apply JS_buff; intros ->; now apply Hne' ].
    1: destruct (all_some_forall as_ascii (fun _ => True) rs) as [ns [Hns _]];
       [ eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; now apply (below_ascii n)
       | pose proof (all_some_inv as_ascii (fun n => TAscii (SLit n)) as_ascii_inv
                       rs ns Hns) as ->;
         exists (TAscii (SLit (max_bound ns))); apply JS_ascii; intros ->; now apply Hne' ].
    1: destruct (all_some_forall as_utf8 (fun _ => True) rs) as [ns [Hns _]];
       [ eapply Forall_impl; [| exact Hrs]; intros r [Hn Hs]; now apply (below_utf8 n)
       | pose proof (all_some_inv as_utf8 (fun n => TUtf8 (SLit n)) as_utf8_inv
                       rs ns Hns) as ->;
         exists (TUtf8 (SLit (max_bound ns))); apply JS_utf8; intros ->; now apply Hne' ].
    - (* Lists: the largest bound, and the join of the element types. *)
      destruct (all_some_forall as_list (fun p => sub (snd p) E = true) rs)
        as [ps [Hps HE]].
      { eapply Forall_impl; [| exact Hrs]. intros r [Hn Hs]. now apply (below_list n). }
      pose proof (all_some_inv as_list (fun p => TList (SLit (fst p)) (snd p))
                    as_list_inv rs ps Hps) as ->.
      assert (Hps' : ps <> []) by (intros ->; now apply Hne').
      destruct (IH HP (map snd ps)) as [e He].
      { intros Hm. apply map_eq_nil in Hm. contradiction. }
      { now apply Forall_map. }
      exists (TList (SLit (max_bound (map fst ps))) e). now apply JS_list.
    - (* Optionals: the join of the contents. *)
      destruct (all_some_forall as_optional (fun u => sub u E = true) rs)
        as [us [Hus HE]].
      { eapply Forall_impl; [| exact Hrs]. intros r [Hn Hs]. now apply below_optional. }
      pose proof (all_some_inv as_optional TOptional as_optional_inv rs us Hus) as ->.
      assert (Hus' : us <> []) by (intros ->; now apply Hne').
      destruct (IH HP us Hus' HE) as [e He].
      exists (TOptional e). now apply JS_optional.
    - (* Responses: the joins of the two sides. *)
      apply orb_false_iff in HP as [HP1 HP2].
      destruct (all_some_forall as_response
                  (fun p => sub (fst p) E1 = true /\ sub (snd p) E2 = true) rs)
        as [ps [Hps HE]].
      { eapply Forall_impl; [| exact Hrs]. intros r [Hn Hs]. now apply below_response. }
      pose proof (all_some_inv as_response (fun p => TResponse (fst p) (snd p))
                    as_response_inv rs ps Hps) as ->.
      assert (Hps' : ps <> []) by (intros ->; now apply Hne').
      destruct (IH1 HP1 (map fst ps)) as [a Ha].
      { intros Hm. apply map_eq_nil in Hm. contradiction. }
      { apply Forall_map. eapply Forall_impl; [| exact HE]. now intros p [Hp _]. }
      destruct (IH2 HP2 (map snd ps)) as [b Hb].
      { intros Hm. apply map_eq_nil in Hm. contradiction. }
      { apply Forall_map. eapply Forall_impl; [| exact HE]. now intros p [_ Hp]. }
      exists (TResponse a b). now apply JS_response.
    - (* Tuples: field by field. *)
      destruct (all_some_forall as_tuple (fun fs => fields_forall2b sub fs Fs = true) rs)
        as [fss [Hfss HF]].
      { eapply Forall_impl; [| exact Hrs]. intros r [Hn Hs]. now apply below_tuple. }
      pose proof (all_some_inv as_tuple TTuple as_tuple_inv rs fss Hfss) as ->.
      assert (Hfss' : fss <> []) by (intros ->; now apply Hne').
      destruct (fields_join_of_upper_bound Fs IH (has_var_fields Fs HP) fss Hfss' HF)
        as [gs Hgs].
      exists (TTuple gs). now apply JS_tuple.
  Qed.

End UpperBound.

(** ** Meet is sound

    [meets_sound]: two types that have a common subtype that does not
    mention [never] meet. Equivalently ([no_meet_common_subtype]), when
    two types do not meet, every type below both mentions [never], as
    2.3.2 states: "Two types that do not meet have no such subtype". The
    converse fails on purpose: [never] meets every type (section Meet).

    So overloads whose parameters do not meet admit no common argument
    unless its type mentions [never], which is the case 2.6.2 reports at
    the call. With [narrow] and [wide], the contract literal type of
    [reader] is below both, so the two traits meet, as [traits_meet]
    says.

    Premises on the two types: they are closed ([has_var]), since
    overlap compares instances (2.6.2); and every trait they name is
    defined ([has_undefined_trait]), since elaboration rejects a trait
    type that names no trait. A trait type with no definition is below
    itself, and meets nothing, not even itself.

    Contracts are given by [abi]: for each contract, the signatures
    declared in its [abi.types] (value layer 5.2), or [None] for no
    deployed contract. Three hypotheses state what the soundness needs
    of the environment; each says why below. *)

(** [t] names a trait that [defs] does not define. *)
Definition has_undefined_trait (defs : trait_defs) (t : ty) : bool :=
  ty_existsb
    (fun u => match u with
              | TTrait x => match defs x with Some _ => false | None => true end
              | _ => false
              end)
    (fun _ => false)
    t.

(** In a list of signatures whose names are distinct, two signatures
    with the same name are the same. *)
Lemma same_name_eq (l : list fn_sig) (f g : fn_sig) :
  NoDup (map fs_name l) -> In f l -> In g l -> fs_name f = fs_name g -> f = g.
Proof.
  induction l as [| a l IH]; intros Hnd Hf Hg Hname; [contradiction |].
  inversion Hnd as [| ? ? Hnot Hnd']; subst.
  destruct Hf as [<- | Hf], Hg as [<- | Hg]; auto.
  - exfalso. apply Hnot. rewrite Hname. now apply in_map.
  - exfalso. apply Hnot. rewrite <- Hname. now apply in_map.
Qed.

Section MeetSound.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable abi : contract_id -> option (list fn_sig).

  (** The hypothesis of [JoinSpec] ([conforms_sub_trait]): the proof
      decides subtyping and meet with [subtypeb] and [meetb], whose
      equivalence with the relations needs it. It is a hypothesis
      because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** Conformance follows value layer 5.2, in the part that meet needs:
      a contract [c] that conforms to [x] is deployed, with signatures
      [sc], and for each function [x] requires, [sc] has a function of
      the same name whose parameter types are above the trait's, one by
      one. (5.2 also constrains the kinds and the results; meet does not
      depend on them.)

      It is a hypothesis because [conforms] and [abi] are parameters:
      the host provides both ([Host.Abi]), and nothing here says what
      they compute. Once [Host.Abi] defines conformance from [abi] by
      the rule of 5.2, this becomes a lemma there. *)
  Hypothesis conforms_abi : forall c x, conforms c x = true ->
    exists sc sx, abi c = Some sc /\ defs x = Some sx /\
      forall f, In f sx -> exists g, In g sc /\ fs_name g = fs_name f /\
        Forall2 (subtype defs conforms) (fs_params f) (fs_params g).

  (** A deployed contract declares each public or read-only function
      once, and their parameter types are closed: interface types have
      no type or size variable (2.3.4, 2.3.5).

      It is a hypothesis because [abi] is a parameter, provided by the
      host from deployed contracts. It holds of every contract that
      passed the static checks of chapter 5 (distinct function names;
      interface types). It becomes a lemma once [Host.Abi] builds
      [abi] from checked contracts. *)
  Hypothesis abi_wf : forall c sc, abi c = Some sc ->
    NoDup (map fs_name sc) /\
    Forall (fun g => Forall (fun q => has_var q = false) (fs_params g)) sc.

  (** A trait requires each function once, and its parameter types are
      closed: a trait signature has interface types (2.4.1).

      It is a hypothesis because [defs] is a parameter: elaboration
      builds it from [define-trait] forms, and the host provides the
      traits of other contracts. [Typing.Elaborate] proves it of the
      traits it builds ([trait_defs_wf], with [sigs_wf] the same
      property), given that it holds of the host's. *)
  Hypothesis defs_wf : forall x sx, defs x = Some sx ->
    NoDup (map fs_name sx) /\
    Forall (fun f => Forall (fun p => has_var p = false) (fs_params f)) sx.

  Local Abbreviation sub := (subtypeb defs conforms).

  (** *** Traits that one contract or one trait can implement meet *)

  (** Parameter types below the same closed types have a join, position
      by position. *)
  Lemma params_join_common (ps Ps : list ty) :
    Forall2 (subtype defs conforms) ps Ps ->
    forall qs, Forall2 (subtype defs conforms) qs Ps ->
    Forall (fun P => has_var P = false) Ps -> params_join defs conforms ps qs.
  Proof.
    unfold params_join.
    induction 1 as [| p P ps Ps HpP _ IH]; intros qs Hq HPs.
    - inversion Hq; subst. constructor.
    - inversion Hq as [| q P' qs' Ps' HqP Hrest]; subst.
      inversion HPs as [| ? ? HP HPs']; subst.
      constructor; [| now apply IH].
      apply (join_of_upper_bound defs conforms conforms_sub_trait P HP);
        [discriminate |].
      apply (subtypeb_spec defs conforms conforms_sub_trait) in HpP, HqP.
      repeat constructor; assumption.
  Qed.

  Lemma Forall2_subtype_refl (l : list ty) : Forall2 (subtype defs conforms) l l.
  Proof. induction l; constructor; [apply ST_refl | assumption]. Qed.

  (** Two traits that one contract conforms to meet: a function both
      require is one function of the contract, whose parameter types
      are above both. *)
  Lemma traits_meet_conforms (c : contract_id) (x y : trait_id) :
    conforms c x = true -> conforms c y = true -> traits_meet defs conforms x y.
  Proof.
    intros Hx Hy.
    destruct (conforms_abi c x Hx) as (sc & sx & Hc & Hdx & Hix).
    destruct (conforms_abi c y Hy) as (sc' & sy & Hc' & Hdy & Hiy).
    rewrite Hc in Hc'. injection Hc' as <-.
    destruct (abi_wf c sc Hc) as [Hnd Hcl].
    exists sx, sy. split; [exact Hdx | split; [exact Hdy |]].
    intros f g Hf Hg Hname.
    destruct (Hix f Hf) as (gf & Hgf & Hnf & Hpf).
    destruct (Hiy g Hg) as (gg & Hgg & Hng & Hpg).
    assert (gg = gf) as ->
      by (apply (same_name_eq sc); [exact Hnd | exact Hgg | exact Hgf | congruence]).
    apply (params_join_common _ (fs_params gf) Hpf _ Hpg).
    rewrite Forall_forall in Hcl. now apply Hcl.
  Qed.

  (** Two traits that one trait is a sub-trait of meet: a function both
      require is one function of that trait, with the same signature in
      both. *)
  Lemma traits_meet_sub_trait (z x y : trait_id) :
    sub_trait defs z x = true -> sub_trait defs z y = true ->
    traits_meet defs conforms x y.
  Proof.
    rewrite !sub_trait_spec.
    intros (sz & sx & Hz & Hx & Hzx) (sz' & sy & Hz' & Hy & Hzy).
    rewrite Hz in Hz'. injection Hz' as <-.
    destruct (defs_wf z sz Hz) as [Hnd Hcl].
    exists sx, sy. split; [exact Hx | split; [exact Hy |]].
    intros f g Hf Hg Hname.
    assert (g = f) as ->
      by (apply (same_name_eq sz);
          [exact Hnd | now apply Hzy | now apply Hzx | congruence]).
    apply (params_join_common _ (fs_params f) (Forall2_subtype_refl _) _
             (Forall2_subtype_refl _)).
    rewrite Forall_forall in Hcl. now apply Hcl, Hzx.
  Qed.

  (** *** Above a type, the shape of that type

      The types above a given type [u]: those of its shape, with
      components above its components, and for a principal-like [u],
      [principal] and the traits it implements. Closed types only: a
      variable is above only itself. *)

  Local Ltac above :=
    let s := fresh "s" in
    intros s; destruct s; repeat match goal with n : size |- _ => destruct n end;
    intros;
    match goal with H : subtypeb _ _ _ _ = true |- _ =>
      cbn [subtypeb] in H;
      (apply orb_true_iff in H as [H | H];
       [ apply ty_eqb_true in H; inversion H; subst | ])
    end;
    try discriminate;
    try (unfold has_var in *; simpl in *; discriminate).

  Lemma above_int : forall s, sub TInt s = true -> s = TInt.
  Proof. above. reflexivity. Qed.

  Lemma above_uint : forall s, sub TUInt s = true -> s = TUInt.
  Proof. above. reflexivity. Qed.

  Lemma above_bool : forall s, sub TBool s = true -> s = TBool.
  Proof. above. reflexivity. Qed.

  Lemma above_principal : forall s, sub TPrincipal s = true -> s = TPrincipal.
  Proof. above. reflexivity. Qed.

  Lemma above_buff (k : size) : forall s, has_var s = false ->
    sub (TBuff k) s = true -> exists m, s = TBuff (SLit m).
  Proof. above; eexists; reflexivity. Qed.

  Lemma above_ascii (k : size) : forall s, has_var s = false ->
    sub (TAscii k) s = true -> exists m, s = TAscii (SLit m).
  Proof. above; eexists; reflexivity. Qed.

  Lemma above_utf8 (k : size) : forall s, has_var s = false ->
    sub (TUtf8 k) s = true -> exists m, s = TUtf8 (SLit m).
  Proof. above; eexists; reflexivity. Qed.

  Lemma above_list (k : size) (e : ty) : forall s, has_var s = false ->
    sub (TList k e) s = true ->
    exists m E, s = TList (SLit m) E /\ sub e E = true.
  Proof.
    above; do 2 eexists; split; try reflexivity.
    - apply subtypeb_refl.
    - match goal with H : _ && _ = true |- _ => now apply andb_prop in H as [_ H] end.
  Qed.

  Lemma above_optional (e : ty) : forall s,
    sub (TOptional e) s = true -> exists E, s = TOptional E /\ sub e E = true.
  Proof.
    above; eexists; split; try reflexivity; [apply subtypeb_refl | assumption].
  Qed.

  Lemma above_response (e1 e2 : ty) : forall s,
    sub (TResponse e1 e2) s = true ->
    exists E1 E2, s = TResponse E1 E2 /\ sub e1 E1 = true /\ sub e2 E2 = true.
  Proof.
    above; do 2 eexists; split; try reflexivity.
    - split; apply subtypeb_refl.
    - match goal with H : _ && _ = true |- _ => now apply andb_prop in H end.
  Qed.

  Lemma above_tuple (us : list (string * ty)) : forall s,
    sub (TTuple us) s = true ->
    exists Fs, s = TTuple Fs /\ fields_forall2b sub us Fs = true.
  Proof.
    above; eexists; split; try reflexivity.
    - apply fields_forall2b_refl, subtypeb_refl.
    - assumption.
  Qed.

  Lemma above_trait (z : trait_id) : forall s,
    sub (TTrait z) s = true ->
    s = TPrincipal \/ s = TTrait z \/ exists y, s = TTrait y /\ sub_trait defs z y = true.
  Proof. above; first [now left | now (right; left) | right; right; eauto]. Qed.

  Lemma above_contract (c : contract_id) : forall s,
    sub (TContract c) s = true ->
    s = TPrincipal \/ s = TContract c \/ exists y, s = TTrait y /\ conforms c y = true.
  Proof. above; first [now left | now (right; left) | right; right; eauto]. Qed.

  Lemma above_var (x : string) : forall s, sub (TVar x) s = true -> s = TVar x.
  Proof. above. reflexivity. Qed.

  (** *** Soundness *)

  (** Unfold the structural predicates and split them over the
      components of a type. *)
  Local Ltac flatten :=
    unfold has_never, has_var, has_undefined_trait in *; simpl in *;
    repeat match goal with H : _ || _ = false |- _ =>
             apply orb_false_iff in H as [? ?] end.

  (** On the decision procedures, by induction on the common subtype:
      its shape fixes the shapes of [s] and [t] (the [above_] lemmas),
      and their components meet by induction. *)
  Lemma meetb_common_subtype (u : ty) :
    has_never u = false ->
    forall s t, has_var s = false -> has_var t = false ->
    has_undefined_trait defs s = false -> has_undefined_trait defs t = false ->
    sub u s = true -> sub u t = true -> meetb defs conforms s t = true.
  Proof.
    induction u as [| | | | | k | k | k | k e IH | e IH | e1 e2 IH1 IH2
                    | us IH | z | c | x];
      intros Hn s t Hvs Hvt Hds Hdt Hs Ht.
    - apply above_int in Hs, Ht. now subst.
    - apply above_uint in Hs, Ht. now subst.
    - apply above_bool in Hs, Ht. now subst.
    - apply above_principal in Hs, Ht. now subst.
    - (* [never] is excluded. *)
      unfold has_never in Hn. simpl in Hn. discriminate Hn.
    - destruct (above_buff k s Hvs Hs) as [m ->].
      destruct (above_buff k t Hvt Ht) as [m' ->]. reflexivity.
    - destruct (above_ascii k s Hvs Hs) as [m ->].
      destruct (above_ascii k t Hvt Ht) as [m' ->]. reflexivity.
    - destruct (above_utf8 k s Hvs Hs) as [m ->].
      destruct (above_utf8 k t Hvt Ht) as [m' ->]. reflexivity.
    - destruct (above_list k e s Hvs Hs) as (m & E & -> & HE).
      destruct (above_list k e t Hvt Ht) as (m' & E' & -> & HE').
      flatten. apply IH; assumption.
    - destruct (above_optional e s Hs) as (E & -> & HE).
      destruct (above_optional e t Ht) as (E' & -> & HE').
      flatten. apply IH; assumption.
    - destruct (above_response e1 e2 s Hs) as (E1 & E2 & -> & HE1 & HE2).
      destruct (above_response e1 e2 t Ht) as (E1' & E2' & -> & HE1' & HE2').
      flatten. apply andb_true_intro. split; [apply IH1 | apply IH2]; assumption.
    - (* Tuples: field by field. *)
      destruct (above_tuple us s Hs) as (Fs & -> & HF).
      destruct (above_tuple us t Ht) as (Gs & -> & HG).
      clear Hs Ht. flatten. revert Fs Gs Hvs Hvt Hds Hdt HF HG Hn.
      induction IH as [| [x e] us He _ IHus];
        intros [| [y E] Fs] [| [w E'] Gs] Hvs Hvt Hds Hdt HF HG Hn;
        cbn [fields_forall2b] in HF, HG |- *; try discriminate; [reflexivity |].
      simpl in Hvs, Hvt, Hds, Hdt, Hn.
      repeat match goal with H : _ || _ = false |- _ =>
               apply orb_false_iff in H as [? ?] end.
      apply andb_prop in HF as [HF HFs]. apply andb_prop in HF as [Hxy HeE].
      apply andb_prop in HG as [HG HGs]. apply andb_prop in HG as [Hxw HeE'].
      apply String.eqb_eq in Hxy as <-. apply String.eqb_eq in Hxw as <-.
      rewrite String.eqb_refl. cbn [andb].
      apply andb_true_intro. split; [apply He | apply IHus]; assumption.
    - (* A trait type: [principal], or a trait it is a sub-trait of,
         itself included, since it is defined. *)
      assert (Hup : forall r, has_undefined_trait defs r = false ->
                    sub (TTrait z) r = true ->
                    r = TPrincipal \/ exists a, r = TTrait a /\ sub_trait defs z a = true).
      { intros r Hd Hr. destruct (above_trait z r Hr) as [-> | [-> | (a & -> & Ha)]].
        - now left.
        - right. exists z. split; [reflexivity |].
          unfold has_undefined_trait in Hd. simpl in Hd.
          destruct (defs z) as [sz |] eqn:E; [| discriminate Hd].
          exact (sub_trait_refl defs z sz E).
        - right. eauto. }
      destruct (Hup s Hds Hs) as [-> | (a & -> & Ha)],
               (Hup t Hdt Ht) as [-> | (b & -> & Hb)]; try reflexivity.
      cbn [meetb]. apply (traits_meetb_spec defs conforms conforms_sub_trait).
      exact (traits_meet_sub_trait z a b Ha Hb).
    - (* A contract literal: [principal], itself, or a trait it conforms
         to. *)
      destruct (above_contract c s Hs) as [-> | [-> | (a & -> & Ha)]],
               (above_contract c t Ht) as [-> | [-> | (b & -> & Hb)]];
        cbn [meetb]; try reflexivity; try assumption.
      + now destruct (contract_id_eq_dec c c).
      + apply (traits_meetb_spec defs conforms conforms_sub_trait).
        exact (traits_meet_conforms c a b Ha Hb).
    - (* A type variable is above only itself, which is not closed. *)
      apply above_var in Hs. subst. unfold has_var in Hvs. simpl in Hvs.
      discriminate Hvs.
  Qed.

  Theorem meets_sound (u s t : ty) :
    has_never u = false ->
    has_var s = false -> has_var t = false ->
    has_undefined_trait defs s = false -> has_undefined_trait defs t = false ->
    subtype defs conforms u s -> subtype defs conforms u t ->
    meets defs conforms s t.
  Proof.
    intros Hn Hvs Hvt Hds Hdt Hs Ht.
    apply (meetb_spec defs conforms conforms_sub_trait).
    apply (meetb_common_subtype u Hn); auto;
      now apply (subtypeb_spec defs conforms conforms_sub_trait).
  Qed.

  (** The contrapositive, in the words of the definition: when two
      closed types do not meet, every type below both mentions
      [never]. *)
  Corollary no_meet_common_subtype (s t : ty) :
    has_var s = false -> has_var t = false ->
    has_undefined_trait defs s = false -> has_undefined_trait defs t = false ->
    ~ meets defs conforms s t ->
    forall u, subtype defs conforms u s -> subtype defs conforms u t ->
              has_never u = true.
  Proof.
    intros Hvs Hvt Hds Hdt Hm u Hs Ht.
    destruct (has_never u) eqn:E; [reflexivity |].
    exfalso. apply Hm. now apply (meets_sound u).
  Qed.

End MeetSound.

(** ** Meet and the join

    "Outside the principal-like types [meet] is exactly the condition
    under which [lub] is defined" (2.3.2). [meets_iff_join] proves it
    for closed types that contain no principal-like type at any depth
    ([has_principal_like]). That is how "outside the principal-like
    types" is read here: not only types that are not principal-like
    themselves, but types that contain none. [(optional (trait X))] and
    [(optional (trait Y))] have the join [(optional principal)], and
    meet only when [(trait X)] and [(trait Y)] do.

    One direction holds of every closed type ([meets_join]): two types
    that meet have a closed common upper bound ([meets_upper_bound]),
    so a join ([join_of_upper_bound]). The other needs the premise: two
    traits that no contract can implement have the join [principal],
    and do not meet. Its proof goes through the join as an upper bound
    ([join_upper_bound]): by induction on an upper bound, two types
    below it, with no principal-like type inside, meet
    ([below_meets]). *)

Definition has_principal_like (t : ty) : bool :=
  ty_existsb principal_like (fun _ => false) t.

(** Unfold the structural predicates and split them over the components
    of a type. *)
Local Ltac split_preds :=
  unfold has_var, has_principal_like in *; simpl in *;
  repeat match goal with H : _ || _ = false |- _ =>
           apply orb_false_iff in H as [? ?] end.

Lemma no_principal_like_head (t : ty) :
  has_principal_like t = false -> principal_like t = false.
Proof. unfold has_principal_like. destruct t; simpl; auto. Qed.

Section MeetJoin.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** The hypothesis of [JoinSpec] ([conforms_sub_trait]):
      [join_of_upper_bound] and [subtypeb_spec] need it. It is a
      hypothesis because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation sub := (subtypeb defs conforms).

  (** *** Types that meet have a join *)

  (** Each rule of [meets] names an upper bound: the larger bound and
      the components' upper bounds for a shape, the other type next to
      [never], and among principal-like types, the trait or [principal]
      above both. *)
  Lemma meets_upper_bound (s t : ty) :
    meets defs conforms s t -> has_var s = false -> has_var t = false ->
    exists P, has_var P = false /\
              subtype defs conforms s P /\ subtype defs conforms t P.
  Proof.
    revert s t.
    apply (meets_mut defs conforms
      (fun s t _ => has_var s = false -> has_var t = false ->
         exists P, has_var P = false /\
                   subtype defs conforms s P /\ subtype defs conforms t P)
      (fun fs gs _ => has_var (TTuple fs) = false -> has_var (TTuple gs) = false ->
         exists hs, has_var (TTuple hs) = false /\
                    fields_subtype defs conforms fs hs /\
                    fields_subtype defs conforms gs hs)).
    - (* [never] on the left: the other type. *)
      intros t _ Ht. exists t. repeat split; [exact Ht | apply ST_never | apply ST_refl].
    - intros t Ht _. exists t. repeat split; [exact Ht | apply ST_refl | apply ST_never].
    - intros _ _. exists TInt. repeat split; apply ST_refl.
    - intros _ _. exists TUInt. repeat split; apply ST_refl.
    - intros _ _. exists TBool. repeat split; apply ST_refl.
    - (* Buffers and strings: the larger bound. *)
      intros n m _ _. exists (TBuff (SLit (N.max n m))).
      repeat split; apply ST_buff; lia.
    - intros n m _ _. exists (TAscii (SLit (N.max n m))).
      repeat split; apply ST_ascii; lia.
    - intros n m _ _. exists (TUtf8 (SLit (N.max n m))).
      repeat split; apply ST_utf8; lia.
    - (* Lists, optionals and responses: the components' upper bounds. *)
      intros n m s t _ IH Hvs Hvt. split_preds.
      edestruct IH as (P & HP & HsP & HtP); [eassumption | eassumption |].
      exists (TList (SLit (N.max n m)) P).
      split; [simpl; exact HP | split; apply ST_list; auto; lia].
    - intros s t _ IH Hvs Hvt. split_preds.
      edestruct IH as (P & HP & HsP & HtP); [eassumption | eassumption |].
      exists (TOptional P). split; [simpl; exact HP | split; now apply ST_optional].
    - intros s1 s2 t1 t2 _ IH1 _ IH2 Hvs Hvt. split_preds.
      edestruct IH1 as (P1 & HP1 & HsP1 & HtP1); [eassumption | eassumption |].
      edestruct IH2 as (P2 & HP2 & HsP2 & HtP2); [eassumption | eassumption |].
      exists (TResponse P1 P2).
      split; [simpl; now rewrite HP1, HP2 | split; now apply ST_response].
    - (* Tuples: field by field. *)
      intros fs gs _ IH Hvs Hvt.
      destruct (IH Hvs Hvt) as (hs & Hh & Hfs & Hgs).
      exists (TTuple hs). split; [exact Hh | split; now apply ST_tuple].
    - (* Principal-like types: [principal], or the trait. *)
      intros t Hp _ _. exists TPrincipal. split; [reflexivity | split; [apply ST_refl |]].
      destruct t; try discriminate Hp;
        first [apply ST_refl | apply ST_contract_principal | apply ST_trait_principal].
    - intros t Hp _ _. exists TPrincipal. split; [reflexivity | split; [| apply ST_refl]].
      destruct t; try discriminate Hp;
        first [apply ST_refl | apply ST_contract_principal | apply ST_trait_principal].
    - intros c _ _. exists (TContract c). repeat split; apply ST_refl.
    - intros c x Hc _ _. exists (TTrait x).
      split; [reflexivity | split; [now apply ST_contract_trait | apply ST_refl]].
    - intros x c Hc _ _. exists (TTrait x).
      split; [reflexivity | split; [apply ST_refl | now apply ST_contract_trait]].
    - intros x y _ _ _. exists TPrincipal.
      split; [reflexivity | split; apply ST_trait_principal].
    - intros _ _. exists []. split; [reflexivity | split; constructor].
    - intros x s t fs gs _ IH _ IHfs Hvs Hvt. split_preds.
      edestruct IH as (P & HP & HsP & HtP); [eassumption | eassumption |].
      edestruct IHfs as (hs & Hh & Hfs & Hgs); [eassumption | eassumption |].
      exists ((x, P) :: hs).
      split; [simpl; now rewrite HP, Hh | split; now apply FS_cons].
  Qed.

  Theorem meets_join (s t : ty) :
    has_var s = false -> has_var t = false ->
    meets defs conforms s t -> exists u, is_join defs conforms [s; t] u.
  Proof.
    intros Hvs Hvt Hm.
    destruct (meets_upper_bound s t Hm Hvs Hvt) as (P & HP & Hs & Ht).
    apply (join_of_upper_bound defs conforms conforms_sub_trait P HP); [discriminate |].
    apply (subtypeb_spec defs conforms conforms_sub_trait) in Hs, Ht.
    repeat constructor; assumption.
  Qed.

  (** *** Types below an upper bound meet *)

  (** A closed type other than [never] is not below a type whose head
      has a variable: only that type itself is. *)
  Lemma below_open (P r : ty) :
    has_var r = false -> is_never r = false -> sub r P = true ->
    match P with
    | TBuff (SVar _) | TAscii (SVar _) | TUtf8 (SVar _) | TList (SVar _) _
    | TVar _ => False
    | _ => True
    end.
  Proof.
    intros Hv Hn Hs.
    destruct P; repeat match goal with n : size |- _ => destruct n end; try exact I;
      destruct r; repeat match goal with n : size |- _ => destruct n end;
      try discriminate Hn;
      cbn [subtypeb] in Hs; apply orb_true_iff in Hs as [Hs | Hs]; try discriminate Hs;
      apply ty_eqb_true in Hs; inversion Hs; subst;
      unfold has_var in Hv; simpl in Hv; discriminate Hv.
  Qed.

  (** By induction on the upper bound [P]: [never] meets every type;
      otherwise both types have the shape of [P] (the [below_] lemmas),
      and their components meet by induction. A principal-like [P] has
      only principal-like types below it, other than [never], which the
      premises exclude. *)
  Lemma below_meets (P : ty) :
    forall s t, has_var s = false -> has_var t = false ->
    has_principal_like s = false -> has_principal_like t = false ->
    sub s P = true -> sub t P = true -> meets defs conforms s t.
  Proof.
    induction P as [| | | | | n | n | n | n E IH | E IH | E1 E2 IH1 IH2
                    | Fs IH | x | c | x];
      intros s t Hvs Hvt Hps Hpt Hs Ht;
      (* [never] on either side. *)
      (destruct (is_never s) eqn:Ens;
       [destruct s; try discriminate Ens; apply M_never_l |]);
      (destruct (is_never t) eqn:Ent;
       [destruct t; try discriminate Ent; apply M_never_r |]);
      (* A variable in [P]: nothing closed is below it. *)
      repeat match goal with n : size |- _ =>
               destruct n as [n | v];
               [| exfalso; exact (below_open _ s Hvs Ens Hs)]
             end;
      try (exfalso; exact (below_open _ s Hvs Ens Hs)).
    - rewrite (below_int defs conforms s Ens Hs), (below_int defs conforms t Ent Ht).
      apply M_int.
    - rewrite (below_uint defs conforms s Ens Hs), (below_uint defs conforms t Ent Ht).
      apply M_uint.
    - rewrite (below_bool defs conforms s Ens Hs), (below_bool defs conforms t Ent Ht).
      apply M_bool.
    - (* [principal]: only principal-like types are below it. *)
      exfalso. apply no_principal_like_head in Hps.
      rewrite (below_principal_like defs conforms TPrincipal eq_refl s Ens Hs) in Hps.
      discriminate Hps.
    - exfalso. exact (below_never defs conforms s Ens Hs).
    - destruct (below_buff defs conforms n s Ens Hs) as [ns [Hns _]].
      destruct (below_buff defs conforms n t Ent Ht) as [nt [Hnt _]].
      apply as_buff_inv in Hns, Hnt. subst. apply M_buff.
    - destruct (below_ascii defs conforms n s Ens Hs) as [ns [Hns _]].
      destruct (below_ascii defs conforms n t Ent Ht) as [nt [Hnt _]].
      apply as_ascii_inv in Hns, Hnt. subst. apply M_ascii.
    - destruct (below_utf8 defs conforms n s Ens Hs) as [ns [Hns _]].
      destruct (below_utf8 defs conforms n t Ent Ht) as [nt [Hnt _]].
      apply as_utf8_inv in Hns, Hnt. subst. apply M_utf8.
    - destruct (below_list defs conforms n E s Ens Hs) as [p [Hp HpE]].
      destruct (below_list defs conforms n E t Ent Ht) as [q [Hq HqE]].
      apply as_list_inv in Hp, Hq. subst. clear Hs Ht.
      apply M_list. split_preds. apply IH; assumption.
    - destruct (below_optional defs conforms E s Ens Hs) as [u [Hu HuE]].
      destruct (below_optional defs conforms E t Ent Ht) as [w [Hw HwE]].
      apply as_optional_inv in Hu, Hw. subst. clear Hs Ht.
      apply M_optional. split_preds. apply IH; assumption.
    - destruct (below_response defs conforms E1 E2 s Ens Hs) as [p [Hp [Hp1 Hp2]]].
      destruct (below_response defs conforms E1 E2 t Ent Ht) as [q [Hq [Hq1 Hq2]]].
      apply as_response_inv in Hp, Hq. subst. clear Hs Ht.
      split_preds. apply M_response; [apply IH1 | apply IH2]; assumption.
    - (* Tuples: field by field. *)
      destruct (below_tuple defs conforms Fs s Ens Hs) as [fs [Hfs HF]].
      destruct (below_tuple defs conforms Fs t Ent Ht) as [gs [Hgs HG]].
      apply as_tuple_inv in Hfs, Hgs. subst. clear Hs Ht.
      apply M_tuple. split_preds.
      revert fs gs Hvs Hvt Hps Hpt HF HG.
      induction IH as [| [x E] Fs HE _ IHFs];
        intros [| [y e] fs] [| [w e'] gs] Hvs Hvt Hps Hpt HF HG;
        cbn [fields_forall2b] in HF, HG; try discriminate; [apply FM_nil |].
      simpl in Hvs, Hvt, Hps, Hpt.
      repeat match goal with H : _ || _ = false |- _ =>
               apply orb_false_iff in H as [? ?] end.
      apply andb_prop in HF as [HF HFs]. apply andb_prop in HF as [Hyx HeE].
      apply andb_prop in HG as [HG HGs]. apply andb_prop in HG as [Hwx HeE'].
      apply String.eqb_eq in Hyx as ->. apply String.eqb_eq in Hwx as ->.
      apply FM_cons; [apply HE | apply IHFs]; assumption.
    - exfalso. apply no_principal_like_head in Hps.
      rewrite (below_principal_like defs conforms (TTrait x) eq_refl s Ens Hs) in Hps.
      discriminate Hps.
    - exfalso. apply no_principal_like_head in Hps.
      rewrite (below_principal_like defs conforms (TContract c) eq_refl s Ens Hs) in Hps.
      discriminate Hps.
  Qed.

  (** *** Meet is the join, outside the principal-like types *)

  Theorem meets_iff_join (s t : ty) :
    has_var s = false -> has_var t = false ->
    has_principal_like s = false -> has_principal_like t = false ->
    meets defs conforms s t <-> exists u, is_join defs conforms [s; t] u.
  Proof.
    intros Hvs Hvt Hps Hpt. split; [now apply meets_join |].
    intros [u Hu]. apply join_upper_bound in Hu.
    inversion Hu as [| ? ? Hs Hrest]; subst.
    inversion Hrest as [| ? ? Ht _]; subst.
    apply (below_meets u); auto; now apply (subtypeb_spec defs conforms conforms_sub_trait).
  Qed.

End MeetJoin.

(** ** The weak order

    The join is not least under [<:]: two distinct equivalent traits join
    to [principal], which is below neither, although each trait is above
    both. "Least" in 2.6.2 is read "the way [lub] is", and the order that
    reading uses is a weaker one, [≤w] ([subwb]): subtyping with all the
    principal-like types ([principal], the trait types and the contract
    literal types) in one class, each [≤w] every other, at any depth.

    Subtyping is included in it ([subtypeb_subwb]), it is a preorder
    ([subwb_refl], [subwb_trans]), and the join is least under it: a type
    [≤w]-above every member of a set is [≤w]-above its join
    ([join_least_w]). It needs no trait definitions and no conformance,
    since within the principal-like class every type is related to every
    other. *)

Fixpoint subwb (s t : ty) {struct s} : bool :=
  ty_eqb s t ||
  match s, t with
  | TNever, _ => true
  | TBuff (SLit n), TBuff (SLit m)
  | TAscii (SLit n), TAscii (SLit m)
  | TUtf8 (SLit n), TUtf8 (SLit m) => (n <=? m)%N
  | TList (SLit n) s', TList (SLit m) t' => (n <=? m)%N && subwb s' t'
  | TOptional s', TOptional t' => subwb s' t'
  | TResponse s1 s2, TResponse t1 t2 => subwb s1 t1 && subwb s2 t2
  | TTuple fs, TTuple gs => fields_forall2b subwb fs gs
  | _, _ => principal_like s && principal_like t
  end.

Lemma subwb_refl (t : ty) : subwb t t = true.
Proof. destruct t; cbn [subwb]; now rewrite ty_eqb_refl. Qed.

(** Field lists are related by [R'] where they are by [R], when [R]
    implies [R'] on their types. *)
Lemma fields_forall2b_impl (R R' : ty -> ty -> bool) fs :
  Forall (fun f => forall t, R (snd f) t = true -> R' (snd f) t = true) fs ->
  forall gs, fields_forall2b R fs gs = true -> fields_forall2b R' fs gs = true.
Proof.
  induction 1 as [| [x s] fs Hs _ IH]; intros [| [y t] gs]; cbn; try discriminate; auto.
  intros H. apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hxy Hst].
  cbn [snd] in Hs. rewrite Hxy, (Hs t Hst). cbn. now apply IH.
Qed.

(** Subtyping is included in [≤w]. *)
Lemma subtypeb_subwb defs conforms (s : ty) :
  forall t, subtypeb defs conforms s t = true -> subwb s t = true.
Proof.
  induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                  | fs IH | x | c | x];
    intros t H; cbn [subtypeb] in H; cbn [subwb]; apply orb_true_iff in H as [H | H];
    try (rewrite H; reflexivity);
    apply orb_true_iff; right;
    destruct t; repeat match goal with n : size |- _ => destruct n end;
    try discriminate; try reflexivity; try exact H.
  (* Lists, optionals, responses: the components by induction. *)
  - apply andb_prop in H as [Hn H]. now rewrite Hn, (IH _ H).
  - now apply IH.
  - apply andb_prop in H as [H1 H2]. now rewrite (IH1 _ H1), (IH2 _ H2).
  (* Tuples: field by field. *)
  - refine (fields_forall2b_impl _ _ fs _ _ H).
    eapply Forall_impl; [| exact IH]. intros f Hf u. apply Hf.
Qed.

Lemma subwb_trans (s : ty) :
  forall t u, subwb s t = true -> subwb t u = true -> subwb s u = true.
Proof.
  induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                  | fs IH | x | c | x];
    intros t u Hst Htu.
  (* If [s = t] or [t = u], one of the hypotheses is the goal. *)
  all: lazymatch type of Hst with
       | subwb ?s0 _ = true => destruct (ty_eqb s0 t) eqn:Est
       end; [apply ty_eqb_true in Est as <-; exact Htu |].
  all: destruct (ty_eqb t u) eqn:Etu; [apply ty_eqb_true in Etu as <-; exact Hst |].
  (* Otherwise both steps are rules; so is their composition. *)
  all: cbn [subwb] in Hst |- *; rewrite Est, orb_false_l in Hst;
    apply orb_true_iff; right.
  (* The rule of the first step, by the head of [t]. *)
  all: destruct t; repeat match goal with n : size |- _ => destruct n end;
    try discriminate.
  (* The rule of the second step, by the head of [u]. *)
  all: cbn [subwb] in Htu; rewrite Etu, orb_false_l in Htu;
    destruct u; repeat match goal with n : size |- _ => destruct n end;
    try discriminate; try reflexivity.
  (* Compose: bounds by [lia], components by induction, tuples field by
     field. *)
  all: repeat match goal with H : _ && _ = true |- _ =>
                apply andb_prop in H as [? ?] end;
    try (apply andb_true_intro; split);
    try (rewrite N.leb_le in *; lia);
    first [ eapply IH; eassumption
          | eapply IH1; eassumption
          | eapply IH2; eassumption
          | eapply fields_forall2b_trans; eassumption ].
Qed.

(** *** Above a type of a shape

    Above a type of a shape other than the principal-like ones, a type
    has that shape, with larger bounds and components above; above a
    principal-like type, a type is principal-like. *)

Local Ltac above H :=
  apply orb_true_iff in H as [H | H];
  [ apply ty_eqb_true in H as <-
  | match goal with P : ty |- _ =>
      destruct P; repeat match goal with n : size |- _ => destruct n end;
      cbn in H; try discriminate H end ].

Lemma w_above_int (P : ty) : subwb TInt P = true -> P = TInt.
Proof. intros H. cbn [subwb] in H. above H; reflexivity. Qed.

Lemma w_above_uint (P : ty) : subwb TUInt P = true -> P = TUInt.
Proof. intros H. cbn [subwb] in H. above H; reflexivity. Qed.

Lemma w_above_bool (P : ty) : subwb TBool P = true -> P = TBool.
Proof. intros H. cbn [subwb] in H. above H; reflexivity. Qed.

Lemma w_above_buff (n : N) (P : ty) :
  subwb (TBuff (SLit n)) P = true -> exists m, P = TBuff (SLit m) /\ (n <= m)%N.
Proof.
  intros H. cbn [subwb] in H. above H; [exists n; split; [reflexivity | lia] |].
  eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_above_ascii (n : N) (P : ty) :
  subwb (TAscii (SLit n)) P = true -> exists m, P = TAscii (SLit m) /\ (n <= m)%N.
Proof.
  intros H. cbn [subwb] in H. above H; [exists n; split; [reflexivity | lia] |].
  eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_above_utf8 (n : N) (P : ty) :
  subwb (TUtf8 (SLit n)) P = true -> exists m, P = TUtf8 (SLit m) /\ (n <= m)%N.
Proof.
  intros H. cbn [subwb] in H. above H; [exists n; split; [reflexivity | lia] |].
  eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_above_list (n : N) (e P : ty) :
  subwb (TList (SLit n) e) P = true ->
  exists m E, P = TList (SLit m) E /\ (n <= m)%N /\ subwb e E = true.
Proof.
  intros H. cbn [subwb] in H.
  above H; [exists n, e; split; [reflexivity | split; [lia | apply subwb_refl]] |].
  apply andb_prop in H as [Hn H]. eexists _, _. split; [reflexivity |].
  split; [now apply N.leb_le | exact H].
Qed.

Lemma w_above_optional (e P : ty) :
  subwb (TOptional e) P = true -> exists E, P = TOptional E /\ subwb e E = true.
Proof.
  intros H. cbn [subwb] in H.
  above H; [exists e; split; [reflexivity | apply subwb_refl] |]. eauto.
Qed.

Lemma w_above_response (e1 e2 P : ty) :
  subwb (TResponse e1 e2) P = true ->
  exists E1 E2, P = TResponse E1 E2 /\ subwb e1 E1 = true /\ subwb e2 E2 = true.
Proof.
  intros H. cbn [subwb] in H.
  above H; [exists e1, e2; split; [reflexivity | split; apply subwb_refl] |].
  apply andb_prop in H as [H1 H2]. eauto.
Qed.

Lemma w_above_tuple (fs : list (string * ty)) (P : ty) :
  subwb (TTuple fs) P = true ->
  exists Gs, P = TTuple Gs /\ fields_forall2b subwb fs Gs = true.
Proof.
  intros H. cbn [subwb] in H.
  above H; [exists fs; split; [reflexivity | apply fields_forall2b_refl, subwb_refl] |].
  eauto.
Qed.

Lemma w_above_principal_like (s P : ty) :
  principal_like s = true -> subwb s P = true -> principal_like P = true.
Proof.
  intros Hs H. destruct s; try discriminate Hs; cbn [subwb] in H;
    apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H as <-; reflexivity);
    destruct P; try discriminate H; reflexivity.
Qed.

(** A field list [≤w]-below [Gs] starts as [Gs] does. *)
Lemma w_above_fields (x : string) (a : ty) (fs Gs : list (string * ty)) :
  fields_forall2b subwb ((x, a) :: fs) Gs = true ->
  exists U Gs', Gs = (x, U) :: Gs' /\ subwb a U = true /\ fields_forall2b subwb fs Gs' = true.
Proof.
  destruct Gs as [| [y U] Gs']; cbn; [discriminate |].
  intros H. apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hxy Ha].
  apply String.eqb_eq in Hxy as <-. eauto.
Qed.

(** *** Below a type of a shape

    Below a type of a shape other than the principal-like ones, a type
    other than [never] has that shape, with smaller bounds and
    components below. *)

Lemma w_below_buff (m : N) (r : ty) :
  is_never r = false -> subwb r (TBuff (SLit m)) = true ->
  exists j, r = TBuff (SLit j) /\ (j <= m)%N.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_below_ascii (m : N) (r : ty) :
  is_never r = false -> subwb r (TAscii (SLit m)) = true ->
  exists j, r = TAscii (SLit j) /\ (j <= m)%N.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_below_utf8 (m : N) (r : ty) :
  is_never r = false -> subwb r (TUtf8 (SLit m)) = true ->
  exists j, r = TUtf8 (SLit j) /\ (j <= m)%N.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma w_below_list (m : N) (E r : ty) :
  is_never r = false -> subwb r (TList (SLit m) E) = true ->
  exists j e, r = TList (SLit j) e /\ (j <= m)%N /\ subwb e E = true.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as -> ->.
    exists m, E. split; [reflexivity | split; [lia | apply subwb_refl]].
  - apply andb_prop in H as [Hn' H]. eexists _, _.
    split; [reflexivity | split; [now apply N.leb_le | exact H]].
Qed.

Lemma w_below_optional (E r : ty) :
  is_never r = false -> subwb r (TOptional E) = true ->
  exists e, r = TOptional e /\ subwb e E = true.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists E. split; [reflexivity | apply subwb_refl].
  - eauto.
Qed.

Lemma w_below_response (E1 E2 r : ty) :
  is_never r = false -> subwb r (TResponse E1 E2) = true ->
  exists e1 e2, r = TResponse e1 e2 /\ subwb e1 E1 = true /\ subwb e2 E2 = true.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as -> ->.
    exists E1, E2. split; [reflexivity | split; apply subwb_refl].
  - apply andb_prop in H as [H1 H2]. eauto.
Qed.

Lemma w_below_tuple (Us : list (string * ty)) (r : ty) :
  is_never r = false -> subwb r (TTuple Us) = true ->
  exists gs, r = TTuple gs /\ fields_forall2b subwb gs Us = true.
Proof.
  intros Hn H. destruct r; try discriminate Hn;
    repeat match goal with s : size |- _ => destruct s end;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->.
    exists Us. split; [reflexivity | apply fields_forall2b_refl, subwb_refl].
  - eauto.
Qed.

(** *** The join is least *)

Theorem join_least_w defs conforms (ts : list ty) (t : ty) :
  is_join defs conforms ts t ->
  forall P, Forall (fun m => subwb m P = true) ts -> subwb t P = true.
Proof.
  revert ts t.
  apply (is_join_mut defs conforms
           (fun ts t _ => forall P, Forall (fun m => subwb m P = true) ts -> subwb t P = true)
           (fun ts t _ => forall P, Forall (fun m => subwb m P = true) ts -> subwb t P = true)
           (fun fss gs _ => forall Gs, fss <> [] ->
                              Forall (fun fs => fields_forall2b subwb fs Gs = true) fss ->
                              fields_forall2b subwb gs Gs = true)).
  (* [never] is below everything. *)
  1: intros ts _ _ P _; cbn [subwb]; apply orb_true_r.
  (* The members other than [never]. *)
  1: intros ts t _ IH P HP; apply IH, Forall_drop_never, HP.
  (* [int], [uint], [bool]: the join is a member. *)
  1-3: intros [| m ts] Hne Hall P HP; [contradiction |];
       inversion Hall; subst; inversion HP; subst; assumption.
  (* Buffers and strings: the largest bound is at most [P]'s. *)
  1-3: intros [| n0 ns] Hne P HP; [contradiction |];
       rewrite Forall_map in HP;
       inversion HP as [| ? ? H0 _]; subst;
       first [ destruct (w_above_buff n0 P H0) as (m & -> & _)
             | destruct (w_above_ascii n0 P H0) as (m & -> & _)
             | destruct (w_above_utf8 n0 P H0) as (m & -> & _) ];
       cbn [subwb]; apply orb_true_iff; right; apply N.leb_le, max_bound_le;
       eapply Forall_impl; [| exact HP]; intros n Hn; cbv beta in Hn;
       first [ destruct (w_above_buff n _ Hn) as (m' & E & Hle)
             | destruct (w_above_ascii n _ Hn) as (m' & E & Hle)
             | destruct (w_above_utf8 n _ Hn) as (m' & E & Hle) ];
       injection E as <-; exact Hle.
  (* Lists: the largest bound, and the join of the element types. *)
  - intros [| p0 ps] e Hne _ IH P HP; [contradiction |].
    rewrite Forall_map in HP. inversion HP as [| ? ? H0 _]; subst.
    destruct (w_above_list (fst p0) (snd p0) P H0) as (m & E & -> & _ & _).
    assert (Hps : Forall (fun p => (fst p <= m)%N /\ subwb (snd p) E = true) (p0 :: ps)).
    { eapply Forall_impl; [| exact HP]. intros p Hp. cbv beta in Hp.
      destruct (w_above_list _ _ _ Hp) as (m' & E' & Eq & Hle & Hs).
      injection Eq as <- <-. auto. }
    cbn [subwb]. apply orb_true_iff. right. apply andb_true_intro. split.
    + apply N.leb_le, max_bound_le, Forall_map.
      eapply Forall_impl; [| exact Hps]. now intros p [Hp _].
    + apply IH, Forall_map. eapply Forall_impl; [| exact Hps]. now intros p [_ Hp].
  (* Optionals and responses: the joins of the components. *)
  - intros [| e0 ts] e Hne _ IH P HP; [contradiction |].
    rewrite Forall_map in HP. inversion HP as [| ? ? H0 _]; subst.
    destruct (w_above_optional e0 P H0) as (E & -> & _).
    cbn [subwb]. apply orb_true_iff. right. apply IH.
    eapply Forall_impl; [| exact HP]. intros u Hu. cbv beta in Hu.
    destruct (w_above_optional _ _ Hu) as (E' & Eq & Hs). now injection Eq as <-.
  - intros [| p0 ps] a b Hne _ IH1 _ IH2 P HP; [contradiction |].
    rewrite Forall_map in HP. inversion HP as [| ? ? H0 _]; subst.
    destruct (w_above_response (fst p0) (snd p0) P H0) as (E1 & E2 & -> & _ & _).
    assert (Hps : Forall (fun p => subwb (fst p) E1 = true /\ subwb (snd p) E2 = true)
                    (p0 :: ps)).
    { eapply Forall_impl; [| exact HP]. intros p Hp. cbv beta in Hp.
      destruct (w_above_response _ _ _ Hp) as (E1' & E2' & Eq & H1 & H2).
      injection Eq as <- <-. auto. }
    cbn [subwb]. apply orb_true_iff. right. apply andb_true_intro. split.
    + apply IH1, Forall_map. eapply Forall_impl; [| exact Hps]. now intros p [Hp _].
    + apply IH2, Forall_map. eapply Forall_impl; [| exact Hps]. now intros p [_ Hp].
  (* Tuples: field by field. *)
  - intros [| fs0 fss] gs Hne _ IH P HP; [contradiction |].
    rewrite Forall_map in HP. inversion HP as [| ? ? H0 _]; subst.
    destruct (w_above_tuple fs0 P H0) as (Gs & -> & _).
    cbn [subwb]. apply orb_true_iff. right. apply IH; [discriminate |].
    eapply Forall_impl; [| exact HP]. intros fs Hfs. cbv beta in Hfs.
    destruct (w_above_tuple _ _ Hfs) as (Gs' & Eq & Hf). now injection Eq as <-.
  (* A unique upper member: it is a member. *)
  - intros ts m _ [Hm _] _ P HP. rewrite Forall_forall in HP. apply HP, Hm.
  (* [principal]: [P] is above a principal-like member, so principal-like. *)
  - intros [| m ts] Hne Hpl _ P HP; [contradiction |].
    inversion Hpl as [| ? ? Hm _]; subst. inversion HP as [| ? ? H0 _]; subst.
    pose proof (w_above_principal_like m P Hm H0) as HPl.
    cbn [subwb]. rewrite HPl. apply orb_true_r.
  (* Field lists: empty, or the join of the first fields and of the
     rest. *)
  - intros [| fs0 fss] Hall Gs Hne HP; [contradiction |].
    inversion Hall; subst. now inversion HP.
  - intros x [| p0 ps] u gs _ IH1 _ IH2 Gs Hne HP; [contradiction |].
    inversion HP as [| ? ? H0 _]; subst.
    destruct (w_above_fields x (fst p0) (snd p0) Gs H0) as (U & Gs' & -> & _ & _).
    assert (Hps : Forall (fun p => subwb (fst p) U = true
                                   /\ fields_forall2b subwb (snd p) Gs' = true) (p0 :: ps)).
    { rewrite Forall_map in HP.
      eapply Forall_impl; [| exact HP]. intros p Hp. cbv beta in Hp.
      destruct (w_above_fields _ _ _ _ Hp) as (U' & Gs'' & Eq & H1 & H2).
      injection Eq as <- <-. auto. }
    cbn [fields_forall2b]. rewrite String.eqb_refl. cbn.
    apply andb_true_intro. split.
    + apply IH1, Forall_map. eapply Forall_impl; [| exact Hps]. now intros p [Hp _].
    + apply IH2; [discriminate |]. apply Forall_map.
      eapply Forall_impl; [| exact Hps]. now intros p [_ Hp].
Qed.

(** [principal] is [≤w]-below any trait, as the join of two equivalent
    traits must be to be least, also inside an [optional]; sizes and
    shapes are compared as by subtyping: [(buff 32)] is not below
    [(buff 20)], nor [int] below [uint]. *)
Example subwb_examples (x : trait_id) :
  subwb TPrincipal (TTrait x) = true
  /\ subwb (TOptional TPrincipal) (TOptional (TTrait x)) = true
  /\ subwb (TBuff (SLit 32)) (TBuff (SLit 20)) = false
  /\ subwb TInt TUInt = false.
Proof. repeat split. Qed.

(** ** The size order

    [≤s] ([subsb]) relates two types of the same shape whose sizes are in
    order, position by position: [(list 2 (buff 4)) ≤s (list 3 (buff 8))].
    Everything else must be equal: no [never] below another type, and no
    principal-like type below another. It is subtyping restricted to
    sizes ([subsb_sub]). Lowering the sizes of an instantiation lowers
    its types in [≤s], and its proofs of leastness use that. *)

Fixpoint subsb (s t : ty) {struct s} : bool :=
  ty_eqb s t ||
  match s, t with
  | TBuff (SLit n), TBuff (SLit m)
  | TAscii (SLit n), TAscii (SLit m)
  | TUtf8 (SLit n), TUtf8 (SLit m) => (n <=? m)%N
  | TList (SLit n) s', TList (SLit m) t' => (n <=? m)%N && subsb s' t'
  | TOptional s', TOptional t' => subsb s' t'
  | TResponse s1 s2, TResponse t1 t2 => subsb s1 t1 && subsb s2 t2
  | TTuple fs, TTuple gs => fields_forall2b subsb fs gs
  | _, _ => false
  end.

Lemma subsb_refl (t : ty) : subsb t t = true.
Proof. destruct t; cbn [subsb]; now rewrite ty_eqb_refl. Qed.

Lemma subsb_trans (s : ty) :
  forall t u, subsb s t = true -> subsb t u = true -> subsb s u = true.
Proof.
  induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                  | fs IH | x | c | x];
    intros t u Hst Htu.
  (* If [s = t] or [t = u], one of the hypotheses is the goal. *)
  all: lazymatch type of Hst with
       | subsb ?s0 _ = true => destruct (ty_eqb s0 t) eqn:Est
       end; [apply ty_eqb_true in Est as <-; exact Htu |].
  all: destruct (ty_eqb t u) eqn:Etu; [apply ty_eqb_true in Etu as <-; exact Hst |].
  (* Otherwise both steps are rules; so is their composition. *)
  all: cbn [subsb] in Hst |- *; rewrite Est, orb_false_l in Hst;
    apply orb_true_iff; right.
  all: destruct t; repeat match goal with n : size |- _ => destruct n end;
    try discriminate.
  all: cbn [subsb] in Htu; rewrite Etu, orb_false_l in Htu;
    destruct u; repeat match goal with n : size |- _ => destruct n end;
    try discriminate; try reflexivity.
  all: repeat match goal with H : _ && _ = true |- _ =>
                apply andb_prop in H as [? ?] end;
    try (apply andb_true_intro; split);
    try (rewrite N.leb_le in *; lia);
    first [ eapply IH; eassumption
          | eapply IH1; eassumption
          | eapply IH2; eassumption
          | eapply fields_forall2b_trans; eassumption ].
Qed.

(** The size order is included in subtyping. *)
Lemma subsb_sub defs conforms (s : ty) :
  forall t, subsb s t = true -> subtypeb defs conforms s t = true.
Proof.
  induction s as [| | | | | n | n | n | n s IH | s IH | s1 s2 IH1 IH2
                  | fs IH | x | c | x];
    intros t H; cbn [subsb] in H; cbn [subtypeb]; apply orb_true_iff in H as [H | H];
    try (rewrite H; reflexivity);
    apply orb_true_iff; right;
    destruct t; repeat match goal with n : size |- _ => destruct n end;
    try discriminate; try exact H.
  - apply andb_prop in H as [Hn H]. now rewrite Hn, (IH _ H).
  - now apply IH.
  - apply andb_prop in H as [H1 H2]. now rewrite (IH1 _ H1), (IH2 _ H2).
  - refine (fields_forall2b_impl _ _ fs _ _ H).
    eapply Forall_impl; [| exact IH]. intros f Hf u. apply Hf.
Qed.

(** *** Shapes in the size order

    Above or below a type of a shape with sizes, a type has that shape,
    with bounds in order and components in order; above or below any
    other type, a type is that type. *)

(** A type with no size and no component is related only to itself. *)
Definition sizeless (t : ty) : bool :=
  match t with
  | TBuff _ | TAscii _ | TUtf8 _ | TList _ _ | TOptional _ | TResponse _ _ | TTuple _ => false
  | _ => true
  end.

Lemma s_below_sizeless (t r : ty) : sizeless t = true -> subsb r t = true -> r = t.
Proof.
  intros Ht H. destruct r, t; repeat match goal with n : size |- _ => destruct n end;
    try discriminate Ht; cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (now apply ty_eqb_true in H); discriminate H.
Qed.

Lemma s_above_sizeless (t r : ty) : sizeless t = true -> subsb t r = true -> r = t.
Proof.
  intros Ht H. destruct t, r; repeat match goal with n : size |- _ => destruct n end;
    try discriminate Ht; cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (symmetry; now apply ty_eqb_true in H); discriminate H.
Qed.

Lemma s_below_buff (m : N) (r : ty) :
  subsb r (TBuff (SLit m)) = true -> exists n, r = TBuff (SLit n) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_above_buff (n : N) (r : ty) :
  subsb (TBuff (SLit n)) r = true -> exists m, r = TBuff (SLit m) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <-. exists n. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_below_ascii (m : N) (r : ty) :
  subsb r (TAscii (SLit m)) = true -> exists n, r = TAscii (SLit n) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_above_ascii (n : N) (r : ty) :
  subsb (TAscii (SLit n)) r = true -> exists m, r = TAscii (SLit m) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <-. exists n. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_below_utf8 (m : N) (r : ty) :
  subsb r (TUtf8 (SLit m)) = true -> exists n, r = TUtf8 (SLit n) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_above_utf8 (n : N) (r : ty) :
  subsb (TUtf8 (SLit n)) r = true -> exists m, r = TUtf8 (SLit m) /\ (n <= m)%N.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <-. exists n. split; [reflexivity | lia].
  - eexists. split; [reflexivity | now apply N.leb_le].
Qed.

Lemma s_below_list (m : N) (E r : ty) :
  subsb r (TList (SLit m) E) = true ->
  exists n e, r = TList (SLit n) e /\ (n <= m)%N /\ subsb e E = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as -> ->.
    exists m, E. split; [reflexivity | split; [lia | apply subsb_refl]].
  - apply andb_prop in H as [Hn H]. eexists _, _.
    split; [reflexivity | split; [now apply N.leb_le | exact H]].
Qed.

Lemma s_above_list (n : N) (e r : ty) :
  subsb (TList (SLit n) e) r = true ->
  exists m E, r = TList (SLit m) E /\ (n <= m)%N /\ subsb e E = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <- <-.
    exists n, e. split; [reflexivity | split; [lia | apply subsb_refl]].
  - apply andb_prop in H as [Hn H]. eexists _, _.
    split; [reflexivity | split; [now apply N.leb_le | exact H]].
Qed.

Lemma s_below_optional (E r : ty) :
  subsb r (TOptional E) = true -> exists e, r = TOptional e /\ subsb e E = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->. exists E. split; [reflexivity | apply subsb_refl].
  - eauto.
Qed.

Lemma s_above_optional (e r : ty) :
  subsb (TOptional e) r = true -> exists E, r = TOptional E /\ subsb e E = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <-. exists e. split; [reflexivity | apply subsb_refl].
  - eauto.
Qed.

Lemma s_below_response (E1 E2 r : ty) :
  subsb r (TResponse E1 E2) = true ->
  exists e1 e2, r = TResponse e1 e2 /\ subsb e1 E1 = true /\ subsb e2 E2 = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as -> ->.
    exists E1, E2. split; [reflexivity | split; apply subsb_refl].
  - apply andb_prop in H as [H1 H2]. eauto.
Qed.

Lemma s_above_response (e1 e2 r : ty) :
  subsb (TResponse e1 e2) r = true ->
  exists E1 E2, r = TResponse E1 E2 /\ subsb e1 E1 = true /\ subsb e2 E2 = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <- <-.
    exists e1, e2. split; [reflexivity | split; apply subsb_refl].
  - apply andb_prop in H as [H1 H2]. eauto.
Qed.

Lemma s_below_tuple (Us : list (string * ty)) (r : ty) :
  subsb r (TTuple Us) = true -> exists gs, r = TTuple gs /\ fields_forall2b subsb gs Us = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as ->.
    exists Us. split; [reflexivity | apply fields_forall2b_refl, subsb_refl].
  - eauto.
Qed.

Lemma s_above_tuple (gs : list (string * ty)) (r : ty) :
  subsb (TTuple gs) r = true -> exists Us, r = TTuple Us /\ fields_forall2b subsb gs Us = true.
Proof.
  intros H. destruct r; repeat match goal with n : size |- _ => destruct n end;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H.
  - apply ty_eqb_true in H. injection H as <-.
    exists gs. split; [reflexivity | apply fields_forall2b_refl, subsb_refl].
  - eauto.
Qed.

(** [(list 2 (buff 4)) ≤s (list 3 (buff 8))], and it is subtyping; but
    [never] is not [≤s]-below [int], nor a trait below [principal]. *)
Example subsb_examples (x : trait_id) :
  subsb (TList (SLit 2) (TBuff (SLit 4))) (TList (SLit 3) (TBuff (SLit 8))) = true
  /\ subsb TNever TInt = false
  /\ subsb (TTrait x) TPrincipal = false.
Proof. repeat split. Qed.

(** *** Joins in the size order

    Below a set of types with a join, a set below it member by member in
    [≤s] has a join, and that join is [≤s]-below ([join_below_s]). Each
    rule of the join applies to the smaller set too: the members have
    the same shapes, with smaller bounds, so the largest bound is no
    larger and the components join below; [never] members are [never]
    in both; and principal-like members are the same, so they join the
    same way. *)

(** Building [≤s] at the head, from bounds and components. *)
Lemma subsb_buff (j a : N) : (j <= a)%N -> subsb (TBuff (SLit j)) (TBuff (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subsb]. now rewrite H, orb_true_r. Qed.

Lemma subsb_ascii (j a : N) : (j <= a)%N -> subsb (TAscii (SLit j)) (TAscii (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subsb]. now rewrite H, orb_true_r. Qed.

Lemma subsb_utf8 (j a : N) : (j <= a)%N -> subsb (TUtf8 (SLit j)) (TUtf8 (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subsb]. now rewrite H, orb_true_r. Qed.

Lemma subsb_list (j a : N) (e u : ty) :
  (j <= a)%N -> subsb e u = true -> subsb (TList (SLit j) e) (TList (SLit a) u) = true.
Proof. intros H He. apply N.leb_le in H. cbn [subsb]. now rewrite H, He, orb_true_r. Qed.

Lemma subsb_optional (e u : ty) : subsb e u = true -> subsb (TOptional e) (TOptional u) = true.
Proof. intros He. cbn [subsb]. now rewrite He, orb_true_r. Qed.

Lemma subsb_response (e1 e2 u1 u2 : ty) :
  subsb e1 u1 = true -> subsb e2 u2 = true -> subsb (TResponse e1 e2) (TResponse u1 u2) = true.
Proof. intros H1 H2. cbn [subsb]. now rewrite H1, H2, orb_true_r. Qed.

Lemma subsb_tuple (gs us : list (string * ty)) :
  fields_forall2b subsb gs us = true -> subsb (TTuple gs) (TTuple us) = true.
Proof. intros H. cbn [subsb]. now rewrite H, orb_true_r. Qed.

(** A list related member by member to an image is an image, of a list
    related member by member, when each member below an image is one. *)
Lemma Forall2_image {E C} (Rel : E -> E -> Prop) (f : C -> E) (Q : C -> C -> Prop)
    (l1 : list E) (ps2 : list C) :
  (forall a p2, Rel a (f p2) -> exists p1, a = f p1 /\ Q p1 p2) ->
  Forall2 Rel l1 (map f ps2) -> exists ps1, l1 = map f ps1 /\ Forall2 Q ps1 ps2.
Proof.
  intros Hinv. revert l1. induction ps2 as [| p2 ps2 IH]; intros l1 H.
  - inversion H; subst. now exists [].
  - inversion H as [| a b l1' l2' Hab Hrest]; subst.
    destruct (Hinv _ _ Hab) as (p1 & -> & Hq). destruct (IH _ Hrest) as (ps1 & -> & Hqs).
    exists (p1 :: ps1). split; [reflexivity | now constructor].
Qed.

Lemma Forall2_map_both {A B C D} (R : A -> B -> Prop) (S : C -> D -> Prop) (f : A -> C)
    (g : B -> D) (l1 : list A) (l2 : list B) :
  (forall a b, R a b -> S (f a) (g b)) -> Forall2 R l1 l2 -> Forall2 S (map f l1) (map g l2).
Proof. intros H. induction 1; constructor; auto. Qed.

Lemma Forall2_nonempty {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> l2 <> [] -> l1 <> [].
Proof. intros H Hne ->. inversion H; subst. contradiction. Qed.

(** Below a list of sizeless types, member by member, is the list. *)
Lemma Forall2_sizeless (l1 l2 : list ty) :
  Forall (fun t => sizeless t = true) l2 ->
  Forall2 (fun a b => subsb a b = true) l1 l2 -> l1 = l2.
Proof.
  intros Hs H. induction H as [| a b l1 l2 Hab _ IH]; [reflexivity |].
  inversion Hs as [| ? ? Hb Hs']; subst.
  now rewrite (s_below_sizeless b a Hb Hab), (IH Hs').
Qed.

Lemma principal_like_sizeless (t : ty) : principal_like t = true -> sizeless t = true.
Proof. destruct t; try discriminate; reflexivity. Qed.

(** [never] is below [never] only, and above [never] only. *)
Lemma subsb_never_iff (a b : ty) : subsb a b = true -> is_never a = is_never b.
Proof.
  intros H. destruct (is_never b) eqn:Eb.
  - destruct b; try discriminate Eb. now rewrite (s_below_sizeless TNever a eq_refl H).
  - destruct (is_never a) eqn:Ea; [| reflexivity].
    destruct a; try discriminate Ea. rewrite (s_above_sizeless TNever b eq_refl H) in Eb.
    discriminate Eb.
Qed.

Lemma Forall2_drop_never (l1 l2 : list ty) :
  Forall2 (fun a b => subsb a b = true) l1 l2 ->
  Forall2 (fun a b => subsb a b = true) (drop_never l1) (drop_never l2).
Proof.
  induction 1 as [| a b l1 l2 Hab _ IH]; [constructor |].
  unfold drop_never in *. cbn. rewrite (subsb_never_iff a b Hab).
  destruct (is_never b); cbn; [exact IH | now constructor].
Qed.

Lemma max_bound_Forall2 (ns1 ns2 : list N) :
  Forall2 (fun a b => (a <= b)%N) ns1 ns2 -> (max_bound ns1 <= max_bound ns2)%N.
Proof.
  induction 1 as [| a b l l' Hab _ IH]; [apply N.le_refl |].
  change (N.max a (max_bound l) <= N.max b (max_bound l'))%N. lia.
Qed.

(** A field list below a field list starts the same way. *)
Lemma s_below_fields (x : string) (a2 : ty) (fs1 rest2 : list (string * ty)) :
  fields_forall2b subsb fs1 ((x, a2) :: rest2) = true ->
  exists a1 rest1, fs1 = (x, a1) :: rest1 /\ subsb a1 a2 = true
                   /\ fields_forall2b subsb rest1 rest2 = true.
Proof.
  destruct fs1 as [| [y a1] rest1]; cbn; [discriminate |].
  intros H. apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hyx Ha].
  apply String.eqb_eq in Hyx as ->. eauto.
Qed.

Theorem join_below_s defs conforms (l2 : list ty) (t2 : ty) :
  is_join defs conforms l2 t2 ->
  forall l1, Forall2 (fun a b => subsb a b = true) l1 l2 ->
  exists t1, is_join defs conforms l1 t1 /\ subsb t1 t2 = true.
Proof.
  revert l2 t2.
  apply (is_join_mut defs conforms
           (fun l2 t2 _ => forall l1, Forall2 (fun a b => subsb a b = true) l1 l2 ->
                           exists t1, is_join defs conforms l1 t1 /\ subsb t1 t2 = true)
           (fun l2 t2 _ => forall l1, Forall2 (fun a b => subsb a b = true) l1 l2 ->
                           exists t1, join_shape defs conforms l1 t1 /\ subsb t1 t2 = true)
           (fun fss2 gs2 _ => forall fss1,
                Forall2 (fun fs gs => fields_forall2b subsb fs gs = true) fss1 fss2 ->
                exists gs1, fields_join defs conforms fss1 gs1
                            /\ fields_forall2b subsb gs1 gs2 = true)).
  (* All [never]: so is the smaller set. *)
  1: intros l2 Hne Hall l1 H; exists TNever; split; [| apply subsb_refl];
     apply J_never; [exact (Forall2_nonempty _ _ _ H Hne) |];
     clear Hne; revert Hall; induction H as [| a b l1 l2 Hab _ IH]; intros Hall; [constructor |];
     inversion Hall as [| ? ? Hb Hall']; subst;
     constructor; [exact (s_below_sizeless TNever a eq_refl Hab) | exact (IH Hall')].
  (* The members other than [never]. *)
  1: intros l2 t2 _ IH l1 H; destruct (IH _ (Forall2_drop_never _ _ H)) as (t1 & Hj & Ht);
     exists t1; split; [now apply J_shape | exact Ht].
  (* [int], [uint], [bool]: the smaller set is the same. *)
  1-3: intros l2 Hne Hall l1 H;
       rewrite (Forall2_sizeless l1 l2 (Forall_impl _ (fun t Ht => eq_ind_r _ eq_refl Ht) Hall) H);
       eexists; (split; [| apply subsb_refl]); constructor; assumption.
  (* Buffers and strings: bounds no larger. *)
  1-3: intros ns2 Hne l1 H;
       first [ destruct (Forall2_image _ (fun n => TBuff (SLit n)) (fun a b => (a <= b)%N) l1 ns2
                           (fun a n2 Ha => s_below_buff n2 a Ha) H) as (ns1 & -> & Hns)
             | destruct (Forall2_image _ (fun n => TAscii (SLit n)) (fun a b => (a <= b)%N) l1 ns2
                           (fun a n2 Ha => s_below_ascii n2 a Ha) H) as (ns1 & -> & Hns)
             | destruct (Forall2_image _ (fun n => TUtf8 (SLit n)) (fun a b => (a <= b)%N) l1 ns2
                           (fun a n2 Ha => s_below_utf8 n2 a Ha) H) as (ns1 & -> & Hns) ];
       eexists; split;
       [ constructor; exact (Forall2_nonempty _ _ _ Hns Hne)
       | first [apply subsb_buff | apply subsb_ascii | apply subsb_utf8];
         exact (max_bound_Forall2 _ _ Hns) ].
  (* Lists: bounds no larger, element types joining below. *)
  - intros ps2 e2 Hne _ IH l1 H.
    destruct (Forall2_image _ (fun p => TList (SLit (fst p)) (snd p))
                (fun p1 p2 => (fst p1 <= fst p2)%N /\ subsb (snd p1) (snd p2) = true) l1 ps2
                (fun a p2 Ha => match s_below_list (fst p2) (snd p2) a Ha with
                                | ex_intro _ n (ex_intro _ e (conj E (conj Hn He))) =>
                                    ex_intro _ (n, e) (conj E (conj Hn He))
                                end) H)
      as (ps1 & -> & Hps).
    destruct (IH (map snd ps1)) as (e1 & Hj & He).
    { apply (Forall2_map_both _ _ snd snd _ _ (fun p1 p2 H => proj2 H) Hps). }
    exists (TList (SLit (max_bound (map fst ps1))) e1). split.
    + constructor; [exact (Forall2_nonempty _ _ _ Hps Hne) | exact Hj].
    + apply subsb_list; [| exact He].
      apply max_bound_Forall2, (Forall2_map_both _ _ fst fst _ _ (fun p1 p2 H => proj1 H) Hps).
  (* Optionals and responses: the components joining below. *)
  - intros ts2 e2 Hne _ IH l1 H.
    destruct (Forall2_image _ TOptional (fun a b => subsb a b = true) l1 ts2
                (fun a u Ha => s_below_optional u a Ha) H) as (ts1 & -> & Hts).
    destruct (IH ts1 Hts) as (e1 & Hj & He). exists (TOptional e1). split.
    + constructor; [exact (Forall2_nonempty _ _ _ Hts Hne) | exact Hj].
    + now apply subsb_optional.
  - intros ps2 a2 b2 Hne _ IH1 _ IH2 l1 H.
    destruct (Forall2_image _ (fun p => TResponse (fst p) (snd p))
                (fun p1 p2 => subsb (fst p1) (fst p2) = true /\ subsb (snd p1) (snd p2) = true)
                l1 ps2
                (fun a p2 Ha => match s_below_response (fst p2) (snd p2) a Ha with
                                | ex_intro _ e1 (ex_intro _ e2 (conj E (conj H1 H2))) =>
                                    ex_intro _ (e1, e2) (conj E (conj H1 H2))
                                end) H)
      as (ps1 & -> & Hps).
    destruct (IH1 (map fst ps1)) as (a1 & Ha1 & Ha).
    { apply (Forall2_map_both _ _ fst fst _ _ (fun p1 p2 H => proj1 H) Hps). }
    destruct (IH2 (map snd ps1)) as (b1 & Hb1 & Hb).
    { apply (Forall2_map_both _ _ snd snd _ _ (fun p1 p2 H => proj2 H) Hps). }
    exists (TResponse a1 b1). split.
    + constructor; [exact (Forall2_nonempty _ _ _ Hps Hne) | exact Ha1 | exact Hb1].
    + now apply subsb_response.
  (* Tuples: field by field. *)
  - intros fss2 gs2 Hne _ IH l1 H.
    destruct (Forall2_image _ TTuple (fun fs gs => fields_forall2b subsb fs gs = true) l1 fss2
                (fun a gs Ha => s_below_tuple gs a Ha) H) as (fss1 & -> & Hfss).
    destruct (IH fss1 Hfss) as (gs1 & Hj & Hg). exists (TTuple gs1). split.
    + constructor; [exact (Forall2_nonempty _ _ _ Hfss Hne) | exact Hj].
    + now apply subsb_tuple.
  (* Principal-like members: the smaller set is the same. *)
  - intros l2 m Hpl Hup Huniq l1 H.
    rewrite (Forall2_sizeless l1 l2 (Forall_impl _ (fun t Ht => principal_like_sizeless t Ht) Hpl) H).
    exists m. split; [now apply JS_member | apply subsb_refl].
  - intros l2 Hne Hpl Hnot l1 H.
    rewrite (Forall2_sizeless l1 l2 (Forall_impl _ (fun t Ht => principal_like_sizeless t Ht) Hpl) H).
    exists TPrincipal. split; [now apply JS_principal | apply subsb_refl].
  (* Field lists: empty, or the same first name, joining below. *)
  - intros fss2 Hall fss1 H. exists []. split; [| reflexivity].
    apply FJ_nil. revert Hall. induction H as [| fs1 fs2 fss1 fss2 Hf _ IH]; intros Hall;
      [constructor |].
    inversion Hall as [| ? ? Hfs2 Hall']; subst.
    constructor; [| exact (IH Hall')].
    destruct fs1 as [| [y a] fs1]; [reflexivity | cbn in Hf; discriminate Hf].
  - intros x ps2 u2 gs2 _ IH1 _ IH2 fss1 H.
    destruct (Forall2_image _ (fun p => (x, fst p) :: snd p)
                (fun p1 p2 => subsb (fst p1) (fst p2) = true
                              /\ fields_forall2b subsb (snd p1) (snd p2) = true)
                fss1 ps2
                (fun fs p2 Hfs => match s_below_fields x (fst p2) fs (snd p2) Hfs with
                                  | ex_intro _ a1 (ex_intro _ r1 (conj E (conj H1 H2))) =>
                                      ex_intro _ (a1, r1) (conj E (conj H1 H2))
                                  end) H)
      as (ps1 & -> & Hps).
    destruct (IH1 (map fst ps1)) as (u1 & Hu1 & Hu).
    { apply (Forall2_map_both _ _ fst fst _ _ (fun p1 p2 H => proj1 H) Hps). }
    destruct (IH2 (map snd ps1)) as (gs1 & Hg1 & Hg).
    { apply (Forall2_map_both _ _ snd snd _ _ (fun p1 p2 H => proj2 H) Hps). }
    exists ((x, u1) :: gs1). split; [now apply FJ_cons |].
    cbn [fields_forall2b]. now rewrite String.eqb_refl, Hu, Hg.
Qed.

(** [[(list 1 (buff 2)); (list 2 (buff 1))]] is below
    [[(list 1 (buff 4)); (list 3 (buff 1))]] member by member: their joins
    are [(list 2 (buff 2))] and [(list 3 (buff 4))], the first [≤s]-below
    the second. *)
Example join_below_s_example :
  let l1 := [TList (SLit 1) (TBuff (SLit 2)); TList (SLit 2) (TBuff (SLit 1))] in
  let l2 := [TList (SLit 1) (TBuff (SLit 4)); TList (SLit 3) (TBuff (SLit 1))] in
  join (fun _ => None) (fun _ _ => false) l1 = Some (TList (SLit 2) (TBuff (SLit 2)))
  /\ join (fun _ => None) (fun _ _ => false) l2 = Some (TList (SLit 3) (TBuff (SLit 4)))
  /\ subsb (TList (SLit 2) (TBuff (SLit 2))) (TList (SLit 3) (TBuff (SLit 4))) = true.
Proof. vm_compute. repeat split. Qed.
