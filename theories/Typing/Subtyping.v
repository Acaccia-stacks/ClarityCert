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
    when it holds of [never]. *)
Lemma Forall_drop_never (P : ty -> Prop) (ts : list ty) :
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
  - apply Forall_drop_never; [apply ST_never | assumption].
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
    leaves, as the equivalence with [is_join] will show. The depth is
    internal: [join] takes the set alone.

    The principal-like case lists the candidates, the members every
    member is a subtype of ([subtypeb]): the join is the candidate if
    there is exactly one, up to repetition, and [principal] otherwise. *)

(** The height of a type: [0] for a type with no component. *)
Fixpoint ty_height (t : ty) : nat :=
  match t with
  | TList _ u | TOptional u => S (ty_height u)
  | TResponse a b => S (Nat.max (ty_height a) (ty_height b))
  | TTuple fs =>
      S ((fix fields_height (fs : list (string * ty)) : nat :=
            match fs with
            | [] => 0
            | (_, u) :: rest => Nat.max (ty_height u) (fields_height rest)
            end) fs)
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

Section JoinFn.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  Fixpoint join_depth (d : nat) (ts : list ty) : option ty :=
    match d with
    | O => None
    | S d' =>
        match ts with
        | [] => None
        | _ =>
            match drop_never ts with
            | [] => Some TNever
            | (r :: _) as rs =>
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
                          (join_depth d' (map snd ps))
                    | None => None
                    end
                | TOptional _ =>
                    match all_some as_optional rs with
                    | Some us => option_map TOptional (join_depth d' us)
                    | None => None
                    end
                | TResponse _ _ =>
                    match all_some as_response rs with
                    | Some ps =>
                        match join_depth d' (map fst ps),
                              join_depth d' (map snd ps) with
                        | Some a, Some b => Some (TResponse a b)
                        | _, _ => None
                        end
                    | None => None
                    end
                | TTuple fs0 =>
                    match all_some as_tuple rs with
                    | Some fss =>
                        (* Field by field, following the first member's
                           names. *)
                        option_map TTuple
                          ((fix fields (spine : list (string * ty))
                                (fss : list (list (string * ty)))
                                : option (list (string * ty)) :=
                              match spine with
                              | [] => if forallb is_nil fss then Some [] else None
                              | (x, _) :: spine' =>
                                  match all_some (as_field x) fss with
                                  | Some ps =>
                                      match join_depth d' (map fst ps),
                                            fields spine' (map snd ps) with
                                      | Some u, Some gs => Some ((x, u) :: gs)
                                      | _, _ => None
                                      end
                                  | None => None
                                  end
                              end) fs0 fss)
                    | None => None
                    end
                | TPrincipal | TContract _ | TTrait _ =>
                    if forallb principal_like rs then
                      match filter (fun m => forallb (fun x =>
                                      subtypeb defs conforms x m) rs) rs with
                      | c :: cs =>
                          if forallb (ty_eqb c) cs then Some c else Some TPrincipal
                      | [] => Some TPrincipal
                      end
                    else None
                | _ => None
                end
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
