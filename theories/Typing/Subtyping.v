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
Section TraitExamples.
  Let sig (name : string) : fn_sig :=
    {| fs_name := name; fs_kind := IfPublic; fs_params := [];
       fs_result := TResponse TBool TUInt |}.
  Let trait (name : string) : trait_id :=
    {| ti_contract := example_contract; ti_name := name |}.
  Let defs : trait_defs := fun x =>
    match ti_name x with
    | "p" | "a" | "b" => Some [sig "f"; sig "g"]
    | "q" => Some [sig "f"; sig "h"]
    | "r" => Some [sig "f"]
    | _ => None
    end%string.

  Example trait_examples :
    sub_trait defs (trait "p") (trait "r") = true
    /\ sub_trait defs (trait "q") (trait "r") = true
    /\ sub_trait defs (trait "p") (trait "q") = false
    /\ sub_trait defs (trait "r") (trait "p") = false
    /\ equivalent_traits defs (trait "a") (trait "b") = true
    /\ sub_trait defs (trait "z") (trait "z") = false.
  Proof. repeat split. Qed.
End TraitExamples.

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
