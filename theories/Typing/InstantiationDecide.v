(** * Deciding instantiation and overload resolution

    Functions that compute what [Typing.Instantiation] states as
    relations, each proved equivalent to its relation (spec 2.6.2): the
    lower bounds of the variables of a candidate, the least
    instantiation, the fixpoint of the variables of function results,
    and overload resolution. These are
    what a checker runs. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation.

(** ** Lower bounds

    The lower bounds of a variable are what the value and rest
    arguments have at its positions ([value_lower]). [value_comps]
    lists them, for every variable at once, in the order of the
    arguments; [types_at], [sizes_at] and [kinds_at] select those of one
    variable.

    The join is of a set, and the join of any list of its members is
    the same ([is_join_members]). So the join of the selected list
    decides the join of the lower bounds: [join_list] for a type
    variable ([join_of]), with [never] for none, and [kind_join] for a
    kind variable ([kind_join_of]), with no join for none. *)

(** Each variable of a value or rest parameter, with what its argument
    has at the variable's position: [positions] of each value parameter
    against its argument's type, of the rest parameter against each
    rest argument's type, and of the rest parameter against a spread
    list's element type. Parameters of other kinds give nothing. *)
Definition value_comps (s : signature) (args : list arg) (ra : option rest_args)
    : list (sig_var * comp) :=
  flat_map (fun pa => match pa with (PValue t, AValue a) => positions t a | _ => [] end)
    (combine (sg_params s) args)
  ++ match sg_rest s, ra with
     | Some t, Some (RestArgs ts) => flat_map (positions t) ts
     | Some t, Some (RestSpread (TList _ e)) => positions t e
     | _, _ => []
     end.

Lemma value_comps_spec (s : signature) (args : list arg) (ra : option rest_args)
    (v : sig_var) (c : comp) :
  In (v, c) (value_comps s args ra) <-> value_lower s args ra v c.
Proof.
  unfold value_comps, value_lower. rewrite in_app_iff, in_flat_map. split.
  - intros [([p a] & Hin & Hpos) | Hr].
    + destruct p, a; try (cbn in Hpos; contradiction). left. eauto.
    + right. destruct (sg_rest s) as [t |], ra as [[ts | l] |]; try (cbn in Hr; contradiction).
      * now rewrite in_flat_map in Hr.
      * destruct l; cbn in Hr |- *; try contradiction. exact Hr.
  - intros [(t & a & Hin & Hpos) | Hr].
    + left. now exists (PValue t, AValue a).
    + right. destruct (sg_rest s) as [t |], ra as [[ts | l] |]; try contradiction.
      * now rewrite in_flat_map.
      * destruct l; cbn in Hr |- *; try contradiction. exact Hr.
Qed.

(** The lower bounds of one variable, in the order of [cs]: the types of
    the type variable [x], the sizes of the size variable [n], the kinds
    of the kind variable [v], and the types its element type must be
    above. *)
Definition types_at (x : string) (cs : list (sig_var * comp)) : list ty :=
  flat_map (fun vc => match vc with
                      | (VType y, CTy u) => if String.eqb y x then [u] else []
                      | _ => []
                      end) cs.

Definition sizes_at (n : string) (cs : list (sig_var * comp)) : list N :=
  flat_map (fun vc => match vc with
                      | (VSize y, CSize k) => if String.eqb y n then [k] else []
                      | _ => []
                      end) cs.

Definition kinds_at (v : string) (cs : list (sig_var * comp)) : list seq_kind :=
  flat_map (fun vc => match vc with
                      | (VKind y, CKind k) => if String.eqb y v then [k] else []
                      | _ => []
                      end) cs.

Definition elems_at (v : string) (cs : list (sig_var * comp)) : list ty :=
  flat_map (fun vc => match vc with
                      | (VKind y, CElem u) => if String.eqb y v then [u] else []
                      | _ => []
                      end) cs.

Local Ltac select_spec :=
  unfold types_at, sizes_at, kinds_at, elems_at; rewrite in_flat_map; split;
  [ intros ([[y | y | y] [u' | u' | u' | u']] & Hin & Hu); cbn in Hu; try contradiction;
    match type of Hu with context [String.eqb y ?x] =>
      destruct (String.eqb_spec y x); [| contradiction] end;
    destruct Hu as [<- | []]; subst; exact Hin
  | intros H; eexists; split; [exact H | cbn; rewrite String.eqb_refl; now left] ].

Lemma types_at_spec (x : string) (cs : list (sig_var * comp)) (u : ty) :
  In u (types_at x cs) <-> In (VType x, CTy u) cs.
Proof. select_spec. Qed.

Lemma sizes_at_spec (n : string) (cs : list (sig_var * comp)) (k : N) :
  In k (sizes_at n cs) <-> In (VSize n, CSize k) cs.
Proof. select_spec. Qed.

Lemma kinds_at_spec (v : string) (cs : list (sig_var * comp)) (k : seq_kind) :
  In k (kinds_at v cs) <-> In (VKind v, CKind k) cs.
Proof. select_spec. Qed.

Lemma elems_at_spec (v : string) (cs : list (sig_var * comp)) (u : ty) :
  In u (elems_at v cs) <-> In (VKind v, CElem u) cs.
Proof. select_spec. Qed.

(** Lists with the same members, appended, have the same members. *)
Lemma same_members_app {A} (a a' b b' : list A) :
  same_members a a' -> same_members b b' -> same_members (a ++ b) (a' ++ b').
Proof. intros Ha Hb x. rewrite !in_app_iff, (Ha x), (Hb x). reflexivity. Qed.

(** The element type of a list kind. *)
Definition as_klist (k : seq_kind) : option ty :=
  match k with KList t => Some t | _ => None end.

Lemma as_klist_inv : forall k t, as_klist k = Some t -> k = KList t.
Proof. intros [| | | u] t H; try discriminate. now injection H as <-. Qed.

Section JoinList.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.

  (** The hypothesis of [join_spec], which this section uses to read
      [join] as the join. It is a hypothesis because [conforms] is a
      parameter, provided by the host ([Host.Abi]), where it will become
      a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** The value of a type variable with the lower bounds [us]: [never]
      when there is none, the least type (2.6.2), and otherwise their
      join, [None] when it is undefined. *)
  Definition join_list (us : list ty) : option ty :=
    match us with [] => Some TNever | _ => join defs conforms us end.

  (** Some kind other than a list kind has an element type above every
      type of [le]: [buff]'s is [(buff 1)], and the strings' are their
      one-character strings. *)
  Definition flat_admits (le : list ty) : bool :=
    existsb (fun f => forallb (fun u => subtypeb defs conforms u (elem_ty f)) le)
      [KBuff; KAscii; KUtf8].

  Lemma flat_admits_spec (le : list ty) :
    flat_admits le = true
    <-> exists f, (forall e, f <> KList e)
                  /\ Forall (fun u => subtype defs conforms u (elem_ty f)) le.
  Proof.
    unfold flat_admits. rewrite existsb_exists. split.
    - intros (f & Hf & H). exists f. split.
      + intros e ->. destruct Hf as [Hf | [Hf | [Hf | []]]]; discriminate.
      + rewrite forallb_forall in H. apply Forall_forall. intros u Hu.
        exact (subtypeb_sound defs conforms _ _ (H u Hu)).
    - intros (f & Hnl & H). exists f. split.
      + destruct f as [| | | e]; [now left | right; now left | right; right; now left |].
        now destruct (Hnl e).
      + apply forallb_forall. intros u Hu. rewrite Forall_forall in H.
        exact (subtypeb_complete defs conforms conforms_sub_trait _ _ (H u Hu)).
  Qed.

  (** The value of a kind variable with the lower bounds [ks], and the
      types [le] its element type must be above:
      - list kinds: the list kind of the join of their element types and
        of [le], when every lower bound is a list kind and the join is
        defined;
      - another kind: that kind, when every lower bound is the same;
      - none: the list kind of the join of [le], when [le] is not empty
        and no other kind's element type is above all of it; otherwise
        no value, since no kind is below every other (2.6.2).
      Otherwise, as for [buff] and [string-ascii], there is none. *)
  Definition kind_join (ks : list seq_kind) (le : list ty) : option seq_kind :=
    match ks with
    | [] =>
        match le with
        | [] => None
        | _ => if flat_admits le then None else option_map KList (join defs conforms le)
        end
    | KList _ :: _ =>
        match all_some as_klist ks with
        | Some ts => option_map KList (join defs conforms (ts ++ le))
        | None => None
        end
    | k :: rest =>
        if forallb (fun k' => if seq_kind_eq_dec k' k then true else false) rest
        then Some k else None
    end.

  Theorem join_list_spec (L : ty -> Prop) (us : list ty) (t : ty) :
    (forall u, In u us <-> L u) ->
    join_list us = Some t <-> join_of defs conforms L t.
  Proof.
    intros HL. unfold join_of. split.
    - intros H. exists us. split; [exact HL |].
      destruct us as [| u us']; [left; split; [reflexivity | now injection H] |].
      right. split; [discriminate |]. now apply (join_spec defs conforms conforms_sub_trait).
    - intros (l & Hl & [[-> ->] | [Hne Hj]]).
      + (* No lower bound: [us] is empty too. *)
        destruct us as [| u us']; [reflexivity |].
        exfalso. apply (proj2 (Hl u)), HL. now left.
      + (* [us] has the members of [l], so the same join. *)
        assert (Hs : same_members l us) by (intros u; rewrite Hl, HL; reflexivity).
        pose proof (is_join_members defs conforms l us t Hs Hj) as Hj'.
        destruct us as [| u us']; [now destruct (same_members_nonempty _ _ Hs Hne) |].
        now apply (join_spec defs conforms conforms_sub_trait).
  Qed.

  Theorem kind_join_spec (L : seq_kind -> Prop) (E : ty -> Prop) (ks : list seq_kind)
      (le : list ty) (k : seq_kind) :
    (forall k', In k' ks <-> L k') -> (forall u, In u le <-> E u) ->
    kind_join ks le = Some k <-> kind_join_of defs conforms L E k.
  Proof.
    intros HL HE. unfold kind_join_of. split.
    - intros H. exists ks, le. split; [exact HL | split; [exact HE |]].
      destruct ks as [| k0 rest].
      + (* No kind bound: the element bounds, and no other kind fits. *)
        destruct le as [| u le']; cbn [kind_join] in H; [discriminate |].
        destruct (flat_admits (u :: le')) eqn:Ef; [discriminate |].
        destruct (join defs conforms (u :: le')) as [e |] eqn:Ee; cbn in H; [| discriminate].
        injection H as <-. left. exists [], e.
        split; [reflexivity | split; [discriminate | split; [| split; [reflexivity |]]]].
        * now apply (join_spec defs conforms conforms_sub_trait).
        * intros _ Hf. apply flat_admits_spec in Hf. congruence.
      + destruct k0 as [| | | t0].
        (* A non-list kind: every member is the first. *)
        1-3: cbn in H; destruct (forallb _ rest) eqn:Eb; [| discriminate];
             injection H as <-; right; split; [discriminate | split; [| discriminate]];
             constructor; [reflexivity |];
             apply Forall_forall; intros k' Hk';
             rewrite forallb_forall in Eb; specialize (Eb k' Hk');
             destruct (seq_kind_eq_dec k' _); [assumption | discriminate].
        (* A list kind: every member is a list, and the element types and
           the element bounds join. *)
        left. cbn [kind_join] in H.
        destruct (all_some as_klist (KList t0 :: rest)) as [ts |] eqn:Ets; [| discriminate].
        destruct (join defs conforms (ts ++ le)) as [e |] eqn:Ee; [| discriminate].
        injection H as <-.
        pose proof (all_some_inv as_klist KList as_klist_inv _ _ Ets) as Eks.
        exists ts, e. split; [exact Eks |].
        destruct ts as [| t ts']; [discriminate Eks |].
        split; [discriminate | split; [| split; [reflexivity | discriminate]]].
        now apply (join_spec defs conforms conforms_sub_trait).
    - intros (l & le' & Hl & Hle & Hk).
      assert (Hs : same_members l ks) by (intros k'; rewrite Hl, HL; reflexivity).
      assert (Hse : same_members le' le) by (intros u; rewrite Hle, HE; reflexivity).
      destruct Hk as [(ts & e & -> & Hne & Hj & -> & Hflat) | (Hne & Hall & Hnl)].
      + (* [ks] is a list of list kinds, with the same element types. *)
        destruct (same_members_image KList as_klist (fun _ => eq_refl) as_klist_inv ts ks Hs)
          as (ts' & -> & Hts).
        pose proof (is_join_members defs conforms _ _ e (same_members_app _ _ _ _ Hts Hse) Hj)
          as Hj'.
        apply (join_spec defs conforms conforms_sub_trait) in Hj'.
        destruct ts' as [| t ts''].
        * (* No kind bound: [ts] is empty too, so the element bounds are
             not, and no other kind fits them. *)
          assert (Ets : ts = []).
          { destruct ts as [| t ts]; [reflexivity |].
            destruct (proj1 (Hts t) (or_introl eq_refl)). }
          subst ts. rewrite app_nil_l in Hj'.
          destruct le as [| u le]; cbn [map kind_join].
          { exfalso. apply Hne. cbn. destruct le' as [| u le']; [reflexivity |].
            destruct (proj1 (Hse u) (or_introl eq_refl)). }
          destruct (flat_admits (u :: le)) eqn:Ef.
          { exfalso. apply (Hflat eq_refl).
            apply flat_admits_spec in Ef as (f & Hnl & Hf). exists f. split; [exact Hnl |].
            exact (same_members_Forall _ _ _ (same_members_sym _ _ Hse) Hf). }
          now rewrite Hj'.
        * cbn [map kind_join].
          change (KList t :: map KList ts'') with (map KList (t :: ts'')).
          rewrite (all_some_map as_klist KList (fun _ => eq_refl)).
          change (option_map KList (join defs conforms ((t :: ts'') ++ le)) = Some (KList e)).
          now rewrite Hj'.
      + (* Every member of [ks] is [k], which is not a list kind. *)
        pose proof (same_members_Forall _ _ _ Hs Hall) as Hall'.
        destruct ks as [| k0 rest]; [now destruct (same_members_nonempty _ _ Hs Hne) |].
        inversion Hall' as [| ? ? Hk0 Hrest]; subst k0.
        assert (Hb : forallb (fun k' => if seq_kind_eq_dec k' k then true else false) rest = true).
        { apply forallb_forall. intros k' Hk'.
          rewrite Forall_forall in Hrest. rewrite (Hrest k' Hk').
          now destruct (seq_kind_eq_dec k k). }
        destruct k as [| | | t]; [cbn; now rewrite Hb .. |]. now destruct (Hnl t).
  Qed.
End JoinList.

Section LowerExamples.
Local Open Scope string_scope.

#[local] Definition no_defs : trait_defs := fun _ => None.
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.

#[local] Definition concat_sig : signature :=
  rest_sig [SgSeq "S" (SzVar "N")] (SgSeq "S" (SzVar "M"))
    (SgSeq "S" (SzAdd (SzVar "N") SzRestSum)).

#[local] Definition buffs (n m : N) : ty := TList (SLit n) (TBuff (SLit m)).

(** [(concat (list 0x01) (list 0x0203))]: [S] has the lower bounds
    [(list _ (buff 1))] and [(list _ (buff 2))], which join to
    [(list _ (buff 2))]; [N] and [M] have the lower bound [1] each. *)
Example concat_lower :
  let cs := value_comps concat_sig [AValue (buffs 1 1)] (Some (RestArgs [buffs 1 2])) in
  kinds_at "S" cs = [KList (TBuff (SLit 1)); KList (TBuff (SLit 2))]
  /\ kind_join no_defs none_conform (kinds_at "S" cs) (elems_at "S" cs)
     = Some (KList (TBuff (SLit 2)))
  /\ sizes_at "N" cs = [1%N] /\ sizes_at "M" cs = [1%N].
Proof. vm_compute. repeat split. Qed.

(** [(concat 0x01 "a")]: [S] has the lower bounds [buff] and
    [string-ascii], which have no join. *)
Example concat_mixed_lower :
  let cs := value_comps concat_sig [AValue (TBuff (SLit 1))]
              (Some (RestArgs [TAscii (SLit 1)])) in
  kind_join no_defs none_conform (kinds_at "S" cs) (elems_at "S" cs) = None.
Proof. vm_compute. reflexivity. Qed.

End LowerExamples.

(** ** Checking a value instantiation

    Whether a substitution is an instantiation of a candidate for value,
    size, type and rest arguments ([is_value_instantiation]) is decided
    one condition at a time, subtyping by [subtypeb]
    ([check_value_inst_spec]).

    A spread argument [l] must be below [(list K P[σ])] for some bound
    [K]. If any bound fits, so does [l]'s own: a list of bound [k] is
    below a list of bound [K] only when [k <= K], and below the list of
    bound [k] with the same element type when it is below that one
    ([spread_bound]). [never] is below every list. *)

(** [f] holds of the two lists element by element, and they have the
    same length: the boolean form of [Forall2]. *)
Fixpoint forall2b {A B} (f : A -> B -> bool) (l1 : list A) (l2 : list B) : bool :=
  match l1, l2 with
  | [], [] => true
  | a :: l1', b :: l2' => f a b && forall2b f l1' l2'
  | _, _ => false
  end.

Lemma forall2b_spec {A B} (f : A -> B -> bool) (R : A -> B -> Prop) :
  (forall a b, f a b = true <-> R a b) ->
  forall l1 l2, forall2b f l1 l2 = true <-> Forall2 R l1 l2.
Proof.
  intros Hf. induction l1 as [| a l1 IH]; intros [| b l2]; cbn.
  - split; constructor.
  - split; [discriminate | intros H; inversion H].
  - split; [discriminate | intros H; inversion H].
  - rewrite andb_true_iff, Hf, IH. split; [intros []; now constructor |].
    intros H. now inversion H.
Qed.

(** [σ] assigns the variable [v]: a type to a type variable, a size to a
    size variable, a kind to a kind variable ([assigned]). An
    instantiation assigns every variable of its candidate, those its
    parameters fix and those its result and conditions use. *)
Definition assignedb (sb : subst) (v : sig_var) : bool :=
  match v with
  | VType x => match sb_types sb x with Some _ => true | None => false end
  | VSize x => match sb_sizes sb x with Some _ => true | None => false end
  | VKind x => match sb_kinds sb x with Some _ => true | None => false end
  end.

Lemma assignedb_spec (sb : subst) (v : sig_var) : assignedb sb v = true <-> assigned sb v.
Proof.
  destruct v as [x | x | x]; cbn;
    [destruct (sb_types sb x) | destruct (sb_sizes sb x) | destruct (sb_kinds sb x)];
    split; congruence.
Qed.

(** The bound of a spread argument's own list type. *)
Definition spread_bound (l : ty) : N :=
  match l with TList (SLit k) _ => k | _ => 0%N end.

Section CheckValue.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** The hypothesis of [subtypeb_spec], which this section uses to
      decide subtyping. It is a hypothesis because [conforms] is a
      parameter, provided by the host ([Host.Abi]), where it will become
      a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation sub := (subtypeb defs conforms).
  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Lemma sub_spec (s t : ty) : sub s t = true <-> subtype defs conforms s t.
  Proof. split; [apply subtypeb_sound | apply subtypeb_complete]; exact conforms_sub_trait. Qed.

  (** One parameter and its argument ([param_ok]):
      - a value parameter [P] and a value argument of type [A]:
        [P[σ]] is defined and [A <: P[σ]];
      - a size parameter naming [N] and a size argument [k]: [σ]
        assigns [k] to [N], so the argument fixes it;
      - a type parameter naming [T] and a type argument [U]: [σ]
        assigns [U] to [T].
      Any other pairing, a reference parameter included, fails: a value
      instantiation has no reference argument. *)
  Definition param_okb (sb : subst) (p : sig_param) (a : arg) : bool :=
    match p, a with
    | PValue t, AValue a => match app sb t with Some u => sub a u | None => false end
    | PSize n, ASize k => match sb_sizes sb n with Some k' => N.eqb k' k | None => false end
    | PType x, AType u => match sb_types sb x with Some u' => ty_eqb u' u | None => false end
    | _, _ => false
    end.

  Lemma param_okb_spec (sb : subst) (p : sig_param) (a : arg) :
    param_okb sb p a = true <-> param_ok defs conforms serialized_size sb p a.
  Proof.
    split.
    - destruct p as [t | r | n | x], a; cbn; try discriminate.
      + destruct (app sb t) as [u |] eqn:E; [| discriminate].
        intros H. econstructor; [exact E | now apply sub_spec].
      + destruct (sb_sizes sb n) as [k |] eqn:E; [| discriminate].
        intros H. apply N.eqb_eq in H as <-. now constructor.
      + destruct (sb_types sb x) as [u |] eqn:E; [| discriminate].
        intros H. apply ty_eqb_true in H as <-. now constructor.
    - intros H. inversion H as [t a' u Ha Hs | n k Hk | x u Hu]; subst; cbn.
      + rewrite Ha. now apply sub_spec.
      + rewrite Hk. apply N.eqb_refl.
      + rewrite Hu. apply ty_eqb_refl.
  Qed.

  (** The rest parameter and what fills it ([rest_ok], 2.6.5):
      - no rest parameter: no rest argument and no spread;
      - rest arguments, one or more: each is below [P[σ]], [P] the
        rest parameter's type, all under the one [σ];
      - a spread [l]: [l] is below [(list K P[σ])] at its own bound
        [K] ([spread_own_bound]).
      Rest arguments or a spread without a rest parameter, or a rest
      parameter with neither, fail: that is an arity the candidate does
      not accept. *)
  Definition rest_okb (sb : subst) (rest : option sig_ty) (ra : option rest_args) : bool :=
    match rest, ra with
    | None, None => true
    | Some t, Some (RestArgs ts) =>
        negb (is_nil ts)
        && match app sb t with Some u => forallb (fun a => sub a u) ts | None => false end
    | Some t, Some (RestSpread l) =>
        match app sb t with
        | Some u => sub l (TList (SLit (spread_bound l)) u)
        | None => false
        end
    | _, _ => false
    end.

  (** A spread argument below a list of some bound is below the list of
      its own bound. *)
  Lemma spread_own_bound (l u : ty) (k : N) :
    sub l (TList (SLit k) u) = true -> sub l (TList (SLit (spread_bound l)) u) = true.
  Proof.
    intros H. destruct (is_never l) eqn:En.
    - destruct l; try discriminate. apply sub_spec, ST_never.
    - destruct (below_list defs conforms k u l En H) as ([n e] & Hp & He).
      apply as_list_inv in Hp. cbn in Hp, He. subst l. cbn [spread_bound subtypeb].
      now rewrite He, N.leb_refl, andb_true_r, orb_true_r.
  Qed.

  Lemma rest_okb_spec (sb : subst) (rest : option sig_ty) (ra : option rest_args) :
    rest_okb sb rest ra = true <-> rest_ok defs conforms serialized_size sb rest ra.
  Proof.
    destruct rest as [t |], ra as [[ts | l] |]; cbn; try (split; easy).
    - rewrite andb_true_iff, negb_true_iff. split.
      + intros [Hn H]. split; [now destruct ts |].
        destruct (app sb t) as [u |]; [| discriminate].
        exists u. split; [reflexivity |].
        apply Forall_forall. intros a Ha. rewrite forallb_forall in H. now apply sub_spec, H.
      + intros [Hn (u & -> & H)]. split; [now destruct ts |].
        apply forallb_forall. intros a Ha. rewrite Forall_forall in H. now apply sub_spec, H.
    - split.
      + destruct (app sb t) as [u |]; [| discriminate].
        intros H. exists u, (spread_bound l). split; [reflexivity |]. now apply sub_spec.
      + intros (u & k & -> & H). apply (spread_own_bound l u k), sub_spec, H.
  Qed.

  (** A condition of the signature ([cond_ok], 3): the type [σ] assigns
      to [T] is storable ([to-consensus-buff], [from-consensus-buff?]),
      or the size it assigns to [N] is within its bound (the width of
      the [*-to-buff-*] primitives). *)
  Definition cond_okb (sb : subst) (c : sig_cond) : bool :=
    match c with
    | CStorable x => match sb_types sb x with Some u => storable u | None => false end
    | CSizeAtMost x b => match sb_sizes sb x with Some k => (k <=? b)%N | None => false end
    end.

  Lemma cond_okb_spec (sb : subst) (c : sig_cond) : cond_okb sb c = true <-> cond_ok sb c.
  Proof.
    destruct c as [x | x b]; cbn.
    - destruct (sb_types sb x) as [u |]; split.
      + intros H. now exists u.
      + now intros (u' & [=<-] & H).
      + discriminate.
      + now intros (u' & [=] & _).
    - destruct (sb_sizes sb x) as [k |]; split.
      + intros H. exists k. split; [reflexivity | now apply N.leb_le].
      + intros (k' & [=<-] & H). now apply N.leb_le.
      + discriminate.
      + now intros (k' & [=] & _).
  Qed.

  (** [σ] is a value instantiation of [s] for the call: it assigns every
      variable of [s], each parameter accepts its argument, the rest
      parameter accepts the rest arguments or the spread, and the
      conditions hold. *)
  Definition check_value_inst (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) : bool :=
    forallb (assignedb sb) (fixed_vars s ++ used_vars s)
    && forall2b (param_okb sb) (sg_params s) args
    && rest_okb sb (sg_rest s) ra
    && forallb (cond_okb sb) (sg_conds s).

  Theorem check_value_inst_spec (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) :
    check_value_inst sb s args ra = true
    <-> is_value_instantiation defs conforms serialized_size sb s args ra.
  Proof.
    unfold check_value_inst, is_value_instantiation, instantiation_with.
    rewrite !andb_true_iff, !forallb_forall, !Forall_forall,
      (forall2b_spec _ _ (param_okb_spec sb)), rest_okb_spec.
    split.
    - intros (((Ha & Hp) & Hr) & Hc). split; [| split; [exact Hp | split; [exact Hr |]]].
      + intros v Hv. now apply assignedb_spec, Ha.
      + intros c Hc'. now apply cond_okb_spec, Hc.
    - intros (Ha & Hp & Hr & Hc). split; [split; [split |] |]; [| exact Hp | exact Hr |].
      + intros v Hv. now apply assignedb_spec, Ha.
      + intros c Hc'. now apply cond_okb_spec, Hc.
  Qed.
End CheckValue.

Section CheckExamples.
Local Open Scope string_scope.

#[local] Definition only_size (sz : list (string * N)) : string -> option N :=
  fun x => option_map snd (find (fun p => String.eqb (fst p) x) sz).

#[local] Definition no_size : ty -> N := fun _ => 0%N.

#[local] Definition buff (n : N) : ty := TBuff (SLit n).

#[local] Definition concat_sigma (m : N) : subst :=
  {| sb_types := fun _ => None; sb_sizes := only_size [("N", 1%N); ("M", m)];
     sb_kinds := fun s => if String.eqb s "S" then Some KBuff else None |}.

(** [(concat 0x01 0x0203 0x040506)]: [S := buff], [N := 1], [M := 3]
    is an instantiation, and [M := 2] is not, since [(buff 3)] is not
    below [(buff 2)]. *)
Example check_concat :
  check_value_inst no_defs none_conform no_size (concat_sigma 3) concat_sig
    [AValue (buff 1)] (Some (RestArgs [buff 2; buff 3])) = true
  /\ check_value_inst no_defs none_conform no_size (concat_sigma 2) concat_sig
       [AValue (buff 1)] (Some (RestArgs [buff 2; buff 3])) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** [(concat 0x01 xs...)] with [xs : (list 4 (buff 2))]: the spread is
    checked against [(list 4 (buff 2))], [S[M]] at the list's own
    bound. *)
Example check_concat_spread :
  check_value_inst no_defs none_conform no_size (concat_sigma 2) concat_sig
    [AValue (buff 1)] (Some (RestSpread (TList (SLit 4) (buff 2)))) = true.
Proof. vm_compute. reflexivity. Qed.

(** [(uint-to-buff-be u5 u20)]: [W := 20] is above the bound of 16. *)
Example check_to_buff_too_wide :
  check_value_inst no_defs none_conform no_size
    {| sb_types := fun _ => None; sb_sizes := only_size [("W", 20%N)];
       sb_kinds := fun _ => None |}
    (to_buff_sig SgUInt) [AValue TUInt; ASize 20] None = false.
Proof. vm_compute. reflexivity. Qed.

End CheckExamples.

(** ** The least value instantiation

    The least instantiation of a candidate for value, size, type and
    rest arguments ([least_value]) is the one a function argument is
    taken at (2.6.2). This section computes it as a candidate
    substitution, checks the candidate, and proves the result sound and
    complete. *)

(** *** Simple sizes

    The computation is complete for signatures whose parameter types
    have only numerals and variables as sizes ([simple_params]). With
    size arithmetic in a parameter type, as in [(buff (N + 1))], a lower
    bound on the sum is not one on [N], and the largest lower bound of
    [N] would not be its least size. Contracts write no size arithmetic
    (2.3.5), and the primitives write it only in their results
    ([prim_sigs_simple_params]). *)

(** A size in a parameter type is a numeral or a variable. *)
Definition simple_size (n : sig_size) : bool :=
  match n with SzLit _ | SzVar _ => true | _ => false end.

(** Every size in [t] is a numeral or a variable. *)
Fixpoint simple_ty (t : sig_ty) : bool :=
  match t with
  | SgBuff n | SgAscii n | SgUtf8 n | SgSeq _ n => simple_size n
  | SgList n u => simple_size n && simple_ty u
  | SgOptional u => simple_ty u
  | SgResponse u e => simple_ty u && simple_ty e
  | SgTuple fields =>
      (fix go (fs : list (string * sig_ty)) : bool :=
         match fs with
         | [] => true
         | (_, u) :: rest => simple_ty u && go rest
         end) fields
  | _ => true
  end.

(** Every parameter type of [s], reference kinds and the rest parameter
    included, has only numerals and variables as sizes. *)
Definition simple_params (s : signature) : bool := forallb simple_ty (param_tys s).

Lemma prim_sigs_simple_params :
  forallb (fun p => forallb simple_params (prim_sigs p)) all_prims = true.
Proof. vm_compute. reflexivity. Qed.

(** *** Arguments and parameters *)

(** The argument of each parameter, as [Forall2] relates them. *)
Lemma Forall2_combine {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) a b :
  Forall2 R l1 l2 -> In (a, b) (combine l1 l2) -> R a b.
Proof. induction 1; cbn; [contradiction |]. intros [[= -> ->] | H']; auto. Qed.

Lemma Forall2_combine_left {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) a :
  Forall2 R l1 l2 -> In a l1 -> exists b, In (a, b) (combine l1 l2) /\ R a b.
Proof.
  induction 1 as [| x y l1 l2 Hxy _ IH]; cbn; [contradiction |].
  intros [-> | H']; [eauto |]. destruct (IH H') as (b & Hb & Hr). eauto.
Qed.

Lemma Forall2_combine_impl {A B} (R R' : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> (forall a b, In (a, b) (combine l1 l2) -> R a b -> R' a b) ->
  Forall2 R' l1 l2.
Proof.
  induction 1 as [| x y l1 l2 Hxy _ IH]; intros H'; constructor.
  - apply H'; [now left | exact Hxy].
  - apply IH. intros a b Hin. apply H'. now right.
Qed.

(** The argument of the first size parameter naming [n] that has a size
    argument. *)
Definition size_arg (s : signature) (args : list arg) (n : string) : option N :=
  fold_right (fun pa acc => match pa with
                            | (PSize m, ASize k) => if String.eqb m n then Some k else acc
                            | _ => acc
                            end) None (combine (sg_params s) args).

(** The argument of the first type parameter naming [x] that has a type
    argument. *)
Definition type_arg (s : signature) (args : list arg) (x : string) : option ty :=
  fold_right (fun pa acc => match pa with
                            | (PType y, AType u) => if String.eqb y x then Some u else acc
                            | _ => acc
                            end) None (combine (sg_params s) args).

Lemma size_arg_In (s : signature) (args : list arg) (n : string) (k : N) :
  size_arg s args n = Some k -> In (PSize n, ASize k) (combine (sg_params s) args).
Proof.
  unfold size_arg. induction (combine (sg_params s) args) as [| [p a] l IH]; cbn; [discriminate |].
  intros H. destruct p as [? | ? | m | ?], a as [? | k' | ? | ? | ?]; try (right; now apply IH).
  destruct (String.eqb_spec m n); [injection H as <-; subst; now left | right; now apply IH].
Qed.

Lemma size_arg_exists (s : signature) (args : list arg) (n : string) (k : N) :
  In (PSize n, ASize k) (combine (sg_params s) args) -> exists k', size_arg s args n = Some k'.
Proof.
  unfold size_arg. induction (combine (sg_params s) args) as [| [p a] l IH]; cbn; [contradiction |].
  intros [E | H].
  - injection E as -> ->. rewrite String.eqb_refl. eauto.
  - destruct p as [? | ? | m | ?], a as [? | k' | ? | ? | ?]; try (apply IH; exact H).
    destruct (String.eqb m n); [eauto | apply IH, H].
Qed.

Lemma type_arg_In (s : signature) (args : list arg) (x : string) (u : ty) :
  type_arg s args x = Some u -> In (PType x, AType u) (combine (sg_params s) args).
Proof.
  unfold type_arg. induction (combine (sg_params s) args) as [| [p a] l IH]; cbn; [discriminate |].
  intros H. destruct p as [? | ? | ? | y], a as [? | ? | u' | ? | ?]; try (right; now apply IH).
  destruct (String.eqb_spec y x); [injection H as <-; subst; now left | right; now apply IH].
Qed.

Lemma type_arg_exists (s : signature) (args : list arg) (x : string) (u : ty) :
  In (PType x, AType u) (combine (sg_params s) args) -> exists u', type_arg s args x = Some u'.
Proof.
  unfold type_arg. induction (combine (sg_params s) args) as [| [p a] l IH]; cbn; [contradiction |].
  intros [E | H].
  - injection E as -> ->. rewrite String.eqb_refl. eauto.
  - destruct p as [? | ? | ? | y], a as [? | ? | u' | ? | ?]; try (apply IH; exact H).
    destruct (String.eqb y x); [eauto | apply IH, H].
Qed.

(** The variables of a parameter type, a size or type parameter, or a
    condition are variables of the signature. *)
Lemma param_ty_var (s : signature) (t : sig_ty) (v : sig_var) :
  In t (param_tys s) -> In v (ty_vars t) -> In v (fixed_vars s ++ used_vars s).
Proof.
  intros Ht Hv. apply in_app_iff. left. unfold fixed_vars. apply in_app_iff. left.
  apply in_flat_map. eauto.
Qed.

Lemma value_param_ty (s : signature) (t : sig_ty) :
  In (PValue t) (sg_params s) -> In t (param_tys s).
Proof.
  intros H. unfold param_tys. apply in_app_iff. left. apply in_flat_map.
  exists (PValue t). split; [exact H | now left].
Qed.

Lemma rest_param_ty (s : signature) (t : sig_ty) :
  sg_rest s = Some t -> In t (param_tys s).
Proof. intros H. unfold param_tys. rewrite H. apply in_app_iff. right. now left. Qed.

Lemma type_param_var (s : signature) (x : string) :
  In (PType x) (sg_params s) -> In (VType x) (fixed_vars s ++ used_vars s).
Proof.
  intros H. apply in_app_iff. left. unfold fixed_vars. apply in_app_iff. right.
  apply in_flat_map. exists (PType x). split; [exact H | now left].
Qed.

Lemma storable_cond_var (s : signature) (x : string) :
  In (CStorable x) (sg_conds s) -> In (VType x) (fixed_vars s ++ used_vars s).
Proof.
  intros H. apply in_app_iff. right. unfold used_vars. apply in_app_iff. right.
  apply in_flat_map. exists (CStorable x). split; [exact H | now left].
Qed.

(** A variable of a [(var T)], [(map K V)] or [(non-fungible-token T)]
    reference, or one that occurs only in event references, comes with
    a reference parameter. *)
Lemma ref_vars_param (s : signature) (v : sig_var) :
  In v (ref_vars s) -> exists r, In (PReference r) (sg_params s).
Proof.
  unfold ref_vars. rewrite in_flat_map. intros (q & Hq & Hv).
  destruct q; [cbn in Hv; contradiction | eauto | cbn in Hv; contradiction
              | cbn in Hv; contradiction].
Qed.

Lemma event_only_param (s : signature) (v : sig_var) :
  event_only s v = true -> exists r, In (PReference r) (sg_params s).
Proof.
  unfold event_only, event_tys. intros H. apply andb_true_iff in H as [H _].
  apply existsb_exists in H as (w & Hw & _). apply in_flat_map in Hw as (t & Ht & _).
  apply in_flat_map in Ht as (q & Hq & Ht).
  destruct q; [cbn in Ht; contradiction | eauto | cbn in Ht; contradiction
              | cbn in Ht; contradiction].
Qed.

(** *** Unfolding the type functions

    [apply_ty] and [ty_vars] are mutual fixpoints, and [simple_ty] and
    [positions] have a fixpoint inside for tuple fields; unfolded on a
    type with unknown components, they do not fold back. These
    equations unfold them one level, with the tuple fields given by a
    named function. *)

Section Unfold.
  Variable serialized_size : ty -> N.
  Variable sb : subst.
  Variable rest_sum : option N.

  Local Abbreviation app := (apply_ty serialized_size sb rest_sum).
  Local Abbreviation ev := (eval_size serialized_size sb rest_sum).

  (** The tuple fields, substituted. *)
  Fixpoint apply_fields (fs : list (string * sig_ty)) : option (list (string * ty)) :=
    match fs with
    | [] => Some []
    | (x, u) :: rest =>
        match app u, apply_fields rest with
        | Some v, Some vs => Some ((x, v) :: vs)
        | _, _ => None
        end
    end.

  Lemma app_buff n : app (SgBuff n) = option_map (fun k => TBuff (SLit k)) (ev n).
  Proof. reflexivity. Qed.
  Lemma app_ascii n : app (SgAscii n) = option_map (fun k => TAscii (SLit k)) (ev n).
  Proof. reflexivity. Qed.
  Lemma app_utf8 n : app (SgUtf8 n) = option_map (fun k => TUtf8 (SLit k)) (ev n).
  Proof. reflexivity. Qed.
  Lemma app_list n u :
    app (SgList n u) = match ev n, app u with
                       | Some k, Some v => Some (TList (SLit k) v)
                       | _, _ => None
                       end.
  Proof. reflexivity. Qed.
  Lemma app_optional u : app (SgOptional u) = option_map TOptional (app u).
  Proof. reflexivity. Qed.
  Lemma app_response u e :
    app (SgResponse u e) = match app u, app e with
                           | Some v, Some f => Some (TResponse v f)
                           | _, _ => None
                           end.
  Proof. reflexivity. Qed.
  Lemma app_tuple fs : app (SgTuple fs) = option_map TTuple (apply_fields fs).
  Proof. reflexivity. Qed.
  Lemma app_seq s n :
    app (SgSeq s n) = match sb_kinds sb s, ev n with
                      | Some k, Some m => Some (seq_ty k (SLit m))
                      | _, _ => None
                      end.
  Proof. reflexivity. Qed.
End Unfold.

(** The variables of tuple fields. *)
Fixpoint fields_vars (fs : list (string * sig_ty)) : list sig_var :=
  match fs with
  | [] => []
  | (_, u) :: rest => ty_vars u ++ fields_vars rest
  end.

Lemma ty_vars_list n u : ty_vars (SgList n u) = size_vars n ++ ty_vars u.
Proof. reflexivity. Qed.
Lemma ty_vars_response u e : ty_vars (SgResponse u e) = ty_vars u ++ ty_vars e.
Proof. reflexivity. Qed.
Lemma ty_vars_tuple fs : ty_vars (SgTuple fs) = fields_vars fs.
Proof. reflexivity. Qed.

(** Tuple fields have only numerals and variables as sizes. *)
Fixpoint simple_fields (fs : list (string * sig_ty)) : bool :=
  match fs with
  | [] => true
  | (_, u) :: rest => simple_ty u && simple_fields rest
  end.

Lemma simple_ty_tuple fs : simple_ty (SgTuple fs) = simple_fields fs.
Proof. reflexivity. Qed.

(** The positions in tuple fields, field by field. *)
Fixpoint positions_fields (fs : list (string * sig_ty)) (gs : list (string * ty))
    : list (sig_var * comp) :=
  match fs, gs with
  | (_, u) :: fs', (_, e) :: gs' => positions u e ++ positions_fields fs' gs'
  | _, _ => []
  end.

Lemma positions_tuple fs gs : positions (SgTuple fs) (TTuple gs) = positions_fields fs gs.
Proof. reflexivity. Qed.

Lemma fields_forall2b_cons (R : ty -> ty -> bool) y g gs x v vs :
  fields_forall2b R ((y, g) :: gs) ((x, v) :: vs)
  = String.eqb y x && R g v && fields_forall2b R gs vs.
Proof. reflexivity. Qed.

Section LeastValue.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** The hypothesis of [subtypeb_spec] and [join_spec], which this
      section uses to decide subtyping and the join. It is a hypothesis
      because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation sub := (subtypeb defs conforms).
  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Let sub_iff (s t : ty) : sub s t = true <-> subtype defs conforms s t :=
    sub_spec defs conforms conforms_sub_trait s t.

  (** *** Subtyping at the head

      Below a type of a shape, a type other than [never] has that shape,
      with smaller bounds and components below; and the rules build the
      converse. *)

  Lemma sub_never (u : ty) : sub TNever u = true.
  Proof. cbn [subtypeb]. apply orb_true_r. Qed.

  Lemma sub_buff (j a : N) : (j <= a)%N -> sub (TBuff (SLit j)) (TBuff (SLit a)) = true.
  Proof. intros H. apply N.leb_le in H. cbn [subtypeb]. now rewrite H, orb_true_r. Qed.

  Lemma sub_ascii (j a : N) : (j <= a)%N -> sub (TAscii (SLit j)) (TAscii (SLit a)) = true.
  Proof. intros H. apply N.leb_le in H. cbn [subtypeb]. now rewrite H, orb_true_r. Qed.

  Lemma sub_utf8 (j a : N) : (j <= a)%N -> sub (TUtf8 (SLit j)) (TUtf8 (SLit a)) = true.
  Proof. intros H. apply N.leb_le in H. cbn [subtypeb]. now rewrite H, orb_true_r. Qed.

  Lemma sub_list (j a : N) (e u : ty) :
    (j <= a)%N -> sub e u = true -> sub (TList (SLit j) e) (TList (SLit a) u) = true.
  Proof. intros H He. apply N.leb_le in H. cbn [subtypeb]. now rewrite H, He, orb_true_r. Qed.

  Lemma sub_optional (e u : ty) : sub e u = true -> sub (TOptional e) (TOptional u) = true.
  Proof. intros He. cbn [subtypeb]. now rewrite He, orb_true_r. Qed.

  Lemma sub_response (e1 e2 u1 u2 : ty) :
    sub e1 u1 = true -> sub e2 u2 = true -> sub (TResponse e1 e2) (TResponse u1 u2) = true.
  Proof. intros H1 H2. cbn [subtypeb]. now rewrite H1, H2, orb_true_r. Qed.

  Lemma sub_tuple (gs us : list (string * ty)) :
    fields_forall2b sub gs us = true -> sub (TTuple gs) (TTuple us) = true.
  Proof. intros H. cbn [subtypeb]. now rewrite H, orb_true_r. Qed.

  Local Ltac head_inv H :=
    cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
    [apply ty_eqb_true in H; injection H as <-; try lia | ].

  Lemma below_buff_at (a : N) (d : ty) :
    is_never d = false -> sub d (TBuff (SLit a)) = true ->
    exists j, d = TBuff (SLit j) /\ (j <= a)%N.
  Proof.
    intros En H. destruct (below_buff defs conforms a d En H) as (j & Hj & _).
    apply as_buff_inv in Hj. subst d. exists j. split; [reflexivity |].
    head_inv H. now apply N.leb_le.
  Qed.

  Lemma below_ascii_at (a : N) (d : ty) :
    is_never d = false -> sub d (TAscii (SLit a)) = true ->
    exists j, d = TAscii (SLit j) /\ (j <= a)%N.
  Proof.
    intros En H. destruct (below_ascii defs conforms a d En H) as (j & Hj & _).
    apply as_ascii_inv in Hj. subst d. exists j. split; [reflexivity |].
    head_inv H. now apply N.leb_le.
  Qed.

  Lemma below_utf8_at (a : N) (d : ty) :
    is_never d = false -> sub d (TUtf8 (SLit a)) = true ->
    exists j, d = TUtf8 (SLit j) /\ (j <= a)%N.
  Proof.
    intros En H. destruct (below_utf8 defs conforms a d En H) as (j & Hj & _).
    apply as_utf8_inv in Hj. subst d. exists j. split; [reflexivity |].
    head_inv H. now apply N.leb_le.
  Qed.

  Lemma below_list_at (a : N) (u d : ty) :
    is_never d = false -> sub d (TList (SLit a) u) = true ->
    exists j e, d = TList (SLit j) e /\ (j <= a)%N /\ sub e u = true.
  Proof.
    intros En H. destruct (below_list defs conforms a u d En H) as ([j e] & Hp & He).
    apply as_list_inv in Hp. cbn in Hp, He. subst d. exists j, e.
    split; [reflexivity | split; [| exact He]].
    head_inv H. apply andb_true_iff in H as [H _]. now apply N.leb_le.
  Qed.

  Lemma below_optional_at (u d : ty) :
    is_never d = false -> sub d (TOptional u) = true ->
    exists e, d = TOptional e /\ sub e u = true.
  Proof.
    intros En H. destruct (below_optional defs conforms u d En H) as (e & He & Hs).
    apply as_optional_inv in He. eauto.
  Qed.

  Lemma below_response_at (u1 u2 d : ty) :
    is_never d = false -> sub d (TResponse u1 u2) = true ->
    exists e1 e2, d = TResponse e1 e2 /\ sub e1 u1 = true /\ sub e2 u2 = true.
  Proof.
    intros En H. destruct (below_response defs conforms u1 u2 d En H) as ([e1 e2] & He & H1 & H2).
    apply as_response_inv in He. cbn in *. eauto.
  Qed.

  Lemma below_tuple_at (us : list (string * ty)) (d : ty) :
    is_never d = false -> sub d (TTuple us) = true ->
    exists gs, d = TTuple gs /\ fields_forall2b sub gs us = true.
  Proof.
    intros En H. destruct (below_tuple defs conforms us d En H) as (gs & Hg & Hf).
    apply as_tuple_inv in Hg. eauto.
  Qed.

  (** *** Lower bounds of sizes are below every instantiation

      The candidate gives a size variable the largest of its lower
      bounds. That is no more than any instantiation gives it: a size an
      argument has at the variable's position is at most the size the
      instantiated parameter has there, since the argument is below the
      parameter ([lower_bounds_below]). The proof goes down the
      parameter type and the argument's type together; below a shape,
      an argument other than [never] has the same shape, and [never]
      has no size position. *)

  (** Each size [j] that [d] has at a position of a size variable [n] of
      [t] is at most what [σ] gives [n]. *)
  Definition bounds_below (sb : subst) (t : sig_ty) (d : ty) : Prop :=
    forall n j, In (VSize n, CSize j) (positions t d) ->
                exists m, sb_sizes sb n = Some m /\ (j <= m)%N.

  Local Ltac never_first d En :=
    destruct (is_never d) eqn:En;
    [destruct d; try discriminate En; intros ? ? Hin; cbn in Hin; contradiction |].

  Theorem lower_bounds_below (sb : subst) (t : sig_ty) :
    forall u d, app sb t = Some u -> sub d u = true -> bounds_below sb t d.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => forall u d, app sb t = Some u -> sub d u = true -> bounds_below sb t d)
             (fun _ => True)); try (intros; exact I).
    (* No size position. *)
    1-5: intros u d _ _ n j Hin; cbn in Hin; contradiction.
    (* Buffers and strings: the bound of [d] is below the parameter's. *)
    1-3: intros sz _ u d Hu Hsub;
         first [rewrite app_buff in Hu | rewrite app_ascii in Hu | rewrite app_utf8 in Hu];
         destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
         cbn in Hu; [| discriminate]; injection Hu as <-;
         never_first d En;
         first [ destruct (below_buff_at a d En Hsub) as (j0 & -> & Hle)
               | destruct (below_ascii_at a d En Hsub) as (j0 & -> & Hle)
               | destruct (below_utf8_at a d En Hsub) as (j0 & -> & Hle) ];
         intros n j Hin; destruct sz; cbn in Hin; try contradiction;
         destruct Hin as [Hin | []]; injection Hin as <- <-; cbn in Ea; eauto.
    (* Lists: the bound, then the element type. *)
    - intros sz t _ IH u d Hu Hsub. rewrite app_list in Hu.
      destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
        destruct (app sb t) as [v |] eqn:Ev; cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct (below_list_at a v d En Hsub) as (j0 & e & -> & Hle & He).
      intros n j Hin. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + destruct sz; cbn in Hin; try contradiction.
        destruct Hin as [Hin | []]. injection Hin as <- <-. cbn in Ea. eauto.
      + exact (IH v e eq_refl He n j Hin).
    - intros t IH u d Hu Hsub. rewrite app_optional in Hu.
      destruct (app sb t) as [v |] eqn:Ev; cbn in Hu; [| discriminate]. injection Hu as <-.
      never_first d En. destruct (below_optional_at v d En Hsub) as (e & -> & He).
      intros n j Hin. exact (IH v e eq_refl He n j Hin).
    - intros t1 t2 IH1 IH2 u d Hu Hsub. rewrite app_response in Hu.
      destruct (app sb t1) as [v1 |] eqn:Ev1, (app sb t2) as [v2 |] eqn:Ev2;
        cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct (below_response_at v1 v2 d En Hsub) as (e1 & e2 & -> & He1 & He2).
      intros n j Hin. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + exact (IH1 v1 e1 eq_refl He1 n j Hin).
      + exact (IH2 v2 e2 eq_refl He2 n j Hin).
    (* Tuples: field by field. *)
    - intros fs IH u d Hu Hsub. rewrite app_tuple in Hu.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hu; [| discriminate].
      injection Hu as <-. never_first d En.
      destruct (below_tuple_at us d En Hsub) as (gs & -> & Hf).
      intros n j Hin. rewrite positions_tuple in Hin. clear Hsub En.
      revert us gs Eus Hf Hin. induction IH as [| [x t] fs' Ht _ IHrec]; intros us gs Eus Hf Hin.
      + cbn in Hin. contradiction.
      + cbn [apply_fields] in Eus.
        destruct (app sb t) as [v |] eqn:Ev; [| cbn in Eus; discriminate].
        destruct (apply_fields serialized_size sb None fs') as [vs |] eqn:Evs;
          cbn in Eus; [| discriminate].
        injection Eus as <-.
        destruct gs as [| [y g] gs']; [cbn in Hf; discriminate |].
        rewrite fields_forall2b_cons in Hf.
        apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [_ Hg].
        cbn [positions_fields] in Hin. apply in_app_iff in Hin as [Hin | Hin].
        * exact (Ht v g Ev Hg n j Hin).
        * exact (IHrec vs gs' eq_refl Hrest Hin).
    (* A type variable: no size position. *)
    - intros x u d _ _ n j Hin. cbn in Hin. destruct Hin as [Hin | []]. discriminate.
    (* A sequence of a kind variable: the bound, by kind. *)
    - intros s sz _ u d Hu Hsub. rewrite app_seq in Hu.
      destruct (sb_kinds sb s) as [k |] eqn:Ek,
        (eval_size serialized_size sb None sz) as [a |] eqn:Ea; cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct k as [| | | el]; cbn [seq_ty] in Hsub;
        first [ destruct (below_buff_at a d En Hsub) as (j0 & -> & Hle)
              | destruct (below_ascii_at a d En Hsub) as (j0 & -> & Hle)
              | destruct (below_utf8_at a d En Hsub) as (j0 & -> & Hle)
              | destruct (below_list_at a el d En Hsub) as (j0 & e & -> & Hle & _) ];
        intros n j Hin; cbn [positions as_seq] in Hin;
        (destruct Hin as [Hin | Hin]; [discriminate |]);
        destruct sz; cbn in Hin; try contradiction;
        destruct Hin as [Hin | []]; injection Hin as <- <-; cbn in Ea; eauto.
    (* An element type: a position of the kind variable, not of a size. *)
    - intros s u d _ _ n j Hin. destruct Hin as [Hin | []]. discriminate.
    (* A trait or a contract literal: no size position. *)
    - intros x u d _ _ n j Hin. cbn in Hin. contradiction.
    - intros c u d _ _ n j Hin. cbn in Hin. contradiction.
  Qed.

  (** *** Lowering sizes to their lower bounds

      The converse direction, for completeness: when a least
      instantiation exists, the candidate is an instantiation too. The
      candidate agrees with it on types and kinds, and its sizes are no
      larger but still at least the lower bounds. An instantiation
      whose sizes are lowered that way is still one ([lower_sizes]):
      every argument below the parameter type under the first is below
      it under the second. This needs sizes in the parameter type to be
      numerals or variables ([simple_ty]): a lowered variable inside a
      sum could take the sum below an argument's size. *)

  (** [σ'] gives the type and kind variables of [t] what [σ] gives
      them. *)
  Definition agree (sb sb' : subst) (t : sig_ty) : Prop :=
    forall v, In v (ty_vars t) ->
      match v with
      | VType x => sb_types sb' x = sb_types sb x
      | VKind x => sb_kinds sb' x = sb_kinds sb x
      | VSize _ => True
      end.

  (** If [σ] instantiates [t], and [σ'] gives the same types and kinds
      and a size to each size variable, [σ'] instantiates it too, to a
      type that every argument below [t[σ]] is below, provided [σ']'s
      sizes are at least the argument's at their positions. *)
  Theorem lower_sizes (sb sb' : subst) (t : sig_ty) :
    simple_ty t = true -> forall u, app sb t = Some u -> agree sb sb' t ->
    (forall n, In (VSize n) (ty_vars t) -> sb_sizes sb' n <> None) ->
    exists u', app sb' t = Some u'
               /\ forall d, sub d u = true -> bounds_below sb' t d -> sub d u' = true.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true -> forall u, app sb t = Some u -> agree sb sb' t ->
                       (forall n, In (VSize n) (ty_vars t) -> sb_sizes sb' n <> None) ->
                       exists u', app sb' t = Some u'
                         /\ forall d, sub d u = true -> bounds_below sb' t d -> sub d u' = true)
             (fun _ => True)); try (intros; exact I).
    (* No variable: the same type. *)
    1-5: intros _ u Hu _ _; exists u; split; [exact Hu | intros d Hd _; exact Hd].
    (* Buffers and strings: a numeral bound is unchanged, and a variable
       bound covers the argument's. *)
    1-3: intros sz _ Hs u Hu _ Hdef; cbn in Hs;
         destruct sz as [l | x | | | |]; try discriminate Hs;
         [ exists u; split; [exact Hu | intros d Hd _; exact Hd] |];
         cbn in Hu; destruct (sb_sizes sb x) as [a |] eqn:Ea; cbn in Hu; [| discriminate];
         injection Hu as <-;
         destruct (sb_sizes sb' x) as [a' |] eqn:Ea';
         [| exfalso; apply (Hdef x); [now left | exact Ea']];
         eexists; split; [cbn; rewrite Ea'; reflexivity |];
         intros d Hd Hb; destruct (is_never d) eqn:En;
         [destruct d; try discriminate En; apply sub_never |];
         first [ destruct (below_buff_at a d En Hd) as (j & -> & _); apply sub_buff
               | destruct (below_ascii_at a d En Hd) as (j & -> & _); apply sub_ascii
               | destruct (below_utf8_at a d En Hd) as (j & -> & _); apply sub_utf8 ];
         destruct (Hb x j) as (m & Hm & Hle); [now left |];
         rewrite Ea' in Hm; injection Hm as <-; exact Hle.
    (* Lists. *)
    - intros sz t _ IH Hs u Hu Hag Hdef. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hsz Ht].
      rewrite app_list in Hu.
      destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
        destruct (app sb t) as [v |] eqn:Ev; cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct (IH Ht v eq_refl) as (v' & Ev' & Hlow).
      { intros w Hw. apply Hag. rewrite ty_vars_list. apply in_app_iff. now right. }
      { intros n Hn. apply Hdef. rewrite ty_vars_list. apply in_app_iff. now right. }
      (* The bound under [σ']: the same numeral, or the variable's size. *)
      assert (Ha' : exists a', eval_size serialized_size sb' None sz = Some a').
      { destruct sz as [l | x | | | |]; try discriminate Hsz.
        - now exists l.
        - destruct (sb_sizes sb' x) as [a' |] eqn:E; [now exists a' |].
          exfalso. apply (Hdef x); [| exact E].
          rewrite ty_vars_list. apply in_app_iff. left. now left. }
      destruct Ha' as (a' & Ea').
      exists (TList (SLit a') v'). split; [rewrite app_list, Ea', Ev'; reflexivity |].
      intros d Hd Hb. destruct (is_never d) eqn:En; [destruct d; try discriminate En; apply sub_never |].
      destruct (below_list_at a v d En Hd) as (j & e & -> & Hle & He).
      apply sub_list.
      + destruct sz as [l | x | | | |]; try discriminate Hsz.
        * cbn in Ea, Ea'. injection Ea as <-. injection Ea' as <-. exact Hle.
        * destruct (Hb x j) as (m & Hm & Hle'); [cbn [positions]; apply in_app_iff; left; now left |].
          cbn in Ea'. rewrite Ea' in Hm. injection Hm as <-. exact Hle'.
      + apply Hlow; [exact He |]. intros n j' Hin. apply Hb. cbn [positions].
        apply in_app_iff. now right.
    - intros t IH Hs u Hu Hag Hdef. cbn [simple_ty] in Hs. rewrite app_optional in Hu.
      destruct (app sb t) as [v |] eqn:Ev; cbn in Hu; [| discriminate]. injection Hu as <-.
      destruct (IH Hs v eq_refl Hag Hdef) as (v' & Ev' & Hlow).
      exists (TOptional v'). split; [rewrite app_optional, Ev'; reflexivity |].
      intros d Hd Hb. destruct (is_never d) eqn:En; [destruct d; try discriminate En; apply sub_never |].
      destruct (below_optional_at v d En Hd) as (e & -> & He).
      apply sub_optional, Hlow; [exact He | exact Hb].
    - intros t1 t2 IH1 IH2 Hs u Hu Hag Hdef. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hs1 Hs2].
      rewrite app_response in Hu.
      destruct (app sb t1) as [v1 |] eqn:Ev1, (app sb t2) as [v2 |] eqn:Ev2;
        cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct (IH1 Hs1 v1 eq_refl) as (v1' & Ev1' & Hlow1).
      { intros w Hw. apply Hag. rewrite ty_vars_response. apply in_app_iff. now left. }
      { intros n Hn. apply Hdef. rewrite ty_vars_response. apply in_app_iff. now left. }
      destruct (IH2 Hs2 v2 eq_refl) as (v2' & Ev2' & Hlow2).
      { intros w Hw. apply Hag. rewrite ty_vars_response. apply in_app_iff. now right. }
      { intros n Hn. apply Hdef. rewrite ty_vars_response. apply in_app_iff. now right. }
      exists (TResponse v1' v2'). split; [rewrite app_response, Ev1', Ev2'; reflexivity |].
      intros d Hd Hb. destruct (is_never d) eqn:En; [destruct d; try discriminate En; apply sub_never |].
      destruct (below_response_at v1 v2 d En Hd) as (e1 & e2 & -> & He1 & He2).
      apply sub_response.
      + apply Hlow1; [exact He1 |]. intros n j Hin. apply Hb. cbn [positions].
        apply in_app_iff. now left.
      + apply Hlow2; [exact He2 |]. intros n j Hin. apply Hb. cbn [positions].
        apply in_app_iff. now right.
    (* Tuples: field by field. *)
    - intros fs IH Hs u Hu Hag Hdef. rewrite simple_ty_tuple in Hs. rewrite app_tuple in Hu.
      unfold agree in Hag. rewrite ty_vars_tuple in Hag, Hdef.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hu; [| discriminate].
      injection Hu as <-.
      cut (exists us', apply_fields serialized_size sb' None fs = Some us'
                       /\ forall gs, fields_forall2b sub gs us = true ->
                          (forall n j, In (VSize n, CSize j) (positions_fields fs gs) ->
                                       exists m, sb_sizes sb' n = Some m /\ (j <= m)%N) ->
                          fields_forall2b sub gs us' = true).
      { intros (us' & Eus' & Hlow). exists (TTuple us').
        split; [rewrite app_tuple, Eus'; reflexivity |].
        intros d Hd Hb. destruct (is_never d) eqn:En; [destruct d; try discriminate En; apply sub_never |].
        destruct (below_tuple_at us d En Hd) as (gs & -> & Hf).
        apply sub_tuple, Hlow; [exact Hf |]. intros n j Hin. apply Hb.
        rewrite positions_tuple. exact Hin. }
      revert us Eus Hs Hag Hdef. induction IH as [| [x t] fs' Ht _ IHrec]; intros us Eus Hs Hag Hdef.
      + cbn in Eus. injection Eus as <-. exists []. split; [reflexivity |].
        intros [| [y g] gs] Hf _; [reflexivity | cbn in Hf; discriminate].
      + cbn [apply_fields simple_fields fields_vars] in Eus, Hs, Hag, Hdef.
        apply andb_true_iff in Hs as [Hst Hsr].
        destruct (app sb t) as [v |] eqn:Ev; [| cbn in Eus; discriminate].
        destruct (apply_fields serialized_size sb None fs') as [vs |] eqn:Evs;
          cbn in Eus; [| discriminate].
        injection Eus as <-.
        destruct (Ht Hst v Ev) as (v' & Ev' & Hlow).
        { intros w Hw. apply Hag. apply in_app_iff. now left. }
        { intros n Hn. apply Hdef. apply in_app_iff. now left. }
        destruct (IHrec vs eq_refl Hsr) as (vs' & Evs' & Hlows).
        { intros w Hw. apply Hag. apply in_app_iff. now right. }
        { intros n Hn. apply Hdef. apply in_app_iff. now right. }
        cbn [snd] in Ev', Hlow.
        exists ((x, v') :: vs'). split; [cbn [apply_fields]; now rewrite Ev', Evs' |].
        intros [| [y g] gs'] Hf Hb; [cbn in Hf; discriminate |].
        rewrite fields_forall2b_cons in Hf |- *.
        apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [Hyx Hg].
        assert (Hg' : sub g v' = true).
        { apply Hlow; [exact Hg |]. intros n j Hin. apply Hb. cbn [positions_fields].
          apply in_app_iff. now left. }
        assert (Hr' : fields_forall2b sub gs' vs' = true).
        { apply Hlows; [exact Hrest |]. intros n j Hin. apply Hb. cbn [positions_fields].
          apply in_app_iff. now right. }
        now rewrite Hyx, Hg', Hr'.
    (* A type variable: the same type. *)
    - intros x _ u Hu Hag _. exists u. split; [| intros d Hd _; exact Hd].
      cbn in Hu |- *. rewrite (Hag (VType x)); [exact Hu | now left].
    (* A sequence of a kind variable: the same kind, and the bound as for
       a buffer. *)
    - intros s sz _ Hs u Hu Hag Hdef. cbn [simple_ty] in Hs. rewrite app_seq in Hu.
      destruct (sb_kinds sb s) as [k |] eqn:Ek,
        (eval_size serialized_size sb None sz) as [a |] eqn:Ea; cbn in Hu; try discriminate.
      injection Hu as <-.
      assert (Ek' : sb_kinds sb' s = Some k) by (rewrite (Hag (VKind s)); [exact Ek | now left]).
      destruct sz as [l | x | | | |]; try discriminate Hs.
      + exists (seq_ty k (SLit l)). cbn in Ea. injection Ea as <-.
        split; [cbn; now rewrite Ek' | intros d Hd _; exact Hd].
      + destruct (sb_sizes sb' x) as [a' |] eqn:Ea';
          [| exfalso; apply (Hdef x); [right; now left | exact Ea']].
        exists (seq_ty k (SLit a')). split; [cbn; now rewrite Ek', Ea' |].
        intros d Hd Hb. destruct (is_never d) eqn:En; [destruct d; try discriminate En; apply sub_never |].
        destruct k as [| | | el]; cbn [seq_ty] in Hd |- *;
          first [ destruct (below_buff_at a d En Hd) as (j & -> & _); apply sub_buff
                | destruct (below_ascii_at a d En Hd) as (j & -> & _); apply sub_ascii
                | destruct (below_utf8_at a d En Hd) as (j & -> & _); apply sub_utf8
                | destruct (below_list_at a el d En Hd) as (j & e & -> & _ & He);
                  apply sub_list; [| exact He] ];
          (destruct (Hb x j) as (m & Hm & Hle); [cbn; right; now left |]);
          rewrite Ea' in Hm; injection Hm as <-; exact Hle.
    (* An element type: the same kind. *)
    - intros s _ u Hu Hag _. exists u. split; [| intros d Hd _; exact Hd].
      cbn in Hu |- *. rewrite (Hag (VKind s)); [exact Hu | now left].
    (* A trait or a contract literal: the same type. *)
    - intros x _ u Hu _ _. exists u. split; [exact Hu | intros d Hd _; exact Hd].
    - intros c _ u Hu _ _. exists u. split; [exact Hu | intros d Hd _; exact Hd].
  Qed.

  (** *** The candidate

      [least_valueb] computes a candidate substitution, [value_cand],
      and keeps it when it passes [check_value_inst]. *)

  (** The candidate substitution, from the lower bounds [cs] of the value
      and rest arguments:
      - a type variable: the type argument of a type parameter naming
        it, or else the join of its lower bounds, [never] for none, and
        nothing when the join is undefined;
      - a size variable: the size argument of a size parameter naming
        it, or else the largest of its lower bounds, [0] for none;
      - a kind variable: the join of its lower bounds and of the bounds
        on its element type ([kind_join]), nothing when there is none. *)
  Definition value_cand (s : signature) (args : list arg) (ra : option rest_args) : subst :=
    let cs := value_comps s args ra in
    {| sb_types := fun x => match type_arg s args x with
                            | Some u => Some u
                            | None => join_list defs conforms (types_at x cs)
                            end;
       sb_sizes := fun n => match size_arg s args n with
                            | Some k => Some k
                            | None => Some (max_bound (sizes_at n cs))
                            end;
       sb_kinds := fun v => kind_join defs conforms (kinds_at v cs) (elems_at v cs) |}.

  (** The candidate, when it is an instantiation. *)
  Definition least_valueb (s : signature) (args : list arg) (ra : option rest_args)
      : option subst :=
    let sb := value_cand s args ra in
    if check_value_inst defs conforms serialized_size sb s args ra then Some sb else None.

  (** A value instantiation has no reference parameter: [param_ok] pairs
      none with an argument. *)
  Lemma value_inst_no_ref (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (r : ref_kind sig_ty) :
    is_value_instantiation defs conforms serialized_size sb s args ra ->
    ~ In (PReference r) (sg_params s).
  Proof.
    intros (_ & Hp & _) Hin. destruct (Forall2_combine_left _ _ _ _ Hp Hin) as (b & _ & Hb).
    inversion Hb.
  Qed.

  (** Every instantiation gives a size variable at least each of its
      lower bounds: [lower_bounds_below], for each value argument, rest
      argument and spread element. *)
  Lemma value_lower_size (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (n : string) (j : N) :
    is_value_instantiation defs conforms serialized_size sb s args ra ->
    value_lower s args ra (VSize n) (CSize j) ->
    exists m, sb_sizes sb n = Some m /\ (j <= m)%N.
  Proof.
    intros (_ & Hp & Hr & _) [(t & a & Hin & Hpos) | Hrest].
    - pose proof (Forall2_combine _ _ _ _ _ Hp Hin) as Ho.
      inversion Ho as [? ? u Hu Hs | |]; subst.
      exact (lower_bounds_below sb t u a Hu (proj2 (sub_iff _ _) Hs) n j Hpos).
    - destruct (sg_rest s) as [t |], ra as [[ts | l] |]; cbn in Hr, Hrest; try contradiction.
      + destruct Hrest as (a & Ha & Hpos). destruct Hr as (_ & u & Hu & Hall).
        rewrite Forall_forall in Hall.
        exact (lower_bounds_below sb t u a Hu (proj2 (sub_iff _ _) (Hall a Ha)) n j Hpos).
      + destruct l; try contradiction. destruct Hr as (u & k & Hu & Hs).
        apply sub_iff in Hs.
        destruct (below_list_at k u (TList n0 l) eq_refl Hs) as (j0 & e & Eq & _ & He).
        injection Eq as _ ->.
        exact (lower_bounds_below sb t u e Hu He n j Hrest).
  Qed.

  (** *** Soundness

      A candidate that passes the check is least ([value_cand_least]):
      its type and kind variables are the joins of their lower bounds
      ([join_list_spec], [kind_join_spec]), and its sizes are at most
      any instantiation's ([value_lower_size]). *)

  Theorem value_cand_least (s : signature) (args : list arg) (ra : option rest_args) :
    check_value_inst defs conforms serialized_size (value_cand s args ra) s args ra = true ->
    least_value defs conforms serialized_size (value_cand s args ra) s args ra.
  Proof.
    intros Hc. apply (check_value_inst_spec defs conforms serialized_size conforms_sub_trait) in Hc.
    pose proof Hc as Hinst. destruct Hc as (Has & _). rewrite Forall_forall in Has.
    split; [exact Hinst | split; [| split]].
    - (* A type variable no argument fixes: the join of its lower bounds. *)
      intros x Hx Hnf. specialize (Has _ Hx). unfold value_cand in Has |- *.
      cbn [assigned sb_types] in Has |- *.
      destruct (type_arg s args x) as [u |] eqn:Ea.
      + exfalso. apply Hnf. left. apply type_arg_In in Ea. exact (in_combine_l _ _ _ _ Ea).
      + destruct (join_list defs conforms (types_at x (value_comps s args ra))) as [t |] eqn:Ej;
          [| contradiction].
        exists t. split; [reflexivity |].
        refine (proj1 (join_list_spec defs conforms conforms_sub_trait _ _ t _) Ej).
        intros u. rewrite types_at_spec. apply value_comps_spec.
    - (* A size variable no argument fixes: the largest of its lower
         bounds. *)
      intros n _ Hnf. unfold value_cand. cbn [sb_sizes].
      destruct (size_arg s args n) as [k0 |] eqn:Ea.
      + exfalso. apply Hnf. left. apply size_arg_In in Ea. exact (in_combine_l _ _ _ _ Ea).
      + eexists. split; [reflexivity |]. split.
        * intros j Hj. apply max_bound_ge, sizes_at_spec, value_comps_spec, Hj.
        * destruct (max_bound_cases (sizes_at n (value_comps s args ra))) as [-> | Hin];
            [now left | right].
          apply sizes_at_spec, value_comps_spec in Hin. exact Hin.
    - (* A kind variable: the join of its kinds and element bounds. *)
      intros v Hv _. specialize (Has _ Hv). unfold value_cand in Has |- *.
      cbn [assigned sb_kinds] in Has |- *.
      destruct (kind_join defs conforms (kinds_at v (value_comps s args ra))
                  (elems_at v (value_comps s args ra))) as [k |] eqn:Ek; [| contradiction].
      exists k. split; [reflexivity |].
      refine (proj1 (kind_join_spec defs conforms conforms_sub_trait _ _ _ _ k _ _) Ek).
      + intros k'. rewrite kinds_at_spec. apply value_comps_spec.
      + intros u. rewrite elems_at_spec. apply value_comps_spec.
  Qed.

  Corollary least_valueb_sound (s : signature) (args : list arg) (ra : option rest_args)
      (sb : subst) :
    least_valueb s args ra = Some sb -> least_value defs conforms serialized_size sb s args ra.
  Proof.
    unfold least_valueb. destruct (check_value_inst _ _ _ _ _ _ _) eqn:Ec; [| discriminate].
    intros [= <-]. now apply value_cand_least.
  Qed.

  (** *** Completeness

      For a signature with simple sizes, when a least instantiation
      exists, the candidate passes the check ([value_cand_complete]). It
      gives the same types and kinds as the least instantiation, since
      both are the joins of the same lower bounds, and sizes that are at
      least the lower bounds and at most the least instantiation's. So
      [lower_sizes] carries each parameter over from the least
      instantiation to the candidate, and the conditions hold since the
      types are the same and the sizes no larger. *)

  Theorem value_cand_complete (s : signature) (args : list arg) (ra : option rest_args)
      (sb : subst) :
    simple_params s = true -> least_value defs conforms serialized_size sb s args ra ->
    check_value_inst defs conforms serialized_size (value_cand s args ra) s args ra = true.
  Proof.
    intros Hsimple (Hinst & Htypes & Hsizes & Hkinds).
    apply (check_value_inst_spec defs conforms serialized_size conforms_sub_trait).
    pose proof Hinst as (Has & Hp & Hr & Hc). rewrite Forall_forall in Has, Hc.
    remember (value_cand s args ra) as cand eqn:Ecand.
    assert (Hnoref : forall r, ~ In (PReference r) (sg_params s))
      by (intros r; exact (value_inst_no_ref sb s args ra r Hinst)).
    (* The candidate gives the types of the least instantiation. *)
    assert (Ht : forall x, In (VType x) (fixed_vars s ++ used_vars s) ->
                           sb_types cand x = sb_types sb x).
    { intros x Hx. subst cand. unfold value_cand. cbn [sb_types].
      destruct (type_arg s args x) as [u |] eqn:Ea.
      - apply type_arg_In in Ea. pose proof (Forall2_combine _ _ _ _ _ Hp Ea) as Ho.
        inversion Ho as [| | x' u' Hu]; subst. now rewrite Hu.
      - assert (Hnf : ~ type_fixed s x).
        { intros [HP | [HR | HE]].
          - destruct (Forall2_combine_left _ _ _ _ Hp HP) as (b & Hin & Ho).
            inversion Ho as [| | x' u Hu]; subst.
            destruct (type_arg_exists s args x u Hin) as (u' & E). congruence.
          - destruct (ref_vars_param s _ HR) as (r & Hr'). exact (Hnoref r Hr').
          - destruct (event_only_param s _ HE) as (r & Hr'). exact (Hnoref r Hr'). }
        destruct (Htypes x Hx Hnf) as (t & Hsb & Hj). rewrite Hsb.
        refine (proj2 (join_list_spec defs conforms conforms_sub_trait _ _ t _) Hj).
        intros u. rewrite types_at_spec. apply value_comps_spec. }
    (* And its kinds. *)
    assert (Hk : forall v, In (VKind v) (fixed_vars s ++ used_vars s) ->
                           sb_kinds cand v = sb_kinds sb v).
    { intros v Hv. subst cand. unfold value_cand. cbn [sb_kinds].
      destruct (Hkinds v Hv) as (k & Hsb & Hj).
      { intros HR. destruct (ref_vars_param s _ HR) as (r & Hr'). exact (Hnoref r Hr'). }
      rewrite Hsb. refine (proj2 (kind_join_spec defs conforms conforms_sub_trait _ _ _ _ k _ _) Hj).
      - intros k'. rewrite kinds_at_spec. apply value_comps_spec.
      - intros u. rewrite elems_at_spec. apply value_comps_spec. }
    (* Its sizes: at least the lower bounds, at most the least
       instantiation's, and the size argument where there is one. *)
    assert (Hsz : forall n, exists m, sb_sizes cand n = Some m
                    /\ (forall j, value_lower s args ra (VSize n) (CSize j) -> (j <= m)%N)
                    /\ (forall m', sb_sizes sb n = Some m' -> (m <= m')%N)
                    /\ (forall k, In (PSize n, ASize k) (combine (sg_params s) args) -> m = k)).
    { intros n. subst cand. unfold value_cand. cbn [sb_sizes].
      destruct (size_arg s args n) as [k0 |] eqn:Ea.
      - apply size_arg_In in Ea.
        assert (Hk0 : sb_sizes sb n = Some k0).
        { pose proof (Forall2_combine _ _ _ _ _ Hp Ea) as Ho. inversion Ho; subst. assumption. }
        exists k0. split; [reflexivity | split; [| split]].
        + intros j Hj. destruct (value_lower_size sb s args ra n j Hinst Hj) as (m & Hm & Hle).
          rewrite Hk0 in Hm. injection Hm as <-. exact Hle.
        + intros m' Hm'. rewrite Hk0 in Hm'. injection Hm' as <-. lia.
        + intros k Hin. pose proof (Forall2_combine _ _ _ _ _ Hp Hin) as Ho.
          inversion Ho; subst. congruence.
      - exists (max_bound (sizes_at n (value_comps s args ra))).
        split; [reflexivity | split; [| split]].
        + intros j Hj. apply max_bound_ge, sizes_at_spec, value_comps_spec, Hj.
        + intros m' Hm'. apply max_bound_le, Forall_forall. intros j Hj.
          apply sizes_at_spec, value_comps_spec in Hj.
          destruct (value_lower_size sb s args ra n j Hinst Hj) as (m & Hm & Hle).
          rewrite Hm' in Hm. injection Hm as <-. exact Hle.
        + intros k Hin. destruct (size_arg_exists s args n k Hin) as (k' & E). congruence. }
    assert (Hag : forall t, In t (param_tys s) -> agree sb cand t).
    { intros t Ht' v Hv. pose proof (param_ty_var s t v Ht' Hv) as Hvars.
      destruct v as [x | n | x]; [exact (Ht x Hvars) | exact I | exact (Hk x Hvars)]. }
    assert (Hdef : forall t n, In (VSize n) (ty_vars t) -> sb_sizes cand n <> None).
    { intros t n _. destruct (Hsz n) as (m & Hm & _). congruence. }
    assert (Hbound : forall t d,
               (forall n j, In (VSize n, CSize j) (positions t d) ->
                            value_lower s args ra (VSize n) (CSize j)) ->
               bounds_below cand t d).
    { intros t d Hpos n j Hin. destruct (Hsz n) as (m & Hm & Hlow & _).
      exists m. split; [exact Hm |]. apply Hlow, Hpos, Hin. }
    assert (Hsimple' : forall t, In t (param_tys s) -> simple_ty t = true).
    { intros t Ht'. unfold simple_params in Hsimple. rewrite forallb_forall in Hsimple.
      exact (Hsimple t Ht'). }
    clear Ecand.
    split; [| split; [| split]].
    - (* Every variable is assigned. *)
      apply Forall_forall. intros v Hv. destruct v as [x | n | x]; cbn [assigned].
      + rewrite (Ht x Hv). exact (Has _ Hv).
      + destruct (Hsz n) as (m & Hm & _). congruence.
      + rewrite (Hk x Hv). exact (Has _ Hv).
    - (* Each parameter accepts its argument. *)
      apply (Forall2_combine_impl _ _ _ _ Hp). intros p a Hin Ho.
      inversion Ho as [t a' u Hu Hs | n k Hsk | x u Hu]; subst.
      + assert (HtP : In t (param_tys s)) by exact (value_param_ty s t (in_combine_l _ _ _ _ Hin)).
        destruct (lower_sizes sb cand t (Hsimple' t HtP) u Hu (Hag t HtP) (Hdef t))
          as (u' & Hu' & Hlow).
        econstructor; [exact Hu' |]. apply sub_iff, Hlow; [now apply sub_iff |].
        apply Hbound. intros n j Hnj. left. exists t, a'. split; assumption.
      + destruct (Hsz n) as (m & Hm & _ & _ & Heq). rewrite (Heq k Hin) in Hm. now constructor.
      + constructor. rewrite (Ht x (type_param_var s x (in_combine_l _ _ _ _ Hin))). exact Hu.
    - (* The rest parameter accepts the rest arguments or the spread. *)
      destruct (sg_rest s) as [t |] eqn:Er, ra as [[ts | l] |]; cbn in Hr |- *;
        try contradiction; try exact I.
      + destruct Hr as (Hne & u & Hu & Hall). split; [exact Hne |].
        pose proof (rest_param_ty s t Er) as HtP.
        destruct (lower_sizes sb cand t (Hsimple' t HtP) u Hu (Hag t HtP) (Hdef t))
          as (u' & Hu' & Hlow).
        exists u'. split; [exact Hu' |]. rewrite Forall_forall in Hall |- *. intros a Ha.
        apply sub_iff, Hlow; [now apply sub_iff, Hall |].
        apply Hbound. intros n j Hnj. right. rewrite Er. exists a. split; assumption.
      + destruct Hr as (u & k & Hu & Hs).
        pose proof (rest_param_ty s t Er) as HtP.
        destruct (lower_sizes sb cand t (Hsimple' t HtP) u Hu (Hag t HtP) (Hdef t))
          as (u' & Hu' & Hlow).
        destruct (is_never l) eqn:En.
        * destruct l; try discriminate En. exists u', 0%N. split; [exact Hu' | apply ST_never].
        * apply sub_iff in Hs. destruct (below_list_at k u l En Hs) as (j & e & -> & _ & He).
          exists u', j. split; [exact Hu' |]. apply sub_iff, sub_list; [lia |].
          apply Hlow; [exact He |]. apply Hbound. intros n j' Hnj. right. rewrite Er. exact Hnj.
    - (* The conditions hold: the same types, and sizes no larger. *)
      apply Forall_forall. intros c Hcin. specialize (Hc c Hcin). destruct c as [x | n b];
        unfold cond_ok in Hc |- *.
      + destruct Hc as (u & Hu & Hst). exists u. split; [| exact Hst].
        rewrite (Ht x (storable_cond_var s x Hcin)). exact Hu.
      + destruct Hc as (k & Hk' & Hle). destruct (Hsz n) as (m & Hm & _ & Hmin & _).
        exists m. split; [exact Hm |]. specialize (Hmin k Hk'). lia.
  Qed.

  Corollary least_valueb_complete (s : signature) (args : list arg) (ra : option rest_args)
      (sb : subst) :
    simple_params s = true -> least_value defs conforms serialized_size sb s args ra ->
    exists sb', least_valueb s args ra = Some sb'.
  Proof.
    intros Hs Hl. unfold least_valueb.
    rewrite (value_cand_complete s args ra sb Hs Hl). eauto.
  Qed.
End LeastValue.

Section LeastValueExamples.
Local Open Scope string_scope.

#[local] Definition sha256_sig : signature := fixed_sig [SgBuff (SzVar "N")] (SgBuff (SzLit 32)).
#[local] Definition len_sig : signature := fixed_sig [SgSeq "S" (SzVar "N")] SgUInt.

#[local] Definition sizes_of (r : option subst) (n : string) : option (option N) :=
  option_map (fun sb => sb_sizes sb n) r.

(** [(sha256 0x0102)]: [((buff N)) -> (buff 32)] with [N := 2]. *)
Example sha256_least_valueb :
  sizes_of (least_valueb no_defs none_conform no_size sha256_sig
              [AValue (TBuff (SLit 2))] None) "N" = Some (Some 2%N).
Proof. vm_compute. reflexivity. Qed.

(** [(concat 0x01 0x0203 0x040506)]: [(S[N] S[M]...)] with [S := buff],
    [N := 1], and [M := 3], the largest bound of the rest arguments. *)
Example concat_least_valueb :
  sizes_of (least_valueb no_defs none_conform no_size concat_sig
              [AValue (TBuff (SLit 1))] (Some (RestArgs [TBuff (SLit 2); TBuff (SLit 3)]))) "M"
  = Some (Some 3%N).
Proof. vm_compute. reflexivity. Qed.

(** [(len (panic))]: [S] has no lower bound, so no least instantiation. *)
Example len_panic_least_valueb :
  least_valueb no_defs none_conform no_size len_sig [AValue TNever] None = None.
Proof. vm_compute. reflexivity. Qed.

(** [(concat 0x01 "a")]: [buff] and [string-ascii] have no join. *)
Example concat_mixed_least_valueb :
  least_valueb no_defs none_conform no_size concat_sig
    [AValue (TBuff (SLit 1))] (Some (RestArgs [TAscii (SLit 1)])) = None.
Proof. vm_compute. reflexivity. Qed.

(** A signature [(S[N] elem(S)) -> bool], which no primitive has, called
    with [(list 0x01)] and [0x0203]: [S] has the kind bound
    [(list _ (buff 1))] and the element bound [(buff 2)], whose join is
    [(list _ (buff 2))], the least kind whose element type is above
    [(buff 2)]. *)
#[local] Definition seq_elem_sig : signature :=
  fixed_sig [SgSeq "S" (SzVar "N"); SgElem "S"] SgBool.

Example seq_elem_least_valueb :
  option_map (fun sb => (sb_kinds sb "S", sb_sizes sb "N"))
    (least_valueb no_defs none_conform no_size seq_elem_sig
       [AValue (TList (SLit 1) (TBuff (SLit 1))); AValue (TBuff (SLit 2))] None)
  = Some (Some (KList (TBuff (SLit 2))), Some 1%N).
Proof. vm_compute. reflexivity. Qed.

(** The same with [0x01] and [0x0203]: [S] is [buff], whose element type
    [(buff 1)] is not above [(buff 2)], so there is no instantiation. *)
Example seq_elem_buff_rejected :
  least_valueb no_defs none_conform no_size seq_elem_sig
    [AValue (TBuff (SLit 1)); AValue (TBuff (SLit 2))] None = None.
Proof. vm_compute. reflexivity. Qed.

#[local] Definition elem_only_sig : signature := fixed_sig [SgElem "S"] SgBool.

(** A signature [(elem(S)) -> bool], with no [S[N]] position: called
    with [1], only list kinds have an element type above [int], so
    [S := (list _ int)]; called with [0x01], [buff]'s element type
    [(buff 1)] is above it as well as [(list _ (buff 1))]'s, neither kind
    is below the other, and there is no least. *)
Example elem_only_least_valueb :
  option_map (fun sb => sb_kinds sb "S")
    (least_valueb no_defs none_conform no_size elem_only_sig [AValue TInt] None)
  = Some (Some (KList TInt))
  /\ least_valueb no_defs none_conform no_size elem_only_sig [AValue (TBuff (SLit 1))] None
     = None.
Proof. vm_compute. split; reflexivity. Qed.

End LeastValueExamples.

(** ** The least value instantiation is unique

    Two least value instantiations of a definition for the same
    arguments give each of its variables the same value
    ([least_value_unique]):
    - a type or kind variable is the join of the same lower bounds, and
      a set has one join ([join_of_unique], [kind_join_of_unique]);
    - a size variable is the largest of the same lower bounds, and a set
      has one largest member ([max_of_unique]);
    - a variable a type argument fixes is that argument in both, and no
      variable is fixed by a reference, since a value instantiation has
      none.
    So the definition a function argument names has one instance, and
    the result of [least_valueb] stands for every least value
    instantiation. *)

(** [σ1] and [σ2] give each of the variables [vs] the same value. *)
Definition same_on (sb1 sb2 : subst) (vs : list sig_var) : Prop :=
  forall v, In v vs ->
    match v with
    | VType x => sb_types sb1 x = sb_types sb2 x
    | VSize n => sb_sizes sb1 n = sb_sizes sb2 n
    | VKind s => sb_kinds sb1 s = sb_kinds sb2 s
    end.

Section Unique.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** The hypothesis of [join_spec], through [join_list_spec] and
      [kind_join_spec]. It is a hypothesis because [conforms] is a
      parameter, provided by the host ([Host.Abi]), where it will become
      a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** A set of types has at most one join. *)
  Lemma join_of_unique (L : ty -> Prop) (t1 t2 : ty) :
    join_of defs conforms L t1 -> join_of defs conforms L t2 -> t1 = t2.
  Proof.
    intros H1 H2. destruct H1 as (l & Hl & Hj).
    assert (E1 : join_list defs conforms l = Some t1)
      by (apply (join_list_spec defs conforms conforms_sub_trait L); [exact Hl | now exists l]).
    assert (E2 : join_list defs conforms l = Some t2)
      by (apply (join_list_spec defs conforms conforms_sub_trait L); [exact Hl | exact H2]).
    congruence.
  Qed.

  (** Sets of kinds and of element bounds have at most one join. *)
  Lemma kind_join_of_unique (L : seq_kind -> Prop) (E : ty -> Prop) (k1 k2 : seq_kind) :
    kind_join_of defs conforms L E k1 -> kind_join_of defs conforms L E k2 -> k1 = k2.
  Proof.
    intros H1 H2. pose proof H1 as (l & le & Hl & Hle & _).
    assert (E1 : kind_join defs conforms l le = Some k1)
      by exact (proj2 (kind_join_spec defs conforms conforms_sub_trait L E l le k1 Hl Hle) H1).
    assert (E2 : kind_join defs conforms l le = Some k2)
      by exact (proj2 (kind_join_spec defs conforms conforms_sub_trait L E l le k2 Hl Hle) H2).
    congruence.
  Qed.

  (** A set of sizes has at most one largest member, [0] when empty. *)
  Lemma max_of_unique (L : N -> Prop) (k1 k2 : N) : max_of L k1 -> max_of L k2 -> k1 = k2.
  Proof.
    intros [Le1 [Z1 | L1]] [Le2 [Z2 | L2]]; [lia | | | ].
    - specialize (Le1 k2 L2). lia.
    - specialize (Le2 k1 L1). lia.
    - specialize (Le1 k2 L2). specialize (Le2 k1 L1). lia.
  Qed.

  Theorem least_value_unique (sb1 sb2 : subst) (g : signature) (args : list arg)
      (ra : option rest_args) :
    least_value defs conforms serialized_size sb1 g args ra ->
    least_value defs conforms serialized_size sb2 g args ra ->
    same_on sb1 sb2 (fixed_vars g ++ used_vars g).
  Proof.
    intros (Hinst1 & Ht1 & Hs1 & Hk1) (Hinst2 & Ht2 & Hs2 & Hk2) v Hv.
    pose proof Hinst1 as (Has1 & Hp1 & _). pose proof Hinst2 as (Has2 & Hp2 & _).
    rewrite Forall_forall in Has1, Has2.
    assert (Hnoref : forall r, ~ In (PReference r) (sg_params g))
      by (intros r; exact (value_inst_no_ref defs conforms serialized_size sb1 g args ra r Hinst1)).
    destruct v as [x | n | s].
    - (* Fixed by a type argument: the argument in both. *)
      destruct (existsb (fun p => match p with PType z => String.eqb z x | _ => false end)
                  (sg_params g)) eqn:EP.
      + apply existsb_exists in EP as (p & Hp & Ep).
        destruct p as [| | | z]; try discriminate Ep. apply String.eqb_eq in Ep as ->.
        destruct (Forall2_combine_left _ _ _ _ Hp1 Hp) as (b & Hin & Ho1).
        pose proof (Forall2_combine _ _ _ _ _ Hp2 Hin) as Ho2.
        inversion Ho1 as [| | ? u1 U1]; subst. inversion Ho2 as [| | ? u2 U2]; subst.
        now rewrite U1, U2.
      + (* Otherwise not fixed: the join of the same lower bounds. *)
        assert (Hnf : ~ type_fixed g x).
        { intros [HP | [HR | HE]].
          - assert (existsb (fun p => match p with PType z => String.eqb z x | _ => false end)
                      (sg_params g) = true)
              by (apply existsb_exists; exists (PType x);
                  split; [exact HP | apply String.eqb_refl]).
            congruence.
          - destruct (ref_vars_param g _ HR) as (r & Hr). exact (Hnoref r Hr).
          - destruct (event_only_param g _ HE) as (r & Hr). exact (Hnoref r Hr). }
        destruct (Ht1 x Hv Hnf) as (t1 & T1 & J1), (Ht2 x Hv Hnf) as (t2 & T2 & J2).
        rewrite T1, T2. f_equal. exact (join_of_unique _ t1 t2 J1 J2).
    - (* A size variable: the size argument in both, or the largest of
         the same lower bounds. *)
      destruct (in_dec sig_param_eq_dec (PSize n) (sg_params g)) as [HP | HP].
      + destruct (Forall2_combine_left _ _ _ _ Hp1 HP) as (b & Hin & Ho1).
        pose proof (Forall2_combine _ _ _ _ _ Hp2 Hin) as Ho2.
        inversion Ho1 as [| ? k1 K1 |]; subst. inversion Ho2 as [| ? k2 K2 |]; subst.
        cbn. now rewrite K1, K2.
      + assert (Hnf : ~ size_fixed g n).
        { intros [HP' | [HR | HE]]; [contradiction | |].
          - destruct (ref_vars_param g _ HR) as (r & Hr). exact (Hnoref r Hr).
          - destruct (event_only_param g _ HE) as (r & Hr). exact (Hnoref r Hr). }
        destruct (Hs1 n Hv Hnf) as (k1 & K1 & M1), (Hs2 n Hv Hnf) as (k2 & K2 & M2).
        cbn. rewrite K1, K2. f_equal. exact (max_of_unique _ k1 k2 M1 M2).
    - (* A kind variable: the join of the same lower bounds. *)
      assert (Hnr : ~ In (VKind s) (ref_vars g)).
      { intros HR. destruct (ref_vars_param g _ HR) as (r & Hr). exact (Hnoref r Hr). }
      destruct (Hk1 s Hv Hnr) as (k1 & K1 & J1), (Hk2 s Hv Hnr) as (k2 & K2 & J2).
      rewrite K1, K2. f_equal. exact (kind_join_of_unique _ _ k1 k2 J1 J2).
  Qed.
End Unique.

(** ** Checking an instantiation

    Whether a substitution is an instantiation of a candidate, reference
    arguments included ([is_instantiation]), is decided one condition at
    a time ([check_inst_spec]). A reference argument is checked by kind
    ([ref_okb]): storage and token references by the declared types,
    event references by subtyping, and a function argument by its
    definition's least instantiation, computed by [least_valueb], and
    the result of that instance, which a parameter gives
    ([inst_resultb]).

    A function argument is decided for definitions whose parameter types
    have only numerals and variables as sizes, where [least_valueb] is
    complete. Its definition has one least instantiation, up to its own
    variables ([least_value_unique]), and the result of an instance
    depends only on those ([inst_result_local]), so the one
    [least_valueb] computes decides it. *)

(** [k] argument types for a definition, in the form its parameters
    take: all of them for its fixed parameters when it has no rest
    parameter, or all but the last, which fills its rest parameter. *)
Definition named_args (g : signature) (qs : list ty) : option (list ty * option rest_args) :=
  match sg_rest g with
  | None => Some (qs, None)
  | Some _ => match rev qs with
              | q :: rqs => Some (rev rqs, Some (RestArgs [q]))
              | [] => None
              end
  end.

Lemma named_args_named_at (g : signature) (qs fixed : list ty) (ra : option rest_args) :
  named_args g qs = Some (fixed, ra) -> named_at qs fixed ra.
Proof.
  unfold named_args, named_at. destruct (sg_rest g).
  - destruct (rev qs) as [| q rqs] eqn:E; [discriminate |].
    intros [= <- <-]. right. exists q. split; [| reflexivity].
    rewrite <- (rev_involutive qs), E. reflexivity.
  - intros [= <- <-]. now left.
Qed.

(** [σ] gives [v] exactly [c] ([sigma_has]). *)
Definition sigma_hasb (sb : subst) (v : sig_var) (c : comp) : bool :=
  match v, c with
  | VType x, CTy u => match sb_types sb x with Some u' => ty_eqb u' u | None => false end
  | VSize x, CSize k => match sb_sizes sb x with Some k' => N.eqb k' k | None => false end
  | VKind x, CKind k =>
      match sb_kinds sb x with
      | Some k' => if seq_kind_eq_dec k' k then true else false
      | None => false
      end
  | VKind x, CElem u =>
      match sb_kinds sb x with Some k' => ty_eqb (elem_ty k') u | None => false end
  | _, _ => false
  end.

Lemma sigma_hasb_spec (sb : subst) (v : sig_var) (c : comp) :
  sigma_hasb sb v c = true <-> sigma_has sb v c.
Proof.
  destruct v as [x | x | x], c as [u | k | k | u]; cbn;
    try (split; [discriminate | intros H; contradiction]).
  4: { destruct (sb_kinds sb x) as [k' |].
       - split; [intros H; apply ty_eqb_true in H; now exists k' |].
         intros (k'' & [= <-] & <-). apply ty_eqb_refl.
       - split; [discriminate | now intros (k'' & [=] & _)]. }
  - destruct (sb_types sb x) as [u' |]; [| split; discriminate].
    split; [intros H; apply ty_eqb_true in H; now subst | intros [= ->]; apply ty_eqb_refl].
  - destruct (sb_sizes sb x) as [k' |]; [| split; discriminate].
    split; [intros H; apply N.eqb_eq in H; now subst | intros [= ->]; apply N.eqb_refl].
  - destruct (sb_kinds sb x) as [k' |]; [| split; discriminate].
    destruct (seq_kind_eq_dec k' k) as [-> | Hne]; [split; reflexivity |].
    split; [discriminate | intros [= E]; contradiction].
Qed.

(** [f] decides [R] on the pairs of the two lists, position by
    position. *)
Lemma forall2b_spec_in {A B} (f : A -> B -> bool) (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  (forall a b, In (a, b) (combine l1 l2) -> f a b = true <-> R a b) ->
  forall2b f l1 l2 = true <-> Forall2 R l1 l2.
Proof.
  revert l2. induction l1 as [| a l1 IH]; intros [| b l2] Hf; cbn.
  - split; constructor.
  - split; [discriminate | intros H; inversion H].
  - split; [discriminate | intros H; inversion H].
  - rewrite andb_true_iff, (Hf a b (or_introl eq_refl)), IH.
    + split; [intros []; now constructor | intros H; now inversion H].
    + intros a' b' Hin. apply Hf. now right.
Qed.

Section CheckInst.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** The result type of a definition's instance, as a function. *)
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypothesis of [subtypeb_spec] and [join_spec]. It is a
      hypothesis because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** [inst_resultb] computes [inst_result]. Both are parameters: the
      result of a function of the contract is inferred from its body
      (2.6.4), which typing provides, as a relation and as a function. *)
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.

  (** The result of an instance depends only on the definition's
      variables: a primitive's result type mentions only variables of its
      signature, and a function of the contract is typed under the
      substitution of its own variables. It is a hypothesis for the same
      reason as [inst_result_spec]. *)
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  Local Abbreviation sub := (subtypeb defs conforms).
  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Let sub_iff (s t : ty) : sub s t = true <-> subtype defs conforms s t :=
    sub_spec defs conforms conforms_sub_trait s t.

  (** One reference parameter and its argument ([ref_ok]):
      - [(var T)], [(non-fungible-token T)]: [T[σ]] is the declared type;
      - [(map K V)]: [K[σ]] and [V[σ]] are the declared types;
      - [(fungible-token)]: nothing to check;
      - [(event T)]: [T[σ]] is below the declared type;
      - [(function (Q ...) R)]: the definition, named at [Q[σ] ...] in
        the form of its parameters ([named_args]), has a least
        instantiation, whose result is below [R[σ]].
      Any other pairing fails. *)
  Definition ref_okb (sb : subst) (p : sig_param) (a : arg) : bool :=
    match p, a with
    | PReference (RVar t), ARef (RVar d)
    | PReference (RNonFungibleToken t), ARef (RNonFungibleToken d) =>
        match app sb t with Some d' => ty_eqb d' d | None => false end
    | PReference (RMap k v), ARef (RMap dk dv) =>
        match app sb k, app sb v with
        | Some dk', Some dv' => ty_eqb dk' dk && ty_eqb dv' dv
        | _, _ => false
        end
    | PReference RFungibleToken, ARef RFungibleToken => true
    | PReference (REvent t), ARef (REvent d) =>
        match app sb t with Some u => sub u d | None => false end
    | PReference (RFunction qs r), AFunction g =>
        match apply_tys serialized_size sb qs, app sb r with
        | Some qs', Some r' =>
            match named_args g qs' with
            | Some (fixed, ra) =>
                match least_valueb defs conforms serialized_size g (map AValue fixed) ra with
                | Some sb' =>
                    match inst_resultb g sb' with Some rt => sub rt r' | None => false end
                | None => false
                end
            | None => false
            end
        | _, _ => false
        end
    | _, _ => false
    end.

  (** A definition named in the form its least instantiation accepts is
      named as [named_args] names it. *)
  Lemma named_at_args (g : signature) (qs fixed : list ty) (ra : option rest_args) (sb : subst) :
    named_at qs fixed ra -> least_value defs conforms serialized_size sb g (map AValue fixed) ra ->
    named_args g qs = Some (fixed, ra).
  Proof.
    intros Hn ((_ & _ & Hr & _) & _). unfold named_args.
    destruct Hn as [[-> ->] | (q & <- & ->)]; destruct (sg_rest g); cbn in Hr; try contradiction.
    - reflexivity.
    - rewrite rev_app_distr. cbn. now rewrite rev_involutive.
  Qed.

  Lemma ref_okb_spec (sb : subst) (p : sig_param) (a : arg) :
    (forall g, a = AFunction g -> simple_params g = true) ->
    ref_okb sb p a = true <-> ref_ok defs conforms serialized_size inst_result sb p a.
  Proof.
    intros Hsimple.
    (* Only a reference parameter has a rule here. *)
    destruct p as [t | rk | n | x]; [destruct a; cbn; split; easy | | destruct a; cbn; split; easy
                                    | destruct a; cbn; split; easy].
    destruct rk as [t | k v | | t | t | qs r], a as [u | n | u | ra | g]; cbn; try (split; easy);
      try (destruct ra as [d | dk dv | | d | d | ps dr]; cbn; try (split; easy)).
    (* Storage and token references: the declared types. *)
    1,3: destruct (app sb t) as [d' |]; [| split; discriminate];
         split; [intros H; apply ty_eqb_true in H; now subst | intros [= ->]; apply ty_eqb_refl].
    - destruct (app sb k) as [dk' |], (app sb v) as [dv' |]; try (split; [discriminate | intuition discriminate]).
      rewrite andb_true_iff. split.
      + intros [H1 H2]. apply ty_eqb_true in H1, H2. now subst.
      + intros [[= ->] [= ->]]. now rewrite !ty_eqb_refl.
    (* Events: below the declared type. *)
    - split.
      + destruct (app sb t) as [u |]; [| discriminate]. intros H. exists u.
        split; [reflexivity | now apply sub_iff].
      + intros (u & -> & H). now apply sub_iff.
    (* A function argument: its least instantiation. *)
    - split.
      + destruct (apply_tys serialized_size sb qs) as [qs' |] eqn:Eq,
          (app sb r) as [r' |] eqn:Er; try discriminate.
        destruct (named_args g qs') as [[fixed ra'] |] eqn:En; [| discriminate].
        destruct (least_valueb defs conforms serialized_size g (map AValue fixed) ra')
          as [sb' |] eqn:El; [| discriminate].
        destruct (inst_resultb g sb') as [rt |] eqn:Et; [| discriminate].
        intros H. exists qs', r', fixed, ra', sb', rt.
        split; [reflexivity | split; [reflexivity | split; [| split; [| split]]]].
        * exact (named_args_named_at g qs' fixed ra' En).
        * exact (least_valueb_sound defs conforms serialized_size conforms_sub_trait _ _ _ _ El).
        * now apply inst_result_spec.
        * now apply sub_iff.
      + intros (qs' & r' & fixed & ra' & sb' & rt & Eq & Er & Hn & Hl & Hrt & Hsub).
        rewrite Eq, Er, (named_at_args g qs' fixed ra' sb' Hn Hl).
        destruct (least_valueb_complete defs conforms serialized_size conforms_sub_trait
                    g (map AValue fixed) ra' sb' (Hsimple g eq_refl) Hl) as (sb'' & El).
        rewrite El.
        pose proof (least_valueb_sound defs conforms serialized_size conforms_sub_trait
                      _ _ _ _ El) as Hl''.
        rewrite (inst_result_local g sb'' sb'
                   (least_value_unique defs conforms serialized_size conforms_sub_trait
                      sb'' sb' g _ ra' Hl'' Hl)).
        apply inst_result_spec in Hrt. rewrite Hrt. now apply sub_iff.
  Qed.

  (** A variable that occurs only in event references has, in [σ], what
      each event's declared type has at its positions ([events_ok]). *)
  Definition events_okb (sb : subst) (s : signature) (args : list arg) : bool :=
    forall2b (fun p a =>
                match p, a with
                | PReference (REvent t), ARef (REvent d) =>
                    forallb (fun vc => negb (event_only s (fst vc)) || sigma_hasb sb (fst vc) (snd vc))
                      (positions t d)
                | _, _ => true
                end) (sg_params s) args.

  Lemma events_okb_spec (sb : subst) (s : signature) (args : list arg) :
    events_okb sb s args = true <-> events_ok sb s args.
  Proof.
    apply forall2b_spec_in. intros p a _.
    destruct p as [| [] | |], a as [| | | [] |]; try (split; easy).
    rewrite forallb_forall, Forall_forall. split.
    - intros H vc Hvc He. specialize (H vc Hvc). rewrite He in H. cbn in H.
      now apply sigma_hasb_spec.
    - intros H vc Hvc. destruct (event_only s (fst vc)) eqn:He; [| reflexivity].
      cbn. now apply sigma_hasb_spec, H.
  Qed.

  (** [σ] is an instantiation of [s] for the call: it assigns every
      variable of [s], each parameter accepts its argument as a value,
      size or type ([param_okb]) or as a reference ([ref_okb]), the rest
      parameter accepts the rest arguments or the spread, the conditions
      hold, and the variables of event references only take the
      declared types. *)
  Definition check_inst (sb : subst) (s : signature) (args : list arg)
      (ra : option rest_args) : bool :=
    forallb (assignedb sb) (fixed_vars s ++ used_vars s)
    && forall2b (fun p a => param_okb defs conforms serialized_size sb p a || ref_okb sb p a)
         (sg_params s) args
    && rest_okb defs conforms serialized_size sb (sg_rest s) ra
    && forallb (cond_okb sb) (sg_conds s)
    && events_okb sb s args.

  Theorem check_inst_spec (sb : subst) (s : signature) (args : list arg) (ra : option rest_args) :
    (forall g, In (AFunction g) args -> simple_params g = true) ->
    check_inst sb s args ra = true
    <-> is_instantiation defs conforms serialized_size inst_result sb s args ra.
  Proof.
    intros Hsimple. unfold check_inst, is_instantiation, instantiation_with.
    rewrite !andb_true_iff, !forallb_forall, !Forall_forall,
      (rest_okb_spec defs conforms serialized_size conforms_sub_trait), events_okb_spec.
    rewrite (forall2b_spec_in _ (fun p a => param_ok defs conforms serialized_size sb p a
                                          \/ ref_ok defs conforms serialized_size inst_result sb p a)).
    2: { intros p a Hin. rewrite orb_true_iff,
           (param_okb_spec defs conforms serialized_size conforms_sub_trait), ref_okb_spec;
           [reflexivity |]. intros g ->. exact (Hsimple g (in_combine_r _ _ _ _ Hin)). }
    split.
    - intros ((((Ha & Hp) & Hr) & Hc) & He). repeat split; auto.
      + intros v Hv. now apply assignedb_spec, Ha.
      + intros c Hc'. now apply cond_okb_spec, Hc.
    - intros ((Ha & Hp & Hr & Hc) & He). repeat split; auto.
      + intros v Hv. now apply assignedb_spec, Ha.
      + intros c Hc'. now apply cond_okb_spec, Hc.
  Qed.
End CheckInst.

Section CheckInstExamples.
Local Open Scope string_scope.

(** A primitive's result: its result type under the substitution. *)
#[local] Definition prim_resultb (g : signature) (sb : subst) : option ty :=
  match stated_result g with Some t => apply_ty no_size sb None t | None => None end.

#[local] Definition map_sig : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := RStated (SgList (SzVar "N") (SgVar "U")); sg_conds := [] |}.

#[local] Definition to_int_sig : signature := fixed_sig [SgUInt] SgInt.

(** The signatures are those of chapter 3. *)
Example check_inst_sigs : seq_sigs SqMap = [map_sig] /\ arith_sigs ArToInt = [to_int_sig].
Proof. split; reflexivity. Qed.

#[local] Definition map_sigma (u : ty) : subst :=
  {| sb_types := fun x => if String.eqb x "U" then Some u else None;
     sb_sizes := only_size [("N", 3%N)];
     sb_kinds := fun s => if String.eqb s "S" then Some (KList TUInt) else None |}.

(** [(map to-int xs)] with [xs : (list 3 uint)]: [to-int] named at
    [(uint)], its least instantiation, returns [int], below [U := int]
    but not below [U := bool]. *)
Example check_map_to_int :
  check_inst no_defs none_conform no_size prim_resultb (map_sigma TInt) map_sig
    [AFunction to_int_sig; AValue (TList (SLit 3) TUInt)] None = true
  /\ check_inst no_defs none_conform no_size prim_resultb (map_sigma TBool) map_sig
       [AFunction to_int_sig; AValue (TList (SLit 3) TUInt)] None = false.
Proof. vm_compute. split; reflexivity. Qed.

End CheckInstExamples.
