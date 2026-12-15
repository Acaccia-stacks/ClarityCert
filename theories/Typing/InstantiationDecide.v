(** * Deciding instantiation and overload resolution

    Functions that compute what [Typing.Instantiation] states as
    relations, each proved equivalent to its relation (spec 2.6.2): the
    lower bounds of the variables of a candidate, the least
    instantiation, the fold fixpoint, and overload resolution. These are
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

Local Ltac select_spec :=
  unfold types_at, sizes_at, kinds_at; rewrite in_flat_map; split;
  [ intros ([[y | y | y] [u' | u' | u']] & Hin & Hu); cbn in Hu; try contradiction;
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

  Definition join_list (us : list ty) : option ty :=
    match us with [] => Some TNever | _ => join defs conforms us end.

  Definition kind_join (ks : list seq_kind) : option seq_kind :=
    match ks with
    | [] => None
    | KList _ :: _ =>
        match all_some as_klist ks with
        | Some ts => option_map KList (join defs conforms ts)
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

  Theorem kind_join_spec (L : seq_kind -> Prop) (ks : list seq_kind) (k : seq_kind) :
    (forall k', In k' ks <-> L k') ->
    kind_join ks = Some k <-> kind_join_of defs conforms L k.
  Proof.
    intros HL. unfold kind_join_of. split.
    - intros H. exists ks. split; [exact HL |].
      destruct ks as [| k0 rest]; [discriminate |]. split; [discriminate |].
      destruct k0 as [| | | t0].
      (* A non-list kind: every member is the first. *)
      1-3: cbn in H; destruct (forallb _ rest) eqn:E; [| discriminate];
           injection H as <-; right; split; [| discriminate];
           constructor; [reflexivity |];
           apply Forall_forall; intros k' Hk';
           rewrite forallb_forall in E; specialize (E k' Hk');
           destruct (seq_kind_eq_dec k' _); [assumption | discriminate].
      (* A list kind: every member is a list, and the element types join. *)
      left. cbn [kind_join] in H.
      destruct (all_some as_klist (KList t0 :: rest)) as [ts |] eqn:Ets; [| discriminate].
      destruct (join defs conforms ts) as [e |] eqn:Ee; [| discriminate].
      injection H as <-. exists ts, e. split; [| split; [| reflexivity]].
      + exact (all_some_inv as_klist KList as_klist_inv _ _ Ets).
      + now apply (join_spec defs conforms conforms_sub_trait).
    - intros (l & Hl & Hne & Hk).
      assert (Hs : same_members l ks) by (intros k'; rewrite Hl, HL; reflexivity).
      destruct Hk as [(ts & e & -> & Hj & ->) | [Hall Hnl]].
      + (* [ks] is a list of list kinds, with the same element types. *)
        destruct (same_members_image KList as_klist (fun _ => eq_refl) as_klist_inv ts ks Hs)
          as (ts' & -> & Hts).
        pose proof (is_join_members defs conforms ts ts' e Hts Hj) as Hj'.
        apply (join_spec defs conforms conforms_sub_trait) in Hj'.
        destruct ts' as [| t ts'']; [now destruct (same_members_nonempty _ _ Hs Hne) |].
        cbn [map kind_join].
        change (KList t :: map KList ts'') with (map KList (t :: ts'')).
        rewrite (all_some_map as_klist KList (fun _ => eq_refl)).
        change (option_map KList (join defs conforms (t :: ts'')) = Some (KList e)).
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
  /\ kind_join no_defs none_conform (kinds_at "S" cs) = Some (KList (TBuff (SLit 2)))
  /\ sizes_at "N" cs = [1%N] /\ sizes_at "M" cs = [1%N].
Proof. vm_compute. repeat split. Qed.

(** [(concat 0x01 "a")]: [S] has the lower bounds [buff] and
    [string-ascii], which have no join. *)
Example concat_mixed_lower :
  let cs := value_comps concat_sig [AValue (TBuff (SLit 1))]
              (Some (RestArgs [TAscii (SLit 1)])) in
  kind_join no_defs none_conform (kinds_at "S" cs) = None.
Proof. vm_compute. reflexivity. Qed.

End LowerExamples.
