(** * Deciding the least instantiation

    The least instantiation of a candidate for a call, reference
    arguments included ([least], [Typing.Instantiation]), computed and
    proved equal to the relation: the values that arguments and
    references fix, the joint fixpoint of the variables of function
    results, and the candidate substitution built from them (spec
    2.6.2). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastFixpoint.

(** ** What arguments and references fix

    A variable is fixed by a size or type argument ([size_arg],
    [type_arg]), or by a reference ([type_fixed], [size_fixed]):
    - in a [(var T)], [(map K V)] or [(non-fungible-token T)] reference,
      the substituted types are the declared ones, so the declared type
      has the variable's value at each of its positions
      ([positions_exact]);
    - a variable that occurs only in event references takes what the
      declared types have at its positions ([events_ok]).
    [fixed_comps] lists those positions, from the reference arguments;
    [fixed_type] and [fixed_size] take a fixed variable's value from the
    argument or from the first of them. Every instantiation gives the
    variable that value ([fixed_type_spec], [fixed_size_spec]): each
    position has it, and there is one, since the declared type has the
    parameter type's shape wherever it has a variable
    ([positions_cover]). *)

(** The types of the [(var T)], [(map K V)] and [(non-fungible-token T)]
    references, each with the declared type of its argument. *)
Definition ref_pairs (s : signature) (args : list arg) : list (sig_ty * ty) :=
  flat_map (fun pa => match pa with
                      | (PReference (RVar t), ARef (RVar d))
                      | (PReference (RNonFungibleToken t), ARef (RNonFungibleToken d)) => [(t, d)]
                      | (PReference (RMap k v), ARef (RMap dk dv)) => [(k, dk); (v, dv)]
                      | _ => []
                      end) (combine (sg_params s) args).

(** The types of the event references, each with the declared type of
    its argument. *)
Definition event_pairs (s : signature) (args : list arg) : list (sig_ty * ty) :=
  flat_map (fun pa => match pa with
                      | (PReference (REvent t), ARef (REvent d)) => [(t, d)]
                      | _ => []
                      end) (combine (sg_params s) args).

(** The positions references fix: every position of a [(var T)],
    [(map K V)] or [(non-fungible-token T)] reference, and the positions
    of event references of the variables that occur only there. *)
Definition fixed_comps (s : signature) (args : list arg) : list (sig_var * comp) :=
  flat_map (fun td => positions (fst td) (snd td)) (ref_pairs s args)
  ++ filter (fun vc => event_only s (fst vc))
       (flat_map (fun td => positions (fst td) (snd td)) (event_pairs s args)).

(** The value of a fixed type variable: the type argument, or what a
    reference has at its position. *)
Definition fixed_type (s : signature) (args : list arg) (x : string) : option ty :=
  match type_arg s args x with
  | Some u => Some u
  | None => match types_at x (fixed_comps s args) with u :: _ => Some u | [] => None end
  end.

(** The value of a fixed size variable: the size argument, or what a
    reference has at its position. *)
Definition fixed_size (s : signature) (args : list arg) (n : string) : option N :=
  match size_arg s args n with
  | Some k => Some k
  | None => match sizes_at n (fixed_comps s args) with k :: _ => Some k | [] => None end
  end.

Section Positions.
  Variable serialized_size : ty -> N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Local Ltac size_pos :=
    match goal with
    | Hin : In _ (size_positions ?sz _), Ea : eval_size _ _ _ ?sz = Some _ |- _ =>
        destruct sz; cbn in Hin; try contradiction;
        destruct Hin as [Hin | []]; injection Hin as <- <-; cbn in Ea; exact Ea
    end.

  (** Where [t[σ]] is [d], each position of [t] in [d] has what [σ]
      gives the variable. *)
  Theorem positions_exact (sb : subst) (t : sig_ty) :
    forall d, app sb t = Some d -> forall v c, In (v, c) (positions t d) -> sigma_has sb v c.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => forall d, app sb t = Some d ->
                       forall v c, In (v, c) (positions t d) -> sigma_has sb v c)
             (fun _ => True)); try (intros; exact I).
    1-5: intros d _ v c Hin; cbn in Hin; contradiction.
    1-3: intros sz _ d Hd v c Hin;
         first [rewrite app_buff in Hd | rewrite app_ascii in Hd | rewrite app_utf8 in Hd];
         destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
         cbn in Hd; [| discriminate]; injection Hd as <-; cbn [positions] in Hin; size_pos.
    - intros sz t _ IH d Hd v c Hin. rewrite app_list in Hd.
      destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
        destruct (app sb t) as [w |] eqn:Ew; cbn in Hd; try discriminate.
      injection Hd as <-. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin];
        [size_pos | exact (IH w eq_refl v c Hin)].
    - intros t IH d Hd v c Hin. rewrite app_optional in Hd.
      destruct (app sb t) as [w |] eqn:Ew; cbn in Hd; [| discriminate].
      injection Hd as <-. exact (IH w eq_refl v c Hin).
    - intros t1 t2 IH1 IH2 d Hd v c Hin. rewrite app_response in Hd.
      destruct (app sb t1) as [w1 |] eqn:Ew1, (app sb t2) as [w2 |] eqn:Ew2;
        cbn in Hd; try discriminate.
      injection Hd as <-. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin];
        [exact (IH1 w1 eq_refl v c Hin) | exact (IH2 w2 eq_refl v c Hin)].
    - intros fs IH d Hd v c Hin. rewrite app_tuple in Hd.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hd; [| discriminate].
      injection Hd as <-. rewrite positions_tuple in Hin.
      revert us Eus Hin. induction IH as [| [x t] fs' Ht _ IHrec]; intros us Eus Hin.
      + cbn in Hin. contradiction.
      + cbn [apply_fields] in Eus.
        destruct (app sb t) as [w |] eqn:Ew; [| cbn in Eus; discriminate].
        destruct (apply_fields serialized_size sb None fs') as [ws |] eqn:Ews;
          cbn in Eus; [| discriminate].
        injection Eus as <-. cbn [positions_fields] in Hin.
        apply in_app_iff in Hin as [Hin | Hin];
          [exact (Ht w Ew v c Hin) | exact (IHrec ws eq_refl Hin)].
    - intros x d Hd v c Hin. destruct Hin as [Hin | []]. injection Hin as <- <-.
      cbn in Hd |- *. exact Hd.
    - intros s sz _ d Hd v c Hin. rewrite app_seq in Hd.
      destruct (sb_kinds sb s) as [k |] eqn:Ek,
        (eval_size serialized_size sb None sz) as [a |] eqn:Ea; cbn in Hd; try discriminate.
      injection Hd as <-. cbn [positions] in Hin. rewrite as_seq_seq_ty in Hin.
      destruct Hin as [Hin | Hin]; [injection Hin as <- <-; exact Ek | size_pos].
    - intros s d _ v c Hin. cbn in Hin. contradiction.
    - intros x d _ v c Hin. cbn in Hin. contradiction.
  Qed.

  (** Where [t[σ] ≤w d], every type or size variable of [t] has a
      position in [d]: [d] has the shape of [t] down to each of them. *)
  Theorem positions_cover (sb : subst) (t : sig_ty) :
    simple_ty t = true -> forall u d, app sb t = Some u -> subwb u d = true ->
    forall v, In v (ty_vars t) ->
    match v with
    | VType _ | VSize _ => exists c, In (v, c) (positions t d)
    | VKind _ => True
    end.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true -> forall u d, app sb t = Some u -> subwb u d = true ->
                       forall v, In v (ty_vars t) ->
                       match v with
                       | VType _ | VSize _ => exists c, In (v, c) (positions t d)
                       | VKind _ => True
                       end)
             (fun _ => True)); try (intros; exact I).
    1-5: intros _ u d _ _ v Hv; cbn in Hv; contradiction.
    (* Buffers and strings: [d] is one too, with a numeral bound. *)
    1-3: intros sz _ Hs u d Hu Hud v Hv; cbn in Hs;
         destruct sz as [l | n | | | |]; try discriminate Hs; cbn in Hv; [contradiction |];
         destruct Hv as [<- | []];
         cbn in Hu; destruct (sb_sizes sb n) as [a |]; cbn in Hu; [| discriminate];
         injection Hu as <-;
         first [ destruct (w_above_buff a d Hud) as (m & -> & _)
               | destruct (w_above_ascii a d Hud) as (m & -> & _)
               | destruct (w_above_utf8 a d Hud) as (m & -> & _) ];
         exists (CSize m); cbn; now left.
    (* Lists: the bound, then the element type. *)
    - intros sz t _ IH Hs u d Hu Hud v Hv. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hsz Ht]. rewrite app_list in Hu.
      destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
        destruct (app sb t) as [w |] eqn:Ew; cbn in Hu; try discriminate.
      injection Hu as <-. destruct (w_above_list a w d Hud) as (m & E & -> & _ & HwE).
      rewrite ty_vars_list in Hv. apply in_app_iff in Hv as [Hv | Hv].
      + destruct sz as [l | n | | | |]; try discriminate Hsz; cbn in Hv; [contradiction |].
        destruct Hv as [<- | []]. exists (CSize m). cbn. now left.
      + specialize (IH Ht w E eq_refl HwE v Hv).
        destruct v; [| | exact I]; destruct IH as (c & Hc); exists c;
          cbn [positions]; apply in_app_iff; now right.
    - intros t IH Hs u d Hu Hud v Hv. cbn [simple_ty] in Hs. rewrite app_optional in Hu.
      destruct (app sb t) as [w |] eqn:Ew; cbn in Hu; [| discriminate].
      injection Hu as <-. destruct (w_above_optional w d Hud) as (E & -> & HwE).
      exact (IH Hs w E eq_refl HwE v Hv).
    - intros t1 t2 IH1 IH2 Hs u d Hu Hud v Hv. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hs1 Hs2]. rewrite app_response in Hu.
      destruct (app sb t1) as [w1 |] eqn:Ew1, (app sb t2) as [w2 |] eqn:Ew2;
        cbn in Hu; try discriminate.
      injection Hu as <-. destruct (w_above_response w1 w2 d Hud) as (E1 & E2 & -> & H1 & H2).
      rewrite ty_vars_response in Hv. apply in_app_iff in Hv as [Hv | Hv].
      + specialize (IH1 Hs1 w1 E1 eq_refl H1 v Hv).
        destruct v; [| | exact I]; destruct IH1 as (c & Hc); exists c;
          cbn [positions]; apply in_app_iff; now left.
      + specialize (IH2 Hs2 w2 E2 eq_refl H2 v Hv).
        destruct v; [| | exact I]; destruct IH2 as (c & Hc); exists c;
          cbn [positions]; apply in_app_iff; now right.
    (* Tuples: field by field. *)
    - intros fs IH Hs u d Hu Hud v Hv. rewrite simple_ty_tuple in Hs. rewrite app_tuple in Hu.
      rewrite ty_vars_tuple in Hv.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hu; [| discriminate].
      injection Hu as <-. destruct (w_above_tuple us d Hud) as (Gs & -> & Hf).
      cut (match v with
           | VType _ | VSize _ => exists c, In (v, c) (positions_fields fs Gs)
           | VKind _ => True
           end).
      { intros H. destruct v; [| | exact I]; destruct H as (c & Hc); exists c;
          now rewrite positions_tuple. }
      clear Hud. revert us Gs Eus Hf Hs Hv. induction IH as [| [x t] fs' Ht _ IHrec];
        intros us Gs Eus Hf Hs Hv; [cbn in Hv; contradiction |].
      cbn [apply_fields simple_fields fields_vars] in Eus, Hs, Hv.
      apply andb_true_iff in Hs as [Hst Hsr].
      destruct (app sb t) as [w |] eqn:Ew; [| cbn in Eus; discriminate].
      destruct (apply_fields serialized_size sb None fs') as [ws |] eqn:Ews;
        cbn in Eus; [| discriminate].
      injection Eus as <-.
      destruct (w_above_fields x w ws Gs Hf) as (U & Gs' & -> & HwU & Hrest).
      apply in_app_iff in Hv as [Hv | Hv].
      + specialize (Ht Hst w U Ew HwU v Hv).
        destruct v; [| | exact I]; destruct Ht as (c & Hc); exists c;
          cbn [positions_fields]; apply in_app_iff; now left.
      + specialize (IHrec ws Gs' eq_refl Hrest Hsr Hv).
        destruct v; [| | exact I]; destruct IHrec as (c & Hc); exists c;
          cbn [positions_fields]; apply in_app_iff; now right.
    (* A type variable: its position is the whole type. *)
    - intros x _ u d _ _ v Hv. destruct Hv as [<- | []]. exists (CTy d). now left.
    (* A sequence of a kind variable: [d] is a sequence, with a numeral
       bound. *)
    - intros s sz _ Hs u d Hu Hud v Hv. cbn in Hs. rewrite app_seq in Hu.
      destruct (sb_kinds sb s) as [k |] eqn:Ek,
        (eval_size serialized_size sb None sz) as [a |] eqn:Ea; cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct Hv as [<- | Hv]; [exact I |].
      destruct sz as [l | n | | | |]; try discriminate Hs; cbn in Hv; [contradiction |].
      destruct Hv as [<- | []].
      assert (Hseq : exists k' m, d = seq_ty k' (SLit m)).
      { destruct k as [| | | el]; cbn [seq_ty] in Hud;
          first [ destruct (w_above_buff a d Hud) as (m & -> & _); now exists KBuff, m
                | destruct (w_above_ascii a d Hud) as (m & -> & _); now exists KAscii, m
                | destruct (w_above_utf8 a d Hud) as (m & -> & _); now exists KUtf8, m
                | destruct (w_above_list a el d Hud) as (m & E & -> & _); now exists (KList E), m ]. }
      destruct Hseq as (k' & m & ->). exists (CSize m).
      cbn [positions]. rewrite as_seq_seq_ty. right. cbn. now left.
    - intros s _ u d _ _ v Hv. destruct Hv as [<- | []]. exact I.
    - intros x _ u d _ _ v Hv. cbn in Hv. contradiction.
  Qed.
End Positions.

Section FixedSpec.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** The hypothesis of [subtypeb_spec]: an event's type is below its
      declared type by [subtype], which [≤w] includes through
      [subtypeb]. It is a hypothesis because [conforms] is a parameter,
      provided by the host ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).
  Local Abbreviation inst sb s args ra :=
    (is_instantiation defs conforms serialized_size inst_result sb s args ra).

  (** Each position references fix has what every instantiation gives
      the variable. *)
  Lemma fixed_comps_exact (sb : subst) (s : signature) (args : list arg) (ra : option rest_args) :
    inst sb s args ra -> forall v c, In (v, c) (fixed_comps s args) -> sigma_has sb v c.
  Proof.
    intros ((_ & Hp & _) & He) v c Hin. unfold fixed_comps in Hin.
    apply in_app_iff in Hin as [Hin | Hin].
    - (* A storage or token reference: the substituted type is the
         declared one. *)
      apply in_flat_map in Hin as ([t d] & Htd & Hin). cbn in Hin.
      unfold ref_pairs in Htd. apply in_flat_map in Htd as ([p a] & Hpa & Htd).
      destruct p as [| rk | |]; try (cbn in Htd; contradiction).
      destruct (Forall2_combine _ _ _ _ _ Hp Hpa) as [Ho | Ho]; [inversion Ho |].
      destruct rk, a as [| | | ra' |]; cbn in Htd; try contradiction;
        destruct ra'; cbn in Htd, Ho; try contradiction.
      + destruct Htd as [[= <- <-] | []]. exact (positions_exact serialized_size sb _ _ Ho _ _ Hin).
      + destruct Ho as [Ho1 Ho2].
        destruct Htd as [[= <- <-] | [[= <- <-] | []]];
          [exact (positions_exact serialized_size sb _ _ Ho1 _ _ Hin)
          | exact (positions_exact serialized_size sb _ _ Ho2 _ _ Hin)].
      + destruct Htd as [[= <- <-] | []]. exact (positions_exact serialized_size sb _ _ Ho _ _ Hin).
    - (* An event reference, for a variable that occurs only there. *)
      apply filter_In in Hin as [Hin Hev]. cbn in Hev.
      apply in_flat_map in Hin as ([t d] & Htd & Hin). cbn in Hin.
      unfold event_pairs in Htd. apply in_flat_map in Htd as ([p a] & Hpa & Htd).
      destruct p as [| [] | |], a as [| | | [] |]; cbn in Htd; try contradiction.
      destruct Htd as [[= <- <-] | []].
      pose proof (Forall2_combine _ _ _ _ _ He Hpa) as Hev'. cbn in Hev'.
      rewrite Forall_forall in Hev'. exact (Hev' (v, c) Hin Hev).
  Qed.

  (** A type or size variable fixed by a reference has a position among
      those references fix. *)
  Lemma fixed_comps_has (sb : subst) (s : signature) (args : list arg) (ra : option rest_args)
      (v : sig_var) :
    simple_params s = true -> inst sb s args ra ->
    In v (ref_vars s) \/ event_only s v = true ->
    match v with
    | VType _ | VSize _ => exists c, In (v, c) (fixed_comps s args)
    | VKind _ => True
    end.
  Proof.
    intros Hs ((_ & Hp & _) & _) Hv.
    assert (Hsimple : forall t, In t (param_tys s) -> simple_ty t = true)
      by (intros t Ht; unfold simple_params in Hs; rewrite forallb_forall in Hs; exact (Hs t Ht)).
    (* The declared type of a reference has a position for each type or
       size variable of the reference's type. *)
    assert (Hcover : forall t u d, In t (param_tys s) -> In v (ty_vars t) ->
                       app sb t = Some u -> subwb u d = true ->
                       forall l, (forall c, In (v, c) (positions t d) -> In (v, c) l) ->
                       match v with
                       | VType _ | VSize _ => exists c, In (v, c) l
                       | VKind _ => True
                       end).
    { intros t u d Ht Hvt Hu Hud l Hl.
      pose proof (positions_cover serialized_size sb t (Hsimple t Ht) u d Hu Hud v Hvt) as Hc.
      destruct v; [| | exact I]; destruct Hc as (c & Hc); eauto. }
    destruct Hv as [HR | HE].
    - (* A storage or token reference. *)
      unfold ref_vars in HR. apply in_flat_map in HR as (p & Hp' & Hv).
      destruct p as [| rk | |]; cbn in Hv; try contradiction.
      destruct (Forall2_combine_left _ _ _ _ Hp Hp') as (b & Hin & [Ho | Ho]); [inversion Ho |].
      assert (Hpair : forall t d, In t (ref_kind_tys rk) -> In (t, d) (ref_pairs s args) ->
                        In v (ty_vars t) -> app sb t = Some d ->
                        match v with
                        | VType _ | VSize _ => exists c, In (v, c) (fixed_comps s args)
                        | VKind _ => True
                        end).
      { intros t d Ht Htd Hvt Hd.
        refine (Hcover t d d (ref_param_ty s rk t Hp' Ht) Hvt Hd (subwb_refl d) _ _).
        intros c Hc. unfold fixed_comps. apply in_app_iff. left.
        apply in_flat_map. exists (t, d). split; [exact Htd | exact Hc]. }
      assert (Hrp : forall t d, In (PReference rk, b) (combine (sg_params s) args) ->
                      In (t, d) (match (PReference rk, b) with
                                 | (PReference (RVar t), ARef (RVar d))
                                 | (PReference (RNonFungibleToken t), ARef (RNonFungibleToken d)) =>
                                     [(t, d)]
                                 | (PReference (RMap k v), ARef (RMap dk dv)) => [(k, dk); (v, dv)]
                                 | _ => []
                                 end) ->
                      In (t, d) (ref_pairs s args)).
      { intros t d Hin' Htd. unfold ref_pairs. apply in_flat_map. eauto. }
      destruct rk as [t | k w | | t | t | qs r]; cbn in Hv; try contradiction;
        destruct b as [| | | rb |]; cbn in Ho; try contradiction;
        destruct rb; cbn in Ho; try contradiction.
      + exact (Hpair t _ (or_introl eq_refl) (Hrp t _ Hin (or_introl eq_refl)) Hv Ho).
      + destruct Ho as [Ho1 Ho2]. apply in_app_iff in Hv as [Hv | Hv].
        * exact (Hpair k _ (or_introl eq_refl) (Hrp k _ Hin (or_introl eq_refl)) Hv Ho1).
        * exact (Hpair w _ (or_intror (or_introl eq_refl))
                   (Hrp w _ Hin (or_intror (or_introl eq_refl))) Hv Ho2).
      + exact (Hpair t _ (or_introl eq_refl) (Hrp t _ Hin (or_introl eq_refl)) Hv Ho).
    - (* An event reference: the declared type is above the event's
         type, and the variable occurs only in event references. *)
      pose proof HE as HE'. unfold event_only, event_tys in HE'.
      apply andb_true_iff in HE' as [HE' _]. apply existsb_exists in HE' as (w & Hw & Ew).
      assert (w = v) as -> by (destruct v, w; cbn in Ew; try discriminate;
                               now apply String.eqb_eq in Ew as ->).
      apply in_flat_map in Hw as (te & Ht & Hvt). apply in_flat_map in Ht as (p & Hp' & Ht).
      destruct p as [| [| | | | t |] | |]; cbn in Ht; try contradiction.
      destruct Ht as [-> | []].
      destruct (Forall2_combine_left _ _ _ _ Hp Hp') as (b & Hin & [Ho | Ho]); [inversion Ho |].
      destruct b as [| | | [| | | | d |] |]; cbn in Ho; try contradiction.
      destruct Ho as (u & Hu & Hsub).
      pose proof (subtypeb_subwb defs conforms _ _
                    (subtypeb_complete defs conforms conforms_sub_trait _ _ Hsub)) as Hud.
      refine (Hcover te u d (ref_param_ty s _ te Hp' (or_introl eq_refl)) Hvt Hu Hud _ _).
      intros c Hc. unfold fixed_comps. apply in_app_iff. right. apply filter_In.
      split; [| exact HE]. apply in_flat_map. exists (te, d). split; [| exact Hc].
      unfold event_pairs. apply in_flat_map. exists (PReference (REvent te), ARef (REvent d)).
      split; [exact Hin | now left].
  Qed.

  (** A fixed type variable has, in every instantiation, the value
      [fixed_type] computes. *)
  Theorem fixed_type_spec (sb : subst) (s : signature) (args : list arg) (ra : option rest_args)
      (x : string) :
    simple_params s = true -> inst sb s args ra -> type_fixed s x ->
    fixed_type s args x = sb_types sb x.
  Proof.
    intros Hs Hinst Hf. pose proof Hinst as ((_ & Hp & _) & _). unfold fixed_type.
    destruct (type_arg s args x) as [u |] eqn:Ea.
    - (* The type argument. *)
      apply type_arg_In in Ea. destruct (Forall2_combine _ _ _ _ _ Hp Ea) as [Ho | Ho];
        [| cbn in Ho; contradiction].
      inversion Ho as [| | ? ? Hu]; subst. now rewrite Hu.
    - (* A reference: the first position has the instantiation's type. *)
      assert (Href : In (VType x) (ref_vars s) \/ event_only s (VType x) = true).
      { destruct Hf as [HP | [HR | HE]]; [| now left | now right]. exfalso.
        destruct (Forall2_combine_left _ _ _ _ Hp HP) as (b & Hin & [Ho | Ho]);
          [| cbn in Ho; destruct b; contradiction].
        inversion Ho as [| | ? u Hu]; subst.
        destruct (type_arg_exists s args x u Hin) as (u' & E). congruence. }
      destruct (fixed_comps_has sb s args ra (VType x) Hs Hinst Href) as (c & Hc).
      pose proof (fixed_comps_exact sb s args ra Hinst _ _ Hc) as Hsc.
      destruct c as [u | | ]; cbn in Hsc; try contradiction.
      destruct (types_at x (fixed_comps s args)) as [| u0 us] eqn:Et.
      { exfalso. assert (In u (types_at x (fixed_comps s args))) by (now apply types_at_spec).
        rewrite Et in H. contradiction. }
      assert (Hu0 : In u0 (types_at x (fixed_comps s args))) by (rewrite Et; now left).
      apply types_at_spec in Hu0.
      pose proof (fixed_comps_exact sb s args ra Hinst _ _ Hu0) as Hs0. cbn in Hs0.
      now rewrite Hs0.
  Qed.

  (** A fixed size variable has, in every instantiation, the value
      [fixed_size] computes. *)
  Theorem fixed_size_spec (sb : subst) (s : signature) (args : list arg) (ra : option rest_args)
      (n : string) :
    simple_params s = true -> inst sb s args ra -> size_fixed s n ->
    fixed_size s args n = sb_sizes sb n.
  Proof.
    intros Hs Hinst Hf. pose proof Hinst as ((_ & Hp & _) & _). unfold fixed_size.
    destruct (size_arg s args n) as [k |] eqn:Ea.
    - (* The size argument. *)
      apply size_arg_In in Ea. destruct (Forall2_combine _ _ _ _ _ Hp Ea) as [Ho | Ho];
        [| cbn in Ho; contradiction].
      inversion Ho as [| ? ? Hk |]; subst. now rewrite Hk.
    - (* A reference: the first position has the instantiation's size. *)
      assert (Href : In (VSize n) (ref_vars s) \/ event_only s (VSize n) = true).
      { destruct Hf as [HP | [HR | HE]]; [| now left | now right]. exfalso.
        destruct (Forall2_combine_left _ _ _ _ Hp HP) as (b & Hin & [Ho | Ho]);
          [| cbn in Ho; destruct b; contradiction].
        inversion Ho as [| ? k Hk |]; subst.
        destruct (size_arg_exists s args n k Hin) as (k' & E). congruence. }
      destruct (fixed_comps_has sb s args ra (VSize n) Hs Hinst Href) as (c & Hc).
      pose proof (fixed_comps_exact sb s args ra Hinst _ _ Hc) as Hsc.
      destruct c as [| k |]; cbn in Hsc; try contradiction.
      destruct (sizes_at n (fixed_comps s args)) as [| k0 ks] eqn:Et.
      { exfalso. assert (In k (sizes_at n (fixed_comps s args))) by (now apply sizes_at_spec).
        rewrite Et in H. contradiction. }
      assert (Hk0 : In k0 (sizes_at n (fixed_comps s args))) by (rewrite Et; now left).
      apply sizes_at_spec in Hk0.
      pose proof (fixed_comps_exact sb s args ra Hinst _ _ Hk0) as Hs0. cbn in Hs0.
      now rewrite Hs0.
  Qed.
End FixedSpec.

Section FixedExamples.
Local Open Scope string_scope.

(** [(var-get counter)] with [(define-data-var counter int 0)]:
    [((var T)) -> T] with [T] fixed at [int], the declared type. *)
Example fixed_var_get :
  fixed_type (ref_sig var_ref [] (SgVar "T")) [ARef (RVar TInt)] "T" = Some TInt.
Proof. reflexivity. Qed.

#[local] Definition note_sig : signature :=
  {| sg_params := [PReference (REvent (SgVar "X"))]; sg_rest := None;
     sg_result := SgBool; sg_conds := [] |}.

(** [(note logged)] with [(define-private (note (e (event X))) true)]
    and [(define-event logged (buff 8))]: [X] occurs only in the event
    reference, so it is fixed at [(buff 8)]. *)
Example fixed_event :
  fixed_type note_sig [ARef (REvent (TBuff (SLit 8)))] "X" = Some (TBuff (SLit 8)).
Proof. vm_compute. reflexivity. Qed.

(** [(map-get? listings k)] with
    [(define-map listings uint (tuple (price uint)))]: [K] and [V] are
    fixed at the map's key and value types. *)
Example fixed_map :
  let s := ref_sig map_ref [SgVar "K"] (SgOptional (SgVar "V")) in
  let args := [ARef (RMap TUInt (TTuple [("price", TUInt)])); AValue TUInt] in
  fixed_type s args "K" = Some TUInt /\ fixed_type s args "V" = Some (TTuple [("price", TUInt)]).
Proof. vm_compute. split; reflexivity. Qed.

End FixedExamples.
