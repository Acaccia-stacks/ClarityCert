(** * Deciding the least instantiation

    The least instantiation of a candidate for a call, reference
    arguments included ([least], [Typing.Instantiation]), computed and
    proved equal to the relation: the values that arguments and
    references fix, the joint fixpoint of the variables of function
    results, and the candidate substitution built from them (spec
    2.6.2). *)

From ClarityCert Require Import
  Common.Base
  Common.Limits
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide
  Typing.LeastFixpoint
  Typing.LeastSizes.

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
    - intros s d Hd v c Hin. destruct Hin as [Hin | []]. injection Hin as <- <-.
      cbn in Hd |- *. destruct (sb_kinds sb s) as [k |]; [| discriminate].
      injection Hd as <-. now exists k.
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
      destruct c as [u | | | ]; cbn in Hsc; try contradiction.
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
      destruct c as [| k | |]; cbn in Hsc; try contradiction.
      destruct (sizes_at n (fixed_comps s args)) as [| k0 ks] eqn:Et.
      { exfalso. assert (In k (sizes_at n (fixed_comps s args))) by (now apply sizes_at_spec).
        rewrite Et in H. contradiction. }
      assert (Hk0 : In k0 (sizes_at n (fixed_comps s args))) by (rewrite Et; now left).
      apply sizes_at_spec in Hk0.
      pose proof (fixed_comps_exact sb s args ra Hinst _ _ Hk0) as Hs0. cbn in Hs0.
      now rewrite Hs0.
  Qed.
End FixedSpec.

(** ** Bounds from function arguments, computed

    What a function argument's result has at a variable's position is a
    lower bound for it ([fun_lower]). [fun_comps] lists those positions:
    for each function argument, its definition is named at the function
    parameter's types under [σ] ([named_args]), taken at the least
    instantiation [least_valueb] computes, and its result
    ([inst_resultb]) is matched against the function parameter's result
    type. They are the relation's lower bounds ([fun_comps_spec]): the
    definition has one least instantiation on its variables
    ([least_value_unique]), and its result depends only on those.

    Whether a variable is fixed is decided too ([type_fixedb],
    [size_fixedb]), for the step of the iteration to keep a fixed
    variable at its value. *)

Lemma sig_var_eqb_iff (v w : sig_var) : sig_var_eqb v w = true <-> v = w.
Proof.
  destruct v, w; cbn; try (split; [discriminate | intros H; discriminate H]);
    rewrite String.eqb_eq; (split; [now intros -> | now intros [= ->]]).
Qed.

(** A type variable is fixed by a type argument or a reference
    ([type_fixed]). *)
Definition type_fixedb (s : signature) (x : string) : bool :=
  existsb (fun p => match p with PType y => String.eqb y x | _ => false end) (sg_params s)
  || existsb (sig_var_eqb (VType x)) (ref_vars s)
  || event_only s (VType x).

(** A size variable is fixed by a size argument or a reference
    ([size_fixed]). *)
Definition size_fixedb (s : signature) (n : string) : bool :=
  existsb (fun p => match p with PSize m => String.eqb m n | _ => false end) (sg_params s)
  || existsb (sig_var_eqb (VSize n)) (ref_vars s)
  || event_only s (VSize n).

Lemma type_fixedb_spec (s : signature) (x : string) : type_fixedb s x = true <-> type_fixed s x.
Proof.
  unfold type_fixedb, type_fixed. rewrite !orb_true_iff, !existsb_exists. split.
  - intros [[(p & Hp & E) | (w & Hw & E)] | HE].
    + destruct p as [| | | y]; try discriminate E. apply String.eqb_eq in E as ->. now left.
    + apply sig_var_eqb_iff in E as ->. right. now left.
    + right. now right.
  - intros [HP | [HR | HE]].
    + left. left. exists (PType x). split; [exact HP | apply String.eqb_refl].
    + left. right. exists (VType x). split; [exact HR | now apply sig_var_eqb_iff].
    + now right.
Qed.

Lemma size_fixedb_spec (s : signature) (n : string) : size_fixedb s n = true <-> size_fixed s n.
Proof.
  unfold size_fixedb, size_fixed. rewrite !orb_true_iff, !existsb_exists. split.
  - intros [[(p & Hp & E) | (w & Hw & E)] | HE].
    + destruct p as [| | m |]; try discriminate E. apply String.eqb_eq in E as ->. now left.
    + apply sig_var_eqb_iff in E as ->. right. now left.
    + right. now right.
  - intros [HP | [HR | HE]].
    + left. left. exists (PSize n). split; [exact HP | apply String.eqb_refl].
    + left. right. exists (VSize n). split; [exact HR | now apply sig_var_eqb_iff].
    + now right.
Qed.

(** ** The least instantiation is least on the result variables

    The premise of [joint_least_below], stated in [Typing.LeastFixpoint],
    holds of the least instantiation ([least_other_below]); so it gives
    each result variable no argument or reference fixes a type
    [≤w]-below what any instantiation gives it
    ([least_results_below]). *)

Section LeastBelowDecide.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** The hypothesis of [value_lower_inst] and [fixed_size_spec]: see
      there. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** As in [JointBelow]: result types grow with their substitution, a
      property of result type inference (2.6.4) for functions of the
      contract. *)
  Hypothesis inst_result_mono : forall g sb1 sb2 r1 r2,
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g) ->
    inst_result g sb1 r1 -> inst_result g sb2 r2 -> subwb r1 r2 = true.

  (** The least instantiation is below every instantiation on the
      variables of function parameters' types the joint fixpoint does
      not compute. A size variable there is fixed, and the same in both
      ([fixed_size_spec]), or the largest of its value lower bounds, each
      at most the instantiation's ([value_lower_inst]). *)
  Theorem least_other_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) :
    simple_params s = true -> no_kind_in_refs s = true ->
    least defs conforms serialized_size inst_result sb s args ra ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    other_below sb sb' s.
  Proof.
    intros Hs Hk (Hinst & Htypes & Hsizes & Hkinds) Hinst'.
    apply (other_below_of defs conforms serialized_size inst_result conforms_sub_trait
             sb sb' s args ra Hs Hk Hinst); [| | | exact Hinst'].
    - intros x Hx Hnf Hnr. destruct (Htypes x Hx Hnf) as (t & Ht & [[Hr _] | [_ Hj]]);
        [contradiction | now exists t].
    - intros n k k' Hn Hres E E'.
      destruct (size_fixedb s n) eqn:Ef.
      + apply size_fixedb_spec in Ef.
        rewrite <- (fixed_size_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb s args ra n Hs Hinst Ef) in E.
        rewrite <- (fixed_size_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb' s args ra n Hs Hinst' Ef) in E'.
        rewrite E in E'. injection E' as ->. lia.
      + assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
        destruct (Hsizes n Hn Hnf) as (k1 & K1 & [[Hr _] | [_ (_ & Hm)]]);
          [exfalso; exact (Hnf (Hres Hr)) |].
        rewrite E in K1. injection K1 as <-.
        destruct Hm as [-> | Hm]; [lia |].
        destruct (value_lower_inst defs conforms serialized_size inst_result conforms_sub_trait
                    sb' s args ra Hinst' _ _ Hm) as (m & M & Hle).
        rewrite E' in M. injection M as <-. exact Hle.
    - intros v Hv Hnr. destruct (Hkinds v Hv Hnr) as (k & K & Hj). exists k. split; [exact K |].
      refine (kind_join_of_iff defs conforms _ _ _ _ k _ _ Hj); intros w;
        (split; [intros [H | H]; [exact H | destruct (fun_lower_no_kind defs conforms serialized_size
                                                         inst_result sb s args v _ Hk H)]
                | now left]).
  Qed.

  (** The least instantiation gives each result variable no argument or
      reference fixes a type [≤w]-below what any instantiation gives
      it. *)
  Corollary least_results_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (x : string) :
    simple_params s = true -> no_kind_in_refs s = true ->
    (forall qs r g, In (PReference (RFunction qs r), AFunction g) (combine (sg_params s) args) ->
                    simple_params g = true) ->
    least defs conforms serialized_size inst_result sb s args ra ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    In x (result_vars s) -> ~ type_fixed s x ->
    exists t u', sb_types sb x = Some t /\ sb_types sb' x = Some u' /\ subwb t u' = true.
  Proof.
    intros Hs Hk Hfs Hl Hinst' Hx Hnf.
    pose proof (least_other_below sb sb' s args ra Hs Hk Hl Hinst') as Ho.
    destruct Hl as (_ & Htypes & _).
    destruct (Htypes x (result_var_var s x Hx) Hnf) as (t & Ht & [[_ Hj] | [Hn _]]);
      [| contradiction].
    destruct (joint_least_below defs conforms serialized_size inst_result conforms_sub_trait
                inst_result_mono sb sb' s args ra x t Hs Hfs Ho Hinst' Hj Hx Hnf)
      as (u' & U' & Hle).
    exists t, u'. auto.
  Qed.
End LeastBelowDecide.

Section FunComps.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypothesis of [subtypeb_spec] and [join_spec]. It is a
      hypothesis because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** As in [Typing.InstantiationDecide]: [inst_resultb] computes
      [inst_result], and an instance's result depends only on the
      definition's variables. Both are properties of result type
      inference (2.6.4), which typing provides. *)
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  (** The positions of the variables of each function parameter's result
      type in the result of its argument's instance, under [σ]. A function
      argument whose definition does not admit the types it is named at
      gives none. *)
  Definition fun_comps (sb : subst) (s : signature) (args : list arg) : list (sig_var * comp) :=
    flat_map (fun pa =>
                match pa with
                | (PReference (RFunction qs r), AFunction g) =>
                    match apply_tys serialized_size sb qs with
                    | Some qs' =>
                        match named_args g qs' with
                        | Some (fixed, ra) =>
                            match least_valueb defs conforms serialized_size g
                                    (map AValue fixed) ra with
                            | Some sb' =>
                                match inst_resultb g sb' with
                                | Some rt => positions r rt
                                | None => []
                                end
                            | None => []
                            end
                        | None => []
                        end
                    | None => []
                    end
                | _ => []
                end) (combine (sg_params s) args).

  Theorem fun_comps_spec (sb : subst) (s : signature) (args : list arg) (v : sig_var) (c : comp) :
    (forall g, In (AFunction g) args -> simple_params g = true) ->
    In (v, c) (fun_comps sb s args)
    <-> fun_lower defs conforms serialized_size inst_result sb s args v c.
  Proof.
    intros Hsimple. unfold fun_comps. rewrite in_flat_map. split.
    - intros ([p a] & Hin & Hc).
      destruct p as [| [| | | | | qs r] | |], a as [| | | | g]; try (cbn in Hc; contradiction).
      destruct (apply_tys serialized_size sb qs) as [qs' |] eqn:Eq; [| contradiction].
      destruct (named_args g qs') as [[fixed ra] |] eqn:En; [| contradiction].
      destruct (least_valueb defs conforms serialized_size g (map AValue fixed) ra)
        as [sb' |] eqn:El; [| contradiction].
      destruct (inst_resultb g sb') as [rt |] eqn:Et; [| contradiction].
      exists qs, r, g. split; [exact Hin |].
      exists qs', fixed, ra, sb', rt.
      split; [exact Eq | split; [exact (named_args_named_at g qs' fixed ra En) |]].
      split; [exact (least_valueb_sound defs conforms serialized_size conforms_sub_trait _ _ _ _ El) |].
      split; [now apply inst_result_spec | exact Hc].
    - intros (qs & r & g & Hin & qs' & fixed & ra & sb' & rt & Eq & Hn & Hl & Hrt & Hpos).
      exists (PReference (RFunction qs r), AFunction g). split; [exact Hin |].
      rewrite Eq, (named_at_args defs conforms serialized_size g qs' fixed ra sb' Hn Hl).
      destruct (least_valueb_complete defs conforms serialized_size conforms_sub_trait
                  g (map AValue fixed) ra sb' (Hsimple g (in_combine_r _ _ _ _ Hin)) Hl)
        as (sb'' & El).
      rewrite El.
      pose proof (least_valueb_sound defs conforms serialized_size conforms_sub_trait
                    _ _ _ _ El) as Hl''.
      rewrite (inst_result_local g sb'' sb'
                 (least_value_unique defs conforms serialized_size conforms_sub_trait
                    sb'' sb' g _ ra Hl'' Hl)).
      apply inst_result_spec in Hrt. now rewrite Hrt.
  Qed.
End FunComps.

(** ** Substitution reads only the type's variables

    Two substitutions that agree on the variables of a type give it the
    same result ([apply_same]). The iteration's states agree with the
    relation's on the variables it computes and may differ elsewhere, so
    its steps are compared through this. *)

Section ApplySame.
  Variable serialized_size : ty -> N.
  Variable rest_sum : option N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb rest_sum t).
  Local Abbreviation ev sb n := (eval_size serialized_size sb rest_sum n).

  Lemma ev_add sb a b :
    ev sb (SzAdd a b) = match ev sb a, ev sb b with
                        | Some p, Some q => Some (p + q)%N
                        | _, _ => None
                        end.
  Proof. reflexivity. Qed.
  Lemma ev_mul sb a b :
    ev sb (SzMul a b) = match ev sb a, ev sb b with
                        | Some p, Some q => Some (p * q)%N
                        | _, _ => None
                        end.
  Proof. reflexivity. Qed.
  Lemma ev_serialized sb t : ev sb (SzSerialized t) = option_map serialized_size (app sb t).
  Proof. reflexivity. Qed.

  Lemma size_vars_add a b : size_vars (SzAdd a b) = size_vars a ++ size_vars b.
  Proof. reflexivity. Qed.
  Lemma size_vars_mul a b : size_vars (SzMul a b) = size_vars a ++ size_vars b.
  Proof. reflexivity. Qed.
  Lemma size_vars_serialized t : size_vars (SzSerialized t) = ty_vars t.
  Proof. reflexivity. Qed.

  Theorem apply_same (sb1 sb2 : subst) (t : sig_ty) :
    same_on sb1 sb2 (ty_vars t) -> app sb1 t = app sb2 t.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => same_on sb1 sb2 (ty_vars t) -> app sb1 t = app sb2 t)
             (fun n => same_on sb1 sb2 (size_vars n) -> ev sb1 n = ev sb2 n)).
    (* Sizes. *)
    1: reflexivity.
    1: intros x H; exact (H (VSize x) (or_introl eq_refl)).
    1: intros a b IHa IHb H; rewrite size_vars_add in H; rewrite !ev_add, IHa, IHb;
       [reflexivity | |]; intros v Hv; apply H, in_app_iff; auto.
    1: intros a b IHa IHb H; rewrite size_vars_mul in H; rewrite !ev_mul, IHa, IHb;
       [reflexivity | |]; intros v Hv; apply H, in_app_iff; auto.
    1: intros t IH H; rewrite size_vars_serialized in H; rewrite !ev_serialized, IH;
       [reflexivity | exact H].
    1: reflexivity.
    (* Types with no component. *)
    1-5: reflexivity.
    (* Buffers and strings: the bound. *)
    1-3: intros n IH H; first [rewrite !app_buff | rewrite !app_ascii | rewrite !app_utf8];
         rewrite IH; [reflexivity | exact H].
    - intros n t IHn IHt H. rewrite ty_vars_list in H. rewrite !app_list, IHn, IHt;
        [reflexivity | |]; intros v Hv; apply H, in_app_iff; auto.
    - intros t IH H. rewrite !app_optional, IH; [reflexivity | exact H].
    - intros t1 t2 IH1 IH2 H. rewrite ty_vars_response in H. rewrite !app_response, IH1, IH2;
        [reflexivity | |]; intros v Hv; apply H, in_app_iff; auto.
    (* Tuples: field by field. *)
    - intros fs IH H. rewrite ty_vars_tuple in H. rewrite !app_tuple. f_equal.
      induction IH as [| [x t] fs' Ht _ IHrec]; [reflexivity |].
      cbn [fields_vars] in H. cbn [apply_fields]. cbn [snd] in Ht.
      rewrite Ht, IHrec; [reflexivity | |]; intros v Hv; apply H, in_app_iff; auto.
    (* Variables: the values the two agree on. *)
    - intros x H. exact (H (VType x) (or_introl eq_refl)).
    - intros s n IH H. rewrite !app_seq, (H (VKind s) (or_introl eq_refl)), IH;
        [reflexivity |]. intros v Hv. apply H. now right.
    - intros s H. cbn. now rewrite (H (VKind s) (or_introl eq_refl)).
    - reflexivity.
  Qed.

End ApplySame.

Lemma apply_tys_same (serialized_size : ty -> N) (sb1 sb2 : subst) (qs : list sig_ty) :
  Forall (fun q => same_on sb1 sb2 (ty_vars q)) qs ->
  apply_tys serialized_size sb1 qs = apply_tys serialized_size sb2 qs.
Proof.
  unfold apply_tys. induction 1 as [| q qs Hq _ IH]; [reflexivity |].
  cbn [fold_right]. now rewrite IH, (apply_same serialized_size None sb1 sb2 q Hq).
Qed.

(** ** The joint fixpoint, computed

    The iteration of [joint_fix], with [σ] the substitution the
    fixpoint is computed under:
    - [startb]: each result variable at its fixed type or the join of
      its value lower bounds, each size variable of a function result at
      its fixed size or the largest of its value lower bounds;
    - [stepb]: each at its fixed value, or the join, or the largest, of
      its current value and of what the function arguments' results
      have at its positions under the current values ([fun_comps]);
    - [iterb]: steps until one gives back the values it is given, at most
      as many as the step limit ([jointb]).
    A state is a type for each variable and a size for each variable;
    only those of the result variables and of the size variables of
    function results are read, and two states that agree on them are
    the same state ([agree_res]).

    [jointb] is sound ([jointb_sound]): its values are a fixpoint of the
    relation. It is complete ([jointb_complete]): every fixpoint of the
    relation has its values. The relation's step is determined on the
    variables it computes, and [stepb] reads only those, so the two
    iterations go in step; the computed one stops at the first state a
    step gives back, and every later state of the relation's agrees
    with it. *)

(** Two states agree on the result variables and the size variables of
    function results. *)
Definition agree_res (s : signature) (g1 : string -> ty) (z1 : string -> N)
    (g2 : string -> ty) (z2 : string -> N) : Prop :=
  (forall x, In x (result_vars s) -> g1 x = g2 x)
  /\ (forall n, In n (size_result_vars s) -> z1 n = z2 n).

Lemma agree_res_refl s g z : agree_res s g z g z.
Proof. split; reflexivity. Qed.

Lemma agree_res_sym s g1 z1 g2 z2 : agree_res s g1 z1 g2 z2 -> agree_res s g2 z2 g1 z1.
Proof. intros [Ht Hz]. split; intros; symmetry; auto. Qed.

Lemma agree_res_trans s g1 z1 g2 z2 g3 z3 :
  agree_res s g1 z1 g2 z2 -> agree_res s g2 z2 g3 z3 -> agree_res s g1 z1 g3 z3.
Proof. intros [Ht1 Hz1] [Ht2 Hz2]. split; intros; [rewrite Ht1 | rewrite Hz1]; auto. Qed.

(** States that agree give [σ] with them the same values everywhere. *)
Lemma with_results_same (sb : subst) (s : signature) g1 z1 g2 z2 :
  agree_res s g1 z1 g2 z2 ->
  forall vs, same_on (with_results sb s g1 z1) (with_results sb s g2 z2) vs.
Proof.
  intros [Ht Hz] vs v _. destruct v as [y | n | k]; cbn [with_results sb_types sb_sizes sb_kinds].
  - destruct (existsb (String.eqb y) (result_vars s)) eqn:E; [| reflexivity].
    apply existsb_exists in E as (y' & Hy & Ey). apply String.eqb_eq in Ey as <-.
    now rewrite (Ht y Hy).
  - destruct (existsb (String.eqb n) (size_result_vars s)) eqn:E; [| reflexivity].
    apply existsb_exists in E as (n' & Hn & En). apply String.eqb_eq in En as <-.
    now rewrite (Hz n Hn).
  - reflexivity.
Qed.


Lemma max_of_max_bound (L : N -> Prop) (l : list N) :
  (forall j, In j l <-> L j) -> max_of L (max_bound l).
Proof.
  intros Hl. split.
  - intros j Hj. apply max_bound_ge, Hl, Hj.
  - destruct (max_bound_cases l) as [-> | Hin]; [now left | right; now apply Hl].
Qed.

Lemma max_of_unique (L : N -> Prop) (k1 k2 : N) : max_of L k1 -> max_of L k2 -> k1 = k2.
Proof.
  intros [H1 [-> | L1]] [H2 [-> | L2]]; try reflexivity.
  - specialize (H1 k2 L2). lia.
  - specialize (H2 k1 L1). lia.
  - specialize (H1 k2 L2). specialize (H2 k1 L1). lia.
Qed.

Section JointCompute.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [fun_comps_spec]: see there. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  Local Abbreviation comps := (fun_comps defs conforms serialized_size inst_resultb).
  Local Abbreviation flower := (fun_lower defs conforms serialized_size inst_result).

  Variable sb : subst.
  Variable s : signature.
  Variable args : list arg.
  Variable ra : option rest_args.

  (** The definitions named as function arguments have simple sizes, for
      [least_valueb] to be complete. *)
  Hypothesis simple_functions : forall g, In (AFunction g) args -> simple_params g = true.

  (** The first state: fixed values, or the join, or the largest, of the
      value lower bounds. *)
  Definition start_type (x : string) : option ty :=
    if type_fixedb s x then sb_types sb x
    else join_list defs conforms (types_at x (value_comps s args ra)).

  Definition start_size (n : string) : option N :=
    if size_fixedb s n then sb_sizes sb n
    else Some (max_bound (sizes_at n (value_comps s args ra))).

  Definition startb : option ((string -> ty) * (string -> N)) :=
    if forallb (fun x => match start_type x with Some _ => true | None => false end)
         (result_vars s)
       && forallb (fun n => match start_size n with Some _ => true | None => false end)
            (size_result_vars s)
    then Some (fun y => match start_type y with Some u => u | None => TNever end,
               fun n => match start_size n with Some k => k | None => 0%N end)
    else None.

  (** One step from [g] and [z]: fixed values kept, or the join, or the
      largest, of the current value and of the bounds the function
      arguments' results give. *)
  Definition step_type (g : string -> ty) (z : string -> N) (x : string) : option ty :=
    if type_fixedb s x then Some (g x)
    else join_list defs conforms (g x :: types_at x (comps (with_results sb s g z) s args)).

  Definition step_size (g : string -> ty) (z : string -> N) (n : string) : N :=
    if size_fixedb s n then z n
    else max_bound (z n :: sizes_at n (comps (with_results sb s g z) s args)).

  Definition stepb (g : string -> ty) (z : string -> N) : option ((string -> ty) * (string -> N)) :=
    if forallb (fun x => match step_type g z x with Some _ => true | None => false end)
         (result_vars s)
    then Some (fun y => match step_type g z y with Some u => u | None => TNever end,
               step_size g z)
    else None.

  (** Two states with the same result variables and sizes. *)
  Definition same_res (g1 : string -> ty) (z1 : string -> N) (g2 : string -> ty) (z2 : string -> N)
      : bool :=
    forallb (fun x => ty_eqb (g1 x) (g2 x)) (result_vars s)
    && forallb (fun n => N.eqb (z1 n) (z2 n)) (size_result_vars s).

  (** At most [fuel] steps, until one gives back its state. *)
  Fixpoint iterb (fuel : nat) (g : string -> ty) (z : string -> N)
      : option ((string -> ty) * (string -> N)) :=
    match fuel with
    | O => None
    | S f =>
        match stepb g z with
        | Some (g', z') => if same_res g' z' g z then Some (g, z) else iterb f g' z'
        | None => None
        end
    end.

  Definition jointb : option ((string -> ty) * (string -> N)) :=
    match startb with
    | Some (g0, z0) => iterb (N.to_nat fixpoint_step_limit) g0 z0
    | None => None
    end.

  Lemma same_res_spec g1 z1 g2 z2 : same_res g1 z1 g2 z2 = true <-> agree_res s g1 z1 g2 z2.
  Proof.
    unfold same_res, agree_res. rewrite andb_true_iff, !forallb_forall. split.
    - intros [Ht Hz]. split.
      + intros x Hx. apply ty_eqb_true, Ht, Hx.
      + intros n Hn. apply N.eqb_eq, Hz, Hn.
    - intros [Ht Hz]. split.
      + intros x Hx. rewrite (Ht x Hx). apply ty_eqb_refl.
      + intros n Hn. rewrite (Hz n Hn). apply N.eqb_refl.
  Qed.

  (** The bounds from function arguments are the relation's. *)
  Lemma comps_spec g z v c :
    In (v, c) (comps (with_results sb s g z) s args) <-> flower (with_results sb s g z) s args v c.
  Proof.
    exact (fun_comps_spec defs conforms serialized_size inst_result inst_resultb
             conforms_sub_trait inst_result_spec inst_result_local _ s args v c simple_functions).
  Qed.

  (** States that agree have the same bounds from function arguments. *)
  Lemma comps_same g1 z1 g2 z2 :
    agree_res s g1 z1 g2 z2 ->
    comps (with_results sb s g1 z1) s args = comps (with_results sb s g2 z2) s args.
  Proof.
    intros Hag. unfold fun_comps. apply flat_map_ext. intros [p a].
    destruct p as [| [| | | | | qs r] | |], a; try reflexivity.
    rewrite (apply_tys_same serialized_size (with_results sb s g1 z1) (with_results sb s g2 z2) qs).
    - reflexivity.
    - apply Forall_forall. intros q _. apply with_results_same, Hag.
  Qed.

  (** The values a step gives are those of the relation's step. *)
  Lemma step_type_spec g z x t :
    In x (result_vars s) ->
    step_type g z x = Some t <->
    ((type_fixed s x /\ t = g x)
     \/ (~ type_fixed s x
         /\ join_of defs conforms
              (fun u => u = g x \/ flower (with_results sb s g z) s args (VType x) (CTy u)) t)).
  Proof.
    intros Hx. unfold step_type. destruct (type_fixedb s x) eqn:Ef.
    - apply type_fixedb_spec in Ef. split.
      + intros [= <-]. now left.
      + intros [[_ ->] | [Hn _]]; [reflexivity | contradiction].
    - assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
      rewrite (join_list_spec defs conforms conforms_sub_trait
                 (fun u => u = g x \/ flower (with_results sb s g z) s args (VType x) (CTy u))).
      + split; [intros H; now right | intros [[Hf _] | [_ H]]; [contradiction | exact H]].
      + intros u. cbn. rewrite types_at_spec, comps_spec. split; intros [H | H]; auto.
  Qed.

  Lemma step_size_spec g z n :
    In n (size_result_vars s) ->
    ((size_fixed s n /\ step_size g z n = z n)
     \/ (~ size_fixed s n
         /\ max_of (fun j => j = z n \/ flower (with_results sb s g z) s args (VSize n) (CSize j))
              (step_size g z n))).
  Proof.
    intros Hn. unfold step_size. destruct (size_fixedb s n) eqn:Ef.
    - left. split; [now apply size_fixedb_spec | reflexivity].
    - right. split; [intros H; apply size_fixedb_spec in H; congruence |].
      apply max_of_max_bound. intros j. cbn. rewrite sizes_at_spec, comps_spec.
      split; intros [H | H]; auto.
  Qed.

  (** A computed step is a step of the relation. *)
  Lemma stepb_sound g z g' z' :
    stepb g z = Some (g', z') -> joint_step defs conforms serialized_size inst_result sb s args g z g' z'.
  Proof.
    unfold stepb. destruct (forallb _ (result_vars s)) eqn:Ef; [| discriminate].
    intros [= <- <-]. rewrite forallb_forall in Ef. split.
    - intros x Hx. specialize (Ef x Hx). cbv beta.
      destruct (step_type g z x) as [t |] eqn:Et; [| discriminate].
      apply (step_type_spec g z x t Hx) in Et.
      destruct Et as [[Hf ->] | [Hn Hj]];
        [left; split; [exact Hf | reflexivity] | right; split; [exact Hn | exact Hj]].
    - intros n Hn. exact (step_size_spec g z n Hn).
  Qed.

  (** A step of the relation from a state that agrees with [g] and [z]
      is the computed step from [g] and [z], on the variables it
      computes. *)
  Lemma stepb_complete g z c zc g' z' :
    agree_res s c zc g z ->
    joint_step defs conforms serialized_size inst_result sb s args g z g' z' ->
    exists c' zc', stepb c zc = Some (c', zc') /\ agree_res s c' zc' g' z'.
  Proof.
    intros Hag [Hst Hsz].
    pose proof (comps_same c zc g z Hag) as Ecomps.
    (* The computed step from [c] and [zc] is the one from [g] and [z]. *)
    assert (Etype : forall x, In x (result_vars s) -> step_type c zc x = Some (g' x)).
    { intros x Hx. assert (Ecx : c x = g x) by exact (proj1 Hag x Hx).
      unfold step_type. rewrite Ecx, Ecomps. fold (step_type g z x).
      apply (step_type_spec g z x _ Hx).
      destruct (Hst x Hx) as [[Hf ->] | [Hn Hj]]; [now left | now right]. }
    assert (Esize : forall n, In n (size_result_vars s) -> step_size c zc n = z' n).
    { intros n Hn. assert (Ezn : zc n = z n) by exact (proj2 Hag n Hn).
      unfold step_size. rewrite Ezn, Ecomps. fold (step_size g z n).
      destruct (step_size_spec g z n Hn) as [[Hf ->] | [Hnf Hmax]];
        destruct (Hsz n Hn) as [[Hf' E] | [Hnf' Hmax']]; try contradiction.
      - now rewrite E.
      - exact (max_of_unique _ _ _ Hmax Hmax'). }
    exists (fun y => match step_type c zc y with Some u => u | None => TNever end), (step_size c zc).
    split.
    - unfold stepb. replace (forallb _ (result_vars s)) with true; [reflexivity |].
      symmetry. apply forallb_forall. intros x Hx. now rewrite (Etype x Hx).
    - split.
      + intros x Hx. cbv beta. now rewrite (Etype x Hx).
      + exact Esize.
  Qed.

  (** A relation step's result matters only on the variables it
      computes. *)
  Lemma joint_step_agree g z g1 z1 g2 z2 :
    joint_step defs conforms serialized_size inst_result sb s args g z g1 z1 ->
    agree_res s g1 z1 g2 z2 ->
    joint_step defs conforms serialized_size inst_result sb s args g z g2 z2.
  Proof.
    intros [Ht Hz] [At Az]. split.
    - intros x Hx. rewrite <- (At x Hx). exact (Ht x Hx).
    - intros n Hn. rewrite <- (Az n Hn). exact (Hz n Hn).
  Qed.

  (** The computed start is the relation's. *)
  Lemma startb_sound g0 z0 :
    startb = Some (g0, z0) -> joint_start defs conforms sb s args ra g0 z0.
  Proof.
    unfold startb. destruct (forallb _ (result_vars s) && forallb _ (size_result_vars s)) eqn:Ef;
      [| discriminate].
    apply andb_true_iff in Ef as [Eft Efz]. rewrite forallb_forall in Eft, Efz.
    intros [= <- <-]. split.
    - intros x Hx. specialize (Eft x Hx). cbv beta. unfold start_type in *.
      destruct (type_fixedb s x) eqn:Ef.
      + left. split; [now apply type_fixedb_spec |].
        destruct (sb_types sb x); [reflexivity | discriminate].
      + right. split; [intros H; apply type_fixedb_spec in H; congruence |].
        destruct (join_list defs conforms (types_at x (value_comps s args ra))) as [t |] eqn:Ej;
          [| discriminate].
        refine (proj1 (join_list_spec defs conforms conforms_sub_trait
                         (fun u => value_lower s args ra (VType x) (CTy u)) _ t _) Ej).
        intros u. rewrite types_at_spec. apply value_comps_spec.
    - intros n Hn. specialize (Efz n Hn). cbv beta. unfold start_size in *.
      destruct (size_fixedb s n) eqn:Ef.
      + left. split; [now apply size_fixedb_spec |].
        destruct (sb_sizes sb n); [reflexivity | discriminate].
      + right. split; [intros H; apply size_fixedb_spec in H; congruence |].
        apply max_of_max_bound. intros j. rewrite sizes_at_spec. apply value_comps_spec.
  Qed.

  Lemma startb_complete g0 z0 :
    joint_start defs conforms sb s args ra g0 z0 ->
    exists c0 zc0, startb = Some (c0, zc0) /\ agree_res s c0 zc0 g0 z0.
  Proof.
    intros [Ht Hz].
    assert (Etype : forall x, In x (result_vars s) -> start_type x = Some (g0 x)).
    { intros x Hx. unfold start_type. destruct (type_fixedb s x) eqn:Ef.
      - apply type_fixedb_spec in Ef.
        destruct (Ht x Hx) as [[_ E] | [Hn _]]; [exact E | contradiction].
      - destruct (Ht x Hx) as [[Hf _] | [_ Hj]].
        { apply type_fixedb_spec in Hf. congruence. }
        refine (proj2 (join_list_spec defs conforms conforms_sub_trait
                         (fun u => value_lower s args ra (VType x) (CTy u)) _ _ _) Hj).
        intros u. rewrite types_at_spec. apply value_comps_spec. }
    assert (Esize : forall n, In n (size_result_vars s) -> start_size n = Some (z0 n)).
    { intros n Hn. unfold start_size. destruct (size_fixedb s n) eqn:Ef.
      - apply size_fixedb_spec in Ef.
        destruct (Hz n Hn) as [[_ E] | [Hnf _]]; [exact E | contradiction].
      - destruct (Hz n Hn) as [[Hf _] | [_ Hmax]].
        { apply size_fixedb_spec in Hf. congruence. }
        f_equal. refine (max_of_unique _ _ _ (max_of_max_bound _ _ _) Hmax).
        intros j. rewrite sizes_at_spec. apply value_comps_spec. }
    exists (fun y => match start_type y with Some u => u | None => TNever end),
      (fun n => match start_size n with Some k => k | None => 0%N end).
    split.
    - unfold startb. replace (forallb _ (result_vars s) && forallb _ (size_result_vars s))
        with true; [reflexivity |].
      symmetry. apply andb_true_iff. split; apply forallb_forall.
      + intros x Hx. now rewrite (Etype x Hx).
      + intros n Hn. now rewrite (Esize n Hn).
    - split.
      + intros x Hx. cbv beta. now rewrite (Etype x Hx).
      + intros n Hn. cbv beta. now rewrite (Esize n Hn).
  Qed.

  (** The computed iteration ends at a fixpoint of the relation, within
      as many steps as it was given. *)
  Lemma iterb_sound fuel g z h hz :
    iterb fuel g z = Some (h, hz) ->
    exists n, (S n <= fuel)%nat
              /\ joint_chain (joint_step defs conforms serialized_size inst_result sb s args)
                   (result_vars s) (size_result_vars s) n g z h hz.
  Proof.
    revert g z. induction fuel as [| f IH]; intros g z H; cbn in H; [discriminate |].
    destruct (stepb g z) as [[g' z'] |] eqn:Es; [| discriminate].
    pose proof (stepb_sound g z g' z' Es) as Hst.
    destruct (same_res g' z' g z) eqn:Eq.
    - injection H as <- <-. apply same_res_spec in Eq.
      exists O. split; [lia |]. cbn. split; [exact (joint_step_agree g z g' z' g z Hst Eq) |].
      split; reflexivity.
    - destruct (IH g' z' H) as (n & Hn & Hc). exists (S n). split; [lia |].
      cbn. exists g', z'. split; [exact Hst | exact Hc].
  Qed.

  Theorem jointb_sound h hz :
    jointb = Some (h, hz) -> joint_fix defs conforms serialized_size inst_result sb s args ra h hz.
  Proof.
    unfold jointb. destruct startb as [[g0 z0] |] eqn:Es; [| discriminate].
    intros H. destruct (iterb_sound _ g0 z0 h hz H) as (n & Hn & Hc).
    exists g0, z0, n. split; [exact (startb_sound g0 z0 Es) |]. split; [| exact Hc].
    lia.
  Qed.

  (** From a state that a step gives back, every state of the relation's
      chain agrees with it, and so does its end. *)
  Lemma chain_from_fixed n g z h hz c zc c' zc' :
    agree_res s c zc g z -> stepb c zc = Some (c', zc') -> agree_res s c' zc' c zc ->
    joint_chain (joint_step defs conforms serialized_size inst_result sb s args)
      (result_vars s) (size_result_vars s) n g z h hz ->
    agree_res s c zc h hz.
  Proof.
    intros Hag Hfix Hc'. revert g z Hag. induction n as [| n IH]; intros g z Hag Hc; cbn in Hc.
    - destruct Hc as (_ & Ht & Hz). split.
      + intros x Hx. rewrite (Ht x Hx). exact (proj1 Hag x Hx).
      + intros m Hm. rewrite (Hz m Hm). exact (proj2 Hag m Hm).
    - destruct Hc as (g' & z' & Hst & Hc).
      destruct (stepb_complete g z c zc g' z' Hag Hst) as (c'' & zc'' & Es & Hag').
      rewrite Hfix in Es. injection Es as <- <-.
      exact (IH g' z' (agree_res_trans _ _ _ _ _ _ _ (agree_res_sym _ _ _ _ _ Hc') Hag') Hc).
  Qed.

  Lemma iterb_complete n g z h hz c zc fuel :
    agree_res s c zc g z -> (S n <= fuel)%nat ->
    joint_chain (joint_step defs conforms serialized_size inst_result sb s args)
      (result_vars s) (size_result_vars s) n g z h hz ->
    exists h' hz', iterb fuel c zc = Some (h', hz') /\ agree_res s h' hz' h hz.
  Proof.
    revert g z c zc fuel. induction n as [| n IH]; intros g z c zc fuel Hag Hfuel Hc.
    - (* The relation's chain ends with a step that gives back its state:
         so does the computed one. *)
      destruct fuel as [| f]; [lia |]. cbn in Hc |- *. destruct Hc as (Hst & Ht & Hz).
      destruct (stepb_complete g z c zc g z Hag Hst) as (c' & zc' & Es & Hag').
      rewrite Es.
      replace (same_res c' zc' c zc) with true.
      + exists c, zc. split; [reflexivity |]. split.
        * intros x Hx. rewrite (Ht x Hx). exact (proj1 Hag x Hx).
        * intros m Hm. rewrite (Hz m Hm). exact (proj2 Hag m Hm).
      + symmetry. apply same_res_spec. exact (agree_res_trans _ _ _ _ _ _ _ Hag' (agree_res_sym _ _ _ _ _ Hag)).
    - destruct fuel as [| f]; [lia |]. cbn in Hc |- *. destruct Hc as (g' & z' & Hst & Hc).
      destruct (stepb_complete g z c zc g' z' Hag Hst) as (c' & zc' & Es & Hag').
      rewrite Es. destruct (same_res c' zc' c zc) eqn:Eq.
      + (* The computed iteration stops here: the relation's goes on in
           agreement with it. *)
        apply same_res_spec in Eq.
        exists c, zc. split; [reflexivity |].
        exact (chain_from_fixed n g' z' h hz c zc c' zc'
                 (agree_res_trans _ _ _ _ _ _ _ (agree_res_sym _ _ _ _ _ Eq) Hag') Es Eq Hc).
      + exact (IH g' z' c' zc' f Hag' ltac:(lia) Hc).
  Qed.

  Theorem jointb_complete h hz :
    joint_fix defs conforms serialized_size inst_result sb s args ra h hz ->
    exists h' hz', jointb = Some (h', hz') /\ agree_res s h' hz' h hz.
  Proof.
    intros (g0 & z0 & n & Hstart & Hcap & Hc).
    destruct (startb_complete g0 z0 Hstart) as (c0 & zc0 & Es & Hag).
    unfold jointb. rewrite Es.
    refine (iterb_complete n g0 z0 h hz c0 zc0 _ Hag _ Hc).
    lia.
  Qed.
End JointCompute.

(** ** The fixpoint reads [σ] off the variables it computes

    The joint fixpoint under [σ] reads only what [σ] gives the other
    variables: those of the function parameters' types, through
    [with_results], and the fixed value of a result variable or a size
    variable of a function result that an argument or a reference fixes.
    Two substitutions that agree everywhere but on the variables it
    computes ([agree_off]) have the same fixpoints ([joint_fix_off]).
    The computed instantiation runs the fixpoint under a substitution
    whose result variables are not yet computed, and so has the
    fixpoint of its own. *)

(** A size variable of a function result is a variable of the
    signature. *)
Lemma size_result_var_var (s : signature) (n : string) :
  In n (size_result_vars s) -> In (VSize n) (fixed_vars s ++ used_vars s).
Proof.
  unfold size_result_vars. rewrite in_flat_map. intros (q & Hq & Hn).
  destruct q as [| [? | ? ? | | ? | ? | ps r] | |]; cbn in Hn; try contradiction.
  rewrite in_flat_map in Hn. destruct Hn as (v & Hv & Hn).
  destruct v; cbn in Hn; try contradiction. destruct Hn as [<- | []].
  apply (param_ty_var s r); [| exact Hv].
  apply (function_param_tys s ps r r Hq). apply in_app_iff. right. now left.
Qed.

(** [σ1] and [σ2] agree on every variable of [s] except the result
    variables and size variables of function results that nothing
    fixes. *)
Definition agree_off (s : signature) (sb1 sb2 : subst) : Prop :=
  (forall x, In (VType x) (fixed_vars s ++ used_vars s) ->
             ~ (In x (result_vars s) /\ ~ type_fixed s x) -> sb_types sb1 x = sb_types sb2 x)
  /\ (forall n, In (VSize n) (fixed_vars s ++ used_vars s) ->
                ~ (In n (size_result_vars s) /\ ~ size_fixed s n) ->
                sb_sizes sb1 n = sb_sizes sb2 n)
  /\ (forall v, In (VKind v) (fixed_vars s ++ used_vars s) -> sb_kinds sb1 v = sb_kinds sb2 v).

Lemma agree_off_sym (s : signature) (sb1 sb2 : subst) : agree_off s sb1 sb2 -> agree_off s sb2 sb1.
Proof.
  intros (Ht & Hz & Hk). split; [| split]; intros; symmetry; auto.
Qed.

(** With the same result values, they give every variable of [s] the
    same value. *)
Lemma with_results_off (s : signature) (sb1 sb2 : subst) g z :
  agree_off s sb1 sb2 ->
  same_on (with_results sb1 s g z) (with_results sb2 s g z) (fixed_vars s ++ used_vars s).
Proof.
  intros (Ht & Hz & Hk) v Hv. destruct v as [y | n | k]; cbn [with_results sb_types sb_sizes sb_kinds].
  - destruct (existsb (String.eqb y) (result_vars s)) eqn:E; [reflexivity |]. apply Ht; [exact Hv |].
    intros [Hy _]. assert (existsb (String.eqb y) (result_vars s) = true)
      by (apply existsb_exists; exists y; split; [exact Hy | apply String.eqb_refl]).
    congruence.
  - destruct (existsb (String.eqb n) (size_result_vars s)) eqn:E; [reflexivity |]. apply Hz; [exact Hv |].
    intros [Hn _]. assert (existsb (String.eqb n) (size_result_vars s) = true)
      by (apply existsb_exists; exists n; split; [exact Hn | apply String.eqb_refl]).
    congruence.
  - apply Hk, Hv.
Qed.

(** The join of types depends only on which bounds there are. *)
Lemma join_of_iff defs conforms (L1 L2 : ty -> Prop) (t : ty) :
  (forall u, L1 u <-> L2 u) -> join_of defs conforms L1 t -> join_of defs conforms L2 t.
Proof. intros HL (l & Hl & H). exists l. split; [intros u; rewrite Hl; apply HL | exact H]. Qed.

(** So does the largest of sizes. *)
Lemma max_of_iff (L1 L2 : N -> Prop) (k : N) : (forall j, L1 j <-> L2 j) -> max_of L1 k -> max_of L2 k.
Proof.
  intros HL [Hle Hk]. split; [intros j Hj; apply Hle, HL, Hj |].
  destruct Hk as [-> | Hk]; [now left | right; apply HL, Hk].
Qed.

(** A chain of one step relation is a chain of another that includes
    it. *)
Lemma joint_chain_impl step1 step2 xs ns n g z h hz :
  (forall g z g' z', step1 g z g' z' -> step2 g z g' z') ->
  joint_chain step1 xs ns n g z h hz -> joint_chain step2 xs ns n g z h hz.
Proof.
  intros Himpl. revert g z. induction n as [| n IH]; intros g z Hc; cbn in Hc |- *.
  - destruct Hc as (Hst & Ht & Hz). split; [exact (Himpl _ _ _ _ Hst) | split; assumption].
  - destruct Hc as (g' & z' & Hst & Hc). exists g', z'. split; [exact (Himpl _ _ _ _ Hst) | exact (IH _ _ Hc)].
Qed.

Section JointOff.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  Local Abbreviation flower := (fun_lower defs conforms serialized_size inst_result).

  (** A function argument's bounds read [σ] only through the types the
      definition is named at, whose variables are variables of [s]. *)
  Lemma fun_lower_same (sb1 sb2 : subst) (s : signature) (args : list arg) (v : sig_var) (c : comp) :
    same_on sb1 sb2 (fixed_vars s ++ used_vars s) -> flower sb1 s args v c -> flower sb2 s args v c.
  Proof.
    intros Hs (qs & r & g & Hin & qs' & fixed & ra' & sb' & rt & Eq & Hrest).
    exists qs, r, g. split; [exact Hin |]. exists qs', fixed, ra', sb', rt. split; [| exact Hrest].
    rewrite <- (apply_tys_same serialized_size sb1 sb2 qs); [exact Eq |].
    apply Forall_forall. intros q Hq w Hw. apply Hs.
    apply (param_ty_var s q w); [| exact Hw].
    apply (function_param_tys s qs r q (in_combine_l _ _ _ _ Hin)). apply in_app_iff. now left.
  Qed.

  Lemma joint_step_off (sb1 sb2 : subst) (s : signature) (args : list arg) g z g' z' :
    agree_off s sb1 sb2 ->
    joint_step defs conforms serialized_size inst_result sb1 s args g z g' z' ->
    joint_step defs conforms serialized_size inst_result sb2 s args g z g' z'.
  Proof.
    intros Hoff [Ht Hz].
    assert (Hf : forall v c, flower (with_results sb1 s g z) s args v c
                             <-> flower (with_results sb2 s g z) s args v c).
    { intros v c. split; apply fun_lower_same; apply with_results_off;
        [exact Hoff | exact (agree_off_sym _ _ _ Hoff)]. }
    split.
    - intros x Hx. destruct (Ht x Hx) as [H | [Hn Hj]]; [now left | right; split; [exact Hn |]].
      refine (join_of_iff defs conforms _ _ _ _ Hj). intros u.
      split; intros [H | H]; [now left | right; apply Hf, H | now left | right; apply Hf, H].
    - intros n Hn. destruct (Hz n Hn) as [H | [Hnf Hm]]; [now left | right; split; [exact Hnf |]].
      refine (max_of_iff _ _ _ _ Hm). intros j.
      split; intros [H | H]; [now left | right; apply Hf, H | now left | right; apply Hf, H].
  Qed.

  Theorem joint_fix_off (sb1 sb2 : subst) (s : signature) (args : list arg) (ra : option rest_args)
      (h : string -> ty) (hz : string -> N) :
    agree_off s sb1 sb2 ->
    joint_fix defs conforms serialized_size inst_result sb1 s args ra h hz ->
    joint_fix defs conforms serialized_size inst_result sb2 s args ra h hz.
  Proof.
    intros Hoff (g0 & z0 & n & [Hst Hsz] & Hcap & Hc). pose proof Hoff as (Ht & Hz & _).
    exists g0, z0, n. split; [split | split; [exact Hcap |]].
    - (* A fixed result variable starts at its value, the same in both. *)
      intros x Hx. destruct (Hst x Hx) as [[Hf E] | H]; [left | now right].
      split; [exact Hf |]. rewrite <- E. symmetry.
      apply Ht; [exact (result_var_var s x Hx) |]. intros [_ Hn]. contradiction.
    - intros n' Hn. destruct (Hsz n' Hn) as [[Hf E] | H]; [left | now right].
      split; [exact Hf |]. rewrite <- E. symmetry.
      apply Hz; [exact (size_result_var_var s n' Hn) |]. intros [_ Hnf]. contradiction.
    - exact (joint_chain_impl _ _ _ _ n _ _ _ _
               (fun g z g' z' => joint_step_off sb1 sb2 s args g z g' z' Hoff) Hc).
  Qed.
End JointOff.

Section FixedExamples.
Local Open Scope string_scope.

(** [(var-get counter)] with [(define-data-var counter int 0)]:
    [((var T)) -> T] with [T] fixed at [int], the declared type. *)
Example fixed_var_get :
  fixed_type (ref_sig var_ref [] (SgVar "T")) [ARef (RVar TInt)] "T" = Some TInt.
Proof. reflexivity. Qed.

#[local] Definition note_sig : signature :=
  {| sg_params := [PReference (REvent (SgVar "X"))]; sg_rest := None;
     sg_result := RStated SgBool; sg_conds := [] |}.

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

#[local] Definition no_defs : trait_defs := fun _ => None.
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.
#[local] Definition no_size : ty -> N := fun _ => 0%N.

(** A primitive's result: its result type under the substitution. *)
#[local] Definition prim_resultb (g : signature) (sb : subst) : option ty :=
  match stated_result g with Some t => apply_ty no_size sb None t | None => None end.

#[local] Definition map_sig : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := RStated (SgList (SzVar "N") (SgVar "U")); sg_conds := [] |}.

(** [(map to-int xs)] with [xs : (list 3 uint)], [S := (list _ uint)]:
    [to-int] named at [(uint)] returns [int], a lower bound for [U]. *)
Example fun_comps_map_to_int :
  let sb := {| sb_types := fun _ => None; sb_sizes := fun _ => None;
               sb_kinds := fun s => if String.eqb s "S" then Some (KList TUInt) else None |} in
  fun_comps no_defs none_conform no_size prim_resultb sb map_sig
    [AFunction (fixed_sig [SgUInt] SgInt); AValue (TList (SLit 3) TUInt)]
  = [(VType "U", CTy TInt)].
Proof. vm_compute. reflexivity. Qed.

#[local] Definition fold_left_sig : signature :=
  {| sg_params := [PReference (RFunction [SgVar "A"; SgElem "S"] (SgVar "A"));
                   PValue (SgVar "A"); PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := RStated (SgVar "A"); sg_conds := [] |}.

(** The signature is that of chapter 3. *)
Example joint_sigs : seq_sigs SqFoldLeft = [fold_left_sig].
Proof. reflexivity. Qed.

(** [σ] for a fold over [(list n e)]: [S := (list _ e)], [N := n]. *)
#[local] Definition fold_over (n : N) (e : ty) : subst :=
  {| sb_types := fun _ => None; sb_sizes := fun m => if String.eqb m "N" then Some n else None;
     sb_kinds := fun s => if String.eqb s "S" then Some (KList e) else None |}.

#[local] Definition result_A (r : option ((string -> ty) * (string -> N))) : option ty :=
  option_map (fun hz => fst hz "A") r.

(** [(fold-left + 0 xs)] with [xs : (list 3 int)]: [A] starts at [int]
    and the first step gives it back. *)
Example joint_fold_add :
  result_A (jointb no_defs none_conform no_size prim_resultb (fold_over 3 TInt) fold_left_sig
              [AFunction (rest_sig [SgInt] SgInt SgInt); AValue TInt;
               AValue (TList (SLit 3) TInt)] None)
  = Some TInt.
Proof. vm_compute. reflexivity. Qed.

(** A step function that grows its accumulator, [((buff N) (buff 1)) ->
    (buff (N + 1))], folded from [0x] over [(list 20 (buff 1))]: [A] goes
    [(buff 0)], [(buff 1)], [(buff 2)], ..., and no step gives it back
    within the step limit, so there is no fixpoint (2.6.2, 2.8). *)
Example joint_fold_grows :
  jointb no_defs none_conform no_size prim_resultb (fold_over 20 (TBuff (SLit 1))) fold_left_sig
    [AFunction (fixed_sig [SgBuff (SzVar "N"); SgBuff (SzLit 1)]
                  (SgBuff (SzAdd (SzVar "N") (SzLit 1))));
     AValue (TBuff (SLit 0)); AValue (TList (SLit 20) (TBuff (SLit 1)))] None
  = None.
Proof. vm_compute. reflexivity. Qed.

End FixedExamples.

(** ** Lowering sizes keeps an instantiation

    The least instantiation gives a size variable the smallest size of
    any instantiation ("smallest size values", 2.6.2). Take a size
    variable that no argument or reference fixes, and that is not a size
    variable of a function result. Lowered to any size at least what the
    value and rest arguments have at its positions, an instantiation is
    still one ([lower_sizes_inst]). Each part holds again at the lowered
    sizes:
    - a value or rest argument is below its parameter type: what it has
      at each position is below what [σ] gives the variable
      ([positions_sub]), and a lowered size is at least what it has
      there ([sub_param_above]);
    - a size argument, a [(var T)], [(map K V)] or
      [(non-fungible-token T)] reference, and the positions of a
      variable of event references only fix their sizes, which are not
      lowered;
    - an event reference's type is [≤s]-below what it was
      ([apply_below_s]), so still below the declared type;
    - a function argument's definition is named at types [≤s]-below
      ([apply_below_s]), so its least instantiation exists there and is
      below ([least_value_below_s]), and so is its result
      ([inst_result_s]). That result is still below [R[σ]], in which no
      lowered size occurs;
    - a condition [N <= b] holds at a smaller size. *)

(** [σ] with each size variable that [L] selects at the size [z] gives
    it. *)
Definition lower_sizes (sb : subst) (L : string -> bool) (z : string -> N) : subst :=
  {| sb_types := sb_types sb;
     sb_sizes := fun n => if L n then Some (z n) else sb_sizes sb n;
     sb_kinds := sb_kinds sb |}.

Lemma apply_tys_cons (serialized_size : ty -> N) (sb : subst) (q : sig_ty) (qs : list sig_ty) :
  apply_tys serialized_size sb (q :: qs)
  = match apply_ty serialized_size sb None q, apply_tys serialized_size sb qs with
    | Some u, Some us => Some (u :: us)
    | _, _ => None
    end.
Proof. reflexivity. Qed.

(** Types each [≤s]-below the other's, as value arguments. *)
Lemma args_below_s_map (l1 l2 : list ty) :
  Forall2 (fun a b => subsb a b = true) l1 l2 -> args_below_s (map AValue l1) (map AValue l2).
Proof.
  induction 1 as [| x y l1 l2 Hxy _ IH]; constructor; [exists x, y; auto | exact IH].
Qed.

Section LowerSizes.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** A contract that conforms to [X] conforms to every sub-trait of
      [X]: [subtypeb_spec] and [least_value_below_s] need it. It is a
      hypothesis because [conforms] is a parameter, which the host
      provides ([Host.Abi]); it holds of the conformance rule of value
      layer 5.2. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** A definition's result exists under a substitution [≤s]-below
      another on all its variables, and is [≤s]-below the result under
      the other: the same types, with sizes no larger. It is a hypothesis
      because [inst_result] is a parameter: for a primitive, the result
      is its result type under the substitution, which [apply_below_s]
      bounds where its sizes are simple, and the others as far as sums,
      products and [serialized-size] grow with their operands; for a
      function of the contract, it is inferred from the instance's body
      (2.6.4), which typing provides. *)
  Hypothesis inst_result_s : forall g sb1 sb2 r2,
    (forall v, In v (fixed_vars g ++ used_vars g) -> var_below_s sb1 sb2 v) ->
    inst_result g sb2 r2 -> exists r1, inst_result g sb1 r1 /\ subsb r1 r2 = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).
  Local Abbreviation csub := (comp_sub defs conforms).

  (** What an argument has at a size's position is at most the size. *)
  Lemma size_positions_sub (sb : subst) (sz : sig_size) (n m : N) :
    eval_size serialized_size sb None sz = Some m -> (n <= m)%N ->
    forall v c, In (v, c) (size_positions sz n) -> csub sb v c.
  Proof.
    intros E Hn v c H. destruct sz; cbn in H; try contradiction.
    destruct H as [[= <- <-] | []]. cbn in E |- *. exists m. split; [exact E | exact Hn].
  Qed.

  (** Below a parameter type under [σ], what an argument has at each
      position is below what [σ] gives the variable. *)
  Theorem positions_sub (sb : subst) (t : sig_ty) :
    forall a u, app sb t = Some u -> subtypeb defs conforms a u = true ->
    forall v c, In (v, c) (positions t a) -> csub sb v c.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => forall a u, app sb t = Some u -> subtypeb defs conforms a u = true ->
                       forall v c, In (v, c) (positions t a) -> csub sb v c)
             (fun _ => True)); try (intros; exact I).
    (* No variable. *)
    1-5: intros a u _ _ v c Hin; cbn in Hin; contradiction.
    (* Buffers and strings: the bound. *)
    1-3: intros sz _ a u Hu Hsub v c Hin;
         destruct (is_never a) eqn:En;
         [ destruct a; try discriminate En; cbn in Hin; contradiction | ];
         first [rewrite app_buff in Hu | rewrite app_ascii in Hu | rewrite app_utf8 in Hu];
         destruct (eval_size serialized_size sb None sz) as [m |] eqn:Em;
         cbn in Hu; [| discriminate]; injection Hu as <-;
         first [ destruct (b_below_buff defs conforms _ _ Hsub En) as (n & -> & Hn)
               | destruct (b_below_ascii defs conforms _ _ Hsub En) as (n & -> & Hn)
               | destruct (b_below_utf8 defs conforms _ _ Hsub En) as (n & -> & Hn) ];
         exact (size_positions_sub sb sz n m Em Hn v c Hin).
    (* Lists: the bound, and the element type by induction. *)
    - intros sz t _ IH a u Hu Hsub v c Hin.
      destruct (is_never a) eqn:En; [destruct a; try discriminate En; cbn in Hin; contradiction |].
      rewrite app_list in Hu.
      destruct (eval_size serialized_size sb None sz) as [m |] eqn:Em,
        (app sb t) as [w |] eqn:Ew; cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct (b_below_list defs conforms _ _ _ Hsub En) as (n & e & -> & Hn & He).
      cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + exact (size_positions_sub sb sz n m Em Hn v c Hin).
      + exact (IH e w eq_refl He v c Hin).
    - intros t IH a u Hu Hsub v c Hin.
      destruct (is_never a) eqn:En; [destruct a; try discriminate En; cbn in Hin; contradiction |].
      rewrite app_optional in Hu.
      destruct (app sb t) as [w |] eqn:Ew; cbn in Hu; [| discriminate]. injection Hu as <-.
      destruct (b_below_optional defs conforms _ _ Hsub En) as (e & -> & He).
      exact (IH e w eq_refl He v c Hin).
    - intros t1 t2 IH1 IH2 a u Hu Hsub v c Hin.
      destruct (is_never a) eqn:En; [destruct a; try discriminate En; cbn in Hin; contradiction |].
      rewrite app_response in Hu.
      destruct (app sb t1) as [w1 |] eqn:Ew1, (app sb t2) as [w2 |] eqn:Ew2;
        cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct (b_below_response defs conforms _ _ _ Hsub En) as (e1 & e2 & -> & H1 & H2).
      cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin];
        [exact (IH1 e1 w1 eq_refl H1 v c Hin) | exact (IH2 e2 w2 eq_refl H2 v c Hin)].
    (* Tuples: field by field. *)
    - intros fs IH a u Hu Hsub v c Hin.
      destruct (is_never a) eqn:En; [destruct a; try discriminate En; cbn in Hin; contradiction |].
      rewrite app_tuple in Hu.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hu; [| discriminate].
      injection Hu as <-.
      destruct (b_below_tuple defs conforms _ _ Hsub En) as (gs & -> & Hf).
      rewrite positions_tuple in Hin. clear Hsub En.
      revert gs us Eus Hf Hin.
      induction IH as [| [x t] fs' Ht _ IHrec]; intros gs us Eus Hf Hin; [cbn in Hin; contradiction |].
      cbn [apply_fields] in Eus.
      destruct (app sb t) as [w |] eqn:Ew; [| cbn in Eus; discriminate].
      destruct (apply_fields serialized_size sb None fs') as [ws |] eqn:Ews;
        cbn in Eus; [| discriminate].
      injection Eus as <-.
      destruct gs as [| [y g] gs']; [cbn in Hin; contradiction |].
      rewrite fields_forall2b_cons in Hf.
      apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [_ Hg].
      cbn [positions_fields] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + exact (Ht g w Ew Hg v c Hin).
      + exact (IHrec gs' ws eq_refl Hrest Hin).
    (* A type variable: [σ]'s type is above the argument. *)
    - intros x a u Hu Hsub v c Hin. cbn in Hin. destruct Hin as [[= <- <-] | []].
      cbn [comp_sub]. exists u. split; [exact Hu | now apply (subtypeb_sound defs conforms)].
    (* A sequence of a kind variable: [σ]'s kind is above the
       argument's, its bound at least the argument's. *)
    - intros s sz _ a u Hu Hsub v c Hin.
      destruct (is_never a) eqn:En; [destruct a; try discriminate En; cbn in Hin; contradiction |].
      rewrite app_seq in Hu.
      destruct (sb_kinds sb s) as [k2 |] eqn:K2,
        (eval_size serialized_size sb None sz) as [m |] eqn:Em; cbn in Hu; try discriminate.
      injection Hu as <-.
      destruct (b_below_seq defs conforms _ _ _ Hsub En) as (k & n & -> & Hn & Hk).
      cbn [positions] in Hin. rewrite as_seq_seq_ty in Hin.
      destruct Hin as [[= <- <-] | Hin].
      + cbn [comp_sub]. exists k2. split; [exact K2 | exact Hk].
      + exact (size_positions_sub sb sz n m Em Hn v c Hin).
    (* An element type: [σ]'s kind's element type is above the
       argument. *)
    - intros s a u Hu Hsub v c Hin. cbn in Hin. destruct Hin as [[= <- <-] | []].
      cbn in Hu. destruct (sb_kinds sb s) as [k |] eqn:K; [| discriminate Hu]. injection Hu as <-.
      cbn [comp_sub]. exists k. split; [exact K | now apply (subtypeb_sound defs conforms)].
    (* A trait. *)
    - intros x a u _ _ v c Hin. cbn in Hin. contradiction.
  Qed.

  (** Above a component under [σ], and at a lowered size at least the
      component, is above it under the lowered substitution. *)
  Lemma comp_sub_lower (sb : subst) (L : string -> bool) (z : string -> N) (v : sig_var) (c : comp) :
    csub sb v c -> (forall n j, v = VSize n -> c = CSize j -> L n = true -> (j <= z n)%N) ->
    csub (lower_sizes sb L z) v c.
  Proof.
    intros H Hz. destruct v as [x | n | x], c as [w | j | k | w]; cbn [comp_sub] in H |- *;
      try contradiction; try exact H.
    cbn [lower_sizes sb_sizes]. destruct (L n) eqn:Ln; [| exact H].
    exists (z n). split; [reflexivity | exact (Hz n j eq_refl eq_refl Ln)].
  Qed.

  (** Types each [≤s]-below, for a list of parameter types. *)
  Lemma apply_tys_below_s (sb1 sb2 : subst) (qs : list sig_ty) (us2 : list ty) :
    (forall q, In q qs -> simple_ty q = true /\ forall v, In v (ty_vars q) -> var_below_s sb1 sb2 v) ->
    apply_tys serialized_size sb2 qs = Some us2 ->
    exists us1, apply_tys serialized_size sb1 qs = Some us1
                /\ Forall2 (fun a b => subsb a b = true) us1 us2.
  Proof.
    revert us2. induction qs as [| q qs IH]; intros us2 Hq E.
    - cbn in E. injection E as <-. exists []. split; [reflexivity | constructor].
    - rewrite apply_tys_cons in E |- *.
      destruct (Hq q (or_introl eq_refl)) as [Hsq Hvq].
      destruct (apply_below_s serialized_size sb1 sb2 q Hsq Hvq) as (u1 & u2 & U1 & U2 & H12).
      rewrite U2 in E. rewrite U1.
      destruct (apply_tys serialized_size sb2 qs) as [ws2 |] eqn:Ews; [| discriminate E].
      injection E as <-.
      destruct (IH ws2 (fun q' H => Hq q' (or_intror H)) eq_refl) as (ws1 & Ews1 & Hws).
      rewrite Ews1. exists (u1 :: ws1). split; [reflexivity | constructor; assumption].
  Qed.

  Theorem lower_sizes_inst (sb : subst) (L : string -> bool) (z : string -> N) (s : signature)
      (args : list arg) (ra : option rest_args) :
    simple_params s = true ->
    (forall g, In (AFunction g) args -> simple_params g = true /\ no_elem_values g = true) ->
    (forall n, L n = true ->
       ~ size_fixed s n /\ ~ In n (size_result_vars s)
       /\ (exists k, sb_sizes sb n = Some k /\ (z n <= k)%N)
       /\ forall j, value_lower s args ra (VSize n) (CSize j) -> (j <= z n)%N) ->
    is_instantiation defs conforms serialized_size inst_result sb s args ra ->
    is_instantiation defs conforms serialized_size inst_result (lower_sizes sb L z) s args ra.
  Proof.
    intros Hs Hg HL ((Has & Hpk & Hr & Hc) & Hev).
    rewrite Forall_forall in Has, Hc.
    assert (Hsimple : forall t, In t (param_tys s) -> simple_ty t = true).
    { intros t Ht. unfold simple_params in Hs. rewrite forallb_forall in Hs. exact (Hs t Ht). }
    (* The lowered substitution is below on every variable. *)
    assert (Hbelow : forall v, In v (fixed_vars s ++ used_vars s) ->
                               var_below_s (lower_sizes sb L z) sb v).
    { intros v Hv. specialize (Has v Hv).
      destruct v as [x | n | x]; cbn [assigned] in Has;
        cbn [var_below_s lower_sizes sb_types sb_sizes sb_kinds].
      - destruct (sb_types sb x) as [u |]; [| now destruct Has].
        exists u, u. split; [reflexivity | split; [reflexivity | apply subsb_refl]].
      - destruct (L n) eqn:Ln.
        + destruct (HL n Ln) as (_ & _ & (k & K & Hk) & _). exists (z n), k. auto.
        + destruct (sb_sizes sb n) as [k |]; [| now destruct Has].
          exists k, k. split; [reflexivity | split; [reflexivity | lia]].
      - destruct (sb_kinds sb x) as [k |]; [| now destruct Has].
        exists k, k. split; [reflexivity | split; [reflexivity | apply kind_les_refl]]. }
    (* A type with no lowered size has the same type. *)
    assert (Hsame : forall t, (forall n, In (VSize n) (ty_vars t) -> L n = false) ->
                              app (lower_sizes sb L z) t = app sb t).
    { intros t Ht. apply apply_same. intros v Hv.
      destruct v as [x | n | x]; cbn [lower_sizes sb_types sb_sizes sb_kinds];
        [reflexivity | | reflexivity].
      now rewrite (Ht n Hv). }
    (* Sizes that are fixed, or of function results, are not lowered. *)
    assert (Hfixed : forall n, size_fixed s n -> L n = false).
    { intros n Hn. destruct (L n) eqn:Ln; [| reflexivity]. exfalso. exact (proj1 (HL n Ln) Hn). }
    assert (Hresult : forall n, In n (size_result_vars s) -> L n = false).
    { intros n Hn. destruct (L n) eqn:Ln; [| reflexivity]. exfalso.
      exact (proj1 (proj2 (HL n Ln)) Hn). }
    (* An argument below a parameter type is below it at the lowered
       sizes, when each is at least what the argument has there. *)
    assert (Habove : forall t a u, In t (param_tys s) -> app sb t = Some u ->
                       subtypeb defs conforms a u = true ->
                       (forall n j, In (VSize n, CSize j) (positions t a) -> L n = true ->
                                    (j <= z n)%N) ->
                       exists u1, app (lower_sizes sb L z) t = Some u1
                                  /\ subtype defs conforms a u1).
    { intros t a u Ht Hu Hsub Hz.
      apply (sub_param_above defs conforms serialized_size conforms_sub_trait
               (lower_sizes sb L z) sb t a u (Hsimple t Ht) Hu
               (subtypeb_sound defs conforms a u Hsub)).
      - intros v Hv. apply (var_below_assigned _ sb). exact (Hbelow v (param_ty_var s t v Ht Hv)).
      - intros v c Hin. apply comp_sub_lower; [exact (positions_sub sb t a u Hu Hsub v c Hin) |].
        intros n j -> -> Ln. exact (Hz n j Hin Ln). }
    split; [split; [| split; [| split]] |].
    - (* Every variable is assigned. *)
      apply Forall_forall. intros v Hv. exact (var_below_assigned _ _ _ (Hbelow v Hv)).
    - (* Each parameter and its argument. *)
      apply (Forall2_combine_impl _ _ _ _ Hpk). intros p a Hin [Hpa | Hpa].
      + left. inversion Hpa as [t a' u Hu Hsub | n k Hk | x u Hu]; subst.
        * (* A value argument: below its parameter type. *)
          destruct (Habove t a' u (value_param_ty s t (in_combine_l _ _ _ _ Hin)) Hu
                      (subtypeb_complete defs conforms conforms_sub_trait _ _ Hsub))
            as (u1 & Hu1 & Hs1).
          { intros n j Hpos Ln. destruct (HL n Ln) as (_ & _ & _ & Hj). apply Hj.
            left. exists t, a'. split; [exact Hin | exact Hpos]. }
          econstructor; [exact Hu1 | exact Hs1].
        * (* A size argument: its size is fixed. *)
          apply PO_size. cbn [lower_sizes sb_sizes].
          rewrite (Hfixed n (or_introl (in_combine_l _ _ _ _ Hin))). exact Hk.
        * (* A type argument: types are not lowered. *)
          apply PO_type. exact Hu.
      + right. pose proof (in_combine_l _ _ _ _ Hin) as Hp.
        destruct p as [t | rk | n | x]; cbn [ref_ok] in Hpa; try contradiction.
        destruct rk as [t | tk tv | | t | t | qs r];
          destruct a as [| | | rb | g]; cbn [ref_ok] in Hpa |- *; try contradiction;
          try (destruct rb; cbn [ref_ok] in Hpa |- *; try contradiction);
          try exact I.
        * (* A [(var T)]: its sizes are fixed. *)
          rewrite Hsame; [exact Hpa |]. intros n Hn. apply Hfixed. right. left.
          unfold ref_vars. apply in_flat_map. exists (PReference (RVar t)). split; [exact Hp | exact Hn].
        * (* A [(map K V)]: its sizes are fixed. *)
          destruct Hpa as [Hk Hv]. split.
          -- rewrite Hsame; [exact Hk |]. intros n Hn. apply Hfixed. right. left.
             unfold ref_vars. apply in_flat_map. exists (PReference (RMap tk tv)).
             split; [exact Hp | apply in_app_iff; now left].
          -- rewrite Hsame; [exact Hv |]. intros n Hn. apply Hfixed. right. left.
             unfold ref_vars. apply in_flat_map. exists (PReference (RMap tk tv)).
             split; [exact Hp | apply in_app_iff; now right].
        * (* A [(non-fungible-token T)]: its sizes are fixed. *)
          rewrite Hsame; [exact Hpa |]. intros n Hn. apply Hfixed. right. left.
          unfold ref_vars. apply in_flat_map. exists (PReference (RNonFungibleToken t)).
          split; [exact Hp | exact Hn].
        * (* An [(event T)]: [≤s]-below, so below the declared type. *)
          destruct Hpa as (u & Hu & Hud).
          assert (HtP : In t (param_tys s))
            by exact (ref_param_ty s (REvent t) t Hp (or_introl eq_refl)).
          destruct (apply_below_s serialized_size (lower_sizes sb L z) sb t (Hsimple t HtP))
            as (u1 & u2 & U1 & U2 & H12).
          { intros v Hv. exact (Hbelow v (param_ty_var s t v HtP Hv)). }
          rewrite Hu in U2. injection U2 as <-.
          exists u1. split; [exact U1 |]. apply (ST_trans defs conforms _ u); [| exact Hud].
          apply (subtypeb_sound defs conforms). exact (subsb_sub defs conforms _ _ H12).
        * (* A [(function (Q ...) R)]: the definition named at types
             [≤s]-below has a least instantiation below, and a result
             below. *)
          destruct Hpa as (qs' & r' & fixed & ra' & sb' & rt & Hqs & Hr' & Hnamed & Hlv & Hres & Hsub).
          destruct (Hg g (in_combine_r _ _ _ _ Hin)) as (Hgs & Hge).
          assert (Hq : forall q, In q qs -> simple_ty q = true
                                 /\ forall v, In v (ty_vars q) -> var_below_s (lower_sizes sb L z) sb v).
          { intros q Hq.
            assert (HqP : In q (param_tys s))
              by (apply (function_param_tys s qs r q Hp); apply in_app_iff; now left).
            split; [exact (Hsimple q HqP) |]. intros v Hv. exact (Hbelow v (param_ty_var s q v HqP Hv)). }
          destruct (apply_tys_below_s (lower_sizes sb L z) sb qs qs' Hq Hqs) as (qs1 & Hqs1 & H1).
          assert (Hr1 : app (lower_sizes sb L z) r = Some r').
          { rewrite Hsame; [exact Hr' |]. intros n Hn. apply Hresult. unfold size_result_vars.
            apply in_flat_map. exists (PReference (RFunction qs r)). split; [exact Hp |].
            apply in_flat_map. exists (VSize n). split; [exact Hn | cbn; now left]. }
          assert (Hrt : forall rt1, subsb rt1 rt = true -> subtype defs conforms rt1 r').
          { intros rt1 H. apply (ST_trans defs conforms _ rt); [| exact Hsub].
            apply (subtypeb_sound defs conforms). exact (subsb_sub defs conforms _ _ H). }
          destruct Hnamed as [(<- & ->) | (q & <- & ->)].
          -- (* All of [Q] are fixed parameters. *)
             destruct (least_value_below_s defs conforms serialized_size conforms_sub_trait
                         g (map AValue qs1) (map AValue fixed) None None sb' Hgs Hge
                         (args_below_s_map _ _ H1) I Hlv) as (sb1' & Hlv1 & Hb1).
             destruct (inst_result_s g sb1' sb' rt Hb1 Hres) as (rt1 & Hres1 & Hrt1).
             exists qs1, r', qs1, None, sb1', rt1.
             split; [exact Hqs1 | split; [exact Hr1 | split; [left; split; reflexivity |]]].
             split; [exact Hlv1 | split; [exact Hres1 | exact (Hrt rt1 Hrt1)]].
          -- (* The last of [Q] fills the rest parameter. *)
             apply Forall2_app_inv_r in H1 as (l1 & l2 & Hf & Hl & ->).
             inversion Hl as [| q1 q0 l3 l4 Hq1 Hnil]; subst. inversion Hnil; subst.
             destruct (least_value_below_s defs conforms serialized_size conforms_sub_trait
                         g (map AValue l1) (map AValue fixed) (Some (RestArgs [q1]))
                         (Some (RestArgs [q])) sb' Hgs Hge (args_below_s_map _ _ Hf)
                         (Forall2_cons _ _ Hq1 (Forall2_nil _)) Hlv) as (sb1' & Hlv1 & Hb1).
             destruct (inst_result_s g sb1' sb' rt Hb1 Hres) as (rt1 & Hres1 & Hrt1).
             exists (l1 ++ [q1]), r', l1, (Some (RestArgs [q1])), sb1', rt1.
             split; [exact Hqs1 | split; [exact Hr1 | split; [right; exists q1; split; reflexivity |]]].
             split; [exact Hlv1 | split; [exact Hres1 | exact (Hrt rt1 Hrt1)]].
    - (* The rest arguments, or the spread. *)
      destruct (sg_rest s) as [t |] eqn:Er; [| exact Hr].
      pose proof (rest_param_ty s t Er) as HtP.
      destruct ra as [[ts | l] |]; cbn [rest_ok] in Hr |- *; try contradiction.
      + destruct Hr as (Hne & u & Hu & Hall). rewrite Forall_forall in Hall.
        split; [exact Hne |].
        destruct (apply_defined serialized_size (lower_sizes sb L z) t (Hsimple t HtP)) as (u1 & Hu1).
        { intros v Hv. apply (var_below_assigned _ sb). exact (Hbelow v (param_ty_var s t v HtP Hv)). }
        exists u1. split; [exact Hu1 |]. apply Forall_forall. intros a Ha.
        destruct (Habove t a u HtP Hu (subtypeb_complete defs conforms conforms_sub_trait _ _ (Hall a Ha)))
          as (u1' & Hu1' & Hs1).
        { intros n j Hpos Ln. destruct (HL n Ln) as (_ & _ & _ & Hj). apply Hj.
          right. rewrite Er. exists a. split; [exact Ha | exact Hpos]. }
        rewrite Hu1 in Hu1'. injection Hu1' as <-. exact Hs1.
      + destruct Hr as (u & k & Hu & Hs2).
        destruct (is_never l) eqn:En.
        * destruct l; try discriminate En.
          destruct (apply_defined serialized_size (lower_sizes sb L z) t (Hsimple t HtP)) as (u1 & Hu1).
          { intros v Hv. apply (var_below_assigned _ sb). exact (Hbelow v (param_ty_var s t v HtP Hv)). }
          exists u1, 0%N. split; [exact Hu1 | apply ST_never].
        * apply (subtypeb_complete defs conforms conforms_sub_trait) in Hs2.
          destruct (b_below_list defs conforms k u l Hs2 En) as (j & e & -> & Hj & He).
          destruct (Habove t e u HtP Hu He) as (u1 & Hu1 & Hs1).
          { intros n i Hpos Ln. destruct (HL n Ln) as (_ & _ & _ & Hi). apply Hi.
            right. rewrite Er. exact Hpos. }
          exists u1, j. split; [exact Hu1 | apply ST_list; [lia | exact Hs1]].
    - (* The conditions: types are not lowered, sizes only lowered. *)
      apply Forall_forall. intros c Hcin. specialize (Hc c Hcin).
      destruct c as [x | n b]; cbn [cond_ok] in Hc |- *; [exact Hc |].
      destruct Hc as (k & Hk & Hle). cbn [lower_sizes sb_sizes]. destruct (L n) eqn:Ln.
      + destruct (HL n Ln) as (_ & _ & (k' & K' & Hz) & _). rewrite Hk in K'. injection K' as <-.
        exists (z n). split; [reflexivity | lia].
      + exists k. split; [exact Hk | exact Hle].
    - (* The variables of event references only: their sizes are fixed. *)
      unfold events_ok in Hev |- *. revert Hev. apply Forall2_impl. intros p a H.
      destruct p as [| [] | |]; try exact I; destruct a as [| | | [] |]; try exact I.
      rewrite Forall_forall in H |- *. intros [v c] Hvc Hev'. specialize (H _ Hvc Hev').
      cbn [fst snd] in H, Hev' |- *.
      destruct v as [x | n | x]; [exact H | | exact H].
      destruct c; cbn [sigma_has] in H |- *; try exact H.
      cbn [lower_sizes sb_sizes]. rewrite (Hfixed n (or_intror (or_intror Hev'))). exact H.
  Qed.
End LowerSizes.

Section LowerSizesExamples.
Local Open Scope string_scope.

(** [(apply-buf f 0x0102)] with
    [(define-private (apply-buf (f (function ((buff N)) bool)) (x (buff N))) (f x))]
    and [f] taking a [(buff 8)]: [N := 5] is an instantiation, and so
    is [N := 2], lowered to the argument's size, where [f] is named at
    [(buff 2)]; [N := 1] is below the argument's size, and is not. *)
Example lower_sizes_inst_example :
  let s := {| sg_params := [PReference (RFunction [SgBuff (SzVar "N")] SgBool);
                            PValue (SgBuff (SzVar "N"))];
              sg_rest := None; sg_result := RStated SgBool; sg_conds := [] |} in
  let f := fixed_sig [SgBuff (SzLit 8)] SgBool in
  let sb := {| sb_types := fun _ => None;
               sb_sizes := fun n => if String.eqb n "N" then Some 5%N else None;
               sb_kinds := fun _ => None |} in
  let check sb := check_inst (fun _ => None) (fun _ _ => false) (fun _ => 0%N)
                    (fun g sb => match stated_result g with
                                 | Some t => apply_ty (fun _ => 0%N) sb None t
                                 | None => None
                                 end)
                    sb s [AFunction f; AValue (TBuff (SLit 2))] None in
  check sb = true
  /\ check (lower_sizes sb (String.eqb "N") (fun _ => 2%N)) = true
  /\ check (lower_sizes sb (String.eqb "N") (fun _ => 1%N)) = false.
Proof. vm_compute. split; [| split]; reflexivity. Qed.

End LowerSizesExamples.

(** ** The least instantiation, computed

    The candidate for a call ([leastb]) is built in two stages:
    - [base_cand]: a variable that an argument or a reference fixes at
      its fixed value ([fixed_type], [fixed_size]); a type variable at
      the join of its value lower bounds; a size variable at the largest
      of them, [0] for none; a kind variable at the kind join of its
      value lower bounds and element bounds;
    - [with_joint]: the joint fixpoint computed under that substitution
      ([jointb]) gives the result variables and the size variables of
      function results that nothing fixes their values.
    It is the least instantiation when it is an instantiation
    ([check_inst]); otherwise there is none.

    The candidate is sound ([leastb_sound]): what it gives is a least
    instantiation, when the parameter types are simple and no kind
    variable occurs in a reference ([no_kind_in_refs]):
    - it is an instantiation ([check_inst_spec]);
    - a type variable is the join of its value lower bounds, or the type
      of the fixpoint, which is the fixpoint under the candidate itself,
      since the two substitutions differ only on what it computes
      ([joint_fix_off]);
    - a size variable is the largest of its value lower bounds, or the
      size of the fixpoint;
    - a kind variable is the kind join of its value lower bounds; a
      function argument gives it none ([fun_lower_no_kind]). *)

(** [x] is in [l]. *)
Lemma existsb_eqb_In (x : string) (l : list string) : existsb (String.eqb x) l = true <-> In x l.
Proof.
  rewrite existsb_exists. split; [intros (y & Hy & E); apply String.eqb_eq in E as ->; exact Hy |].
  intros H. exists x. split; [exact H | apply String.eqb_refl].
Qed.

(** [σ] with the result variables and the size variables of function
    results that nothing fixes at the values [h] and [hz] give. *)
Definition with_joint (c0 : subst) (s : signature) (h : string -> ty) (hz : string -> N) : subst :=
  {| sb_types := fun x => if type_fixedb s x then sb_types c0 x
                          else if existsb (String.eqb x) (result_vars s) then Some (h x)
                          else sb_types c0 x;
     sb_sizes := fun n => if size_fixedb s n then sb_sizes c0 n
                          else if existsb (String.eqb n) (size_result_vars s) then Some (hz n)
                          else sb_sizes c0 n;
     sb_kinds := sb_kinds c0 |}.

(** It differs from [σ] only on those. *)
Lemma with_joint_off (c0 : subst) (s : signature) h hz : agree_off s c0 (with_joint c0 s h hz).
Proof.
  split; [| split]; [intros x _ Hx | intros n _ Hn | reflexivity]; cbn [with_joint sb_types sb_sizes].
  - destruct (type_fixedb s x) eqn:Ef; [reflexivity |].
    destruct (existsb (String.eqb x) (result_vars s)) eqn:Er; [| reflexivity].
    exfalso. apply Hx. split; [now apply existsb_eqb_In |].
    intros H. apply type_fixedb_spec in H. congruence.
  - destruct (size_fixedb s n) eqn:Ef; [reflexivity |].
    destruct (existsb (String.eqb n) (size_result_vars s)) eqn:Er; [| reflexivity].
    exfalso. apply Hn. split; [now apply existsb_eqb_In |].
    intros H. apply size_fixedb_spec in H. congruence.
Qed.

Section LeastCompute.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [fun_comps_spec]: [conforms] is a parameter,
      which the host provides ([Host.Abi]); [inst_resultb] computes
      [inst_result], and an instance's result depends only on the
      definition's variables, properties of result type inference
      (2.6.4), which typing provides. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  Local Abbreviation inst sb s args ra :=
    (is_instantiation defs conforms serialized_size inst_result sb s args ra).

  (** Fixed values, joins of the value lower bounds, the largest value
      size bounds, and kind joins. *)
  Definition base_cand (s : signature) (args : list arg) (ra : option rest_args) : subst :=
    let cs := value_comps s args ra in
    {| sb_types := fun x => if type_fixedb s x then fixed_type s args x
                            else join_list defs conforms (types_at x cs);
       sb_sizes := fun n => if size_fixedb s n then fixed_size s args n
                            else Some (max_bound (sizes_at n cs));
       sb_kinds := fun v => kind_join defs conforms (kinds_at v cs) (elems_at v cs) |}.

  (** The candidate, when it is an instantiation. *)
  Definition leastb (s : signature) (args : list arg) (ra : option rest_args) : option subst :=
    let c0 := base_cand s args ra in
    match jointb defs conforms serialized_size inst_resultb c0 s args ra with
    | Some (h, hz) =>
        let c := with_joint c0 s h hz in
        if check_inst defs conforms serialized_size inst_resultb c s args ra then Some c else None
    | None => None
    end.

  Theorem leastb_sound (s : signature) (args : list arg) (ra : option rest_args) (c : subst) :
    simple_params s = true -> no_kind_in_refs s = true ->
    (forall g, In (AFunction g) args -> simple_params g = true) ->
    leastb s args ra = Some c -> least defs conforms serialized_size inst_result c s args ra.
  Proof.
    intros Hs Hk Hfs. unfold leastb.
    destruct (jointb defs conforms serialized_size inst_resultb (base_cand s args ra) s args ra)
      as [[h hz] |] eqn:Ej; [| discriminate].
    destruct (check_inst defs conforms serialized_size inst_resultb
                (with_joint (base_cand s args ra) s h hz) s args ra) eqn:Ec; [| discriminate].
    intros [= <-].
    set (c0 := base_cand s args ra) in *. set (c := with_joint c0 s h hz) in *.
    assert (Hinst : inst c s args ra)
      by exact (proj1 (check_inst_spec defs conforms serialized_size inst_result inst_resultb
                         conforms_sub_trait inst_result_spec inst_result_local c s args ra Hfs) Ec).
    pose proof Hinst as ((Has & _) & _). rewrite Forall_forall in Has.
    (* The fixpoint, under the candidate itself. *)
    assert (Hfix : joint_fix defs conforms serialized_size inst_result c s args ra h hz).
    { apply (joint_fix_off defs conforms serialized_size inst_result c0 c s args ra h hz
               (with_joint_off c0 s h hz)).
      exact (jointb_sound defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
               inst_result_spec inst_result_local c0 s args ra Hfs h hz Ej). }
    (* What the candidate gives each variable. *)
    assert (Etype_res : forall x, In x (result_vars s) -> ~ type_fixed s x -> sb_types c x = Some (h x)).
    { intros x Hx Hnf. subst c. cbn [with_joint sb_types].
      destruct (type_fixedb s x) eqn:Ef; [apply type_fixedb_spec in Ef; contradiction |].
      now rewrite (proj2 (existsb_eqb_In x _) Hx). }
    assert (Etype : forall x, ~ In x (result_vars s) -> ~ type_fixed s x ->
                              sb_types c x = join_list defs conforms (types_at x (value_comps s args ra))).
    { intros x Hx Hnf. subst c c0. cbn [with_joint base_cand sb_types].
      destruct (type_fixedb s x) eqn:Ef; [apply type_fixedb_spec in Ef; contradiction |].
      destruct (existsb (String.eqb x) (result_vars s)) eqn:Er; [apply existsb_eqb_In in Er; contradiction |].
      reflexivity. }
    assert (Esize_fixed : forall n, size_fixed s n -> sb_sizes c n = fixed_size s args n).
    { intros n Hf. subst c c0. cbn [with_joint base_cand sb_sizes].
      apply size_fixedb_spec in Hf. now rewrite Hf. }
    assert (Esize_res : forall n, In n (size_result_vars s) -> ~ size_fixed s n ->
                                  sb_sizes c n = Some (hz n)).
    { intros n Hn Hnf. subst c. cbn [with_joint sb_sizes].
      destruct (size_fixedb s n) eqn:Ef; [apply size_fixedb_spec in Ef; contradiction |].
      now rewrite (proj2 (existsb_eqb_In n _) Hn). }
    assert (Esize : forall n, ~ In n (size_result_vars s) -> ~ size_fixed s n ->
                              sb_sizes c n = Some (max_bound (sizes_at n (value_comps s args ra)))).
    { intros n Hn Hnf. subst c c0. cbn [with_joint base_cand sb_sizes].
      destruct (size_fixedb s n) eqn:Ef; [apply size_fixedb_spec in Ef; contradiction |].
      destruct (existsb (String.eqb n) (size_result_vars s)) eqn:Er;
        [apply existsb_eqb_In in Er; contradiction |].
      reflexivity. }
    assert (Ekind : forall v, sb_kinds c v
                              = kind_join defs conforms (kinds_at v (value_comps s args ra))
                                  (elems_at v (value_comps s args ra))) by reflexivity.
    (* A type variable no reference fixes and the fixpoint does not
       compute: the join of its value lower bounds. *)
    assert (Htypes : forall x, In (VType x) (fixed_vars s ++ used_vars s) -> ~ type_fixed s x ->
                               ~ In x (result_vars s) ->
                               exists t, sb_types c x = Some t
                                         /\ join_of defs conforms
                                              (fun u => value_lower s args ra (VType x) (CTy u)) t).
    { intros x Hx Hnf Hnr. specialize (Has _ Hx). cbn [assigned] in Has.
      destruct (sb_types c x) as [t |] eqn:Et; [| now destruct Has].
      exists t. split; [reflexivity |]. rewrite (Etype x Hnr Hnf) in Et.
      refine (proj1 (join_list_spec defs conforms conforms_sub_trait _ _ t _) Et).
      intros u. rewrite types_at_spec. apply value_comps_spec. }
    (* A kind variable: the kind join of its value lower bounds. *)
    assert (Hkinds : forall v, In (VKind v) (fixed_vars s ++ used_vars s) ->
                               exists k, sb_kinds c v = Some k
                                         /\ kind_join_of defs conforms
                                              (fun k => value_lower s args ra (VKind v) (CKind k))
                                              (fun u => value_lower s args ra (VKind v) (CElem u)) k).
    { intros v Hv. specialize (Has _ Hv). cbn [assigned] in Has.
      destruct (sb_kinds c v) as [k |] eqn:K; [| now destruct Has].
      exists k. split; [reflexivity |]. rewrite Ekind in K.
      refine (proj1 (kind_join_spec defs conforms conforms_sub_trait _ _ _ _ k _ _) K);
        intros w; [rewrite kinds_at_spec | rewrite elems_at_spec]; apply value_comps_spec. }
    split; [exact Hinst | split; [| split]].
    - (* Types: the fixpoint's, or the join of the value lower bounds. *)
      intros x Hx Hnf. destruct (in_dec String.string_dec x (result_vars s)) as [Hr | Hr].
      + exists (h x). split; [exact (Etype_res x Hr Hnf) |]. left.
        split; [exact Hr | exists h, hz; split; [exact Hfix | reflexivity]].
      + destruct (Htypes x Hx Hnf Hr) as (t & Et & Hj). exists t. split; [exact Et |].
        right. split; [exact Hr | exact Hj].
    - (* Sizes: the fixpoint's, or the largest value lower bound. *)
      intros n _ Hnf. destruct (in_dec String.string_dec n (size_result_vars s)) as [Hr | Hr].
      + exists (hz n). split; [exact (Esize_res n Hr Hnf) |]. left.
        split; [exact Hr | exists h, hz; split; [exact Hfix | reflexivity]].
      + exists (max_bound (sizes_at n (value_comps s args ra))).
        split; [exact (Esize n Hr Hnf) |]. right. split; [exact Hr |]. split.
        * intros j Hj. apply max_bound_ge, sizes_at_spec, value_comps_spec, Hj.
        * destruct (max_bound_cases (sizes_at n (value_comps s args ra))) as [-> | Hin];
            [now left | right].
          apply sizes_at_spec, value_comps_spec in Hin. exact Hin.
    - (* Kinds: the kind join of the value lower bounds, which are all of
         them. *)
      intros v Hv _. destruct (Hkinds v Hv) as (k & K & Hj). exists k. split; [exact K |].
      refine (kind_join_of_iff defs conforms _ _ _ _ k _ _ Hj); intros w;
        (split; [now left | intros [H | H]; [exact H
                                            | destruct (fun_lower_no_kind defs conforms serialized_size
                                                          inst_result c s args v _ Hk H)]]).
  Qed.
End LeastCompute.

(** ** The computed instantiation is complete

    When a least instantiation [σ] exists, [leastb] finds one that
    agrees with it on the variables of the signature ([leastb_complete]):
    - a fixed variable has its fixed value in both ([fixed_type_spec],
      [fixed_size_spec]);
    - a type variable the fixpoint does not compute is the join of its
      value lower bounds in both, a size variable the largest of them,
      and a kind variable the kind join of them;
    - so the substitution the fixpoint is computed under agrees with [σ]
      off what it computes, and has the same fixpoints
      ([joint_fix_off]). [σ] gives a result variable that nothing fixes
      the type of a fixpoint, and [jointb] finds one that agrees with
      every fixpoint ([jointb_complete]). When every result variable
      and every size variable of a function result is fixed, the
      relation reads no fixpoint, but one exists, in one step
      ([joint_fix_all_fixed]);
    - the candidate agrees with [σ] on the variables of the signature,
      which are all an instantiation reads ([inst_same]), so it passes
      [check_inst].
    With soundness, a candidate admits a call exactly when [leastb]
    finds an instantiation ([admits_leastb]). The least instantiation
    is unique on the variables of the signature ([least_unique]). None
    of the three needs result types to grow with their substitution. *)

(** A size parameter's variable, and a size condition's, are variables of
    the signature. *)
Lemma size_param_var (s : signature) (n : string) :
  In (PSize n) (sg_params s) -> In (VSize n) (fixed_vars s ++ used_vars s).
Proof.
  intros H. apply in_app_iff. left. unfold fixed_vars. apply in_app_iff. right.
  apply in_flat_map. exists (PSize n). split; [exact H | now left].
Qed.

Lemma size_cond_var (s : signature) (n : string) (b : N) :
  In (CSizeAtMost n b) (sg_conds s) -> In (VSize n) (fixed_vars s ++ used_vars s).
Proof.
  intros H. apply in_app_iff. right. unfold used_vars. apply in_app_iff. right.
  apply in_flat_map. exists (CSizeAtMost n b). split; [exact H | now left].
Qed.

Lemma same_on_sym (sb1 sb2 : subst) (vs : list sig_var) : same_on sb1 sb2 vs -> same_on sb2 sb1 vs.
Proof. intros H v Hv. specialize (H v Hv). destruct v; symmetry; exact H. Qed.

Section InstSame.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  (** An instantiation reads only the variables of the signature. *)
  Theorem inst_same (sb1 sb2 : subst) (s : signature) (args : list arg) (ra : option rest_args) :
    same_on sb1 sb2 (fixed_vars s ++ used_vars s) ->
    is_instantiation defs conforms serialized_size inst_result sb1 s args ra ->
    is_instantiation defs conforms serialized_size inst_result sb2 s args ra.
  Proof.
    intros Hsame ((Has & Hpk & Hr & Hc) & Hev). rewrite Forall_forall in Has, Hc.
    assert (Happ : forall t, In t (param_tys s) -> app sb2 t = app sb1 t).
    { intros t Ht. apply apply_same. intros v Hv.
      pose proof (Hsame v (param_ty_var s t v Ht Hv)) as E. destruct v; symmetry; exact E. }
    split; [split; [| split; [| split]] |].
    - (* Every variable is assigned. *)
      apply Forall_forall. intros v Hv. specialize (Has v Hv). pose proof (Hsame v Hv) as E.
      destruct v; cbn [assigned] in Has |- *; rewrite <- E; exact Has.
    - (* Each parameter and its argument. *)
      apply (Forall2_combine_impl _ _ _ _ Hpk). intros p a Hin [Hpa | Hpa].
      + left. inversion Hpa as [t a' u Hu Hsub | n k Hk | x u Hu]; subst.
        * econstructor; [| exact Hsub].
          rewrite (Happ t (value_param_ty s t (in_combine_l _ _ _ _ Hin))). exact Hu.
        * apply PO_size. pose proof (Hsame _ (size_param_var s n (in_combine_l _ _ _ _ Hin))) as E.
          cbn in E. rewrite <- E. exact Hk.
        * apply PO_type. pose proof (Hsame _ (type_param_var s x (in_combine_l _ _ _ _ Hin))) as E.
          cbn in E. rewrite <- E. exact Hu.
      + right. pose proof (in_combine_l _ _ _ _ Hin) as Hp.
        destruct p as [t | rk | n | x]; cbn [ref_ok] in Hpa; try contradiction.
        assert (Hrk : forall t, In t (ref_kind_tys rk) -> app sb2 t = app sb1 t)
          by (intros t Ht; exact (Happ t (ref_param_ty s rk t Hp Ht))).
        destruct rk as [t | tk tv | | t | t | qs r];
          destruct a as [| | | rb | g]; cbn [ref_ok] in Hpa |- *; try contradiction;
          try (destruct rb; cbn [ref_ok] in Hpa |- *; try contradiction);
          try exact I.
        * rewrite (Hrk t (or_introl eq_refl)). exact Hpa.
        * destruct Hpa as [Hk Hv].
          rewrite (Hrk tk (or_introl eq_refl)), (Hrk tv (or_intror (or_introl eq_refl))).
          split; assumption.
        * rewrite (Hrk t (or_introl eq_refl)). exact Hpa.
        * destruct Hpa as (u & Hu & Hud). exists u. rewrite (Hrk t (or_introl eq_refl)).
          split; assumption.
        * destruct Hpa as (qs' & r' & fixed & ra' & sb' & rt & Eq & Er & Hrest).
          assert (Eqs : apply_tys serialized_size sb2 qs = apply_tys serialized_size sb1 qs).
          { apply apply_tys_same. apply Forall_forall. intros q Hq v Hv.
            assert (HqP : In q (param_tys s))
              by (apply (ref_param_ty s (RFunction qs r) q Hp); apply in_app_iff; now left).
            pose proof (Hsame v (param_ty_var s q v HqP Hv)) as E. destruct v; symmetry; exact E. }
          exists qs', r', fixed, ra', sb', rt.
          assert (Hr' : In r (ref_kind_tys (RFunction qs r)))
            by (apply in_app_iff; right; now left).
          rewrite Eqs, (Hrk r Hr').
          split; [exact Eq | split; [exact Er | exact Hrest]].
    - (* The rest arguments, or the spread. *)
      destruct (sg_rest s) as [t |] eqn:Er; [| exact Hr].
      pose proof (rest_param_ty s t Er) as HtP.
      destruct ra as [[ts | l] |]; cbn [rest_ok] in Hr |- *; try contradiction;
        rewrite (Happ t HtP); exact Hr.
    - (* The conditions. *)
      apply Forall_forall. intros c Hcin. specialize (Hc c Hcin).
      destruct c as [x | n b]; cbn [cond_ok] in Hc |- *;
        [pose proof (Hsame _ (storable_cond_var s x Hcin)) as E
        | pose proof (Hsame _ (size_cond_var s n b Hcin)) as E];
        cbn in E; rewrite <- E; exact Hc.
    - (* The variables of event references only. *)
      unfold events_ok in Hev |- *. apply (Forall2_combine_impl _ _ _ _ Hev). intros p a Hin H.
      destruct p as [| [] | |]; try exact I; destruct a as [| | | [] |]; try exact I.
      rewrite Forall_forall in H |- *. intros [v c] Hvc Hev'. specialize (H _ Hvc Hev').
      cbn [fst snd] in H, Hev' |- *.
      assert (Hv : In v (fixed_vars s ++ used_vars s)).
      { apply (param_ty_var s t v); [| exact (positions_vars t _ v c Hvc)].
        exact (ref_param_ty s (REvent t) t (in_combine_l _ _ _ _ Hin) (or_introl eq_refl)). }
      pose proof (Hsame v Hv) as E.
      destruct v, c; cbn [sigma_has] in H |- *; try contradiction; cbn in E; rewrite <- E; exact H.
  Qed.

  (** When every result variable and every size variable of a function
      result is fixed, and [σ] gives them their values, the fixpoint is
      reached at once: the start, which one step gives back. *)
  Lemma joint_fix_all_fixed (sb : subst) (s : signature) (args : list arg) (ra : option rest_args) :
    (forall x, In x (result_vars s) -> type_fixed s x /\ exists u, sb_types sb x = Some u) ->
    (forall n, In n (size_result_vars s) -> size_fixed s n /\ exists k, sb_sizes sb n = Some k) ->
    exists h hz, joint_fix defs conforms serialized_size inst_result sb s args ra h hz.
  Proof.
    intros Ht Hz.
    set (g0 := fun y => match sb_types sb y with Some u => u | None => TNever end).
    set (z0 := fun n => match sb_sizes sb n with Some k => k | None => 0%N end).
    exists g0, z0, g0, z0, O. split; [split | split; [unfold fixpoint_step_limit; lia |]].
    - intros x Hx. left. destruct (Ht x Hx) as (Hf & u & U). split; [exact Hf |].
      subst g0. cbv beta. now rewrite U.
    - intros n Hn. left. destruct (Hz n Hn) as (Hf & k & K). split; [exact Hf |].
      subst z0. cbv beta. now rewrite K.
    - cbn [joint_chain]. split; [split | split; reflexivity].
      + intros x Hx. left. split; [exact (proj1 (Ht x Hx)) | reflexivity].
      + intros n Hn. left. split; [exact (proj1 (Hz n Hn)) | reflexivity].
  Qed.
End InstSame.

Section LeastComplete.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.
  Variable inst_resultb : signature -> subst -> option ty.

  (** The hypotheses of [fun_comps_spec]: [conforms] is a parameter,
      which the host provides ([Host.Abi]); [inst_resultb] computes
      [inst_result], and an instance's result depends only on the
      definition's variables, properties of result type inference
      (2.6.4), which typing provides. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.
  Hypothesis inst_result_spec : forall g sb rt,
    inst_result g sb rt <-> inst_resultb g sb = Some rt.
  Hypothesis inst_result_local : forall g sb1 sb2,
    same_on sb1 sb2 (fixed_vars g ++ used_vars g) -> inst_resultb g sb1 = inst_resultb g sb2.

  Theorem leastb_complete (s : signature) (args : list arg) (ra : option rest_args) (sb : subst) :
    simple_params s = true -> no_kind_in_refs s = true ->
    (forall g, In (AFunction g) args -> simple_params g = true /\ no_elem_values g = true) ->
    least defs conforms serialized_size inst_result sb s args ra ->
    exists c, leastb defs conforms serialized_size inst_resultb s args ra = Some c
              /\ same_on c sb (fixed_vars s ++ used_vars s).
  Proof.
    intros Hs Hk Hfs Hl. pose proof Hl as (Hinst & Htypes & Hsizes & Hkinds).
    pose proof Hinst as ((Has & _) & _). rewrite Forall_forall in Has.
    assert (Hfs1 : forall g, In (AFunction g) args -> simple_params g = true)
      by (intros g Hg; exact (proj1 (Hfs g Hg))).
    (* A size the fixpoint does not compute and nothing fixes: [σ] gives
       it the largest of its value lower bounds. *)
    assert (Hsz : forall n, In (VSize n) (fixed_vars s ++ used_vars s) -> ~ size_fixed s n ->
                            ~ In n (size_result_vars s) ->
                            sb_sizes sb n = Some (max_bound (sizes_at n (value_comps s args ra)))).
    { intros n Hn Hnf Hnr.
      destruct (Hsizes n Hn Hnf) as (k & K & [[Hr _] | [_ Hm]]); [contradiction |].
      rewrite K. f_equal. apply (max_of_unique _ k _ Hm). split.
      - intros j Hj. apply max_bound_ge, sizes_at_spec, value_comps_spec, Hj.
      - destruct (max_bound_cases (sizes_at n (value_comps s args ra))) as [-> | Hin];
          [now left | right].
        apply sizes_at_spec, value_comps_spec in Hin. exact Hin. }
    (* A size of the fixpoint that nothing fixes: [σ] gives it a
       fixpoint's. *)
    assert (Hzres : forall n, In n (size_result_vars s) -> ~ size_fixed s n ->
                              exists k, sb_sizes sb n = Some k
                                        /\ joint_size defs conforms serialized_size inst_result
                                             sb s args ra n k).
    { intros n Hn Hnf.
      destruct (Hsizes n (size_result_var_var s n Hn) Hnf) as (k & K & [[_ Hj] | [Hr _]]);
        [now exists k | contradiction]. }
    (* The substitution the fixpoint is computed under agrees with [σ]
       off what it computes. *)
    assert (Hoff : agree_off s sb (base_cand defs conforms s args ra)).
    { split; [| split].
      - intros x Hx Hnr. cbn [base_cand sb_types]. destruct (type_fixedb s x) eqn:Ef.
        + apply type_fixedb_spec in Ef. symmetry.
          exact (fixed_type_spec defs conforms serialized_size inst_result conforms_sub_trait
                   sb s args ra x Hs Hinst Ef).
        + assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
          destruct (Htypes x Hx Hnf) as (t & Ht & [[Hr _] | [_ Hj]]);
            [exfalso; exact (Hnr (conj Hr Hnf)) |].
          rewrite Ht. symmetry.
          refine (proj2 (join_list_spec defs conforms conforms_sub_trait _ _ t _) Hj).
          intros u. rewrite types_at_spec. apply value_comps_spec.
      - intros n Hn Hnr. cbn [base_cand sb_sizes]. destruct (size_fixedb s n) eqn:Ef.
        + apply size_fixedb_spec in Ef. symmetry.
          exact (fixed_size_spec defs conforms serialized_size inst_result conforms_sub_trait
                   sb s args ra n Hs Hinst Ef).
        + assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
          exact (Hsz n Hn Hnf (fun H => Hnr (conj H Hnf))).
      - intros v Hv. cbn [base_cand sb_kinds].
        assert (Hnr : ~ In (VKind v) (ref_vars s)).
        { unfold no_kind_in_refs in Hk. rewrite forallb_forall in Hk. intros H.
          specialize (Hk _ (proj2 (in_app_iff _ _ _) (or_introl H))). discriminate. }
        destruct (Hkinds v Hv Hnr) as (k & K & Hj). rewrite K. symmetry.
        refine (proj2 (kind_join_spec defs conforms conforms_sub_trait
                         (fun k => value_lower s args ra (VKind v) (CKind k))
                         (fun u => value_lower s args ra (VKind v) (CElem u)) _ _ k _ _) _).
        + intros w. rewrite kinds_at_spec. apply value_comps_spec.
        + intros w. rewrite elems_at_spec. apply value_comps_spec.
        + refine (kind_join_of_iff defs conforms _ _ _ _ k _ _ Hj); intros w;
            (split; [intros [H | H]; [exact H
                                     | destruct (fun_lower_no_kind defs conforms serialized_size
                                                   inst_result sb s args v _ Hk H)]
                    | now left]). }
    (* A fixpoint under it exists: one of [σ]'s, or, when every result
       variable and every size variable of a function result is fixed,
       the one reached at once. *)
    assert (Hj0 : exists h hz, joint_fix defs conforms serialized_size inst_result
                                 (base_cand defs conforms s args ra) s args ra h hz).
    { destruct (existsb (fun x => negb (type_fixedb s x)) (result_vars s)) eqn:Et;
        [| destruct (existsb (fun n => negb (size_fixedb s n)) (size_result_vars s)) eqn:Ez].
      - apply existsb_exists in Et as (x & Hx & Ef). apply negb_true_iff in Ef.
        assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
        destruct (Htypes x (result_var_var s x Hx) Hnf)
          as (t & _ & [[_ (h & hz & Hfix & _)] | [Hnr _]]); [| contradiction].
        exists h, hz. exact (joint_fix_off defs conforms serialized_size inst_result _ _ s args ra h hz
                              Hoff Hfix).
      - apply existsb_exists in Ez as (n & Hn & Ef). apply negb_true_iff in Ef.
        assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
        destruct (Hzres n Hn Hnf) as (k & _ & h & hz & Hfix & _).
        exists h, hz. exact (joint_fix_off defs conforms serialized_size inst_result _ _ s args ra h hz
                              Hoff Hfix).
      - (* Every one is fixed. *)
        apply joint_fix_all_fixed.
        + intros x Hx.
          assert (Hf : type_fixed s x).
          { apply type_fixedb_spec. destruct (type_fixedb s x) eqn:Ef; [reflexivity |].
            assert (existsb (fun x => negb (type_fixedb s x)) (result_vars s) = true)
              by (apply existsb_exists; exists x; split; [exact Hx | now rewrite Ef]).
            congruence. }
          split; [exact Hf |].
          pose proof (result_var_var s x Hx) as Hv. pose proof (Has _ Hv) as Ax. cbn [assigned] in Ax.
          rewrite <- (proj1 Hoff x Hv (fun '(conj _ H) => H Hf)).
          destruct (sb_types sb x) as [u |]; [now exists u | now destruct Ax].
        + intros n Hn.
          assert (Hf : size_fixed s n).
          { apply size_fixedb_spec. destruct (size_fixedb s n) eqn:Ef; [reflexivity |].
            assert (existsb (fun n => negb (size_fixedb s n)) (size_result_vars s) = true)
              by (apply existsb_exists; exists n; split; [exact Hn | now rewrite Ef]).
            congruence. }
          split; [exact Hf |].
          pose proof (size_result_var_var s n Hn) as Hv. pose proof (Has _ Hv) as An.
          cbn [assigned] in An.
          rewrite <- (proj1 (proj2 Hoff) n Hv (fun '(conj _ H) => H Hf)).
          destruct (sb_sizes sb n) as [k |]; [now exists k | now destruct An]. }
    destruct Hj0 as (h0 & hz0 & Hfix0).
    destruct (jointb_complete defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
                inst_result_spec inst_result_local _ s args ra Hfs1 h0 hz0 Hfix0)
      as (h & hz & Ej & _).
    (* The computed fixpoint agrees with each of [σ]'s. *)
    assert (Hagree : forall h1 hz1, joint_fix defs conforms serialized_size inst_result sb s args ra h1 hz1 ->
                                    agree_res s h hz h1 hz1).
    { intros h1 hz1 Hf1.
      destruct (jointb_complete defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
                  inst_result_spec inst_result_local _ s args ra Hfs1 h1 hz1
                  (joint_fix_off defs conforms serialized_size inst_result _ _ s args ra h1 hz1 Hoff Hf1))
        as (h' & hz' & Ej' & Hag).
      rewrite Ej in Ej'. injection Ej' as <- <-. exact Hag. }
    (* The candidate agrees with [σ] on the variables of [s]. *)
    assert (Hsame : same_on (with_joint (base_cand defs conforms s args ra) s h hz) sb
                      (fixed_vars s ++ used_vars s)).
    { intros v Hv. destruct v as [x | n | w]; cbn [with_joint sb_types sb_sizes sb_kinds].
      - destruct (type_fixedb s x) eqn:Ef.
        { symmetry. apply (proj1 Hoff x Hv). intros [_ H]. apply H, type_fixedb_spec, Ef. }
        assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
        destruct (existsb (String.eqb x) (result_vars s)) eqn:Er.
        + apply existsb_eqb_In in Er.
          destruct (Htypes x Hv Hnf) as (t & Ht & [[_ (h1 & hz1 & Hf1 & E1)] | [Hnr _]]);
            [| contradiction].
          rewrite Ht, <- E1. f_equal. exact (proj1 (Hagree h1 hz1 Hf1) x Er).
        + symmetry. apply (proj1 Hoff x Hv). intros [Hr _]. apply existsb_eqb_In in Hr. congruence.
      - destruct (size_fixedb s n) eqn:Ef.
        { symmetry. apply (proj1 (proj2 Hoff) n Hv). intros [_ H]. apply H, size_fixedb_spec, Ef. }
        assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
        destruct (existsb (String.eqb n) (size_result_vars s)) eqn:Er.
        + apply existsb_eqb_In in Er.
          destruct (Hzres n Er Hnf) as (k & K & h1 & hz1 & Hf1 & E1).
          rewrite K, <- E1. f_equal. exact (proj2 (Hagree h1 hz1 Hf1) n Er).
        + symmetry. apply (proj1 (proj2 Hoff) n Hv). intros [Hr _].
          apply existsb_eqb_In in Hr. congruence.
      - symmetry. exact (proj2 (proj2 Hoff) w Hv). }
    exists (with_joint (base_cand defs conforms s args ra) s h hz). split; [| exact Hsame].
    unfold leastb. cbv zeta. rewrite Ej.
    rewrite (proj2 (check_inst_spec defs conforms serialized_size inst_result inst_resultb
                      conforms_sub_trait inst_result_spec inst_result_local _ s args ra Hfs1)
               (inst_same defs conforms serialized_size inst_result sb _ s args ra
                  (same_on_sym _ _ _ Hsame) Hinst)).
    reflexivity.
  Qed.

  (** There is one least instantiation: two agree on the variables of
      the signature, which are all it constrains. A fixed variable has
      its fixed value in both; another variable the fixpoint does not
      compute is the one join, or the one largest, of its value lower
      bounds ([join_of_unique], [max_of_unique]). So the two agree off
      what the fixpoint
      computes, have the same fixpoints ([joint_fix_off]), and every
      fixpoint agrees with the one [jointb] computes ([jointb_complete]):
      a definition's result is a function of its variables
      ([inst_result_spec], [inst_result_local]). *)
  Theorem least_unique (s : signature) (args : list arg) (ra : option rest_args) (sb1 sb2 : subst) :
    simple_params s = true -> no_kind_in_refs s = true ->
    (forall g, In (AFunction g) args -> simple_params g = true) ->
    least defs conforms serialized_size inst_result sb1 s args ra ->
    least defs conforms serialized_size inst_result sb2 s args ra ->
    same_on sb1 sb2 (fixed_vars s ++ used_vars s).
  Proof.
    intros Hs Hk Hfs (Hi1 & Ht1 & Hz1 & Hk1) (Hi2 & Ht2 & Hz2 & Hk2).
    (* Sizes the fixpoint does not compute: the fixed value, or the
       largest value lower bound. *)
    assert (Hsz : forall n, In (VSize n) (fixed_vars s ++ used_vars s) ->
                            ~ (In n (size_result_vars s) /\ ~ size_fixed s n) ->
                            sb_sizes sb1 n = sb_sizes sb2 n).
    { intros n Hn Hnr. destruct (size_fixedb s n) eqn:Ef.
      - apply size_fixedb_spec in Ef.
        rewrite <- (fixed_size_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb1 s args ra n Hs Hi1 Ef),
                <- (fixed_size_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb2 s args ra n Hs Hi2 Ef).
        reflexivity.
      - assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
        destruct (Hz1 n Hn Hnf) as (k1 & K1 & [[Hr _] | [_ M1]]); [exfalso; exact (Hnr (conj Hr Hnf)) |].
        destruct (Hz2 n Hn Hnf) as (k2 & K2 & [[Hr _] | [_ M2]]); [exfalso; exact (Hnr (conj Hr Hnf)) |].
        rewrite K1, K2. f_equal. exact (max_of_unique _ _ _ M1 M2). }
    (* Types the fixpoint does not compute: the fixed value, or the
       join. *)
    assert (Hty : forall x, In (VType x) (fixed_vars s ++ used_vars s) ->
                            ~ (In x (result_vars s) /\ ~ type_fixed s x) ->
                            sb_types sb1 x = sb_types sb2 x).
    { intros x Hx Hnr. destruct (type_fixedb s x) eqn:Ef.
      - apply type_fixedb_spec in Ef.
        rewrite <- (fixed_type_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb1 s args ra x Hs Hi1 Ef),
                <- (fixed_type_spec defs conforms serialized_size inst_result conforms_sub_trait
                      sb2 s args ra x Hs Hi2 Ef).
        reflexivity.
      - assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
        destruct (Ht1 x Hx Hnf) as (t1 & T1 & [[Hr _] | [_ J1]]); [exfalso; exact (Hnr (conj Hr Hnf)) |].
        destruct (Ht2 x Hx Hnf) as (t2 & T2 & [[Hr _] | [_ J2]]); [exfalso; exact (Hnr (conj Hr Hnf)) |].
        rewrite T1, T2. f_equal. exact (join_of_unique defs conforms conforms_sub_trait _ _ _ J1 J2). }
    (* Kinds: the kind join of the value lower bounds; a function
       argument gives none. *)
    assert (Hkd : forall v, In (VKind v) (fixed_vars s ++ used_vars s) ->
                            sb_kinds sb1 v = sb_kinds sb2 v).
    { intros v Hv.
      assert (Hnr : ~ In (VKind v) (ref_vars s)).
      { unfold no_kind_in_refs in Hk. rewrite forallb_forall in Hk. intros H.
        specialize (Hk _ (proj2 (in_app_iff _ _ _) (or_introl H))). discriminate. }
      destruct (Hk1 v Hv Hnr) as (k1 & K1 & J1). destruct (Hk2 v Hv Hnr) as (k2 & K2 & J2).
      rewrite K1, K2. f_equal.
      apply (kind_join_of_unique defs conforms conforms_sub_trait
               (fun k => value_lower s args ra (VKind v) (CKind k))
               (fun u => value_lower s args ra (VKind v) (CElem u)));
        [refine (kind_join_of_iff defs conforms _ _ _ _ k1 _ _ J1)
        | refine (kind_join_of_iff defs conforms _ _ _ _ k2 _ _ J2)];
        intros w; split; try (now left); intros [H | H]; try exact H;
        [ destruct (fun_lower_no_kind defs conforms serialized_size inst_result sb1 s args v _ Hk H)
        | destruct (fun_lower_no_kind defs conforms serialized_size inst_result sb1 s args v _ Hk H)
        | destruct (fun_lower_no_kind defs conforms serialized_size inst_result sb2 s args v _ Hk H)
        | destruct (fun_lower_no_kind defs conforms serialized_size inst_result sb2 s args v _ Hk H) ]. }
    assert (Hoff : agree_off s sb1 sb2)
      by (split; [exact Hty | split; [exact Hsz | exact Hkd]]).
    (* Two fixpoints, one under each, agree on what they compute. *)
    assert (Hag : forall h1 hz1 h2 hz2,
               joint_fix defs conforms serialized_size inst_result sb1 s args ra h1 hz1 ->
               joint_fix defs conforms serialized_size inst_result sb2 s args ra h2 hz2 ->
               agree_res s h1 hz1 h2 hz2).
    { intros h1 hz1 h2 hz2 F1 F2.
      pose proof (joint_fix_off defs conforms serialized_size inst_result sb1 sb2 s args ra h1 hz1 Hoff F1)
        as F1'.
      destruct (jointb_complete defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
                  inst_result_spec inst_result_local sb2 s args ra Hfs h1 hz1 F1') as (h & hz & Ej & Ag1).
      destruct (jointb_complete defs conforms serialized_size inst_result inst_resultb conforms_sub_trait
                  inst_result_spec inst_result_local sb2 s args ra Hfs h2 hz2 F2) as (h' & hz' & Ej' & Ag2).
      rewrite Ej in Ej'. injection Ej' as <- <-.
      split; [intros x Hr | intros n Hr];
        [rewrite <- (proj1 Ag1 x Hr); exact (proj1 Ag2 x Hr)
        | rewrite <- (proj2 Ag1 n Hr); exact (proj2 Ag2 n Hr)]. }
    intros v Hv. destruct v as [x | n | w]; [| | exact (Hkd w Hv)].
    - destruct (type_fixedb s x) eqn:Ef.
      { apply (Hty x Hv). intros [_ H]. apply H, type_fixedb_spec, Ef. }
      assert (Hnf : ~ type_fixed s x) by (intros H; apply type_fixedb_spec in H; congruence).
      destruct (in_dec String.string_dec x (result_vars s)) as [Hr | Hr];
        [| apply (Hty x Hv); intros [H _]; contradiction].
      (* A result variable: the fixpoint's type, the same in both. *)
      destruct (Ht1 x Hv Hnf) as (t1 & T1 & [[_ (h1 & hz1 & F1 & E1)] | [Hn _]]); [| contradiction].
      destruct (Ht2 x Hv Hnf) as (t2 & T2 & [[_ (h2 & hz2 & F2 & E2)] | [Hn _]]); [| contradiction].
      rewrite T1, T2, <- E1, <- E2. f_equal. exact (proj1 (Hag h1 hz1 h2 hz2 F1 F2) x Hr).
    - destruct (size_fixedb s n) eqn:Ef.
      { apply (Hsz n Hv). intros [_ H]. apply H, size_fixedb_spec, Ef. }
      assert (Hnf : ~ size_fixed s n) by (intros H; apply size_fixedb_spec in H; congruence).
      destruct (in_dec String.string_dec n (size_result_vars s)) as [Hr | Hr];
        [| apply (Hsz n Hv); intros [H _]; contradiction].
      (* A size of a function result: the fixpoint's, the same in both. *)
      destruct (Hz1 n Hv Hnf) as (k1 & K1 & [[_ (h1 & hz1 & F1 & E1)] | [Hn _]]); [| contradiction].
      destruct (Hz2 n Hv Hnf) as (k2 & K2 & [[_ (h2 & hz2 & F2 & E2)] | [Hn _]]); [| contradiction].
      rewrite K1, K2, <- E1, <- E2. f_equal. exact (proj2 (Hag h1 hz1 h2 hz2 F1 F2) n Hr).
  Qed.

  (** A candidate admits a call exactly when [leastb] finds an
      instantiation. *)
  Corollary admits_leastb (s : signature) (args : list arg) (ra : option rest_args) :
    simple_params s = true -> no_kind_in_refs s = true ->
    (forall g, In (AFunction g) args -> simple_params g = true /\ no_elem_values g = true) ->
    admits defs conforms serialized_size inst_result s args ra
    <-> leastb defs conforms serialized_size inst_resultb s args ra <> None.
  Proof.
    intros Hs Hk Hfs. split.
    - intros (sb & Hl). destruct (leastb_complete s args ra sb Hs Hk Hfs Hl) as (c & E & _).
      rewrite E. discriminate.
    - destruct (leastb defs conforms serialized_size inst_resultb s args ra) as [c |] eqn:E;
        [intros _ | intros H; now destruct H].
      exists c. exact (leastb_sound defs conforms serialized_size inst_result inst_resultb
                         conforms_sub_trait inst_result_spec inst_result_local
                         s args ra c Hs Hk (fun g Hg => proj1 (Hfs g Hg)) E).
  Qed.
End LeastComplete.

Section LeastComputeExamples.
Local Open Scope string_scope.

(** What a candidate gives the variables [U], [N] and [S]. *)
#[local] Definition at_vars (c : option subst) :=
  option_map (fun sb => (sb_types sb "U", sb_sizes sb "N", sb_kinds sb "S")) c.

(** [(map to-int (list u1 u2 u3))]: [S := (list _ uint)], [N := 3], and
    [U := int], the result of [to-int] named at [uint]. *)
Example leastb_map_to_int :
  at_vars (leastb no_defs none_conform no_size prim_resultb map_sig
             [AFunction (fixed_sig [SgUInt] SgInt); AValue (TList (SLit 3) TUInt)] None)
  = Some (Some TInt, Some 3%N, Some (KList TUInt)).
Proof. vm_compute. reflexivity. Qed.

(** [(apply-buf f 0x0102)] with
    [(define-private (apply-buf (f (function ((buff N)) bool)) (x (buff N))) (f x))]
    and [f] taking a [(buff 8)]: [N := 2], the argument's size. *)
Example leastb_apply_buf :
  let s := {| sg_params := [PReference (RFunction [SgBuff (SzVar "N")] SgBool);
                            PValue (SgBuff (SzVar "N"))];
              sg_rest := None; sg_result := RStated SgBool; sg_conds := [] |} in
  option_map (fun sb => sb_sizes sb "N")
    (leastb no_defs none_conform no_size prim_resultb s
       [AFunction (fixed_sig [SgBuff (SzLit 8)] SgBool); AValue (TBuff (SLit 2))] None)
  = Some (Some 2%N).
Proof. vm_compute. reflexivity. Qed.

(** [(twice int inc)] with
    [(define-private (twice (T type) (f (function (T) T))) ...)] and
    [inc] from [int] to [int]: the only result variable is fixed by the
    type argument, so the fixpoint is reached at once, and [T := int]. *)
Example leastb_all_fixed :
  let s := {| sg_params := [PType "T"; PReference (RFunction [SgVar "T"] (SgVar "T"))];
              sg_rest := None; sg_result := RStated (SgVar "T"); sg_conds := [] |} in
  option_map (fun sb => sb_types sb "T")
    (leastb no_defs none_conform no_size prim_resultb s
       [AType TInt; AFunction (fixed_sig [SgInt] SgInt)] None)
  = Some (Some TInt).
Proof. vm_compute. reflexivity. Qed.

End LeastComputeExamples.
