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

(** The largest of a list is the largest of its members, [max_of]. *)
Lemma max_bound_cases (l : list N) : max_bound l = 0%N \/ In (max_bound l) l.
Proof.
  induction l as [| a l IH]; [now left |].
  change (max_bound (a :: l)) with (N.max a (max_bound l)).
  destruct (N.max_spec a (max_bound l)) as [[_ ->] | [_ ->]].
  - destruct IH as [-> | IH]; [now left | right; now right].
  - right. now left.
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

#[local] Definition no_defs : trait_defs := fun _ => None.
#[local] Definition none_conform : contract_id -> trait_id -> bool := fun _ _ => false.
#[local] Definition no_size : ty -> N := fun _ => 0%N.

(** A primitive's result: its result type under the substitution. *)
#[local] Definition prim_resultb (g : signature) (sb : subst) : option ty :=
  apply_ty no_size sb None (sg_result g).

#[local] Definition map_sig : signature :=
  {| sg_params := [PReference (RFunction [SgElem "S"] (SgVar "U"));
                   PValue (SgSeq "S" (SzVar "N"))];
     sg_rest := None; sg_result := SgList (SzVar "N") (SgVar "U"); sg_conds := [] |}.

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
     sg_rest := None; sg_result := SgVar "A"; sg_conds := [] |}.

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
