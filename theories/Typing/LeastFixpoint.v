(** * The joint fixpoint is least

    The variables of function results are computed as a capped joint
    fixpoint ([joint_least], [Typing.Instantiation]). This file proves
    that the fixpoint is the least instantiation of 2.6.2, in the order
    "least" is read in there, [≤w] ([subwb], [Typing.Subtyping]): every
    instantiation of the call gives each result variable a type
    [≤w]-above the fixpoint's.

    The proof follows the iteration. The start is below every
    instantiation, since every lower bound from a value argument is. A
    step stays below, since a function argument's definition named at
    smaller types has a smaller least instantiation, and so a smaller
    result. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide.

(** ** What an argument has at a variable's position

    If an argument is [≤w]-below a parameter type under [σ], what it has
    at a position of a variable is below what [σ] gives the variable
    ([positions_below]):
    - a type at a type variable's position is [≤w]-below the variable's
      type;
    - a size at a size variable's position is at most the variable's
      size;
    - a kind at a kind variable's position is below the variable's kind,
      kinds ordered as their sequences are at one bound ([kind_lew]).
    This is [lower_bounds_below] of [Typing.InstantiationDecide] for all
    three kinds of variables, under [≤w] instead of [<:], which it
    includes ([subtypeb_subwb]). *)

(** Kinds in the order of their sequences at one bound: [buff],
    [string-ascii] and [string-utf8] each only below itself, and
    [(list _ T)] below [(list _ U)] when [T ≤w U]. *)
Definition kind_lew (k k' : seq_kind) : bool :=
  subwb (seq_ty k (SLit 0)) (seq_ty k' (SLit 0)).

(** What [σ] gives the variable [v] is above [c]. *)
Definition comp_below (sb : subst) (v : sig_var) (c : comp) : Prop :=
  match v, c with
  | VType x, CTy w => exists u, sb_types sb x = Some u /\ subwb w u = true
  | VSize n, CSize j => exists m, sb_sizes sb n = Some m /\ (j <= m)%N
  | VKind s, CKind k => exists k', sb_kinds sb s = Some k' /\ kind_lew k k' = true
  | VKind s, CElem w => exists k', sb_kinds sb s = Some k' /\ subwb w (elem_ty k') = true
  | _, _ => False
  end.

Section Positions.
  Variable serialized_size : ty -> N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Local Ltac never_first d En :=
    destruct (is_never d) eqn:En;
    [destruct d; try discriminate En; intros ? ? Hin; cbn in Hin; contradiction |].

  Theorem positions_below (sb : subst) (t : sig_ty) :
    forall u a, app sb t = Some u -> subwb a u = true ->
    forall v c, In (v, c) (positions t a) -> comp_below sb v c.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => forall u a, app sb t = Some u -> subwb a u = true ->
                       forall v c, In (v, c) (positions t a) -> comp_below sb v c)
             (fun _ => True)); try (intros; exact I).
    (* No variable position. *)
    1-5: intros u a _ _ v c Hin; cbn in Hin; contradiction.
    (* Buffers and strings: the bound of the argument is below the
       parameter's. *)
    1-3: intros sz _ u d Hu Hsub;
         first [rewrite app_buff in Hu | rewrite app_ascii in Hu | rewrite app_utf8 in Hu];
         destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
         cbn in Hu; [| discriminate]; injection Hu as <-;
         never_first d En;
         first [ destruct (w_below_buff a d En Hsub) as (j0 & -> & Hle)
               | destruct (w_below_ascii a d En Hsub) as (j0 & -> & Hle)
               | destruct (w_below_utf8 a d En Hsub) as (j0 & -> & Hle) ];
         intros v c Hin; destruct sz; cbn in Hin; try contradiction;
         destruct Hin as [Hin | []]; injection Hin as <- <-; cbn in Ea;
         exists a; split; [exact Ea | exact Hle].
    (* Lists: the bound, then the element type. *)
    - intros sz t _ IH u d Hu Hsub. rewrite app_list in Hu.
      destruct (eval_size serialized_size sb None sz) as [a |] eqn:Ea;
        destruct (app sb t) as [w |] eqn:Ew; cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct (w_below_list a w d En Hsub) as (j0 & e & -> & Hle & He).
      intros v c Hin. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + destruct sz; cbn in Hin; try contradiction.
        destruct Hin as [Hin | []]. injection Hin as <- <-. cbn in Ea.
        exists a. split; [exact Ea | exact Hle].
      + exact (IH w e eq_refl He v c Hin).
    - intros t IH u d Hu Hsub. rewrite app_optional in Hu.
      destruct (app sb t) as [w |] eqn:Ew; cbn in Hu; [| discriminate]. injection Hu as <-.
      never_first d En. destruct (w_below_optional w d En Hsub) as (e & -> & He).
      intros v c Hin. exact (IH w e eq_refl He v c Hin).
    - intros t1 t2 IH1 IH2 u d Hu Hsub. rewrite app_response in Hu.
      destruct (app sb t1) as [w1 |] eqn:Ew1, (app sb t2) as [w2 |] eqn:Ew2;
        cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct (w_below_response w1 w2 d En Hsub) as (e1 & e2 & -> & He1 & He2).
      intros v c Hin. cbn [positions] in Hin. apply in_app_iff in Hin as [Hin | Hin].
      + exact (IH1 w1 e1 eq_refl He1 v c Hin).
      + exact (IH2 w2 e2 eq_refl He2 v c Hin).
    (* Tuples: field by field. *)
    - intros fs IH u d Hu Hsub. rewrite app_tuple in Hu.
      destruct (apply_fields serialized_size sb None fs) as [us |] eqn:Eus;
        cbn in Hu; [| discriminate].
      injection Hu as <-. never_first d En.
      destruct (w_below_tuple us d En Hsub) as (gs & -> & Hf).
      intros v c Hin. rewrite positions_tuple in Hin. clear Hsub En.
      revert us gs Eus Hf Hin. induction IH as [| [x t] fs' Ht _ IHrec]; intros us gs Eus Hf Hin.
      + cbn in Hin. contradiction.
      + cbn [apply_fields] in Eus.
        destruct (app sb t) as [w |] eqn:Ew; [| cbn in Eus; discriminate].
        destruct (apply_fields serialized_size sb None fs') as [ws |] eqn:Ews;
          cbn in Eus; [| discriminate].
        injection Eus as <-.
        destruct gs as [| [y g] gs']; [cbn in Hf; discriminate |].
        rewrite fields_forall2b_cons in Hf.
        apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [_ Hg].
        cbn [positions_fields] in Hin. apply in_app_iff in Hin as [Hin | Hin].
        * exact (Ht w g Ew Hg v c Hin).
        * exact (IHrec ws gs' eq_refl Hrest Hin).
    (* A type variable: the argument itself, below the variable's type. *)
    - intros x u d Hu Hsub v c Hin. cbn in Hin. destruct Hin as [Hin | []].
      injection Hin as <- <-. cbn in Hu. exists u. split; [exact Hu | exact Hsub].
    (* A sequence of a kind variable: the kind, then the bound. *)
    - intros s sz _ u d Hu Hsub. rewrite app_seq in Hu.
      destruct (sb_kinds sb s) as [k |] eqn:Ek,
        (eval_size serialized_size sb None sz) as [a |] eqn:Ea; cbn in Hu; try discriminate.
      injection Hu as <-. never_first d En.
      destruct k as [| | | el]; cbn [seq_ty] in Hsub;
        first [ destruct (w_below_buff a d En Hsub) as (j0 & -> & Hle)
              | destruct (w_below_ascii a d En Hsub) as (j0 & -> & Hle)
              | destruct (w_below_utf8 a d En Hsub) as (j0 & -> & Hle)
              | destruct (w_below_list a el d En Hsub) as (j0 & e & -> & Hle & He) ];
        intros v c Hin; cbn [positions as_seq] in Hin;
        (destruct Hin as [Hin | Hin];
         [ injection Hin as <- <-; eexists; split; [exact Ek |];
           unfold kind_lew; cbn [seq_ty];
           first [ apply subwb_refl
                 | cbn [subwb]; apply orb_true_iff; right; now rewrite He ]
         | ]);
        destruct sz; cbn in Hin; try contradiction;
        destruct Hin as [Hin | []]; injection Hin as <- <-; cbn in Ea;
        exists a; exact (conj Ea Hle).
    (* An element type: the argument is below the kind's element type. *)
    - intros s u d Hu Hsub v c Hin. destruct Hin as [Hin | []]. injection Hin as <- <-.
      cbn in Hu |- *. destruct (sb_kinds sb s) as [k |]; [| discriminate].
      injection Hu as <-. exists k. split; [reflexivity | exact Hsub].
    (* A trait: no variable position. *)
    - intros x u d _ _ v c Hin. cbn in Hin. contradiction.
  Qed.
End Positions.

(** ** Substitution is monotone

    A parameter type under a smaller substitution is [≤w]-below the same
    type under a larger one ([apply_below]): if [σ1] gives each variable
    of [t] a type [≤w]-below, a size at most, and a kind below what [σ2]
    gives it ([subst_below]), then [t[σ1] ≤w t[σ2]]. Types have no
    contravariant position, so every position grows with its variable.
    The sizes of [t] must be numerals or variables ([simple_ty]): a size
    the value layer computes, [serialized-size], need not grow with its
    type. *)

(** [σ1] is below [σ2] on the variable [v]: a type [≤w]-below, a size at
    most, or a kind below, both assigned. *)
Definition var_below (sb1 sb2 : subst) (v : sig_var) : Prop :=
  match v with
  | VType x => exists u1 u2, sb_types sb1 x = Some u1 /\ sb_types sb2 x = Some u2
                             /\ subwb u1 u2 = true
  | VSize n => exists k1 k2, sb_sizes sb1 n = Some k1 /\ sb_sizes sb2 n = Some k2
                             /\ (k1 <= k2)%N
  | VKind s => exists k1 k2, sb_kinds sb1 s = Some k1 /\ sb_kinds sb2 s = Some k2
                             /\ kind_lew k1 k2 = true
  end.

(** [σ1] is below [σ2] on each of the variables [vs]. *)
Definition vars_below (sb1 sb2 : subst) (vs : list sig_var) : Prop :=
  forall v, In v vs -> var_below sb1 sb2 v.

(** [σ1] is below [σ2] on the variables of [t]. *)
Definition subst_below (sb1 sb2 : subst) (t : sig_ty) : Prop :=
  vars_below sb1 sb2 (ty_vars t).

(** Building [≤w] at the head, from bounds and components. *)
Lemma subwb_buff (j a : N) : (j <= a)%N -> subwb (TBuff (SLit j)) (TBuff (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subwb]. now rewrite H, orb_true_r. Qed.

Lemma subwb_ascii (j a : N) : (j <= a)%N -> subwb (TAscii (SLit j)) (TAscii (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subwb]. now rewrite H, orb_true_r. Qed.

Lemma subwb_utf8 (j a : N) : (j <= a)%N -> subwb (TUtf8 (SLit j)) (TUtf8 (SLit a)) = true.
Proof. intros H. apply N.leb_le in H. cbn [subwb]. now rewrite H, orb_true_r. Qed.

Lemma subwb_list (j a : N) (e u : ty) :
  (j <= a)%N -> subwb e u = true -> subwb (TList (SLit j) e) (TList (SLit a) u) = true.
Proof. intros H He. apply N.leb_le in H. cbn [subwb]. now rewrite H, He, orb_true_r. Qed.

Lemma subwb_optional (e u : ty) : subwb e u = true -> subwb (TOptional e) (TOptional u) = true.
Proof. intros He. cbn [subwb]. now rewrite He, orb_true_r. Qed.

Lemma subwb_response (e1 e2 u1 u2 : ty) :
  subwb e1 u1 = true -> subwb e2 u2 = true -> subwb (TResponse e1 e2) (TResponse u1 u2) = true.
Proof. intros H1 H2. cbn [subwb]. now rewrite H1, H2, orb_true_r. Qed.

Lemma subwb_tuple (gs us : list (string * ty)) :
  fields_forall2b subwb gs us = true -> subwb (TTuple gs) (TTuple us) = true.
Proof. intros H. cbn [subwb]. now rewrite H, orb_true_r. Qed.

(** Two kinds in order: the same non-list kind, or list kinds with
    element types in order. *)
Lemma kind_lew_inv (k1 k2 : seq_kind) :
  kind_lew k1 k2 = true ->
  (k1 = k2 /\ forall e, k1 <> KList e)
  \/ exists e1 e2, k1 = KList e1 /\ k2 = KList e2 /\ subwb e1 e2 = true.
Proof.
  unfold kind_lew. intros H.
  destruct k1 as [| | | e1], k2 as [| | | e2]; cbn [seq_ty] in H;
    cbn [subwb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H;
    try (left; split; [reflexivity | discriminate]).
  - right. apply ty_eqb_true in H. injection H as <-. exists e1, e1.
    split; [reflexivity | split; [reflexivity | apply subwb_refl]].
  - right. apply andb_prop in H as [_ H]. eauto.
Qed.

(** Sequences of kinds in order, with bounds in order, are in order;
    and so are their element types. *)
Lemma kind_lew_seq (k1 k2 : seq_kind) (a1 a2 : N) :
  kind_lew k1 k2 = true -> (a1 <= a2)%N ->
  subwb (seq_ty k1 (SLit a1)) (seq_ty k2 (SLit a2)) = true.
Proof.
  intros Hk Ha. destruct (kind_lew_inv k1 k2 Hk) as [[<- _] | (e1 & e2 & -> & -> & He)].
  - destruct k1; cbn [seq_ty];
      [apply subwb_buff | apply subwb_ascii | apply subwb_utf8 | apply subwb_list]; auto.
    apply subwb_refl.
  - cbn [seq_ty]. now apply subwb_list.
Qed.

Lemma kind_lew_elem (k1 k2 : seq_kind) :
  kind_lew k1 k2 = true -> subwb (elem_ty k1) (elem_ty k2) = true.
Proof.
  intros Hk. destruct (kind_lew_inv k1 k2 Hk) as [[<- _] | (e1 & e2 & -> & -> & He)].
  - apply subwb_refl.
  - exact He.
Qed.

Section Monotone.
  Variable serialized_size : ty -> N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Theorem apply_below (sb1 sb2 : subst) (t : sig_ty) :
    simple_ty t = true -> subst_below sb1 sb2 t ->
    exists u1 u2, app sb1 t = Some u1 /\ app sb2 t = Some u2 /\ subwb u1 u2 = true.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true -> subst_below sb1 sb2 t ->
                       exists u1 u2, app sb1 t = Some u1 /\ app sb2 t = Some u2
                                     /\ subwb u1 u2 = true)
             (fun _ => True)); try (intros; exact I).
    (* No variable: the same type. *)
    1-5: intros _ _; eexists _, _; split; [reflexivity | split; [reflexivity | apply subwb_refl]].
    (* Buffers and strings: a numeral bound, or the variable's sizes. *)
    1-3: intros sz _ Hs Hb; cbn in Hs; destruct sz as [l | x | | | |]; try discriminate Hs;
         [ eexists _, _; split; [reflexivity | split; [reflexivity | apply subwb_refl]]
         | destruct (Hb (VSize x)) as (k1 & k2 & E1 & E2 & Hk); [now left |];
           eexists _, _; split; [cbn; now rewrite E1 | split; [cbn; now rewrite E2 |]];
           first [apply subwb_buff | apply subwb_ascii | apply subwb_utf8]; exact Hk ].
    (* Lists: the bound and the element type. *)
    - intros sz t _ IH Hs Hb. cbn [simple_ty] in Hs. apply andb_true_iff in Hs as [Hsz Ht].
      destruct (IH Ht) as (e1 & e2 & E1 & E2 & He).
      { intros v Hv. apply Hb. rewrite ty_vars_list. apply in_app_iff. now right. }
      assert (Ha : exists a1 a2, eval_size serialized_size sb1 None sz = Some a1
                                 /\ eval_size serialized_size sb2 None sz = Some a2
                                 /\ (a1 <= a2)%N).
      { destruct sz as [l | x | | | |]; try discriminate Hsz.
        - exists l, l. split; [reflexivity | split; [reflexivity | lia]].
        - destruct (Hb (VSize x)) as (k1 & k2 & K1 & K2 & Hk).
          { rewrite ty_vars_list. apply in_app_iff. left. now left. }
          exists k1, k2. auto. }
      destruct Ha as (a1 & a2 & A1 & A2 & Hle).
      exists (TList (SLit a1) e1), (TList (SLit a2) e2).
      split; [rewrite app_list, A1, E1; reflexivity |].
      split; [rewrite app_list, A2, E2; reflexivity |].
      now apply subwb_list.
    - intros t IH Hs Hb. cbn [simple_ty] in Hs.
      destruct (IH Hs Hb) as (e1 & e2 & E1 & E2 & He).
      exists (TOptional e1), (TOptional e2).
      split; [rewrite app_optional, E1; reflexivity |].
      split; [rewrite app_optional, E2; reflexivity |].
      now apply subwb_optional.
    - intros t1 t2 IH1 IH2 Hs Hb. cbn [simple_ty] in Hs. apply andb_true_iff in Hs as [Hs1 Hs2].
      destruct (IH1 Hs1) as (e1 & f1 & E1 & F1 & He1).
      { intros v Hv. apply Hb. rewrite ty_vars_response. apply in_app_iff. now left. }
      destruct (IH2 Hs2) as (e2 & f2 & E2 & F2 & He2).
      { intros v Hv. apply Hb. rewrite ty_vars_response. apply in_app_iff. now right. }
      exists (TResponse e1 e2), (TResponse f1 f2).
      split; [rewrite app_response, E1, E2; reflexivity |].
      split; [rewrite app_response, F1, F2; reflexivity |].
      now apply subwb_response.
    (* Tuples: field by field, with the same names. *)
    - intros fs IH Hs Hb. rewrite simple_ty_tuple in Hs.
      unfold subst_below, vars_below in Hb. rewrite ty_vars_tuple in Hb.
      cut (exists us1 us2, apply_fields serialized_size sb1 None fs = Some us1
                           /\ apply_fields serialized_size sb2 None fs = Some us2
                           /\ fields_forall2b subwb us1 us2 = true).
      { intros (us1 & us2 & E1 & E2 & Hf). exists (TTuple us1), (TTuple us2).
        split; [rewrite app_tuple, E1; reflexivity |].
        split; [rewrite app_tuple, E2; reflexivity |].
        now apply subwb_tuple. }
      revert Hs Hb. induction IH as [| [x t] fs' Ht _ IHrec]; intros Hs Hb.
      + exists [], []. auto.
      + cbn [simple_fields fields_vars] in Hs, Hb. apply andb_true_iff in Hs as [Hst Hsr].
        destruct (Ht Hst) as (v1 & v2 & V1 & V2 & Hv).
        { intros w Hw. apply Hb. apply in_app_iff. now left. }
        destruct (IHrec Hsr) as (vs1 & vs2 & Vs1 & Vs2 & Hvs).
        { intros w Hw. apply Hb. apply in_app_iff. now right. }
        cbn [snd] in V1, V2.
        exists ((x, v1) :: vs1), ((x, v2) :: vs2).
        split; [cbn [apply_fields]; now rewrite V1, Vs1 |].
        split; [cbn [apply_fields]; now rewrite V2, Vs2 |].
        rewrite fields_forall2b_cons, String.eqb_refl, Hv, Hvs. reflexivity.
    (* A type variable: its two types. *)
    - intros x _ Hb. destruct (Hb (VType x)) as (u1 & u2 & U1 & U2 & Hu); [now left |].
      exists u1, u2. cbn. auto.
    (* A sequence of a kind variable: the kinds and the bounds. *)
    - intros s sz _ Hs Hb. cbn [simple_ty] in Hs.
      destruct (Hb (VKind s)) as (k1 & k2 & K1 & K2 & Hk); [now left |].
      assert (Ha : exists a1 a2, eval_size serialized_size sb1 None sz = Some a1
                                 /\ eval_size serialized_size sb2 None sz = Some a2
                                 /\ (a1 <= a2)%N).
      { destruct sz as [l | x | | | |]; try discriminate Hs.
        - exists l, l. split; [reflexivity | split; [reflexivity | lia]].
        - destruct (Hb (VSize x)) as (n1 & n2 & N1 & N2 & Hn); [right; now left |].
          exists n1, n2. auto. }
      destruct Ha as (a1 & a2 & A1 & A2 & Hle).
      exists (seq_ty k1 (SLit a1)), (seq_ty k2 (SLit a2)).
      split; [rewrite app_seq, K1, A1; reflexivity |].
      split; [rewrite app_seq, K2, A2; reflexivity |].
      now apply kind_lew_seq.
    (* An element type: the element types of the two kinds. *)
    - intros s _ Hb. destruct (Hb (VKind s)) as (k1 & k2 & K1 & K2 & Hk); [now left |].
      exists (elem_ty k1), (elem_ty k2). cbn. rewrite K1, K2.
      split; [reflexivity | split; [reflexivity | now apply kind_lew_elem]].
    (* A trait: the same type. *)
    - intros x _ _. eexists _, _. split; [reflexivity | split; [reflexivity | apply subwb_refl]].
  Qed.
End Monotone.

(** ** The least value instantiation is monotone

    A definition named as a function argument is taken at its least
    instantiation for the value arguments it is named at ([least_value]).
    Named at smaller arguments, its least instantiation is below any
    instantiation at larger ones, on all its variables
    ([least_value_below]):
    - a type variable is the join of its lower bounds; each lower bound
      at the smaller arguments is [≤w]-below what the larger instantiation
      gives the variable ([value_lower_below]), and the join is least
      under [≤w] ([join_least_w]);
    - a kind variable is the join of its kinds, the same way;
    - a size variable is at most the candidate's size, the largest of its
      lower bounds, since the candidate is an instantiation at the
      smaller arguments ([value_cand_complete]); and each of those lower
      bounds is at most the larger instantiation's size.
    The arguments are compared position by position: value arguments
    under [≤w] ([args_below]), and the rest arguments or the spread the
    same way ([rest_below]). *)

(** A join of kinds each below [k2] is below [k2]: list kinds have a
    list kind above them, above every element type, and another kind
    has every lower bound equal to it. *)
(** Below the element type of a kind other than a list kind, a one-unit
    buffer or string, [≤w] is subtyping. *)
Lemma subwb_flat_elem defs conforms (f : seq_kind) (u : ty) :
  (forall e, f <> KList e) -> subwb u (elem_ty f) = true -> subtype defs conforms u (elem_ty f).
Proof.
  intros Hnl H. destruct (is_never u) eqn:En.
  { destruct u; try discriminate En. apply ST_never. }
  destruct f as [| | | e]; [| | | now destruct (Hnl e)]; cbn [elem_ty] in H |- *.
  - destruct (w_below_buff 1 u En H) as (j & -> & Hj). now apply ST_buff.
  - destruct (w_below_ascii 1 u En H) as (j & -> & Hj). now apply ST_ascii.
  - destruct (w_below_utf8 1 u En H) as (j & -> & Hj). now apply ST_utf8.
Qed.

Lemma kind_join_below defs conforms (L : seq_kind -> Prop) (E : ty -> Prop) (k k2 : seq_kind) :
  kind_join_of defs conforms L E k -> (forall k', L k' -> kind_lew k' k2 = true) ->
  (forall u, E u -> subwb u (elem_ty k2) = true) ->
  kind_lew k k2 = true.
Proof.
  intros (l & le & Hl & Hle & Hk) HL HE.
  assert (Hbelow : forall k', In k' l -> kind_lew k' k2 = true) by (intros k' Hk'; apply HL, Hl, Hk').
  assert (Hbe : forall u, In u le -> subwb u (elem_ty k2) = true) by (intros u Hu; apply HE, Hle, Hu).
  destruct Hk as [(ts & e & El & Hne & Hj & -> & Hflat) | (Hne & Hall & Hnl)].
  - (* [σ2]'s kind is a list kind: below a kind bound that is one, or,
       with none, since no other kind's element type is above the
       element bounds. *)
    assert (Hk2 : exists e2, k2 = KList e2).
    { destruct ts as [| t0 ts].
      - assert (Hnl2 : (forall e', k2 <> KList e') \/ exists e2, k2 = KList e2)
          by (destruct k2 as [| | | e2]; [left; intros e' H; discriminate H .. | right; eauto]).
        destruct Hnl2 as [Hnl2 | Hk]; [| exact Hk]. exfalso. apply (Hflat eq_refl).
        exists k2. split; [exact Hnl2 |]. apply Forall_forall. intros u Hu.
        apply subwb_flat_elem; [exact Hnl2 | exact (Hbe u Hu)].
      - subst l. destruct (kind_lew_inv _ _ (Hbelow _ (or_introl eq_refl)))
          as [[<- Hnl] | (e1 & e2 & _ & -> & _)]; [now destruct (Hnl t0) | now exists e2]. }
    destruct Hk2 as (e2 & ->).
    unfold kind_lew. cbn [seq_ty]. apply subwb_list; [lia |].
    apply (join_least_w defs conforms _ e Hj). apply Forall_forall. intros t Ht.
    apply in_app_iff in Ht as [Ht | Ht].
    + assert (Hin : In (KList t) l) by (rewrite El; now apply in_map).
      destruct (kind_lew_inv _ _ (Hbelow _ Hin))
        as [[E' Hnl] | (e1' & e2' & E1' & E2' & He)]; [now destruct (Hnl t) |].
      injection E1' as <-. injection E2' as <-. exact He.
    + exact (Hbe t Ht).
  - destruct l as [| k0 l]; [contradiction |].
    inversion Hall as [| ? ? -> _]; subst. exact (Hbelow _ (or_introl eq_refl)).
Qed.

(** Value arguments, each [≤w]-below the other's at its position. *)
Definition args_below (args1 args2 : list arg) : Prop :=
  Forall2 (fun a1 a2 => exists t1 t2, a1 = AValue t1 /\ a2 = AValue t2 /\ subwb t1 t2 = true)
    args1 args2.

(** Rest arguments, each [≤w]-below the other's, or two spreads, the
    first [≤w]-below the second; or neither. *)
Definition rest_below (ra1 ra2 : option rest_args) : Prop :=
  match ra1, ra2 with
  | None, None => True
  | Some (RestArgs ts1), Some (RestArgs ts2) =>
      Forall2 (fun t1 t2 => subwb t1 t2 = true) ts1 ts2
  | Some (RestSpread l1), Some (RestSpread l2) => subwb l1 l2 = true
  | _, _ => False
  end.

(** The argument at the same position of a related list. *)
Lemma combine_Forall2_right {A B C} (R : B -> C -> Prop) (ps : list A)
    (l1 : list B) (l2 : list C) p b :
  Forall2 R l1 l2 -> In (p, b) (combine ps l1) ->
  exists c, In (p, c) (combine ps l2) /\ R b c.
Proof.
  intros H. revert ps. induction H as [| b' c' l1 l2 Hbc _ IH]; intros [| p' ps]; cbn;
    try contradiction.
  intros [E | Hin].
  - injection E as -> ->. exists c'. split; [now left | exact Hbc].
  - destruct (IH ps Hin) as (c & Hc & Hr). exists c. split; [now right | exact Hr].
Qed.

Lemma Forall2_In_left {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) a :
  Forall2 R l1 l2 -> In a l1 -> exists b, In b l2 /\ R a b.
Proof.
  intros H Ha. destruct (Forall2_combine_left R l1 l2 a H Ha) as (b & Hb & Hr).
  exists b. split; [exact (in_combine_r _ _ _ _ Hb) | exact Hr].
Qed.

Section LeastValueBelow.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** The hypothesis of [subtypeb_spec] and [join_spec], which the
      completeness of [least_valueb] uses. It is a hypothesis because
      [conforms] is a parameter, provided by the host ([Host.Abi]), where
      it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** A subtype is [≤w]-below. *)
  Let subtype_w (s t : ty) : subtype defs conforms s t -> subwb s t = true :=
    fun H => subtypeb_subwb defs conforms s t
               (subtypeb_complete defs conforms conforms_sub_trait s t H).

  (** What the smaller arguments have at a variable's position is below
      what an instantiation at the larger arguments gives the variable. *)
  Lemma value_lower_below (sb2 : subst) (g : signature) (args1 args2 : list arg)
      (ra1 ra2 : option rest_args) :
    args_below args1 args2 -> rest_below ra1 ra2 ->
    is_value_instantiation defs conforms serialized_size sb2 g args2 ra2 ->
    forall v c, value_lower g args1 ra1 v c -> comp_below sb2 v c.
  Proof.
    intros Hargs Hra (_ & Hp & Hr & _) v c [(t & a & Hin & Hpos) | Hrest].
    - (* A value argument, below the larger one at its position. *)
      destruct (combine_Forall2_right _ _ _ _ _ _ Hargs Hin)
        as (a2 & Hin2 & (t1 & t2 & E1 & -> & H12)).
      injection E1 as <-.
      pose proof (Forall2_combine _ _ _ _ _ Hp Hin2) as Ho.
      inversion Ho as [? ? u Hu Hs | |]; subst.
      exact (positions_below serialized_size sb2 t u a Hu
               (subwb_trans a t2 u H12 (subtype_w _ _ Hs)) v c Hpos).
    - destruct (sg_rest g) as [t |], ra1 as [[ts1 | l1] |], ra2 as [[ts2 | l2] |];
        cbn in Hra, Hr, Hrest; try contradiction.
      + (* A rest argument, below the larger one at its position. *)
        destruct Hrest as (a & Ha & Hpos). destruct Hr as (_ & u & Hu & Hall).
        destruct (Forall2_In_left _ _ _ a Hra Ha) as (a2 & Ha2 & H12).
        rewrite Forall_forall in Hall.
        exact (positions_below serialized_size sb2 t u a Hu
                 (subwb_trans a a2 u H12 (subtype_w _ _ (Hall a2 Ha2))) v c Hpos).
      + (* A spread: its element type, below the parameter's. *)
        destruct l1 as [| | | | | | | | sz e | | | | | |]; try contradiction.
        destruct Hr as (u & k & Hu & Hs).
        pose proof (subwb_trans _ _ _ Hra (subtype_w _ _ Hs)) as Hle.
        destruct (w_below_list k u (TList sz e) eq_refl Hle) as (j & e' & Eq & _ & He).
        injection Eq as _ <-.
        exact (positions_below serialized_size sb2 t u e Hu He v c Hrest).
  Qed.

  Theorem least_value_below (g : signature) (args1 args2 : list arg)
      (ra1 ra2 : option rest_args) (sb1 sb2 : subst) :
    simple_params g = true -> args_below args1 args2 -> rest_below ra1 ra2 ->
    least_value defs conforms serialized_size sb1 g args1 ra1 ->
    is_value_instantiation defs conforms serialized_size sb2 g args2 ra2 ->
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g).
  Proof.
    intros Hsimple Hargs Hra Hl Hinst2.
    pose proof Hl as (Hinst1 & Htypes & Hsizes & Hkinds).
    pose proof Hinst1 as (Has1 & Hp1 & _). pose proof Hinst2 as (Has2 & _).
    rewrite Forall_forall in Has1, Has2.
    pose proof (value_lower_below sb2 g args1 args2 ra1 ra2 Hargs Hra Hinst2) as Hlow.
    (* The smaller arguments are all values: no type parameter, and no
       reference, fixes a variable. *)
    assert (Hvalues : forall a, In a args1 -> exists t, a = AValue t).
    { intros a Ha. destruct (Forall2_In_left _ _ _ a Hargs Ha) as (_ & _ & t1 & _ & -> & _).
      eauto. }
    assert (Hnf : forall x, ~ type_fixed g x).
    { intros x [HP | [HR | HE]].
      - destruct (Forall2_combine_left _ _ _ _ Hp1 HP) as (b & Hin & Ho).
        destruct (Hvalues b (in_combine_r _ _ _ _ Hin)) as (t & ->). inversion Ho.
      - destruct (ref_vars_param g _ HR) as (r & Hr).
        exact (value_inst_no_ref defs conforms serialized_size sb1 g args1 ra1 r Hinst1 Hr).
      - destruct (event_only_param g _ HE) as (r & Hr).
        exact (value_inst_no_ref defs conforms serialized_size sb1 g args1 ra1 r Hinst1 Hr). }
    intros v Hv. unfold var_below. destruct v as [x | n | s].
    - (* A type variable: the join of lower bounds each below [σ2]'s
         type. *)
      destruct (Htypes x Hv (Hnf x)) as (t & Ht1 & l & Hl' & Hj).
      specialize (Has2 _ Hv). cbn in Has2.
      destruct (sb_types sb2 x) as [u2 |] eqn:E2; [| contradiction].
      exists t, u2. split; [exact Ht1 | split; [reflexivity |]].
      destruct Hj as [[_ ->] | [_ Hj]]; [cbn [subwb]; apply orb_true_r |].
      apply (join_least_w defs conforms l t Hj). apply Forall_forall. intros u Hu.
      apply Hl' in Hu. destruct (Hlow _ _ Hu) as (u' & E & Hle).
      rewrite E2 in E. injection E as <-. exact Hle.
    - (* A size variable: at most the candidate's, which is at most
         [σ2]'s. *)
      specialize (Has1 _ Hv). specialize (Has2 _ Hv). cbn in Has1, Has2.
      destruct (sb_sizes sb1 n) as [k1 |] eqn:E1; [| contradiction].
      destruct (sb_sizes sb2 n) as [k2 |] eqn:E2; [| contradiction].
      exists k1, k2. split; [reflexivity | split; [reflexivity |]].
      pose proof (value_cand_complete defs conforms serialized_size conforms_sub_trait
                    g args1 ra1 sb1 Hsimple Hl) as Hc.
      apply (check_value_inst_spec defs conforms serialized_size conforms_sub_trait) in Hc.
      assert (Hna : size_arg g args1 n = None).
      { destruct (size_arg g args1 n) as [k |] eqn:Ea; [| reflexivity].
        apply size_arg_In in Ea. destruct (Hvalues _ (in_combine_r _ _ _ _ Ea)) as (t & E).
        discriminate E. }
      assert (Hcand : sb_sizes (value_cand defs conforms g args1 ra1) n
                      = Some (max_bound (sizes_at n (value_comps g args1 ra1)))).
      { unfold value_cand. cbn [sb_sizes]. now rewrite Hna. }
      pose proof (Hsizes n k1 E1 Hv _ _ Hc Hcand) as Hk1.
      enough (max_bound (sizes_at n (value_comps g args1 ra1)) <= k2)%N by lia.
      apply max_bound_le, Forall_forall. intros j Hj.
      apply sizes_at_spec, value_comps_spec in Hj.
      destruct (Hlow _ _ Hj) as (m & Em & Hle). rewrite E2 in Em. injection Em as <-.
      exact Hle.
    - (* A kind variable: the join of kinds each below [σ2]'s kind. *)
      destruct (Hkinds s Hv) as (k & K1 & Hj).
      { intros HR. destruct (ref_vars_param g _ HR) as (r & Hr).
        exact (value_inst_no_ref defs conforms serialized_size sb1 g args1 ra1 r Hinst1 Hr). }
      specialize (Has2 _ Hv). cbn in Has2.
      destruct (sb_kinds sb2 s) as [k2 |] eqn:E2; [| contradiction].
      exists k, k2. split; [exact K1 | split; [reflexivity |]].
      (* Each lower bound, of the kind or of its element type, is below
         [σ2]'s. *)
      refine (kind_join_below defs conforms _ _ k k2 Hj _ _).
      + intros k' Hk'. destruct (Hlow _ _ Hk') as (k'' & E & Hle).
        rewrite E2 in E. injection E as <-. exact Hle.
      + intros u Hu. destruct (Hlow _ _ Hu) as (k'' & E & Hle).
        rewrite E2 in E. injection E as <-. exact Hle.
  Qed.
End LeastValueBelow.

(** ** The joint fixpoint is below every instantiation

    Let [σ'] be any instantiation of the candidate for the call. If the
    substitution [σ] the fixpoint is computed under is below [σ'] on the
    variables of the function parameters' parameter types, other than
    the result variables and the size variables of function results it
    computes ([other_below]), the fixpoint gives each of those a type
    [≤w]-below, or a size at most, what [σ'] gives it
    ([joint_fix_below], [joint_least_below]). Those are the only other
    variables a step reads: the definitions are named at [Q] under the
    current types and sizes. By induction on the iteration, every step
    stays below [σ'] ([results_below]):
    - the start is the join, or the largest, of the value lower bounds,
      each below [σ'] ([value_lower_inst]);
    - a step takes the join, or the largest, of the current value and of
      what the function arguments' results have at the variable's
      position. A definition named at [Q] under the current types and
      sizes is named at types [≤w]-below [Q[σ']] ([apply_below]), so its
      least instantiation is below its instantiation under [σ']
      ([least_value_below]), and so is its result ([inst_result_mono]),
      which is below [R[σ']] ([fun_lower_below]).
    That [σ] is below every instantiation on the other variables, when
    it is the least instantiation, is the next section's. *)

(** The types of a function parameter are parameter types. *)
Lemma function_param_tys (s : signature) (qs : list sig_ty) (r q : sig_ty) :
  In (PReference (RFunction qs r)) (sg_params s) -> In q (qs ++ [r]) -> In q (param_tys s).
Proof.
  intros Hp Hq. unfold param_tys. apply in_app_iff. left. apply in_flat_map.
  exists (PReference (RFunction qs r)). split; [exact Hp | exact Hq].
Qed.

(** A result variable is a variable of the signature. *)
Lemma result_var_var (s : signature) (x : string) :
  In x (result_vars s) -> In (VType x) (fixed_vars s ++ used_vars s).
Proof.
  unfold result_vars. rewrite in_flat_map. intros (q & Hq & Hx).
  destruct q as [| [? | ? ? | | ? | ? | ps r] | |]; cbn in Hx; try contradiction.
  rewrite in_flat_map in Hx. destruct Hx as (v & Hv & Hx).
  destruct v; cbn in Hx; try contradiction. destruct Hx as [<- | []].
  apply (param_ty_var s r); [| exact Hv].
  apply (function_param_tys s ps r r Hq). apply in_app_iff. right. now left.
Qed.

(** Related types, as value arguments. *)
Lemma args_below_map (l1 l2 : list ty) :
  Forall2 (fun a b => subwb a b = true) l1 l2 -> args_below (map AValue l1) (map AValue l2).
Proof. induction 1; constructor; eauto. Qed.

Section JointBelow.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** The hypothesis of [subtypeb_spec] and [join_spec]. It is a
      hypothesis because [conforms] is a parameter, provided by the host
      ([Host.Abi]), where it will become a lemma. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** A definition's result type grows with its substitution: under a
      substitution below another on all its variables, its result is
      [≤w]-below. It is a hypothesis because [inst_result] is a
      parameter: for a primitive, the result is its result type under the
      substitution, monotone by [apply_below] where its sizes are simple
      and as far as [serialized-size] grows with its type; for a function
      of the contract, it is inferred from the instance's body (2.6.4),
      which typing provides. *)
  Hypothesis inst_result_mono : forall g sb1 sb2 r1 r2,
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g) ->
    inst_result g sb1 r1 -> inst_result g sb2 r2 -> subwb r1 r2 = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Let subtype_w (s t : ty) : subtype defs conforms s t -> subwb s t = true :=
    fun H => subtypeb_subwb defs conforms s t
               (subtypeb_complete defs conforms conforms_sub_trait s t H).

  (** What an argument has at a variable's position is below what any
      instantiation gives the variable. *)
  Lemma value_lower_inst (sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) :
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    forall v c, value_lower s args ra v c -> comp_below sb' v c.
  Proof.
    intros ((_ & Hp & Hr & _) & _) v c [(t & a & Hin & Hpos) | Hrest].
    - pose proof (Forall2_combine _ _ _ _ _ Hp Hin) as [Ho | Ho]; [| cbn in Ho; contradiction].
      inversion Ho as [? ? u Hu Hs | |]; subst.
      exact (positions_below serialized_size sb' t u a Hu (subtype_w _ _ Hs) v c Hpos).
    - destruct (sg_rest s) as [t |], ra as [[ts | l] |]; cbn in Hr, Hrest; try contradiction.
      + destruct Hrest as (a & Ha & Hpos). destruct Hr as (_ & u & Hu & Hall).
        rewrite Forall_forall in Hall.
        exact (positions_below serialized_size sb' t u a Hu (subtype_w _ _ (Hall a Ha)) v c Hpos).
      + destruct l as [| | | | | | | | sz e | | | | | |]; try contradiction.
        destruct Hr as (u & k & Hu & Hs).
        destruct (w_below_list k u (TList sz e) eq_refl (subtype_w _ _ Hs))
          as (j & e' & Eq & _ & He).
        injection Eq as _ <-.
        exact (positions_below serialized_size sb' t u e Hu He v c Hrest).
  Qed.

  (** Types each below the other's, substituted, give types each below
      the other's. *)
  Lemma apply_tys_below (sb1 sb2 : subst) (qs : list sig_ty) :
    Forall (fun q => simple_ty q = true /\ subst_below sb1 sb2 q) qs ->
    forall qs1 qs2, apply_tys serialized_size sb1 qs = Some qs1 ->
    apply_tys serialized_size sb2 qs = Some qs2 ->
    Forall2 (fun a b => subwb a b = true) qs1 qs2.
  Proof.
    unfold apply_tys. induction 1 as [| q qs [Hs Hb] _ IH]; intros qs1 qs2 E1 E2;
      cbn [fold_right] in E1, E2.
    - injection E1 as <-. injection E2 as <-. constructor.
    - destruct (apply_below serialized_size sb1 sb2 q Hs Hb) as (u1 & u2 & U1 & U2 & Hu).
      rewrite U1 in E1. rewrite U2 in E2. cbn in E1, E2.
      match type of E1 with context [match ?X with _ => _ end] =>
        destruct X as [vs1 |] eqn:V1 end; [| discriminate].
      match type of E2 with context [match ?X with _ => _ end] =>
        destruct X as [vs2 |] eqn:V2 end; [| discriminate].
      injection E1 as <-. injection E2 as <-. constructor; [exact Hu | exact (IH _ _ eq_refl eq_refl)].
  Qed.

  (** A definition named at types below others, both times in the form
      its parameters take, is named at arguments below. *)
  Lemma named_below (g : signature) (qs1 qs2 fixed1 fixed2 : list ty)
      (ra1 ra2 : option rest_args) (sb1 sb2 : subst) :
    Forall2 (fun a b => subwb a b = true) qs1 qs2 ->
    named_at qs1 fixed1 ra1 -> named_at qs2 fixed2 ra2 ->
    is_value_instantiation defs conforms serialized_size sb1 g (map AValue fixed1) ra1 ->
    is_value_instantiation defs conforms serialized_size sb2 g (map AValue fixed2) ra2 ->
    args_below (map AValue fixed1) (map AValue fixed2) /\ rest_below ra1 ra2.
  Proof.
    intros Hq [[-> ->] | (q1 & E1 & ->)] [[-> ->] | (q2 & E2 & ->)]
      (_ & _ & Hr1 & _) (_ & _ & Hr2 & _).
    - split; [now apply args_below_map | exact I].
    - destruct (sg_rest g); cbn in Hr1, Hr2; contradiction.
    - destruct (sg_rest g); cbn in Hr1, Hr2; contradiction.
    - subst qs1 qs2. apply Forall2_app_inv_l in Hq as (l2 & l2' & Hf & Hl & E).
      inversion Hl as [| ? q2' ? ? Hq12 Hnil]; subst. inversion Hnil; subst.
      apply app_inj_tail in E as [<- <-].
      split; [now apply args_below_map | cbn; now constructor].
  Qed.

  (** [σ] is below [σ'] on every variable of the parameter types of the
      function parameters of [s], except the result variables and the
      size variables of function results that no argument or reference
      fixes. *)
  Definition other_below (sb sb' : subst) (s : signature) : Prop :=
    forall qs r q v, In (PReference (RFunction qs r)) (sg_params s) -> In q qs ->
      In v (ty_vars q) ->
      (match v with
       | VType x => In x (result_vars s) -> type_fixed s x
       | VSize n => In n (size_result_vars s) -> size_fixed s n
       | VKind _ => True
       end) ->
      var_below sb sb' v.

  (** The types [g] of the result variables and the sizes [z] of the
      size variables of function results are below [σ'], or the fixed
      value for a variable an argument or a reference fixes. *)
  Definition results_below (sb sb' : subst) (s : signature) (g : string -> ty)
      (z : string -> N) : Prop :=
    (forall y, In y (result_vars s) ->
       (type_fixed s y /\ sb_types sb y = Some (g y))
       \/ (~ type_fixed s y /\ exists u', sb_types sb' y = Some u' /\ subwb (g y) u' = true))
    /\ (forall n, In n (size_result_vars s) ->
          (size_fixed s n /\ sb_sizes sb n = Some (z n))
          \/ (~ size_fixed s n /\ exists k', sb_sizes sb' n = Some k' /\ (z n <= k')%N)).

  (** Under such types and sizes, [σ] with the result variables at [g]
      and the size variables of function results at [z] is below [σ']
      on the parameter types of every function parameter. *)
  Lemma with_below (sb sb' : subst) (s : signature) (g : string -> ty) (z : string -> N) :
    other_below sb sb' s -> results_below sb sb' s g z ->
    forall qs r q, In (PReference (RFunction qs r)) (sg_params s) -> In q qs ->
    subst_below (with_results sb s g z) sb' q.
  Proof.
    intros Ho [Hr Hrz] qs r q Hp Hq v Hv. pose proof (Ho qs r q v Hp Hq Hv) as Ho'.
    destruct v as [y | n | k].
    - cbn [var_below with_results sb_types].
      destruct (existsb (String.eqb y) (result_vars s)) eqn:E.
      + apply existsb_exists in E as (y' & Hy' & Eq). apply String.eqb_eq in Eq as ->.
        destruct (Hr y' Hy') as [[Hf Hsb] | [_ (u' & U' & Hle)]].
        * destruct (Ho' (fun _ => Hf)) as (u1 & u2 & U1 & U2 & Hle).
          rewrite Hsb in U1. injection U1 as <-. exists (g y'), u2. auto.
        * exists (g y'), u'. auto.
      + apply Ho'. intros Hin. exfalso.
        assert (existsb (String.eqb y) (result_vars s) = true) by
          (apply existsb_exists; exists y; split; [exact Hin | apply String.eqb_refl]).
        congruence.
    - cbn [var_below with_results sb_sizes].
      destruct (existsb (String.eqb n) (size_result_vars s)) eqn:E.
      + apply existsb_exists in E as (n' & Hn' & Eq). apply String.eqb_eq in Eq as ->.
        destruct (Hrz n' Hn') as [[Hf Hsb] | [_ (k' & K' & Hle)]].
        * destruct (Ho' (fun _ => Hf)) as (k1 & k2 & K1 & K2 & Hle).
          rewrite Hsb in K1. injection K1 as <-. exists (z n'), k2. auto.
        * exists (z n'), k'. auto.
      + apply Ho'. intros Hin. exfalso.
        assert (existsb (String.eqb n) (size_result_vars s) = true) by
          (apply existsb_exists; exists n; split; [exact Hin | apply String.eqb_refl]).
        congruence.
    - exact (Ho' I).
  Qed.

  (** The largest of sizes each at most [m] is at most [m]. *)
  Lemma max_of_le (L : N -> Prop) (k m : N) :
    max_of L k -> (forall j, L j -> (j <= m)%N) -> (k <= m)%N.
  Proof. intros [_ [-> | Hk]] H; [lia | exact (H k Hk)]. Qed.

  (** Under types and sizes below [σ'], what a function argument's result
      has at a variable's position is below what [σ'] gives the
      variable. *)
  Lemma fun_lower_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (g : string -> ty) (z : string -> N) :
    simple_params s = true ->
    (forall qs r gd, In (PReference (RFunction qs r), AFunction gd) (combine (sg_params s) args) ->
                     simple_params gd = true) ->
    other_below sb sb' s -> results_below sb sb' s g z ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    forall v c, fun_lower defs conforms serialized_size inst_result (with_results sb s g z)
                  s args v c ->
    comp_below sb' v c.
  Proof.
    intros Hs Hfs Ho Hg ((_ & Hp' & _) & _) v c
      (qs & r & gd & Hin & qs1 & fixed1 & ra1 & sb1 & rt1 & Hq1 & Hn1 & Hl1 & Hrt1 & Hpos).
    pose proof (in_combine_l _ _ _ _ Hin) as Hparam.
    destruct (Forall2_combine _ _ _ _ _ Hp' Hin) as [Ho' | Ho']; [inversion Ho' |].
    destruct Ho' as (qs2 & r2 & fixed2 & ra2 & sb2 & rt2 & Hq2 & Hr2 & Hn2 & Hinst2 & Hrt2 & Hsub).
    (* The types the definition is named at, below. *)
    assert (Hqs : Forall2 (fun a b => subwb a b = true) qs1 qs2).
    { refine (apply_tys_below (with_results sb s g z) sb' qs _ qs1 qs2 Hq1 Hq2).
      apply Forall_forall. intros q Hq.
      assert (HqP : In q (param_tys s))
        by (apply (function_param_tys s qs r q Hparam); apply in_app_iff; now left).
      split.
      - unfold simple_params in Hs. rewrite forallb_forall in Hs. exact (Hs q HqP).
      - exact (with_below sb sb' s g z Ho Hg qs r q Hparam Hq). }
    destruct (named_below gd qs1 qs2 fixed1 fixed2 ra1 ra2 sb1 sb2 Hqs Hn1 Hn2
                (proj1 Hl1) (proj1 Hinst2)) as [Hargs Hra].
    (* Its least instantiation, then its result, below. *)
    pose proof (least_value_below defs conforms serialized_size conforms_sub_trait
                  gd _ _ ra1 ra2 sb1 sb2 (Hfs qs r gd Hin) Hargs Hra Hl1 (proj1 Hinst2))
      as Hvb.
    pose proof (inst_result_mono gd sb1 sb2 rt1 rt2 Hvb Hrt1 Hrt2) as Hrt.
    pose proof (subwb_trans rt1 rt2 r2 Hrt (subtype_w _ _ Hsub)) as Hle.
    exact (positions_below serialized_size sb' r r2 rt1 Hr2 Hle _ _ Hpos).
  Qed.

  Theorem joint_fix_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (h : string -> ty) (hz : string -> N) :
    simple_params s = true ->
    (forall qs r g, In (PReference (RFunction qs r), AFunction g) (combine (sg_params s) args) ->
                    simple_params g = true) ->
    other_below sb sb' s ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    joint_fix defs conforms serialized_size inst_result sb s args ra h hz ->
    results_below sb sb' s h hz.
  Proof.
    intros Hs Hfs Ho Hinst (g0 & z0 & n & [Hstart Hstartz] & _ & Hchain).
    pose proof Hinst as ((Has' & _) & _). rewrite Forall_forall in Has'.
    pose proof (value_lower_inst sb' s args ra Hinst) as Hlow.
    (* [σ'] gives every result variable a type, and every size variable
       of a function result a size. *)
    assert (Hdef : forall y, In y (result_vars s) -> exists u', sb_types sb' y = Some u').
    { intros y Hy. specialize (Has' _ (result_var_var s y Hy)). cbn in Has'.
      destruct (sb_types sb' y) as [u' |]; [eauto | contradiction]. }
    assert (Hdefz : forall m, In m (size_result_vars s) -> exists k', sb_sizes sb' m = Some k').
    { intros m Hm. unfold size_result_vars in Hm. apply in_flat_map in Hm as (p & Hp & Hm).
      destruct p as [| [? | ? ? | | ? | ? | ps r] | |]; cbn in Hm; try contradiction.
      apply in_flat_map in Hm as (w & Hw & Hm).
      destruct w as [? | m' | ?]; cbn in Hm; try contradiction.
      destruct Hm as [-> | []].
      assert (Hv : In (VSize m) (fixed_vars s ++ used_vars s)).
      { apply (param_ty_var s r); [| exact Hw].
        apply (function_param_tys s ps r r Hp). apply in_app_iff. right. now left. }
      specialize (Has' _ Hv). cbn in Has'.
      destruct (sb_sizes sb' m) as [k' |]; [eauto | contradiction]. }
    (* The start is below [σ']. *)
    assert (H0 : results_below sb sb' s g0 z0).
    { split.
      - intros y Hy. destruct (Hstart y Hy) as [Hfixed | [Hnf' (l & Hl & Hj)]]; [now left |].
        right. split; [exact Hnf' |]. destruct (Hdef y Hy) as (u' & U').
        exists u'. split; [exact U' |].
        destruct Hj as [[_ ->] | [_ Hj]]; [cbn [subwb]; apply orb_true_r |].
        apply (join_least_w defs conforms l _ Hj). apply Forall_forall. intros u Hu.
        apply Hl in Hu. destruct (Hlow _ _ Hu) as (u'' & U'' & Hle).
        rewrite U' in U''. injection U'' as <-. exact Hle.
      - intros m Hm. destruct (Hstartz m Hm) as [Hfixed | [Hnf' Hmax]]; [now left |].
        right. split; [exact Hnf' |]. destruct (Hdefz m Hm) as (k' & K').
        exists k'. split; [exact K' |]. apply (max_of_le _ _ _ Hmax). intros j Hj.
        destruct (Hlow _ _ Hj) as (k'' & K'' & Hle). rewrite K' in K''. injection K'' as <-.
        exact Hle. }
    (* A step stays below [σ']. *)
    assert (Hstep : forall g z g' z', results_below sb sb' s g z ->
                      joint_step defs conforms serialized_size inst_result sb s args g z g' z' ->
                      results_below sb sb' s g' z').
    { intros g z g' z' Hg [Hst Hstz].
      pose proof (fun_lower_below sb sb' s args ra g z Hs Hfs Ho Hg Hinst) as Hfun.
      destruct Hg as [Hgt Hgz]. split.
      - intros y Hy. destruct (Hst y Hy) as [[Hf Heq] | [Hnf' (l & Hl & Hj)]].
        + left. split; [exact Hf |]. rewrite Heq.
          destruct (Hgt y Hy) as [[_ Hsb] | [Hn _]]; [exact Hsb | contradiction].
        + right. split; [exact Hnf' |]. destruct (Hdef y Hy) as (u' & U').
          exists u'. split; [exact U' |].
          assert (Hgy : subwb (g y) u' = true).
          { destruct (Hgt y Hy) as [[Hf _] | [_ (u'' & U'' & Hle)]]; [contradiction |].
            rewrite U' in U''. injection U'' as <-. exact Hle. }
          destruct Hj as [[-> _] | [_ Hj]].
          { exfalso. exact (proj2 (Hl (g y)) (or_introl eq_refl)). }
          apply (join_least_w defs conforms l _ Hj). apply Forall_forall. intros u Hu.
          apply Hl in Hu. destruct Hu as [-> | Hu]; [exact Hgy |].
          destruct (Hfun _ _ Hu) as (u'' & U'' & Hle).
          rewrite U' in U''. injection U'' as <-. exact Hle.
      - intros m Hm. destruct (Hstz m Hm) as [[Hf Heq] | [Hnf' Hmax]].
        + left. split; [exact Hf |]. rewrite Heq.
          destruct (Hgz m Hm) as [[_ Hsb] | [Hn _]]; [exact Hsb | contradiction].
        + right. split; [exact Hnf' |]. destruct (Hdefz m Hm) as (k' & K').
          exists k'. split; [exact K' |].
          apply (max_of_le _ _ _ Hmax). intros j [-> | Hj].
          * destruct (Hgz m Hm) as [[Hf _] | [_ (k'' & K'' & Hle)]]; [contradiction |].
            rewrite K' in K''. injection K'' as <-. exact Hle.
          * destruct (Hfun _ _ Hj) as (k'' & K'' & Hle).
            rewrite K' in K''. injection K'' as <-. exact Hle. }
    (* Along the chain. *)
    clear Hstart Hstartz. revert g0 z0 H0 Hchain.
    induction n as [| n IH]; intros g0 z0 H0 Hchain; cbn in Hchain.
    - destruct Hchain as (_ & Heq & Heqz). destruct H0 as [H0t H0z]. split.
      + intros y Hy. rewrite (Heq y Hy). exact (H0t y Hy).
      + intros m Hm. rewrite (Heqz m Hm). exact (H0z m Hm).
    - destruct Hchain as (g' & z' & Hst & Hc).
      exact (IH g' z' (Hstep g0 z0 g' z' H0 Hst) Hc).
  Qed.

  (** In particular, the type of each result variable no argument or
      reference fixes. *)
  Corollary joint_least_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) (x : string) (t : ty) :
    simple_params s = true ->
    (forall qs r g, In (PReference (RFunction qs r), AFunction g) (combine (sg_params s) args) ->
                    simple_params g = true) ->
    other_below sb sb' s ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    joint_least defs conforms serialized_size inst_result sb s args ra x t ->
    In x (result_vars s) -> ~ type_fixed s x ->
    exists u', sb_types sb' x = Some u' /\ subwb t u' = true.
  Proof.
    intros Hs Hfs Ho Hinst (h & hz & Hfix & <-) Hx Hnf.
    destruct (joint_fix_below sb sb' s args ra h hz Hs Hfs Ho Hinst Hfix) as [Ht _].
    destruct (Ht x Hx) as [[Hf _] | [_ R]]; [contradiction | exact R].
  Qed.
End JointBelow.

(** ** The least instantiation is least on the result variables

    The premise of [joint_least_below] holds of the least instantiation
    ([least_other_below]): it is below every instantiation on the
    variables of the function parameters' parameter types, other than the
    result variables it computes.
    - A type variable a type argument fixes has the argument in both.
    - A type variable of a [(var T)], [(map K V)] or
      [(non-fungible-token T)] reference has the same type in both, since
      both substitute the reference's types to the declared types
      ([apply_inj_types]).
    - No variable of a function parameter's types occurs only in event
      references ([not_event_only]).
    - Any other type variable is the join of its value lower bounds, each
      below the instantiation's type.
    - A size variable has the smallest size of any instantiation.
    - A kind variable is the join of its lower bounds, which come from
      the value arguments only when no kind variable occurs in a function
      parameter's result type; and it is not fixed by a reference when
      no kind variable occurs in a reference's types ([no_kind_in_refs]).
      Neither holds of any primitive ([prim_sigs_no_kind_in_refs]), and a
      contract has no kind variables (3.3).
    So the least instantiation gives each result variable no argument or
    reference fixes a type [≤w]-below what any instantiation gives it
    ([least_results_below]). *)

(** What [positions] gives is at variables of the type. *)
Lemma size_positions_vars (n : sig_size) (k : N) (v : sig_var) (c : comp) :
  In (v, c) (size_positions n k) -> In v (size_vars n).
Proof. destruct n; cbn; try contradiction. intros [E | []]. injection E as <- _. now left. Qed.

Lemma positions_vars (t : sig_ty) :
  forall d v c, In (v, c) (positions t d) -> In v (ty_vars t).
Proof.
  revert t.
  apply (sig_ty_size_ind
           (fun t => forall d v c, In (v, c) (positions t d) -> In v (ty_vars t))
           (fun _ => True)); try (intros; exact I).
  1-5: intros d v c Hin; cbn in Hin; contradiction.
  1-3: intros sz _ d v c Hin; destruct d; repeat match goal with s : size |- _ => destruct s end;
       cbn in Hin; try contradiction; exact (size_positions_vars _ _ _ _ Hin).
  - intros sz t _ IH d v c Hin. rewrite ty_vars_list.
    destruct d; repeat match goal with s : size |- _ => destruct s end;
      cbn [positions] in Hin; try (cbn in Hin; contradiction).
    apply in_app_iff in Hin as [Hin | Hin]; apply in_app_iff;
      [left; exact (size_positions_vars _ _ _ _ Hin) | right; exact (IH _ _ _ Hin)].
  - intros t IH d v c Hin. destruct d; cbn [positions] in Hin; try (cbn in Hin; contradiction).
    exact (IH _ _ _ Hin).
  - intros t1 t2 IH1 IH2 d v c Hin. rewrite ty_vars_response.
    destruct d; cbn [positions] in Hin; try (cbn in Hin; contradiction).
    apply in_app_iff in Hin as [Hin | Hin]; apply in_app_iff;
      [left; exact (IH1 _ _ _ Hin) | right; exact (IH2 _ _ _ Hin)].
  - intros fs IH d v c Hin. rewrite ty_vars_tuple.
    destruct d as [| | | | | | | | | | | gs | | |]; try (cbn in Hin; contradiction).
    rewrite positions_tuple in Hin. revert gs Hin.
    induction IH as [| [x t] fs' Ht _ IHrec]; intros gs Hin; [cbn in Hin; contradiction |].
    destruct gs as [| [y g] gs']; [cbn in Hin; contradiction |].
    cbn [positions_fields fields_vars] in Hin |- *. apply in_app_iff in Hin as [Hin | Hin];
      apply in_app_iff; [left; exact (Ht _ _ _ Hin) | right; exact (IHrec _ Hin)].
  - intros x d v c Hin. destruct Hin as [E | []]. injection E as <- _. now left.
  - intros s sz _ d v c Hin. cbn [positions] in Hin.
    destruct (as_seq d) as [[k [m | w]] |]; cbn in Hin; try contradiction.
    destruct Hin as [E | Hin]; [injection E as <- _; now left |].
    right. exact (size_positions_vars _ _ _ _ Hin).
  - intros s d v c Hin. destruct Hin as [E | []]. injection E as <- _. now left.
  - intros x d v c Hin. cbn in Hin. contradiction.
Qed.

Section ApplyInj.
  Variable serialized_size : ty -> N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  (** Two substitutions that give a type with simple sizes the same
      result give each of its type variables the same type. *)
  Lemma apply_inj_types (sb1 sb2 : subst) (t : sig_ty) :
    simple_ty t = true -> forall d, app sb1 t = Some d -> app sb2 t = Some d ->
    forall y, In (VType y) (ty_vars t) -> sb_types sb1 y = sb_types sb2 y.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true -> forall d, app sb1 t = Some d -> app sb2 t = Some d ->
                       forall y, In (VType y) (ty_vars t) -> sb_types sb1 y = sb_types sb2 y)
             (fun _ => True)); try (intros; exact I).
    (* No type variable. *)
    1-5: intros _ d _ _ y Hy; cbn in Hy; contradiction.
    1-3: intros sz _ Hs d _ _ y Hy; cbn in Hs; destruct sz; try discriminate Hs;
         cbn in Hy; [contradiction | destruct Hy as [Hy | []]; discriminate].
    (* Lists, optionals, responses: the components are equal. *)
    - intros sz t _ IH Hs d D1 D2 y Hy. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hsz Ht].
      rewrite ty_vars_list in Hy. apply in_app_iff in Hy as [Hy | Hy].
      { destruct sz; try discriminate Hsz; cbn in Hy; [contradiction |].
        destruct Hy as [Hy | []]; discriminate. }
      rewrite app_list in D1, D2.
      destruct (eval_size serialized_size sb1 None sz), (app sb1 t) as [v1 |] eqn:V1;
        cbn in D1; try discriminate.
      destruct (eval_size serialized_size sb2 None sz), (app sb2 t) as [v2 |] eqn:V2;
        cbn in D2; try discriminate.
      rewrite <- D1 in D2. injection D2 as _ ->. exact (IH Ht _ eq_refl eq_refl y Hy).
    - intros t IH Hs d D1 D2 y Hy. cbn [simple_ty] in Hs. rewrite app_optional in D1, D2.
      destruct (app sb1 t) as [v1 |] eqn:V1; cbn in D1; [| discriminate].
      destruct (app sb2 t) as [v2 |] eqn:V2; cbn in D2; [| discriminate].
      rewrite <- D1 in D2. injection D2 as ->. exact (IH Hs _ eq_refl eq_refl y Hy).
    - intros t1 t2 IH1 IH2 Hs d D1 D2 y Hy. cbn [simple_ty] in Hs.
      apply andb_true_iff in Hs as [Hs1 Hs2]. rewrite app_response in D1, D2.
      destruct (app sb1 t1) as [a1 |] eqn:A1, (app sb1 t2) as [b1 |] eqn:B1;
        cbn in D1; try discriminate.
      destruct (app sb2 t1) as [a2 |] eqn:A2, (app sb2 t2) as [b2 |] eqn:B2;
        cbn in D2; try discriminate.
      rewrite <- D1 in D2. injection D2 as -> ->.
      rewrite ty_vars_response in Hy. apply in_app_iff in Hy as [Hy | Hy];
        [exact (IH1 Hs1 _ eq_refl eq_refl y Hy) | exact (IH2 Hs2 _ eq_refl eq_refl y Hy)].
    (* Tuples: field by field. *)
    - intros fs IH Hs d D1 D2 y Hy. rewrite simple_ty_tuple in Hs.
      rewrite ty_vars_tuple in Hy. rewrite app_tuple in D1, D2.
      destruct (apply_fields serialized_size sb1 None fs) as [us1 |] eqn:U1;
        cbn in D1; [| discriminate].
      destruct (apply_fields serialized_size sb2 None fs) as [us2 |] eqn:U2;
        cbn in D2; [| discriminate].
      rewrite <- D1 in D2. injection D2 as ->. clear D1.
      revert us1 U1 U2 Hs Hy. induction IH as [| [x t] fs' Ht _ IHrec];
        intros us U1 U2 Hs Hy; [cbn in Hy; contradiction |].
      cbn [apply_fields simple_fields fields_vars] in U1, U2, Hs, Hy.
      apply andb_true_iff in Hs as [Hst Hsr].
      destruct (app sb1 t) as [v1 |] eqn:V1; [| cbn in U1; discriminate].
      destruct (apply_fields serialized_size sb1 None fs') as [vs1 |] eqn:Vs1;
        cbn in U1; [| discriminate].
      destruct (app sb2 t) as [v2 |] eqn:V2; [| cbn in U2; discriminate].
      destruct (apply_fields serialized_size sb2 None fs') as [vs2 |] eqn:Vs2;
        cbn in U2; [| discriminate].
      rewrite <- U1 in U2. injection U2 as -> ->.
      apply in_app_iff in Hy as [Hy | Hy];
        [exact (Ht Hst _ V1 V2 y Hy) | exact (IHrec _ eq_refl eq_refl Hsr Hy)].
    (* A type variable: both give it the type. *)
    - intros x _ d D1 D2 y Hy. destruct Hy as [Hy | []]. injection Hy as <-.
      cbn in D1, D2. now rewrite D1, D2.
    (* Sequences, element types, traits: no type variable. *)
    - intros s sz _ Hs d _ _ y Hy. cbn in Hs. destruct sz; try discriminate Hs;
        cbn in Hy; destruct Hy as [Hy | Hy]; try discriminate; [contradiction |].
      destruct Hy as [Hy | []]; discriminate.
    - intros s _ d _ _ y Hy. destruct Hy as [Hy | []]. discriminate.
    - intros x _ d _ _ y Hy. cbn in Hy. contradiction.
  Qed.
End ApplyInj.

(** A variable of a function parameter's types occurs outside event
    references. *)
Lemma not_event_only (s : signature) (qs : list sig_ty) (r q : sig_ty) (v : sig_var) :
  In (PReference (RFunction qs r)) (sg_params s) -> In q qs -> In v (ty_vars q) ->
  event_only s v = false.
Proof.
  intros Hp Hq Hv. unfold event_only. apply andb_false_iff. right.
  apply negb_false_iff, existsb_exists. exists v.
  split; [| destruct v; apply String.eqb_refl].
  unfold other_vars. apply in_app_iff. left. apply in_flat_map.
  exists (PReference (RFunction qs r)). split; [exact Hp |]. cbn.
  apply in_flat_map. exists q. split; [apply in_app_iff; now left | exact Hv].
Qed.

(** A type of a reference parameter is a parameter type. *)
Lemma ref_param_ty (s : signature) (rk : ref_kind sig_ty) (t : sig_ty) :
  In (PReference rk) (sg_params s) -> In t (ref_kind_tys rk) -> In t (param_tys s).
Proof.
  intros Hp Ht. unfold param_tys. apply in_app_iff. left. apply in_flat_map.
  exists (PReference rk). split; [exact Hp | exact Ht].
Qed.

(** No kind variable occurs in a reference's types, other than a
    function's parameter types, nor in a function parameter's result
    type. *)
Definition no_kind_in_refs (s : signature) : bool :=
  forallb (fun v => match v with VKind _ => false | _ => true end)
    (ref_vars s
     ++ flat_map (fun q => match q with
                           | PReference (RFunction _ r) => ty_vars r
                           | _ => []
                           end) (sg_params s)).

Lemma prim_sigs_no_kind_in_refs :
  forallb (fun p => forallb no_kind_in_refs (prim_sigs p)) all_prims = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sig_var_eqb_type (y : string) (w : sig_var) : sig_var_eqb (VType y) w = true -> w = VType y.
Proof. destruct w; cbn; try discriminate. now intros ->%String.eqb_eq. Qed.

(** The join of kinds depends only on which bounds there are. *)
Lemma kind_join_of_iff defs conforms (L1 L2 : seq_kind -> Prop) (E1 E2 : ty -> Prop) (k : seq_kind) :
  (forall k', L1 k' <-> L2 k') -> (forall u, E1 u <-> E2 u) ->
  kind_join_of defs conforms L1 E1 k -> kind_join_of defs conforms L2 E2 k.
Proof.
  intros HL HE (l & le & Hl & Hle & H). exists l, le.
  split; [intros k'; rewrite Hl; apply HL |]. split; [intros u; rewrite Hle; apply HE | exact H].
Qed.

Section LeastBelow.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.
  Variable inst_result : signature -> subst -> ty -> Prop.

  (** The hypotheses of [joint_least_below]: see there. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  (** As in [JointBelow]: result types grow with their substitution, a
      property of result type inference (2.6.4) for functions of the
      contract. *)
  Hypothesis inst_result_mono : forall g sb1 sb2 r1 r2,
    vars_below sb1 sb2 (fixed_vars g ++ used_vars g) ->
    inst_result g sb1 r1 -> inst_result g sb2 r2 -> subwb r1 r2 = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  (** An instantiation that gives each variable a function parameter's
      types read, other than those the joint fixpoint computes, its
      least value is below every instantiation on them: a type the join
      of its value lower bounds, a size at most the instantiation's, a
      kind the join of its value lower bounds. *)
  Theorem other_below_of (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) :
    simple_params s = true -> no_kind_in_refs s = true ->
    is_instantiation defs conforms serialized_size inst_result sb s args ra ->
    (forall x, In (VType x) (fixed_vars s ++ used_vars s) -> ~ type_fixed s x ->
               ~ In x (result_vars s) ->
               exists t, sb_types sb x = Some t
                         /\ join_of defs conforms (fun u => value_lower s args ra (VType x) (CTy u)) t) ->
    (forall n k k', In (VSize n) (fixed_vars s ++ used_vars s) ->
                    (In n (size_result_vars s) -> size_fixed s n) ->
                    sb_sizes sb n = Some k -> sb_sizes sb' n = Some k' -> (k <= k')%N) ->
    (forall v, In (VKind v) (fixed_vars s ++ used_vars s) -> ~ In (VKind v) (ref_vars s) ->
               exists k, sb_kinds sb v = Some k
                         /\ kind_join_of defs conforms
                              (fun k => value_lower s args ra (VKind v) (CKind k))
                              (fun u => value_lower s args ra (VKind v) (CElem u)) k) ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    other_below sb sb' s.
  Proof.
    intros Hs Hk Hinst Htypes Hsizes Hkinds Hinst' qs r q v Hp Hq Hv Hres.
    assert (HqP : In q (param_tys s))
      by (apply (function_param_tys s qs r q Hp); apply in_app_iff; now left).
    pose proof (param_ty_var s q v HqP Hv) as Hvars.
    pose proof Hinst as ((Has & Hpk & _) & _). pose proof Hinst' as ((Has' & Hpk' & _) & _).
    rewrite Forall_forall in Has, Has'.
    pose proof (value_lower_inst defs conforms serialized_size inst_result conforms_sub_trait
                  sb' s args ra Hinst') as Hlow.
    assert (Hsimple : forall t, In t (param_tys s) -> simple_ty t = true).
    { intros t Ht. unfold simple_params in Hs. rewrite forallb_forall in Hs. exact (Hs t Ht). }
    unfold var_below. destruct v as [y | n | k].
    - (* A type variable: [σ'] gives it a type. *)
      specialize (Has' _ Hvars). cbn in Has'.
      destruct (sb_types sb' y) as [u' |] eqn:U'; [| contradiction].
      (* Fixed by a type argument: both give the argument. *)
      destruct (existsb (fun p => match p with PType z => String.eqb z y | _ => false end)
                  (sg_params s)) eqn:EP.
      { apply existsb_exists in EP as (p & Hp' & Ep).
        destruct p as [| | | z]; try discriminate Ep. apply String.eqb_eq in Ep as ->.
        destruct (Forall2_combine_left _ _ _ _ Hpk Hp') as (b & Hin & [Ho | Ho]);
          [| cbn in Ho; contradiction].
        inversion Ho as [| | ? u Hu]; subst.
        destruct (Forall2_combine _ _ _ _ _ Hpk' Hin) as [Ho' | Ho'];
          [| cbn in Ho'; contradiction].
        inversion Ho' as [| | ? ? Hu']; subst. rewrite U' in Hu'. injection Hu' as <-.
        exists u', u'. split; [exact Hu | split; [reflexivity | apply subwb_refl]]. }
      (* Fixed by a storage or token reference: both give the type
         that substitutes to the declared one. *)
      destruct (existsb (sig_var_eqb (VType y)) (ref_vars s)) eqn:ER.
      { apply existsb_exists in ER as (w & Hw & Ew). apply sig_var_eqb_type in Ew as ->.
        unfold ref_vars in Hw. apply in_flat_map in Hw as (p & Hp' & Hy).
        destruct p as [| rk | |]; cbn in Hy; try contradiction.
        assert (Hsame : forall t d, In t (ref_kind_tys rk) -> In (VType y) (ty_vars t) ->
                          app sb t = Some d -> app sb' t = Some d ->
                          sb_types sb y = sb_types sb' y).
        { intros t d Ht Hy' D D'.
          exact (apply_inj_types serialized_size sb sb' t
                   (Hsimple t (ref_param_ty s rk t Hp' Ht)) d D D' y Hy'). }
        destruct (Forall2_combine_left _ _ _ _ Hpk Hp') as (b & Hin & [Ho | Ho]);
          [inversion Ho |].
        destruct (Forall2_combine _ _ _ _ _ Hpk' Hin) as [Ho' | Ho']; [inversion Ho' |].
        assert (E : sb_types sb y = sb_types sb' y).
        { destruct rk as [t | t1 t2 | | t | t | ps rr]; cbn in Hy; try contradiction;
            destruct b as [| | | rb |]; cbn in Ho, Ho'; try contradiction;
            destruct rb; cbn in Ho, Ho'; try contradiction.
          - exact (Hsame t _ (or_introl eq_refl) Hy Ho Ho').
          - destruct Ho as [D1 D2], Ho' as [D1' D2'].
            apply in_app_iff in Hy as [Hy | Hy];
              [exact (Hsame t1 _ (or_introl eq_refl) Hy D1 D1')
              | exact (Hsame t2 _ (or_intror (or_introl eq_refl)) Hy D2 D2')].
          - exact (Hsame t _ (or_introl eq_refl) Hy Ho Ho'). }
        rewrite U' in E. exists u', u'. split; [exact E | split; [reflexivity | apply subwb_refl]]. }
      (* Otherwise not fixed: the join of its value lower bounds. *)
      assert (Hnf : ~ type_fixed s y).
      { intros [HP | [HR | HE]].
        - assert (existsb (fun p => match p with PType z => String.eqb z y | _ => false end)
                    (sg_params s) = true)
            by (apply existsb_exists; exists (PType y); split; [exact HP | apply String.eqb_refl]).
          congruence.
        - assert (existsb (sig_var_eqb (VType y)) (ref_vars s) = true)
            by (apply existsb_exists; exists (VType y); split; [exact HR | apply String.eqb_refl]).
          congruence.
        - rewrite (not_event_only s qs r q _ Hp Hq Hv) in HE. discriminate. }
      destruct (Htypes y Hvars Hnf (fun H => Hnf (Hres H))) as (t & Ht & (l & Hl & Hj)).
      exists t, u'. split; [exact Ht | split; [reflexivity |]].
      destruct Hj as [[_ ->] | [_ Hj]]; [cbn [subwb]; apply orb_true_r |].
      apply (join_least_w defs conforms l t Hj). apply Forall_forall. intros u Hu.
      apply Hl in Hu. destruct (Hlow _ _ Hu) as (u'' & U'' & Hle).
      rewrite U' in U''. injection U'' as <-. exact Hle.
    - (* A size variable: the smallest of any instantiation. *)
      specialize (Has _ Hvars). specialize (Has' _ Hvars). cbn in Has, Has'.
      destruct (sb_sizes sb n) as [k1 |] eqn:E1; [| contradiction].
      destruct (sb_sizes sb' n) as [k2 |] eqn:E2; [| contradiction].
      exists k1, k2. split; [reflexivity | split; [reflexivity |]].
      exact (Hsizes n k1 k2 Hvars Hres E1 E2).
    - (* A kind variable: the join of its value lower bounds. *)
      unfold no_kind_in_refs in Hk. rewrite forallb_forall in Hk.
      assert (Hnr : ~ In (VKind k) (ref_vars s))
        by (intros H; specialize (Hk _ (proj2 (in_app_iff _ _ _) (or_introl H))); discriminate).
      destruct (Hkinds k Hvars Hnr) as (kk & K & Hj).
      specialize (Has' _ Hvars). cbn in Has'.
      destruct (sb_kinds sb' k) as [k2 |] eqn:K2; [| contradiction].
      exists kk, k2. split; [exact K | split; [reflexivity |]].
      refine (kind_join_below defs conforms _ _ kk k2 Hj _ _).
      + intros k' Hk'.
        destruct (Hlow _ _ Hk') as (k'' & E & Hle). rewrite K2 in E. injection E as <-.
        exact Hle.
      + intros u Hu.
        destruct (Hlow _ _ Hu) as (k'' & E & Hle). rewrite K2 in E. injection E as <-.
        exact Hle.
  Qed.

  (** No kind variable occurs in a function parameter's result type, so
      a function argument gives no bound on one. *)
  Lemma fun_lower_no_kind (sb : subst) (s : signature) (args : list arg) (v : string) (c : comp) :
    no_kind_in_refs s = true ->
    ~ fun_lower defs conforms serialized_size inst_result sb s args (VKind v) c.
  Proof.
    intros Hk (qs' & r' & g & Hin & qs1 & fixed & ra' & sb'' & rt & _ & _ & _ & _ & Hpos).
    unfold no_kind_in_refs in Hk. rewrite forallb_forall in Hk.
    apply positions_vars in Hpos.
    assert (Hin' : In (VKind v) (flat_map (fun q => match q with
                                                    | PReference (RFunction _ r) => ty_vars r
                                                    | _ => []
                                                    end) (sg_params s))).
    { apply in_flat_map. exists (PReference (RFunction qs' r')).
      split; [exact (in_combine_l _ _ _ _ Hin) | exact Hpos]. }
    specialize (Hk _ (proj2 (in_app_iff _ _ _) (or_intror Hin'))). discriminate.
  Qed.

  (** The least instantiation is below every instantiation on the
      variables of function parameters' types the joint fixpoint does
      not compute. *)
  Theorem least_other_below (sb sb' : subst) (s : signature) (args : list arg)
      (ra : option rest_args) :
    simple_params s = true -> no_kind_in_refs s = true ->
    least defs conforms serialized_size inst_result sb s args ra ->
    is_instantiation defs conforms serialized_size inst_result sb' s args ra ->
    other_below sb sb' s.
  Proof.
    intros Hs Hk ((Hinst & Htypes & Hsizes & Hkinds) & _) Hinst'.
    apply (other_below_of sb sb' s args ra Hs Hk Hinst); [| | | exact Hinst'].
    - intros x Hx Hnf Hnr. destruct (Htypes x Hx Hnf) as (t & Ht & [[Hr _] | [_ Hj]]);
        [contradiction | now exists t].
    - intros n k k' Hn _ E E'. exact (Hsizes n k E Hn sb' k' Hinst' E').
    - intros v Hv Hnr. destruct (Hkinds v Hv Hnr) as (k & K & Hj). exists k. split; [exact K |].
      refine (kind_join_of_iff defs conforms _ _ _ _ k _ _ Hj); intros w;
        (split; [intros [H | H]; [exact H | destruct (fun_lower_no_kind sb s args v _ Hk H)]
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
    destruct Hl as ((_ & Htypes & _) & _).
    destruct (Htypes x (result_var_var s x Hx) Hnf) as (t & Ht & [[_ Hj] | [Hn _]]);
      [| contradiction].
    destruct (joint_least_below defs conforms serialized_size inst_result conforms_sub_trait
                inst_result_mono sb sb' s args ra x t Hs Hfs Ho Hinst' Hj Hx Hnf)
      as (u' & U' & Hle).
    exists t, u'. auto.
  Qed.
End LeastBelow.
