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
    (* An element type or a trait: no variable position. *)
    - intros s u d _ _ v c Hin. cbn in Hin. contradiction.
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

(** [σ1] is below [σ2] on the variables of [t]. *)
Definition subst_below (sb1 sb2 : subst) (t : sig_ty) : Prop :=
  forall v, In v (ty_vars t) ->
    match v with
    | VType x => exists u1 u2, sb_types sb1 x = Some u1 /\ sb_types sb2 x = Some u2
                               /\ subwb u1 u2 = true
    | VSize n => exists k1 k2, sb_sizes sb1 n = Some k1 /\ sb_sizes sb2 n = Some k2
                               /\ (k1 <= k2)%N
    | VKind s => exists k1 k2, sb_kinds sb1 s = Some k1 /\ sb_kinds sb2 s = Some k2
                               /\ kind_lew k1 k2 = true
    end.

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
      unfold subst_below in Hb. rewrite ty_vars_tuple in Hb.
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
