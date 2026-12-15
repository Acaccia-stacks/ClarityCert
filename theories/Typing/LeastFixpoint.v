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
