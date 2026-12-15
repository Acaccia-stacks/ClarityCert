(** * The least instantiation at smaller sizes

    Lowering sizes keeps an instantiation one, in the order of sizes
    [≤s] ([subsb], [Typing.Subtyping]): an instantiation whose sizes are
    lowered, still above the arguments', is still an instantiation, and
    a definition named as a function argument at smaller types has a
    least instantiation below the one at larger types. The least
    instantiation's sizes are the smallest of any instantiation (2.6.2)
    through this; the decision procedure's completeness uses it
    ([Typing.LeastDecide]). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types
  Typing.Subtyping
  Primitives.Signatures
  Typing.Instantiation
  Typing.InstantiationDecide.

(** ** Substitution and positions in the size order

    A substitution below another in [≤s] gives each parameter type a
    type below ([apply_below_s]); and two arguments in [≤s] have, at the
    positions of a parameter type, the same variables with components in
    order ([positions_s]). *)

(** Kinds in the order of their sequences at one bound, by sizes: each
    kind other than a list kind only below itself, and [(list _ T)] below
    [(list _ U)] when [T ≤s U]. *)
Definition kind_les (k k' : seq_kind) : bool :=
  subsb (seq_ty k (SLit 0)) (seq_ty k' (SLit 0)).

Lemma kind_les_refl (k : seq_kind) : kind_les k k = true.
Proof. apply subsb_refl. Qed.

Lemma kind_les_inv (k1 k2 : seq_kind) :
  kind_les k1 k2 = true ->
  (k1 = k2 /\ forall e, k1 <> KList e)
  \/ exists e1 e2, k1 = KList e1 /\ k2 = KList e2 /\ subsb e1 e2 = true.
Proof.
  unfold kind_les. intros H.
  destruct k1 as [| | | e1], k2 as [| | | e2]; cbn [seq_ty] in H;
    cbn [subsb] in H; apply orb_true_iff in H as [H | H];
    try (apply ty_eqb_true in H; discriminate H); try discriminate H;
    try (left; split; [reflexivity | discriminate]).
  - right. apply ty_eqb_true in H. injection H as <-. exists e1, e1.
    split; [reflexivity | split; [reflexivity | apply subsb_refl]].
  - right. apply andb_prop in H as [_ H]. eauto.
Qed.

Lemma kind_les_seq (k1 k2 : seq_kind) (a1 a2 : N) :
  kind_les k1 k2 = true -> (a1 <= a2)%N ->
  subsb (seq_ty k1 (SLit a1)) (seq_ty k2 (SLit a2)) = true.
Proof.
  intros Hk Ha. destruct (kind_les_inv k1 k2 Hk) as [[<- _] | (e1 & e2 & -> & -> & He)].
  - destruct k1; cbn [seq_ty];
      [apply subsb_buff | apply subsb_ascii | apply subsb_utf8 | apply subsb_list]; auto.
    apply subsb_refl.
  - cbn [seq_ty]. now apply subsb_list.
Qed.

Lemma kind_les_elem (k1 k2 : seq_kind) :
  kind_les k1 k2 = true -> subsb (elem_ty k1) (elem_ty k2) = true.
Proof.
  intros Hk. destruct (kind_les_inv k1 k2 Hk) as [[<- _] | (e1 & e2 & -> & -> & He)].
  - apply subsb_refl.
  - exact He.
Qed.

(** [σ1] is below [σ2] on the variable [v] in sizes: a type [≤s]-below,
    a size at most, or a kind below, both assigned. *)
Definition var_below_s (sb1 sb2 : subst) (v : sig_var) : Prop :=
  match v with
  | VType x => exists u1 u2, sb_types sb1 x = Some u1 /\ sb_types sb2 x = Some u2
                             /\ subsb u1 u2 = true
  | VSize n => exists k1 k2, sb_sizes sb1 n = Some k1 /\ sb_sizes sb2 n = Some k2
                             /\ (k1 <= k2)%N
  | VKind s => exists k1 k2, sb_kinds sb1 s = Some k1 /\ sb_kinds sb2 s = Some k2
                             /\ kind_les k1 k2 = true
  end.

Section MonotoneS.
  Variable serialized_size : ty -> N.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  Theorem apply_below_s (sb1 sb2 : subst) (t : sig_ty) :
    simple_ty t = true -> (forall v, In v (ty_vars t) -> var_below_s sb1 sb2 v) ->
    exists u1 u2, app sb1 t = Some u1 /\ app sb2 t = Some u2 /\ subsb u1 u2 = true.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true -> (forall v, In v (ty_vars t) -> var_below_s sb1 sb2 v) ->
                       exists u1 u2, app sb1 t = Some u1 /\ app sb2 t = Some u2
                                     /\ subsb u1 u2 = true)
             (fun _ => True)); try (intros; exact I).
    (* No variable: the same type. *)
    1-5: intros _ _; eexists _, _; split; [reflexivity | split; [reflexivity | apply subsb_refl]].
    (* Buffers and strings: a numeral bound, or the variable's sizes. *)
    1-3: intros sz _ Hs Hb; cbn in Hs; destruct sz as [l | x | | | |]; try discriminate Hs;
         [ eexists _, _; split; [reflexivity | split; [reflexivity | apply subsb_refl]]
         | destruct (Hb (VSize x)) as (k1 & k2 & E1 & E2 & Hk); [now left |];
           eexists _, _; split; [cbn; now rewrite E1 | split; [cbn; now rewrite E2 |]];
           first [apply subsb_buff | apply subsb_ascii | apply subsb_utf8]; exact Hk ].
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
      now apply subsb_list.
    - intros t IH Hs Hb. cbn [simple_ty] in Hs.
      destruct (IH Hs Hb) as (e1 & e2 & E1 & E2 & He).
      exists (TOptional e1), (TOptional e2).
      split; [rewrite app_optional, E1; reflexivity |].
      split; [rewrite app_optional, E2; reflexivity |].
      now apply subsb_optional.
    - intros t1 t2 IH1 IH2 Hs Hb. cbn [simple_ty] in Hs. apply andb_true_iff in Hs as [Hs1 Hs2].
      destruct (IH1 Hs1) as (e1 & f1 & E1 & F1 & He1).
      { intros v Hv. apply Hb. rewrite ty_vars_response. apply in_app_iff. now left. }
      destruct (IH2 Hs2) as (e2 & f2 & E2 & F2 & He2).
      { intros v Hv. apply Hb. rewrite ty_vars_response. apply in_app_iff. now right. }
      exists (TResponse e1 e2), (TResponse f1 f2).
      split; [rewrite app_response, E1, E2; reflexivity |].
      split; [rewrite app_response, F1, F2; reflexivity |].
      now apply subsb_response.
    (* Tuples: field by field. *)
    - intros fs IH Hs Hb. rewrite simple_ty_tuple in Hs. rewrite ty_vars_tuple in Hb.
      cut (exists us1 us2, apply_fields serialized_size sb1 None fs = Some us1
                           /\ apply_fields serialized_size sb2 None fs = Some us2
                           /\ fields_forall2b subsb us1 us2 = true).
      { intros (us1 & us2 & E1 & E2 & Hf). exists (TTuple us1), (TTuple us2).
        split; [rewrite app_tuple, E1; reflexivity |].
        split; [rewrite app_tuple, E2; reflexivity |].
        now apply subsb_tuple. }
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
      now apply kind_les_seq.
    (* An element type: the element types of the two kinds. *)
    - intros s _ Hb. destruct (Hb (VKind s)) as (k1 & k2 & K1 & K2 & Hk); [now left |].
      exists (elem_ty k1), (elem_ty k2). cbn. rewrite K1, K2.
      split; [reflexivity | split; [reflexivity | now apply kind_les_elem]].
    (* A trait: the same type. *)
    - intros x _ _. eexists _, _. split; [reflexivity | split; [reflexivity | apply subsb_refl]].
  Qed.
End MonotoneS.

(** Two components in order: types and element types in [≤s], sizes at
    most, kinds in [kind_les]. *)
Definition comp_les (c1 c2 : comp) : Prop :=
  match c1, c2 with
  | CTy u1, CTy u2 | CElem u1, CElem u2 => subsb u1 u2 = true
  | CSize k1, CSize k2 => (k1 <= k2)%N
  | CKind k1, CKind k2 => kind_les k1 k2 = true
  | _, _ => False
  end.

(** Two lists of positions in order: the same variables, components in
    order. *)
Definition positions_les (l1 l2 : list (sig_var * comp)) : Prop :=
  Forall2 (fun vc1 vc2 => fst vc1 = fst vc2 /\ comp_les (snd vc1) (snd vc2)) l1 l2.

Lemma comp_les_refl (c : comp) : comp_les c c.
Proof. destruct c; cbn; [apply subsb_refl | lia | apply kind_les_refl | apply subsb_refl]. Qed.

Lemma positions_les_refl (l : list (sig_var * comp)) : positions_les l l.
Proof. induction l; constructor; [split; [reflexivity | apply comp_les_refl] | assumption]. Qed.

Lemma positions_les_app l1 l2 l1' l2' :
  positions_les l1 l2 -> positions_les l1' l2' -> positions_les (l1 ++ l1') (l2 ++ l2').
Proof. apply Forall2_app. Qed.

Lemma size_positions_les (n : sig_size) (k1 k2 : N) :
  (k1 <= k2)%N -> positions_les (size_positions n k1) (size_positions n k2).
Proof. intros H. destruct n; cbn; repeat constructor; cbn; auto. Qed.

(** Two types in [≤s] are the same, or have the same shape, with
    numeral bounds in order and components in [≤s]. *)
Lemma subsb_cases (a1 a2 : ty) :
  subsb a1 a2 = true ->
  a1 = a2
  \/ (exists n m, a1 = TBuff (SLit n) /\ a2 = TBuff (SLit m) /\ (n <= m)%N)
  \/ (exists n m, a1 = TAscii (SLit n) /\ a2 = TAscii (SLit m) /\ (n <= m)%N)
  \/ (exists n m, a1 = TUtf8 (SLit n) /\ a2 = TUtf8 (SLit m) /\ (n <= m)%N)
  \/ (exists n m e E, a1 = TList (SLit n) e /\ a2 = TList (SLit m) E /\ (n <= m)%N
                      /\ subsb e E = true)
  \/ (exists e E, a1 = TOptional e /\ a2 = TOptional E /\ subsb e E = true)
  \/ (exists e1 e2 E1 E2, a1 = TResponse e1 e2 /\ a2 = TResponse E1 E2
                          /\ subsb e1 E1 = true /\ subsb e2 E2 = true)
  \/ (exists gs Us, a1 = TTuple gs /\ a2 = TTuple Us /\ fields_forall2b subsb gs Us = true).
Proof.
  intros H. destruct (ty_eq_dec a1 a2) as [-> | Hne]; [now left | right].
  destruct a1; repeat match goal with n : size |- _ => destruct n end;
    try (exfalso; apply Hne; cbn [subsb] in H; rewrite orb_false_r in H;
         now apply ty_eqb_true in H).
  - destruct (s_above_buff _ _ H) as (m & -> & Hm). left. eauto.
  - destruct (s_above_ascii _ _ H) as (m & -> & Hm). right; left. eauto.
  - destruct (s_above_utf8 _ _ H) as (m & -> & Hm). do 2 right; left. eauto.
  - destruct (s_above_list _ _ _ H) as (m & E & -> & Hm & He). do 3 right; left.
    exists n, m, a1, E. auto.
  - destruct (s_above_optional _ _ H) as (E & -> & He). do 4 right; left. eauto.
  - destruct (s_above_response _ _ _ H) as (E1 & E2 & -> & H1 & H2). do 5 right; left.
    exists a1_1, a1_2, E1, E2. auto.
  - destruct (s_above_tuple _ _ H) as (Us & -> & Hf). do 6 right. eauto.
Qed.

(** Splits [a1 ≤s a2] into its cases, the same type closing the goal. *)
Local Ltac split_s a1 a2 H :=
  destruct (subsb_cases a1 a2 H)
    as [-> | [(n & m & -> & -> & Hnm) | [(n & m & -> & -> & Hnm) | [(n & m & -> & -> & Hnm)
       | [(n & m & e & E & -> & -> & Hnm & He) | [(e & E & -> & -> & He)
       | [(e1 & e2 & E1 & E2 & -> & -> & H1 & H2) | (gs & Us & -> & -> & Hf)]]]]]]];
  [apply positions_les_refl | ..].

Theorem positions_s (t : sig_ty) :
  forall a1 a2, subsb a1 a2 = true -> positions_les (positions t a1) (positions t a2).
Proof.
  revert t.
  apply (sig_ty_size_ind
           (fun t => forall a1 a2, subsb a1 a2 = true ->
                     positions_les (positions t a1) (positions t a2))
           (fun _ => True)); try (intros; exact I).
  (* No variable position. *)
  1-5: intros a1 a2 _; cbn; apply Forall2_nil.
  (* Buffers and strings: the bounds of the same shape, or nothing. *)
  1-3: intros sz _ a1 a2 H; split_s a1 a2 H; cbn [positions]; try apply Forall2_nil;
       apply size_positions_les; exact Hnm.
  (* Lists: the bound and the element type. *)
  - intros sz t _ IH a1 a2 H. split_s a1 a2 H; cbn [positions]; try apply Forall2_nil.
    apply positions_les_app; [apply size_positions_les; exact Hnm | exact (IH _ _ He)].
  - intros t IH a1 a2 H. split_s a1 a2 H; cbn [positions]; try apply Forall2_nil.
    exact (IH _ _ He).
  - intros t1 t2 IH1 IH2 a1 a2 H. split_s a1 a2 H; cbn [positions]; try apply Forall2_nil.
    apply positions_les_app; [exact (IH1 _ _ H1) | exact (IH2 _ _ H2)].
  (* Tuples: field by field. *)
  - intros fs IH a1 a2 H. split_s a1 a2 H; try rewrite !positions_tuple;
      cbn [positions]; try apply Forall2_nil.
    clear H. revert gs Us Hf.
    induction IH as [| [x t] fs' Ht _ IHrec]; intros gs Us Hf; [apply Forall2_nil |].
    destruct gs as [| [y g] gs'], Us as [| [z u] Us']; try discriminate Hf;
      [apply Forall2_nil |].
    rewrite fields_forall2b_cons in Hf.
    apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [_ Hg].
    cbn [positions_fields]. apply positions_les_app; [exact (Ht _ _ Hg) | exact (IHrec _ _ Hrest)].
  (* A type variable: the arguments themselves. *)
  - intros x a1 a2 H. cbn.
    apply Forall2_cons; [split; [reflexivity | exact H] | apply Forall2_nil].
  (* A sequence of a kind variable: the kinds and the bounds. *)
  - intros s sz _ a1 a2 H. split_s a1 a2 H; cbn [positions as_seq]; try apply Forall2_nil.
    all: apply Forall2_cons; [| apply size_positions_les; exact Hnm].
    all: split; [reflexivity | cbn [snd comp_les]].
    all: first [ apply kind_les_refl
               | unfold kind_les; cbn [seq_ty]; apply subsb_list; [lia | exact He] ].
  (* An element type: the arguments themselves. *)
  - intros s a1 a2 H. cbn.
    apply Forall2_cons; [split; [reflexivity | exact H] | apply Forall2_nil].
  (* A trait: no variable position. *)
  - intros x a1 a2 _. cbn. apply Forall2_nil.
Qed.

(** [S[N]] against [(list 1 (buff 2))] and [(list 3 (buff 4))], the first
    [≤s]-below the second: [S] has [(list _ (buff 2))] and
    [(list _ (buff 4))], [N] has [1] and [3]. *)
Example positions_s_example :
  let t := SgSeq "S" (SzVar "N") in
  positions t (TList (SLit 1) (TBuff (SLit 2)))
  = [(VKind "S", CKind (KList (TBuff (SLit 2)))); (VSize "N", CSize 1)]
  /\ positions t (TList (SLit 3) (TBuff (SLit 4)))
     = [(VKind "S", CKind (KList (TBuff (SLit 4)))); (VSize "N", CSize 3)]
  /\ kind_les (KList (TBuff (SLit 2))) (KList (TBuff (SLit 4))) = true.
Proof. repeat split. Qed.

(** ** [type(ai) <: Pi[σ]] at a substitution above the argument

    The condition of a value parameter, [type(ai) <: Pi[σ]] (2.6.2),
    holds at [σ1] when it holds at [σ2] and [σ1] gives each variable of
    [Pi] something above what [type(ai)] has at its positions
    ([sub_param_above]): a type above, a size at least, a kind above, a
    kind whose element type is above. [σ2] only tells the argument's
    shape: it is [never], or has [Pi]'s shape wherever [Pi] has no
    variable. This is
    what keeps an instantiation one when its sizes are lowered to the
    arguments'. *)

Section SubParam.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** A contract that conforms to [X] conforms to every sub-trait of
      [X]: [subtypeb_spec] needs it to read an argument's fit as a rule
      at the head, by its shape. It is a hypothesis because [conforms]
      is a parameter, which the host provides ([Host.Abi]); it holds of
      the conformance rule of value layer 5.2. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).

  (** Kinds in the order of their sequences: a list kind below a list
      kind whose element type is above, any other kind only below
      itself. *)
  Definition kind_sub (k k' : seq_kind) : Prop :=
    match k, k' with
    | KList e, KList e' => subtype defs conforms e e'
    | _, _ => k = k'
    end.

  (** [σ] gives [v] something above [c]: a type above a type, a size at
      least a size, a kind above a kind, or a kind whose element type is
      above an element bound. *)
  Definition comp_sub (sb : subst) (v : sig_var) (c : comp) : Prop :=
    match v, c with
    | VType x, CTy w => exists u, sb_types sb x = Some u /\ subtype defs conforms w u
    | VSize n, CSize j => exists m, sb_sizes sb n = Some m /\ (j <= m)%N
    | VKind s, CKind k => exists k', sb_kinds sb s = Some k' /\ kind_sub k k'
    | VKind s, CElem w =>
        exists k', sb_kinds sb s = Some k' /\ subtype defs conforms w (elem_ty k')
    | _, _ => False
    end.

  Lemma seq_sub (k k' : seq_kind) (n m : N) :
    kind_sub k k' -> (n <= m)%N ->
    subtype defs conforms (seq_ty k (SLit n)) (seq_ty k' (SLit m)).
  Proof.
    intros Hk Hnm.
    destruct k as [| | | e], k' as [| | | e']; cbn [kind_sub seq_ty] in *; try discriminate Hk;
      [apply ST_buff | apply ST_ascii | apply ST_utf8 | apply ST_list]; assumption.
  Qed.

  (** A simple parameter type whose variables [σ] all assigns has a type
      under [σ]. *)
  Lemma apply_defined (sb : subst) (t : sig_ty) :
    simple_ty t = true -> (forall v, In v (ty_vars t) -> assigned sb v) ->
    exists u, app sb t = Some u.
  Proof.
    intros Hs Ha. destruct (apply_below_s serialized_size sb sb t Hs) as (u & _ & E & _ & _);
      [| now exists u].
    intros v Hv. specialize (Ha v Hv). destruct v as [x | x | x]; cbn [assigned var_below_s] in Ha |- *.
    - destruct (sb_types sb x) as [u |]; [| now destruct Ha].
      exists u, u. split; [reflexivity | split; [reflexivity | apply subsb_refl]].
    - destruct (sb_sizes sb x) as [k |]; [| now destruct Ha].
      exists k, k. split; [reflexivity | split; [reflexivity | lia]].
    - destruct (sb_kinds sb x) as [k |]; [| now destruct Ha].
      exists k, k. split; [reflexivity | split; [reflexivity | apply kind_les_refl]].
  Qed.

  (** Below a type with a rule at the head, a type other than [never]
      has its shape, with a bound at most and components below. *)
  Lemma b_below_buff (m : N) (r : ty) :
    subtypeb defs conforms r (TBuff (SLit m)) = true -> is_never r = false ->
    exists n, r = TBuff (SLit n) /\ (n <= m)%N.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
    - eexists. split; [reflexivity | now apply N.leb_le].
  Qed.

  Lemma b_below_ascii (m : N) (r : ty) :
    subtypeb defs conforms r (TAscii (SLit m)) = true -> is_never r = false ->
    exists n, r = TAscii (SLit n) /\ (n <= m)%N.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
    - eexists. split; [reflexivity | now apply N.leb_le].
  Qed.

  Lemma b_below_utf8 (m : N) (r : ty) :
    subtypeb defs conforms r (TUtf8 (SLit m)) = true -> is_never r = false ->
    exists n, r = TUtf8 (SLit n) /\ (n <= m)%N.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as ->. exists m. split; [reflexivity | lia].
    - eexists. split; [reflexivity | now apply N.leb_le].
  Qed.

  Lemma b_below_list (m : N) (E r : ty) :
    subtypeb defs conforms r (TList (SLit m) E) = true -> is_never r = false ->
    exists n e, r = TList (SLit n) e /\ (n <= m)%N /\ subtypeb defs conforms e E = true.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as -> ->.
      exists m, E. split; [reflexivity | split; [lia | apply subtypeb_refl]].
    - apply andb_prop in H as [Hn H]. eexists _, _.
      split; [reflexivity | split; [now apply N.leb_le | exact H]].
  Qed.

  Lemma b_below_optional (E r : ty) :
    subtypeb defs conforms r (TOptional E) = true -> is_never r = false ->
    exists e, r = TOptional e /\ subtypeb defs conforms e E = true.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as ->.
      exists E. split; [reflexivity | apply subtypeb_refl].
    - eauto.
  Qed.

  Lemma b_below_response (E1 E2 r : ty) :
    subtypeb defs conforms r (TResponse E1 E2) = true -> is_never r = false ->
    exists e1 e2, r = TResponse e1 e2 /\ subtypeb defs conforms e1 E1 = true
                  /\ subtypeb defs conforms e2 E2 = true.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as -> ->.
      exists E1, E2. split; [reflexivity | split; apply subtypeb_refl].
    - apply andb_prop in H as [H1 H2]. eauto.
  Qed.

  Lemma b_below_tuple (Us : list (string * ty)) (r : ty) :
    subtypeb defs conforms r (TTuple Us) = true -> is_never r = false ->
    exists gs, r = TTuple gs /\ fields_forall2b (subtypeb defs conforms) gs Us = true.
  Proof.
    intros H Hnv. destruct r; repeat match goal with n : size |- _ => destruct n end;
      cbn [subtypeb] in H; apply orb_true_iff in H as [H | H];
      try (apply ty_eqb_true in H; discriminate H); try discriminate H; try discriminate Hnv.
    - apply ty_eqb_true in H. injection H as ->.
      exists Us. split; [reflexivity | apply fields_forall2b_refl, subtypeb_refl].
    - eauto.
  Qed.

  Lemma b_below_seq (k2 : seq_kind) (m : N) (r : ty) :
    subtypeb defs conforms r (seq_ty k2 (SLit m)) = true -> is_never r = false ->
    exists k n, r = seq_ty k (SLit n) /\ (n <= m)%N.
  Proof.
    intros H Hnv. destruct k2 as [| | | E]; cbn [seq_ty] in H.
    - destruct (b_below_buff m r H Hnv) as (n & -> & Hn). now exists KBuff, n.
    - destruct (b_below_ascii m r H Hnv) as (n & -> & Hn). now exists KAscii, n.
    - destruct (b_below_utf8 m r H Hnv) as (n & -> & Hn). now exists KUtf8, n.
    - destruct (b_below_list m E r H Hnv) as (n & e & -> & Hn & _). now exists (KList e), n.
  Qed.

  (** [never] is below whatever [t] is under [σ]. *)
  Local Ltac never_case a Hs Has :=
    destruct (is_never a) eqn:En;
    [ destruct a; try discriminate En;
      lazymatch goal with
      | |- exists u1, apply_ty _ _ _ ?T = Some u1 /\ _ =>
          let u1 := fresh "u1" in
          let E1 := fresh "E1" in
          destruct (apply_defined _ T Hs Has) as (u1 & E1);
          exists u1; split; [exact E1 | apply ST_never]
      end
    | ].

  (** A size of [t] under [σ1]: a numeral, or what [σ1] gives a size
      variable, at least what [a] has at its position. *)
  Lemma size_above (sb1 sb2 : subst) (sz : sig_size) (n m : N) (l : list (sig_var * comp)) :
    simple_size sz = true -> eval_size serialized_size sb2 None sz = Some m -> (n <= m)%N ->
    (forall v c, In (v, c) (size_positions sz n ++ l) -> comp_sub sb1 v c) ->
    exists m1, eval_size serialized_size sb1 None sz = Some m1 /\ (n <= m1)%N.
  Proof.
    intros Hsz Em Hn Hpos. destruct sz as [k | x | | | |]; try discriminate Hsz.
    - cbn in Em. injection Em as <-. exists k. split; [reflexivity | exact Hn].
    - destruct (Hpos (VSize x) (CSize n)) as (m1 & M1 & Hm1); [cbn; now left |].
      exists m1. split; [cbn; now rewrite M1 | exact Hm1].
  Qed.

  Theorem sub_param_above_b (sb1 sb2 : subst) (t : sig_ty) :
    simple_ty t = true ->
    forall a u2, app sb2 t = Some u2 -> subtypeb defs conforms a u2 = true ->
    (forall v, In v (ty_vars t) -> assigned sb1 v) ->
    (forall v c, In (v, c) (positions t a) -> comp_sub sb1 v c) ->
    exists u1, app sb1 t = Some u1 /\ subtype defs conforms a u1.
  Proof.
    revert t.
    apply (sig_ty_size_ind
             (fun t => simple_ty t = true ->
                       forall a u2, app sb2 t = Some u2 -> subtypeb defs conforms a u2 = true ->
                       (forall v, In v (ty_vars t) -> assigned sb1 v) ->
                       (forall v c, In (v, c) (positions t a) -> comp_sub sb1 v c) ->
                       exists u1, app sb1 t = Some u1 /\ subtype defs conforms a u1)
             (fun _ => True)); try (intros; exact I).
    (* No variable: the same type. *)
    1-5: intros _ a u2 Hu2 Hsub _ _; exists u2; split; [exact Hu2 | now apply subtypeb_sound].
    (* Buffers and strings: the bound under [σ1] is at least [a]'s. *)
    1-3: intros sz _ Hs a u2 Hu2 Hsub Has Hpos; never_case a Hs Has;
         first [rewrite app_buff in Hu2 | rewrite app_ascii in Hu2 | rewrite app_utf8 in Hu2];
         destruct (eval_size serialized_size sb2 None sz) as [m |] eqn:Em;
         cbn in Hu2; [| discriminate]; injection Hu2 as <-;
         first [ destruct (b_below_buff _ _ Hsub En) as (n & -> & Hn)
               | destruct (b_below_ascii _ _ Hsub En) as (n & -> & Hn)
               | destruct (b_below_utf8 _ _ Hsub En) as (n & -> & Hn) ];
         destruct (size_above sb1 sb2 sz n m [] Hs Em Hn) as (m1 & M1 & Hm1);
         [ rewrite app_nil_r; exact Hpos |];
         eexists; (split; [first [rewrite app_buff | rewrite app_ascii | rewrite app_utf8];
                           rewrite M1; reflexivity |]);
         first [apply ST_buff | apply ST_ascii | apply ST_utf8]; exact Hm1.
    (* Lists: the bound, and the element type by induction. *)
    - intros sz t _ IH Hs a u2 Hu2 Hsub Has Hpos. never_case a Hs Has.
      cbn [simple_ty] in Hs. apply andb_true_iff in Hs as [Hsz Ht].
      rewrite app_list in Hu2.
      destruct (eval_size serialized_size sb2 None sz) as [m |] eqn:Em,
        (app sb2 t) as [w |] eqn:Ew; cbn in Hu2; try discriminate.
      injection Hu2 as <-. destruct (b_below_list _ _ _ Hsub En) as (n & e & -> & Hn & He).
      destruct (IH Ht e w eq_refl He) as (e1 & E1 & He1).
      { intros v Hv. apply Has. rewrite ty_vars_list. apply in_app_iff. now right. }
      { intros v c Hin. apply Hpos. cbn [positions]. apply in_app_iff. now right. }
      destruct (size_above sb1 sb2 sz n m (positions t e) Hsz Em Hn Hpos) as (m1 & M1 & Hm1).
      exists (TList (SLit m1) e1). split; [rewrite app_list, M1, E1; reflexivity |].
      now apply ST_list.
    - intros t IH Hs a u2 Hu2 Hsub Has Hpos. never_case a Hs Has.
      cbn [simple_ty] in Hs. rewrite app_optional in Hu2.
      destruct (app sb2 t) as [w |] eqn:Ew; cbn in Hu2; [| discriminate]. injection Hu2 as <-.
      destruct (b_below_optional _ _ Hsub En) as (e & -> & He).
      destruct (IH Hs e w eq_refl He Has Hpos) as (e1 & E1 & He1).
      exists (TOptional e1). split; [rewrite app_optional, E1; reflexivity | now apply ST_optional].
    - intros t1 t2 IH1 IH2 Hs a u2 Hu2 Hsub Has Hpos. never_case a Hs Has.
      cbn [simple_ty] in Hs. apply andb_true_iff in Hs as [Hs1 Hs2].
      rewrite app_response in Hu2.
      destruct (app sb2 t1) as [w1 |] eqn:Ew1, (app sb2 t2) as [w2 |] eqn:Ew2;
        cbn in Hu2; try discriminate.
      injection Hu2 as <-. destruct (b_below_response _ _ _ Hsub En) as (e1 & e2 & -> & H1 & H2).
      destruct (IH1 Hs1 e1 w1 eq_refl H1) as (f1 & F1 & Hf1).
      { intros v Hv. apply Has. rewrite ty_vars_response. apply in_app_iff. now left. }
      { intros v c Hin. apply Hpos. cbn [positions]. apply in_app_iff. now left. }
      destruct (IH2 Hs2 e2 w2 eq_refl H2) as (f2 & F2 & Hf2).
      { intros v Hv. apply Has. rewrite ty_vars_response. apply in_app_iff. now right. }
      { intros v c Hin. apply Hpos. cbn [positions]. apply in_app_iff. now right. }
      exists (TResponse f1 f2). split; [rewrite app_response, F1, F2; reflexivity |].
      now apply ST_response.
    (* Tuples: field by field. *)
    - intros fs IH Hs a u2 Hu2 Hsub Has Hpos. never_case a Hs Has.
      rewrite simple_ty_tuple in Hs. rewrite ty_vars_tuple in Has. rewrite app_tuple in Hu2.
      destruct (apply_fields serialized_size sb2 None fs) as [us |] eqn:Eus;
        cbn in Hu2; [| discriminate].
      injection Hu2 as <-. destruct (b_below_tuple _ _ Hsub En) as (gs & -> & Hf).
      rewrite positions_tuple in Hpos.
      cut (exists us1, apply_fields serialized_size sb1 None fs = Some us1
                       /\ fields_subtype defs conforms gs us1).
      { intros (us1 & E1 & Hf1). exists (TTuple us1).
        split; [rewrite app_tuple, E1; reflexivity | now apply ST_tuple]. }
      clear Hsub En. revert gs us Eus Hf Hs Has Hpos.
      induction IH as [| [x t] fs' Ht _ IHrec]; intros gs us Eus Hf Hs Has Hpos.
      + cbn in Eus. injection Eus as <-.
        destruct gs as [| [y g] gs']; [| cbn in Hf; discriminate Hf].
        exists []. split; [reflexivity | apply FS_nil].
      + cbn [apply_fields] in Eus.
        destruct (app sb2 t) as [w |] eqn:Ew; [| cbn in Eus; discriminate].
        destruct (apply_fields serialized_size sb2 None fs') as [ws |] eqn:Ews;
          cbn in Eus; [| discriminate].
        injection Eus as <-.
        destruct gs as [| [y g] gs']; [cbn in Hf; discriminate Hf |].
        rewrite fields_forall2b_cons in Hf.
        apply andb_true_iff in Hf as [Hf Hrest]. apply andb_true_iff in Hf as [Hyx Hg].
        apply String.eqb_eq in Hyx as ->.
        cbn [simple_fields fields_vars] in Hs, Has. apply andb_true_iff in Hs as [Hst Hsr].
        cbn [positions_fields] in Hpos.
        destruct (Ht Hst g w Ew Hg) as (v1 & V1 & Hv1).
        { intros v Hv. apply Has. apply in_app_iff. now left. }
        { intros v c Hin. apply Hpos. apply in_app_iff. now left. }
        destruct (IHrec gs' ws eq_refl Hrest Hsr) as (vs1 & Vs1 & Hvs1).
        { intros v Hv. apply Has. apply in_app_iff. now right. }
        { intros v c Hin. apply Hpos. apply in_app_iff. now right. }
        cbn [snd] in V1. exists ((x, v1) :: vs1).
        split; [cbn [apply_fields]; now rewrite V1, Vs1 |].
        now apply FS_cons.
    (* A type variable: [σ1]'s type is above [a]. *)
    - intros x _ a u2 _ _ _ Hpos.
      destruct (Hpos (VType x) (CTy a)) as (u & U & Hu); [cbn; now left |].
      exists u. split; [cbn; exact U | exact Hu].
    (* A sequence of a kind variable: [σ1]'s kind is above [a]'s, its
       bound at least [a]'s. *)
    - intros s sz _ Hs a u2 Hu2 Hsub Has Hpos. never_case a Hs Has.
      cbn [simple_ty] in Hs. rewrite app_seq in Hu2.
      destruct (sb_kinds sb2 s) as [k2 |] eqn:K2,
        (eval_size serialized_size sb2 None sz) as [m |] eqn:Em; cbn in Hu2; try discriminate.
      injection Hu2 as <-. destruct (b_below_seq _ _ _ Hsub En) as (k & n & -> & Hn).
      cbn [positions] in Hpos. rewrite as_seq_seq_ty in Hpos.
      destruct (Hpos (VKind s) (CKind k)) as (k1 & K1 & Hk); [now left |].
      destruct (size_above sb1 sb2 sz n m [] Hs Em Hn) as (m1 & M1 & Hm1).
      { intros v c Hin. apply Hpos. right. rewrite app_nil_r in Hin. exact Hin. }
      exists (seq_ty k1 (SLit m1)). split; [rewrite app_seq, K1, M1; reflexivity |].
      now apply seq_sub.
    (* An element type: [σ1]'s kind's element type is above [a]. *)
    - intros s _ a u2 _ _ _ Hpos.
      destruct (Hpos (VKind s) (CElem a)) as (k1 & K1 & Hk); [cbn; now left |].
      exists (elem_ty k1). split; [cbn; now rewrite K1 | exact Hk].
    (* A trait: the same type. *)
    - intros x _ a u2 Hu2 Hsub _ _. exists u2. split; [exact Hu2 | now apply subtypeb_sound].
  Qed.

  Theorem sub_param_above (sb1 sb2 : subst) (t : sig_ty) (a u2 : ty) :
    simple_ty t = true -> app sb2 t = Some u2 -> subtype defs conforms a u2 ->
    (forall v, In v (ty_vars t) -> assigned sb1 v) ->
    (forall v c, In (v, c) (positions t a) -> comp_sub sb1 v c) ->
    exists u1, app sb1 t = Some u1 /\ subtype defs conforms a u1.
  Proof.
    intros Hs Hu2 Hsub. apply (sub_param_above_b sb1 sb2 t Hs a u2 Hu2).
    now apply (subtypeb_spec defs conforms conforms_sub_trait).
  Qed.
End SubParam.

(** [(list N T)] with [N := 3] and [T := (buff 4)] is above the argument
    [(list 2 (buff 1))], and so is it with [N := 2] and [T := (buff 1)],
    the argument's own components: [(list 2 (buff 1))]. *)
Example sub_param_above_example :
  let t := SgList (SzVar "N") (SgVar "T") in
  let at_sizes n b := {| sb_types := fun x => if String.eqb x "T" then Some (TBuff (SLit b))
                                               else None;
                         sb_sizes := fun x => if String.eqb x "N" then Some n else None;
                         sb_kinds := fun _ => None |} in
  apply_ty (fun _ => 0%N) (at_sizes 3%N 4%N) None t = Some (TList (SLit 3) (TBuff (SLit 4)))
  /\ apply_ty (fun _ => 0%N) (at_sizes 2%N 1%N) None t = Some (TList (SLit 2) (TBuff (SLit 1)))
  /\ positions t (TList (SLit 2) (TBuff (SLit 1)))
     = [(VSize "N", CSize 2); (VType "T", CTy (TBuff (SLit 1)))].
Proof. repeat split. Qed.
