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
  Typing.InstantiationDecide
  Typing.LeastFixpoint.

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
    exists k n, r = seq_ty k (SLit n) /\ (n <= m)%N /\ kind_sub k k2.
  Proof.
    intros H Hnv. destruct k2 as [| | | E]; cbn [seq_ty] in H.
    - destruct (b_below_buff m r H Hnv) as (n & -> & Hn). now exists KBuff, n.
    - destruct (b_below_ascii m r H Hnv) as (n & -> & Hn). now exists KAscii, n.
    - destruct (b_below_utf8 m r H Hnv) as (n & -> & Hn). now exists KUtf8, n.
    - destruct (b_below_list m E r H Hnv) as (n & e & -> & Hn & He). exists (KList e), n.
      split; [reflexivity | split; [exact Hn | now apply subtypeb_sound]].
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
      injection Hu2 as <-. destruct (b_below_seq _ _ _ Hsub En) as (k & n & -> & Hn & _).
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

(** ** Lower bounds at smaller arguments

    Value arguments [≤s]-below others, one by one, have lower bounds
    below theirs, variable by variable ([value_comps_les], then
    [types_at_les], [sizes_at_les], [kinds_at_les]): the same positions,
    with components in order ([positions_s]).

    A kind variable's element bounds come from [elem(S)] positions of
    value parameters, and the signatures a function argument names have
    none ([no_elem_values]): only primitives have kind variables, since a
    definition's variables are type and size variables (2.3.5), and a
    primitive writes [elem(S)] only in a function reference or its
    result (3.3) ([prim_sigs_no_elem_values]). With element bounds, a
    smaller argument could have no least kind where a larger one has
    one: [(buff 1)] at an [elem(S)] position fits [buff] as well as
    [(list _ (buff 1))], while [(buff 2)] fits only list kinds. *)

(** [t] has no [elem(S)]. *)
Fixpoint elem_free (t : sig_ty) : bool :=
  match t with
  | SgElem _ => false
  | SgList _ u | SgOptional u => elem_free u
  | SgResponse u e => elem_free u && elem_free e
  | SgTuple fields =>
      (fix go (fs : list (string * sig_ty)) : bool :=
         match fs with
         | [] => true
         | (_, u) :: rest => elem_free u && go rest
         end) fields
  | _ => true
  end.

(** No tuple field has [elem(S)]. *)
Fixpoint elem_free_fields (fs : list (string * sig_ty)) : bool :=
  match fs with
  | [] => true
  | (_, u) :: rest => elem_free u && elem_free_fields rest
  end.

Lemma elem_free_tuple fs : elem_free (SgTuple fs) = elem_free_fields fs.
Proof. reflexivity. Qed.

(** The types of the value parameters and of the rest parameter. *)
Definition value_tys (s : signature) : list sig_ty :=
  flat_map (fun q => match q with PValue t => [t] | _ => [] end) (sg_params s)
  ++ match sg_rest s with Some t => [t] | None => [] end.

(** No value or rest parameter of [s] has [elem(S)]. *)
Definition no_elem_values (s : signature) : bool := forallb elem_free (value_tys s).

Lemma prim_sigs_no_elem_values :
  forallb (fun p => forallb no_elem_values (prim_sigs p)) all_prims = true.
Proof. vm_compute. reflexivity. Qed.

Lemma size_positions_no_elem (n : sig_size) (k : N) (v : sig_var) (u : ty) :
  ~ In (v, CElem u) (size_positions n k).
Proof. destruct n; cbn; intros H; try contradiction; destruct H as [H | []]; discriminate H. Qed.

(** A parameter type with no [elem(S)] gives no element bound. *)
Theorem positions_no_elem (t : sig_ty) :
  elem_free t = true -> forall d v u, ~ In (v, CElem u) (positions t d).
Proof.
  revert t.
  apply (sig_ty_size_ind
           (fun t => elem_free t = true -> forall d v u, ~ In (v, CElem u) (positions t d))
           (fun _ => True)); try (intros; exact I).
  (* No variable position. *)
  1-5: intros _ d v u H; cbn in H; contradiction.
  (* Buffers and strings: a size position, or none. *)
  1-3: intros sz _ _ d v u H;
       destruct d; repeat match goal with s : size |- _ => destruct s end;
       cbn [positions] in H; try (cbn in H; contradiction);
       exact (size_positions_no_elem _ _ _ _ H).
  (* Lists: the bound, then the element type. *)
  - intros sz t _ IH Hs d v u H. cbn [elem_free] in Hs.
    destruct d; repeat match goal with s : size |- _ => destruct s end;
      cbn [positions] in H; try (cbn in H; contradiction).
    apply in_app_iff in H as [H | H];
      [exact (size_positions_no_elem _ _ _ _ H) | exact (IH Hs _ _ _ H)].
  - intros t IH Hs d v u H. cbn [elem_free] in Hs.
    destruct d; cbn [positions] in H; try (cbn in H; contradiction).
    exact (IH Hs _ _ _ H).
  - intros t1 t2 IH1 IH2 Hs d v u H. cbn [elem_free] in Hs.
    apply andb_true_iff in Hs as [Hs1 Hs2].
    destruct d; cbn [positions] in H; try (cbn in H; contradiction).
    apply in_app_iff in H as [H | H]; [exact (IH1 Hs1 _ _ _ H) | exact (IH2 Hs2 _ _ _ H)].
  (* Tuples: field by field. *)
  - intros fs IH Hs d v u H. rewrite elem_free_tuple in Hs.
    destruct d; try (cbn in H; contradiction).
    rewrite positions_tuple in H. revert fields Hs H.
    induction IH as [| [x t] fs' Ht _ IHrec]; intros gs Hs H; [cbn in H; contradiction |].
    cbn [elem_free_fields] in Hs. apply andb_true_iff in Hs as [Hst Hsr].
    destruct gs as [| [y g] gs']; [cbn in H; contradiction |].
    cbn [positions_fields] in H.
    apply in_app_iff in H as [H | H]; [exact (Ht Hst _ _ _ H) | exact (IHrec _ Hsr H)].
  (* A type variable: a type position. *)
  - intros x _ d v u H. cbn in H. destruct H as [H | []]. discriminate H.
  (* A sequence of a kind variable: a kind position, and the bound. *)
  - intros s sz _ _ d v u H. cbn [positions] in H.
    destruct (as_seq d) as [[k m] |]; [| cbn in H; contradiction].
    destruct m; try (cbn in H; contradiction).
    destruct H as [H | H]; [discriminate H | exact (size_positions_no_elem _ _ _ _ H)].
  (* An element type: excluded. *)
  - intros s Hs. discriminate Hs.
  (* A trait: no variable position. *)
  - intros x _ d v u H. cbn in H. contradiction.
Qed.

(** Arguments of the same shapes, each value argument [≤s]-below the
    other's. *)
Definition args_below_s (args1 args2 : list arg) : Prop :=
  Forall2 (fun a1 a2 => exists t1 t2, a1 = AValue t1 /\ a2 = AValue t2 /\ subsb t1 t2 = true)
    args1 args2.

(** Rest arguments each [≤s]-below the other's, or two spreads, the
    first [≤s]-below the second; or neither. *)
Definition rest_below_s (ra1 ra2 : option rest_args) : Prop :=
  match ra1, ra2 with
  | None, None => True
  | Some (RestArgs ts1), Some (RestArgs ts2) => Forall2 (fun a b => subsb a b = true) ts1 ts2
  | Some (RestSpread l1), Some (RestSpread l2) => subsb l1 l2 = true
  | _, _ => False
  end.

Theorem value_comps_les (s : signature) (args1 args2 : list arg) (ra1 ra2 : option rest_args) :
  args_below_s args1 args2 -> rest_below_s ra1 ra2 ->
  positions_les (value_comps s args1 ra1) (value_comps s args2 ra2).
Proof.
  intros Ha Hr. unfold value_comps. apply positions_les_app.
  - (* Value parameters: their arguments in order. *)
    generalize (sg_params s) as ps.
    induction Ha as [| a1 a2 args1 args2 (t1 & t2 & -> & -> & H) _ IH];
      intros [| p ps]; cbn; try apply Forall2_nil.
    apply positions_les_app; [| apply IH].
    destruct p; cbn; [apply positions_s; exact H | apply Forall2_nil ..].
  - (* The rest parameter: each rest argument, or the spread's
       elements. *)
    destruct (sg_rest s) as [t |]; [| apply Forall2_nil].
    destruct ra1 as [[ts1 | l1] |], ra2 as [[ts2 | l2] |]; cbn in Hr;
      try contradiction; try apply Forall2_nil.
    + induction Hr as [| a b ts1 ts2 Hab _ IH]; cbn; [apply Forall2_nil |].
      apply positions_les_app; [apply positions_s; exact Hab | exact IH].
    + destruct (subsb_cases l1 l2 Hr)
        as [-> | [(n & m & -> & -> & _) | [(n & m & -> & -> & _) | [(n & m & -> & -> & _)
           | [(n & m & e & E & -> & -> & _ & He) | [(e & E & -> & -> & _)
           | [(e1 & e2 & E1 & E2 & -> & -> & _ & _) | (gs & Us & -> & -> & _)]]]]]]];
        cbn; try apply Forall2_nil.
      * apply positions_les_refl.
      * apply positions_s. exact He.
Qed.

(** Selecting one variable's lower bounds keeps them in order. *)
Local Ltac at_les :=
  unfold positions_les;
  let IH := fresh "IH" in
  induction 1 as [| [v1 c1] [v2 c2] cs1 cs2 [Hv Hc] _ IH]; [apply Forall2_nil |];
  cbn [fst snd] in Hv, Hc; subst v2;
  destruct v1 as [y | y | y], c1, c2; cbn [comp_les] in Hc; try contradiction;
  cbn; try exact IH;
  match goal with
  | |- context [String.eqb y ?x] =>
      destruct (String.eqb y x); cbn; [constructor; [exact Hc | exact IH] | exact IH]
  end.

Lemma types_at_les (x : string) (cs1 cs2 : list (sig_var * comp)) :
  positions_les cs1 cs2 ->
  Forall2 (fun a b => subsb a b = true) (types_at x cs1) (types_at x cs2).
Proof. at_les. Qed.

Lemma sizes_at_les (n : string) (cs1 cs2 : list (sig_var * comp)) :
  positions_les cs1 cs2 -> Forall2 (fun a b => (a <= b)%N) (sizes_at n cs1) (sizes_at n cs2).
Proof. at_les. Qed.

Lemma kinds_at_les (v : string) (cs1 cs2 : list (sig_var * comp)) :
  positions_les cs1 cs2 ->
  Forall2 (fun a b => kind_les a b = true) (kinds_at v cs1) (kinds_at v cs2).
Proof. at_les. Qed.

(** A signature with no [elem(S)] in its value parameters gives no
    element bound. *)
Lemma elems_at_none (s : signature) (args : list arg) (ra : option rest_args) (v : string) :
  no_elem_values s = true -> elems_at v (value_comps s args ra) = [].
Proof.
  intros Hs. unfold no_elem_values in Hs. rewrite forallb_forall in Hs.
  destruct (elems_at v (value_comps s args ra)) as [| u us] eqn:E; [reflexivity | exfalso].
  assert (Hin : In u (elems_at v (value_comps s args ra))) by (rewrite E; now left).
  apply elems_at_spec, value_comps_spec in Hin.
  destruct Hin as [(t & a & Hin & Hpos) | Hr].
  - refine (positions_no_elem t _ a (VKind v) u Hpos). apply Hs. unfold value_tys.
    apply in_app_iff. left. apply in_flat_map. exists (PValue t).
    split; [exact (in_combine_l _ _ _ _ Hin) | now left].
  - unfold value_tys in Hs.
    destruct (sg_rest s) as [t |], ra as [[ts | l] |]; try contradiction.
    + destruct Hr as (a & _ & Hpos). refine (positions_no_elem t _ a (VKind v) u Hpos).
      apply Hs. apply in_app_iff. right. now left.
    + destruct l; try contradiction. refine (positions_no_elem t _ _ (VKind v) u Hr).
      apply Hs. apply in_app_iff. right. now left.
Qed.

(** [len] at [(buff 2)] and at [(buff 5)]: [S] has the kind [buff] at
    both, [N] has [2] and [5]. *)
Example value_comps_les_example :
  let s := fixed_sig [SgSeq "S" (SzVar "N")] SgUInt in
  value_comps s [AValue (TBuff (SLit 2))] None = [(VKind "S", CKind KBuff); (VSize "N", CSize 2)]
  /\ value_comps s [AValue (TBuff (SLit 5))] None
     = [(VKind "S", CKind KBuff); (VSize "N", CSize 5)].
Proof. split; reflexivity. Qed.

(** ** The least value instantiation at smaller arguments

    At value arguments [≤s]-below others, the least value instantiation
    exists, and gives each variable something [≤s]-below what the one at
    the larger arguments gives it ([least_value_below_s]). Through the
    candidate ([candidate_below_s]):
    - its types are joins of smaller lower bounds, so smaller joins
      ([join_list_below_s]); its sizes are the largest of smaller
      bounds; its kinds are joins of smaller kinds
      ([kind_join_below_s]);
    - it is above its own lower bounds, so each value argument is below
      its parameter type under it ([sub_param_above_b]); and a type
      below a storable type is storable ([storable_s]). *)

(** A predicate that some type inside [t] has, which looks at a type's
    head only, and at a numeral bound not at all, is the same of two
    types in [≤s]: they have the same shape. *)
Lemma ty_existsb_s (p : ty -> bool) (q : size -> bool) :
  (forall t1 t2, subsb t1 t2 = true -> p t1 = p t2) ->
  (forall n m, q (SLit n) = q (SLit m)) ->
  forall t1 t2, subsb t1 t2 = true -> ty_existsb p q t1 = ty_existsb p q t2.
Proof.
  intros Hp Hq t1.
  induction t1 as [| | | | | s | s | s | s e IH | e IH | e1 e2 IH1 IH2 | fs IH | x | c | x];
    intros t2 H;
    destruct (subsb_cases _ t2 H)
      as [<- | [(n & m & E1 & -> & _) | [(n & m & E1 & -> & _) | [(n & m & E1 & -> & _)
         | [(n & m & e' & E & E1 & -> & _ & He) | [(e' & E & E1 & -> & He)
         | [(a1 & a2 & A1 & A2 & E1 & -> & H1 & H2) | (gs & Us & E1 & -> & Hf)]]]]]]];
    try reflexivity; try discriminate E1.
  all: injection E1; intros; subst; cbn [ty_existsb]; rewrite (Hp _ _ H).
  1-3: now rewrite (Hq n m).
  - now rewrite (Hq n m), (IH _ He).
  - now rewrite (IH _ He).
  - now rewrite (IH1 _ H1), (IH2 _ H2).
  - f_equal. clear H E1. revert Us Hf.
    induction IH as [| [y g] gs' Hg _ IHrec]; intros Us Hf.
    + destruct Us as [| [z u] Us']; [reflexivity | cbn in Hf; discriminate Hf].
    + destruct Us as [| [z u] Us']; [cbn in Hf; discriminate Hf |].
      rewrite fields_forall2b_cons in Hf.
      apply andb_true_iff in Hf as [Hf Hr]. apply andb_true_iff in Hf as [_ Hgu].
      cbn [existsb snd]. cbn [snd] in Hg. now rewrite (Hg _ Hgu), (IHrec _ Hr).
Qed.

(** Two types in [≤s] have the same head. *)
Local Ltac same_head H :=
  destruct (subsb_cases _ _ H)
    as [<- | [(? & ? & -> & -> & ?) | [(? & ? & -> & -> & ?) | [(? & ? & -> & -> & ?)
       | [(? & ? & ? & ? & -> & -> & ? & ?) | [(? & ? & -> & -> & ?)
       | [(? & ? & ? & ? & -> & -> & ? & ?) | (? & ? & -> & -> & ?)]]]]]]];
  reflexivity.

(** Below a storable type in [≤s] is a storable type: the same shape,
    with no variable, contract or trait where it has none. *)
Lemma storable_s (t1 t2 : ty) : subsb t1 t2 = true -> storable t2 = true -> storable t1 = true.
Proof.
  intros H.
  assert (Ev : has_var t1 = has_var t2)
    by (unfold has_var; apply ty_existsb_s; [intros a b Hab; same_head Hab | intros; reflexivity
                                            | exact H]).
  assert (Ec : has_contract t1 = has_contract t2)
    by (unfold has_contract; apply ty_existsb_s; [intros a b Hab; same_head Hab
                                                 | intros; reflexivity | exact H]).
  assert (Et : has_trait t1 = has_trait t2)
    by (unfold has_trait; apply ty_existsb_s; [intros a b Hab; same_head Hab
                                              | intros; reflexivity | exact H]).
  unfold storable, interface. now rewrite Ev, Ec, Et.
Qed.

(** Below a list kind in [kind_les] is a list kind. *)
Lemma kind_les_list (a : seq_kind) (t : ty) :
  kind_les a (KList t) = true -> exists t', a = KList t' /\ subsb t' t = true.
Proof.
  intros H. destruct (kind_les_inv a (KList t) H) as [[-> Hnl] | (e1 & e2 & -> & E & He)];
    [now destruct (Hnl t) | injection E as <-; eauto].
Qed.

(** Below kinds none of which is a list kind, member by member, are the
    same kinds. *)
Lemma kinds_les_flat (ks1 ks2 : list seq_kind) :
  Forall2 (fun a b => kind_les a b = true) ks1 ks2 ->
  Forall (fun k => forall e, k <> KList e) ks2 -> ks1 = ks2.
Proof.
  induction 1 as [| a b l1 l2 Hab _ IH]; intros Hf; [reflexivity |].
  inversion Hf as [| ? ? Hb Hf']; subst.
  destruct (kind_les_inv a b Hab) as [[-> _] | (e1 & e2 & _ & -> & _)];
    [now rewrite (IH Hf') | now destruct (Hb e2)].
Qed.

(** Arguments in [args_below_s] are value arguments. *)
Lemma args_below_values (args1 args2 : list arg) :
  args_below_s args1 args2 ->
  Forall (fun a => exists t, a = AValue t) args1 /\ Forall (fun a => exists t, a = AValue t) args2.
Proof.
  induction 1 as [| a1 a2 l1 l2 (t1 & t2 & -> & -> & _) _ [IH1 IH2]];
    split; constructor; eauto.
Qed.

(** With value arguments only, no size or type argument fixes a
    variable. *)
Lemma type_arg_values (s : signature) (args : list arg) (x : string) :
  Forall (fun a => exists t, a = AValue t) args -> type_arg s args x = None.
Proof.
  intros H. destruct (type_arg s args x) as [u |] eqn:E; [| reflexivity].
  apply type_arg_In, in_combine_r in E. rewrite Forall_forall in H.
  destruct (H _ E) as (t & Et). discriminate Et.
Qed.

Lemma size_arg_values (s : signature) (args : list arg) (n : string) :
  Forall (fun a => exists t, a = AValue t) args -> size_arg s args n = None.
Proof.
  intros H. destruct (size_arg s args n) as [k |] eqn:E; [| reflexivity].
  apply size_arg_In, in_combine_r in E. rewrite Forall_forall in H.
  destruct (H _ E) as (t & Et). discriminate Et.
Qed.

(** [σ1] below [σ2] on [v] assigns [v]. *)
Lemma var_below_assigned (sb1 sb2 : subst) (v : sig_var) :
  var_below_s sb1 sb2 v -> assigned sb1 v.
Proof. destruct v; cbn; intros (a & b & E & _); rewrite E; discriminate. Qed.

(** Relating [cs] to [ps] through [bs], pair by pair. *)
Lemma Forall2_back {A B C} (P : A -> B -> Prop) (R : C -> B -> Prop) (Q : A -> C -> Prop)
    (ps : list A) (bs : list B) (cs : list C) :
  Forall2 P ps bs -> Forall2 R cs bs ->
  (forall p b c, In (p, c) (combine ps cs) -> P p b -> R c b -> Q p c) -> Forall2 Q ps cs.
Proof.
  intros HP. revert cs.
  induction HP as [| p b ps bs Hpb _ IH]; intros cs HR Himp;
    inversion HR as [| c b' cs' bs' Hcb HR']; subst; constructor.
  - apply (Himp p b c); [cbn; now left | exact Hpb | exact Hcb].
  - apply IH; [exact HR' |]. intros p' b0 c0 Hin. apply Himp. cbn. now right.
Qed.

Lemma Forall2_In_l {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) (a : A) :
  Forall2 R l1 l2 -> In a l1 -> exists b, In b l2 /\ R a b.
Proof.
  induction 1 as [| a1 b1 l1 l2 Hab _ IH]; [contradiction |].
  intros [<- | Hin]; [exists b1; split; [now left | exact Hab] |].
  destruct (IH Hin) as (b & Hb & Hr). exists b. split; [now right | exact Hr].
Qed.

Section CandidateBelow.
  Variable defs : trait_defs.
  Variable conforms : contract_id -> trait_id -> bool.
  Variable serialized_size : ty -> N.

  (** A contract that conforms to [X] conforms to every sub-trait of
      [X]: [join_spec], [subtypeb_spec] and the soundness and
      completeness of [least_valueb] need it. It is a hypothesis because
      [conforms] is a parameter, which the host provides ([Host.Abi]);
      it holds of the conformance rule of value layer 5.2. *)
  Hypothesis conforms_sub_trait : forall c x y,
    conforms c x = true -> sub_trait defs x y = true -> conforms c y = true.

  Local Abbreviation app sb t := (apply_ty serialized_size sb None t).
  Local Abbreviation candidate := (value_cand defs conforms).

  (** Smaller lower bounds of a type variable have a smaller value. *)
  Lemma join_list_below_s (us1 us2 : list ty) (t2 : ty) :
    Forall2 (fun a b => subsb a b = true) us1 us2 -> join_list defs conforms us2 = Some t2 ->
    exists t1, join_list defs conforms us1 = Some t1 /\ subsb t1 t2 = true.
  Proof.
    intros H E. destruct us2 as [| u2 us2'].
    - inversion H; subst. cbn in E. injection E as <-.
      exists TNever. split; [reflexivity | apply subsb_refl].
    - destruct us1 as [| u1 us1']; [inversion H |].
      cbn [join_list] in E |- *. apply (join_spec defs conforms conforms_sub_trait) in E.
      destruct (join_below_s defs conforms _ _ E _ H) as (t1 & Hj & Ht).
      exists t1. split; [now apply (join_spec defs conforms conforms_sub_trait) | exact Ht].
  Qed.

  (** Smaller kind bounds of a kind variable, with no element bound,
      have a smaller value: the same kind, or the list kind of a smaller
      join. *)
  Lemma kind_join_below_s (ks1 ks2 : list seq_kind) (k2 : seq_kind) :
    Forall2 (fun a b => kind_les a b = true) ks1 ks2 -> kind_join defs conforms ks2 [] = Some k2 ->
    exists k1, kind_join defs conforms ks1 [] = Some k1 /\ kind_les k1 k2 = true.
  Proof.
    intros H E. destruct ks2 as [| k20 rest2]; [cbn in E; discriminate E |].
    destruct k20 as [| | | t20].
    (* Another kind than a list kind: every bound is that kind, at both. *)
    1-3: cbn [kind_join] in E; destruct (forallb _ rest2) eqn:Eb; [| discriminate E];
         injection E as <-;
         lazymatch goal with
         | |- exists k1, _ /\ kind_les k1 ?K = true =>
             assert (Hflat : Forall (fun k => forall e, k <> KList e) (K :: rest2))
         end;
         [ constructor; [intros e Ee; discriminate Ee |];
               apply Forall_forall; intros k' Hk' e ->; rewrite forallb_forall in Eb;
               specialize (Eb _ Hk');
               destruct (seq_kind_eq_dec (KList e) _) as [Ek | _]; [discriminate Ek | discriminate Eb]
         | ];
         rewrite (kinds_les_flat _ _ H Hflat);
         eexists; (split; [cbn [kind_join]; now rewrite Eb | apply kind_les_refl]).
    (* List kinds: the element types join below. *)
    cbn [kind_join] in E.
    destruct (all_some as_klist (KList t20 :: rest2)) as [ts2 |] eqn:Ets; [| discriminate E].
    destruct (join defs conforms (ts2 ++ [])) as [e2 |] eqn:Ee; cbn in E; [| discriminate E].
    injection E as <-.
    pose proof (all_some_inv as_klist KList as_klist_inv _ _ Ets) as Eks. rewrite Eks in H.
    destruct (Forall2_image (fun a b => kind_les a b = true) KList (fun a b => subsb a b = true)
                ks1 ts2 kind_les_list H) as (ts1 & -> & Hts).
    apply (join_spec defs conforms conforms_sub_trait) in Ee.
    destruct (join_below_s defs conforms _ _ Ee (ts1 ++ []) (Forall2_app Hts (Forall2_nil _)))
      as (e1 & Hj1 & He).
    destruct ts1 as [| t1 ts1']; [inversion Hts; subst; cbn in Eks; discriminate Eks |].
    exists (KList e1). split.
    - cbn [map kind_join]. change (KList t1 :: map KList ts1') with (map KList (t1 :: ts1')).
      rewrite (all_some_map as_klist KList (fun _ => eq_refl)).
      change (option_map KList (join defs conforms ((t1 :: ts1') ++ [])) = Some (KList e1)).
      now rewrite (proj2 (join_spec defs conforms conforms_sub_trait _ _) Hj1).
    - unfold kind_les. cbn [seq_ty]. apply subsb_list; [lia | exact He].
  Qed.

  (** The candidate gives each variable something above each of its
      lower bounds, where it assigns it: the join, the largest size, the
      kind join. [comp_below] says only that [v] and [c] are of the same
      sort. *)
  Lemma candidate_above_bounds (s : signature) (args : list arg) (ra : option rest_args)
      (v : sig_var) (c : comp) (sb : subst) :
    no_elem_values s = true -> Forall (fun a => exists t, a = AValue t) args ->
    In (v, c) (value_comps s args ra) -> assigned (candidate s args ra) v -> comp_below sb v c ->
    comp_sub defs conforms (candidate s args ra) v c.
  Proof.
    intros Hne Hv Hin Has Hk.
    destruct v as [x | n | x], c as [w | j | k | w]; cbn in Hk; try contradiction; cbn [comp_sub].
    - (* A type: below the join. *)
      unfold value_cand in Has |- *. cbn [assigned sb_types] in Has |- *.
      rewrite (type_arg_values _ _ _ Hv) in Has |- *.
      assert (Hw : In w (types_at x (value_comps s args ra))) by (apply types_at_spec; exact Hin).
      destruct (join_list defs conforms (types_at x (value_comps s args ra))) as [t |] eqn:E;
        [| contradiction].
      exists t. split; [reflexivity |].
      destruct (types_at x (value_comps s args ra)) as [| u us] eqn:Eu; [destruct Hw |].
      cbn [join_list] in E. apply (join_spec defs conforms conforms_sub_trait) in E.
      pose proof (join_upper_bound defs conforms _ _ E) as Hup. rewrite Forall_forall in Hup.
      exact (Hup w Hw).
    - (* A size: at most the largest. *)
      unfold value_cand. cbn [sb_sizes]. rewrite (size_arg_values _ _ _ Hv).
      eexists. split; [reflexivity |]. apply max_bound_ge, sizes_at_spec, Hin.
    - (* A kind: below the kind join. *)
      unfold value_cand in Has |- *. cbn [assigned sb_kinds] in Has |- *.
      rewrite (elems_at_none _ _ _ _ Hne) in Has |- *.
      assert (Hk' : In k (kinds_at x (value_comps s args ra))) by (apply kinds_at_spec; exact Hin).
      destruct (kind_join defs conforms (kinds_at x (value_comps s args ra)) []) as [k' |] eqn:E;
        [| contradiction].
      exists k'. split; [reflexivity |].
      apply (kind_join_spec defs conforms conforms_sub_trait
               (fun k0 => In k0 (kinds_at x (value_comps s args ra))) (fun u => In u []) _ _ k'
               (fun _ => iff_refl _) (fun _ => iff_refl _)) in E.
      destruct E as (l & le & Hl & Hle & [(ts & e & El & _ & Hj & -> & _) | (_ & Hall & Hnl)]).
      + apply (proj2 (Hl k)) in Hk'. rewrite El in Hk'. apply in_map_iff in Hk' as (t & <- & Ht).
        cbn [kind_sub]. pose proof (join_upper_bound defs conforms _ _ Hj) as Hup.
        rewrite Forall_forall in Hup. apply Hup, in_app_iff. now left.
      + apply (proj2 (Hl k)) in Hk'. rewrite Forall_forall in Hall. rewrite (Hall k Hk').
        destruct k' as [| | | e]; [reflexivity .. | now destruct (Hnl e)].
    - (* An element bound: there is none. *)
      exfalso.
      assert (Hw : In w (elems_at x (value_comps s args ra))) by (apply elems_at_spec; exact Hin).
      rewrite (elems_at_none _ _ _ _ Hne) in Hw. destruct Hw.
  Qed.

  Theorem candidate_below_s (g : signature) (args1 args2 : list arg)
      (ra1 ra2 : option rest_args) :
    simple_params g = true -> no_elem_values g = true ->
    args_below_s args1 args2 -> rest_below_s ra1 ra2 ->
    is_value_instantiation defs conforms serialized_size (candidate g args2 ra2) g args2 ra2 ->
    (forall v, In v (fixed_vars g ++ used_vars g) ->
               var_below_s (candidate g args1 ra1) (candidate g args2 ra2) v)
    /\ is_value_instantiation defs conforms serialized_size (candidate g args1 ra1) g args1 ra1.
  Proof.
    intros Hsimple Hne Ha Hr Hinst2.
    pose proof (value_comps_les g args1 args2 ra1 ra2 Ha Hr) as Hles.
    destruct (args_below_values _ _ Ha) as [Hv1 Hv2].
    pose proof Hinst2 as (Has2 & Hp2 & Hr2 & Hc2). rewrite Forall_forall in Has2, Hc2.
    assert (Hsimple' : forall t, In t (param_tys g) -> simple_ty t = true).
    { intros t Ht. unfold simple_params in Hsimple. rewrite forallb_forall in Hsimple.
      exact (Hsimple t Ht). }
    (* Sizes: the largest of smaller bounds, for every size variable. *)
    assert (Hsz : forall n, var_below_s (candidate g args1 ra1) (candidate g args2 ra2) (VSize n)).
    { intros n. cbn [var_below_s]. unfold value_cand. cbn [sb_sizes].
      rewrite (size_arg_values _ _ _ Hv1), (size_arg_values _ _ _ Hv2).
      eexists _, _. split; [reflexivity | split; [reflexivity |]].
      apply max_bound_Forall2, sizes_at_les, Hles. }
    (* Types and kinds: smaller joins, where the larger is assigned. *)
    assert (Hbelow : forall v, In v (fixed_vars g ++ used_vars g) ->
                               var_below_s (candidate g args1 ra1) (candidate g args2 ra2) v).
    { intros v Hv. specialize (Has2 v Hv).
      destruct v as [x | n | x]; [| apply Hsz |]; cbn [var_below_s];
        unfold value_cand in Has2 |- *; cbn [assigned sb_types sb_kinds] in Has2 |- *.
      - rewrite (type_arg_values _ _ _ Hv1), (type_arg_values _ _ _ Hv2) in *.
        destruct (join_list defs conforms (types_at x (value_comps g args2 ra2))) as [t2 |] eqn:E2;
          [| contradiction].
        destruct (join_list_below_s _ _ t2 (types_at_les x _ _ Hles) E2) as (t1 & E1 & Ht).
        exists t1, t2. auto.
      - rewrite !(elems_at_none _ _ _ _ Hne) in *.
        destruct (kind_join defs conforms (kinds_at x (value_comps g args2 ra2)) []) as [k2 |] eqn:E2;
          [| contradiction].
        destruct (kind_join_below_s _ _ k2 (kinds_at_les x _ _ Hles) E2) as (k1 & E1 & Hk).
        exists k1, k2. auto. }
    assert (Hvars : forall t v, In t (param_tys g) -> In v (ty_vars t) ->
                                assigned (candidate g args1 ra1) v).
    { intros t v Ht Hv. apply (var_below_assigned _ (candidate g args2 ra2)).
      apply Hbelow, (param_ty_var g t v Ht Hv). }
    (* An argument below a parameter type under the larger candidate,
       whose positions are lower bounds at the smaller arguments, is
       below it under the smaller candidate. *)
    assert (Habove : forall t a u2, In t (param_tys g) -> app (candidate g args2 ra2) t = Some u2 ->
                       subtypeb defs conforms a u2 = true ->
                       (forall v c, In (v, c) (positions t a) -> In (v, c) (value_comps g args1 ra1)) ->
                       exists u1, app (candidate g args1 ra1) t = Some u1
                                  /\ subtype defs conforms a u1).
    { intros t a u2 Ht Hu2 Hsub Hpos.
      apply (sub_param_above_b defs conforms serialized_size (candidate g args1 ra1) (candidate g args2 ra2)
               t (Hsimple' t Ht) a u2 Hu2 Hsub).
      - intros v Hv. exact (Hvars t v Ht Hv).
      - intros v c Hin. apply (candidate_above_bounds g args1 ra1 v c (candidate g args2 ra2) Hne Hv1 (Hpos v c Hin)).
        + apply (Hvars t v Ht). eapply positions_vars. exact Hin.
        + exact (positions_below serialized_size (candidate g args2 ra2) t u2 a Hu2
                   (subtypeb_subwb defs conforms a u2 Hsub) v c Hin). }
    split; [exact Hbelow |].
    split; [| split; [| split]].
    - (* Every variable is assigned. *)
      apply Forall_forall. intros v Hv. exact (var_below_assigned _ _ _ (Hbelow v Hv)).
    - (* Each value argument is below its parameter type. *)
      apply (Forall2_back _ _ _ _ _ _ Hp2 Ha). intros p a2 a1 Hin Hpa (t1 & t2 & -> & -> & H12).
      inversion Hpa as [t a u2 Hu2 Hsub2 | |]; subst.
      destruct (Habove t t1 u2 (value_param_ty g t (in_combine_l _ _ _ _ Hin)) Hu2)
        as (u1 & Hu1 & Hsub1).
      + apply (subtypeb_trans defs conforms conforms_sub_trait _ t2);
          [exact (subsb_sub defs conforms _ _ H12)
          | exact (subtypeb_complete defs conforms conforms_sub_trait _ _ Hsub2)].
      + intros v c Hpos. apply value_comps_spec. left. exists t, t1. split; assumption.
      + econstructor; [exact Hu1 | exact Hsub1].
    - (* The rest arguments, or the spread, are below the rest parameter's
         type. *)
      destruct (sg_rest g) as [t |] eqn:Er;
        [| destruct ra1 as [[] |], ra2 as [[] |]; cbn in Hr, Hr2 |- *;
           try contradiction; exact I].
      pose proof (rest_param_ty g t Er) as HtP.
      destruct ra1 as [[ts1 | l1] |], ra2 as [[ts2 | l2] |]; cbn in Hr, Hr2 |- *;
        try contradiction.
      + destruct Hr2 as (Hne2 & u2 & Hu2 & Hall2). rewrite Forall_forall in Hall2.
        split; [exact (Forall2_nonempty _ _ _ Hr Hne2) |].
        destruct (apply_defined serialized_size (candidate g args1 (Some (RestArgs ts1))) t
                    (Hsimple' t HtP) (fun v Hv => Hvars t v HtP Hv)) as (u1 & Hu1).
        exists u1. split; [exact Hu1 |]. apply Forall_forall. intros a1 Ha1.
        destruct (Forall2_In_l _ _ _ _ Hr Ha1) as (a2 & Ha2 & H12).
        destruct (Habove t a1 u2 HtP Hu2) as (u1' & Hu1' & Hs1).
        * apply (subtypeb_trans defs conforms conforms_sub_trait _ a2);
            [exact (subsb_sub defs conforms _ _ H12)
            | exact (subtypeb_complete defs conforms conforms_sub_trait _ _ (Hall2 a2 Ha2))].
        * intros v c Hpos. apply value_comps_spec. right. rewrite Er. exists a1. split; assumption.
        * rewrite Hu1 in Hu1'. injection Hu1' as <-. exact Hs1.
      + destruct Hr2 as (u2 & k & Hu2 & Hs2).
        apply (subtypeb_complete defs conforms conforms_sub_trait) in Hs2.
        assert (Hs12 : subtypeb defs conforms l1 (TList (SLit k) u2) = true)
          by exact (subtypeb_trans defs conforms conforms_sub_trait _ _ _
                      (subsb_sub defs conforms _ _ Hr) Hs2).
        destruct (is_never l1) eqn:En.
        * destruct l1; try discriminate En.
          destruct (apply_defined serialized_size (candidate g args1 (Some (RestSpread TNever))) t
                      (Hsimple' t HtP) (fun v Hv => Hvars t v HtP Hv)) as (u1 & Hu1).
          exists u1, 0%N. split; [exact Hu1 | apply ST_never].
        * destruct (b_below_list defs conforms k u2 l1 Hs12 En) as (j & e1 & -> & _ & He1).
          destruct (Habove t e1 u2 HtP Hu2 He1) as (u1 & Hu1 & Hs1).
          { intros v c Hpos. apply value_comps_spec. right. rewrite Er. exact Hpos. }
          exists u1, j. split; [exact Hu1 | apply ST_list; [lia | exact Hs1]].
    - (* The conditions: storable below storable, sizes no larger. *)
      apply Forall_forall. intros c Hcin. specialize (Hc2 c Hcin).
      destruct c as [x | n b]; cbn [cond_ok] in Hc2 |- *.
      + destruct Hc2 as (u2 & Hu2 & Hst2).
        destruct (Hbelow (VType x) (storable_cond_var g x Hcin)) as (u1 & u2' & U1 & U2 & Hu).
        rewrite Hu2 in U2. injection U2 as <-.
        exists u1. split; [exact U1 | exact (storable_s _ _ Hu Hst2)].
      + destruct Hc2 as (k2 & Hk2 & Hle). destruct (Hsz n) as (k1 & k2' & K1 & K2 & Hk).
        rewrite Hk2 in K2. injection K2 as <-. exists k1. split; [exact K1 | lia].
  Qed.

  Theorem least_value_below_s (g : signature) (args1 args2 : list arg)
      (ra1 ra2 : option rest_args) (sb2 : subst) :
    simple_params g = true -> no_elem_values g = true ->
    args_below_s args1 args2 -> rest_below_s ra1 ra2 ->
    least_value defs conforms serialized_size sb2 g args2 ra2 ->
    exists sb1, least_value defs conforms serialized_size sb1 g args1 ra1
                /\ forall v, In v (fixed_vars g ++ used_vars g) -> var_below_s sb1 sb2 v.
  Proof.
    intros Hs Hne Ha Hr Hl2.
    pose proof (value_cand_complete defs conforms serialized_size conforms_sub_trait
                  g args2 ra2 sb2 Hs Hl2) as Hc2.
    pose proof (proj1 (check_value_inst_spec defs conforms serialized_size conforms_sub_trait
                         _ _ _ _) Hc2) as Hinst2.
    destruct (candidate_below_s g args1 args2 ra1 ra2 Hs Hne Ha Hr Hinst2) as (Hbelow & Hinst1).
    pose proof (value_cand_least defs conforms serialized_size conforms_sub_trait
                  g args2 ra2 Hc2) as Hl2'.
    pose proof (least_value_unique defs conforms serialized_size conforms_sub_trait
                  _ _ g args2 ra2 Hl2' Hl2) as Hsame.
    unfold same_on in Hsame.
    exists (candidate g args1 ra1). split.
    - apply (value_cand_least defs conforms serialized_size conforms_sub_trait).
      now apply (check_value_inst_spec defs conforms serialized_size conforms_sub_trait).
    - intros v Hv. specialize (Hbelow v Hv). specialize (Hsame v Hv).
      destruct v; cbn [var_below_s] in Hbelow |- *; rewrite <- Hsame; exact Hbelow.
  Qed.
End CandidateBelow.

(** [len] at [(list 1 (buff 2))] and at [(list 3 (buff 4))]: [S] is
    [(list _ (buff 2))] and [(list _ (buff 4))], [N] is [1] and [3]. *)
Example least_value_below_s_example :
  let s := fixed_sig [SgSeq "S" (SzVar "N")] SgUInt in
  let at_arg a := option_map (fun sb => (sb_kinds sb "S", sb_sizes sb "N"))
                    (least_valueb (fun _ => None) (fun _ _ => false) (fun _ => 0%N) s
                       [AValue a] None) in
  at_arg (TList (SLit 1) (TBuff (SLit 2))) = Some (Some (KList (TBuff (SLit 2))), Some 1%N)
  /\ at_arg (TList (SLit 3) (TBuff (SLit 4))) = Some (Some (KList (TBuff (SLit 4))), Some 3%N).
Proof. vm_compute. split; reflexivity. Qed.
