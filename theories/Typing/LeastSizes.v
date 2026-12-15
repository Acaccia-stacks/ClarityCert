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
