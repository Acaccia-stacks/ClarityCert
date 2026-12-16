(** * Deciding overload resolution

    Overload resolution ([resolves], [Typing.Instantiation]) computed and
    proved equal to the relation: for each candidate, the call's
    arguments split into its fixed arguments and its rest arguments or
    spread, each choice of a definition for the function arguments, and
    the least instantiation of the candidate for them ([leastb]); then
    the one pair of a candidate and a choice that admits the call, or
    none, or two (spec 2.6.2). *)

From ClarityCert Require Import
  Common.Base
  Syntax.Types
  Primitives.Signatures
  Typing.Instantiation.

(** ** Splitting the call, and choosing the definitions

    A candidate splits the call's arguments one way at most
    ([split_call]): with no rest parameter, all of them are fixed; with
    one, the first as many as its parameters are, and the others are its
    rest arguments, which must be values, or a spread follows them.
    [split_callb] computes that split ([split_callb_spec]).

    A function argument is given by every definition of the function it
    names, and one is chosen ([choose]); every other argument is taken
    as it is. [choices] lists every way to choose, one definition per
    function argument ([choices_spec]): as many as the product of the
    numbers of definitions. *)

(** The types of rest arguments that are all values, or [None]. *)
Definition rest_values (cs : list call_arg) : option (list ty) :=
  fold_right (fun c acc =>
                match c, acc with
                | CallValue t, Some ts => Some (t :: ts)
                | _, _ => None
                end) (Some []) cs.

Lemma rest_values_spec (cs : list call_arg) (ts : list ty) :
  rest_values cs = Some ts <-> map CallValue ts = cs.
Proof.
  revert ts. induction cs as [| c cs IH]; intros ts.
  - cbn. split; [intros [= <-]; reflexivity | destruct ts; [reflexivity | discriminate]].
  - change (rest_values (c :: cs))
      with (match c, rest_values cs with
            | CallValue t, Some ts => Some (t :: ts)
            | _, _ => None
            end).
    split.
    + (* A value, and the others are values. *)
      destruct c as [t | | | |]; try (cbn; intros H; discriminate H).
      destruct (rest_values cs) as [us |] eqn:E; [| intros H; discriminate H].
      intros [= <-]. cbn. f_equal. now apply IH.
    + intros H. destruct ts as [| t ts]; [discriminate |]. cbn in H.
      injection H as <- Hts. apply IH in Hts. now rewrite Hts.
Qed.

(** Rest arguments given as values have one list of types. *)
Lemma map_call_value_inj (ts us : list ty) : map CallValue ts = map CallValue us -> ts = us.
Proof.
  revert us. induction ts as [| t ts IH]; intros [| u us] H; try discriminate H; [reflexivity |].
  injection H as -> H. f_equal. now apply IH.
Qed.

(** The candidate's fixed arguments and its rest arguments or spread,
    or [None] when it cannot split the call:
    - no rest parameter and no spread: every argument is fixed;
    - a rest parameter and no spread: more arguments than parameters,
      the extra ones values;
    - a rest parameter and a spread: every argument is fixed, and the
      spread fills the rest parameter;
    - a spread and no rest parameter: no split. *)
Definition split_callb (s : signature) (cargs : list call_arg) (spread : option ty)
    : option (list call_arg * option rest_args) :=
  let k := length (sg_params s) in
  match sg_rest s, spread with
  | None, None => Some (cargs, None)
  | Some _, None =>
      if Nat.ltb k (length cargs) then
        match rest_values (skipn k cargs) with
        | Some ts => Some (firstn k cargs, Some (RestArgs ts))
        | None => None
        end
      else None
  | Some _, Some t => Some (cargs, Some (RestSpread t))
  | None, Some _ => None
  end.

Lemma split_callb_spec (s : signature) (cargs : list call_arg) (spread : option ty)
    (fixed : list call_arg) (ra : option rest_args) :
  split_call s cargs spread fixed ra <-> split_callb s cargs spread = Some (fixed, ra).
Proof.
  unfold split_call, split_callb.
  destruct (sg_rest s) as [r |], spread as [t |]; cbv zeta.
  - split; [intros [-> ->]; reflexivity | intros [= <- <-]; split; reflexivity].
  - destruct (Nat.ltb_spec (length (sg_params s)) (length cargs)) as [Hlt | Hge].
    + destruct (rest_values (skipn (length (sg_params s)) cargs)) as [ts |] eqn:E.
      * apply rest_values_spec in E. split.
        -- intros (_ & -> & ts' & Hts' & ->). rewrite <- E in Hts'.
           apply map_call_value_inj in Hts' as ->. reflexivity.
        -- intros [= <- <-]. split; [exact Hlt | split; [reflexivity |]].
           exists ts. split; [exact E | reflexivity].
      * split; [| discriminate]. intros (_ & _ & ts & Hts & _).
        apply rest_values_spec in Hts. congruence.
    + split; [intros (Hlt & _); lia | discriminate].
  - split; [contradiction | discriminate].
  - split; [intros [-> ->]; reflexivity | intros [= <- <-]; split; reflexivity].
Qed.

(** The ways to take one call argument: a function argument by each
    definition of the function it names, any other as it is. *)
Definition arg_choices (c : call_arg) : list arg :=
  match c with
  | CallValue t => [AValue t]
  | CallSize n => [ASize n]
  | CallType t => [AType t]
  | CallRef r => [ARef r]
  | CallFunction gs => map AFunction gs
  end.

Lemma arg_choices_spec (c : call_arg) (a : arg) : choose c a <-> In a (arg_choices c).
Proof.
  split.
  - intros []; cbn; try now left. apply in_map. assumption.
  - destruct c; cbn; try (intros [<- | []]; constructor).
    intros Ha. apply in_map_iff in Ha as (g & <- & Hg). now constructor.
Qed.

(** Every way to take the call arguments [cs], one definition per
    function argument. *)
Fixpoint choices (cs : list call_arg) : list (list arg) :=
  match cs with
  | [] => [[]]
  | c :: cs' => flat_map (fun a => map (cons a) (choices cs')) (arg_choices c)
  end.

Lemma choices_spec (cs : list call_arg) (args : list arg) :
  Forall2 choose cs args <-> In args (choices cs).
Proof.
  revert args. induction cs as [| c cs IH]; intros args; cbn.
  - split; [intros H; inversion H; now left | intros [<- | []]; constructor].
  - rewrite in_flat_map. split.
    + intros H. inversion H as [| ? a ? args' Hc Hcs]; subst.
      exists a. split; [now apply arg_choices_spec |].
      apply in_map. now apply IH.
    + intros (a & Ha & Hin). apply in_map_iff in Hin as (args' & <- & Hin).
      constructor; [now apply arg_choices_spec | now apply IH].
Qed.

Section SplitExamples.
Local Open Scope string_scope.

(** [(+ 1 2 3)] against [+] at [int], [(int int...) -> int]: one fixed
    argument and two rest arguments. *)
Example split_add :
  split_callb (rest_sig [SgInt] SgInt SgInt) [CallValue TInt; CallValue TInt; CallValue TInt] None
  = Some ([CallValue TInt], Some (RestArgs [TInt; TInt])).
Proof. reflexivity. Qed.

(** [(+ 1)]: a rest parameter needs at least one rest argument. *)
Example split_add_one :
  split_callb (rest_sig [SgInt] SgInt SgInt) [CallValue TInt] None = None.
Proof. reflexivity. Qed.

(** [(map f xs)], with [f] defined at [int] and at [uint]: two ways to
    take the arguments, one per definition of [f]. *)
Example choices_map :
  let f_int := fixed_sig [SgInt] SgInt in
  let f_uint := fixed_sig [SgUInt] SgUInt in
  choices [CallFunction [f_int; f_uint]; CallValue (TList (SLit 3) TInt)]
  = [[AFunction f_int; AValue (TList (SLit 3) TInt)];
     [AFunction f_uint; AValue (TList (SLit 3) TInt)]].
Proof. reflexivity. Qed.

End SplitExamples.
