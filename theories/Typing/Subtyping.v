(** * Subtyping

    The subtyping preorder and the join (spec 2.3.2): contract-literal
    types, structural sub-traits and equivalent traits, the join among
    principal-like types (two distinct equivalent traits join to
    [principal]), the join of a set taken as a whole rather than as a
    pairwise fold, and the "meet" relation used by overload checks. With
    equivalent traits, the join is not a least upper bound in the
    order-theoretic sense. *)

From ClarityCert Require Import
  Common.Base
  Syntax.Principals
  Syntax.Types.

(** ** Sub-traits

    [(trait X) <: (trait Y)] when every function required by [Y] is
    present in [X] with an identical signature (spec 2.3.2): name, kind
    and types. Two distinct traits that require the same functions are
    equivalent: each is a sub-trait of the other, and they stay distinct
    types. Which functions a trait requires is read from the trait
    definitions ([trait_defs], [Syntax.Types]); a sub-trait relation
    involving a trait with no definition is false. *)

(** [sigs] has the signature [s]. *)
Definition has_sig (sigs : list fn_sig) (s : fn_sig) : bool :=
  existsb (fun s' => if fn_sig_eq_dec s s' then true else false) sigs.

Lemma has_sig_In (sigs : list fn_sig) (s : fn_sig) :
  has_sig sigs s = true <-> In s sigs.
Proof.
  unfold has_sig. rewrite existsb_exists. split.
  - intros [s' [Hin Heq]]. destruct (fn_sig_eq_dec s s'); congruence.
  - intros Hin. exists s. split; [exact Hin |].
    destruct (fn_sig_eq_dec s s); congruence.
Qed.

Definition sub_trait (defs : trait_defs) (x y : trait_id) : bool :=
  match defs x, defs y with
  | Some sx, Some sy => forallb (has_sig sx) sy
  | _, _ => false
  end.

Definition equivalent_traits (defs : trait_defs) (x y : trait_id) : bool :=
  sub_trait defs x y && sub_trait defs y x.

(** [x] is a sub-trait of [y] when every signature of [y] is one of
    [x]. *)
Lemma sub_trait_spec (defs : trait_defs) (x y : trait_id) :
  sub_trait defs x y = true <->
  exists sx sy, defs x = Some sx /\ defs y = Some sy /\
                (forall s, In s sy -> In s sx).
Proof.
  unfold sub_trait. destruct (defs x) as [sx |], (defs y) as [sy |];
    split; try discriminate; try (intros (? & ? & H & H' & _); discriminate).
  - rewrite forallb_forall. intros H. exists sx, sy.
    split; [reflexivity | split; [reflexivity |]].
    intros s Hs. apply has_sig_In, H, Hs.
  - intros (sx' & sy' & Hx & Hy & H). injection Hx as <-. injection Hy as <-.
    apply forallb_forall. intros s Hs. apply has_sig_In, H, Hs.
Qed.

Lemma sub_trait_refl (defs : trait_defs) (x : trait_id) (sx : list fn_sig) :
  defs x = Some sx -> sub_trait defs x x = true.
Proof.
  intros Hx. apply sub_trait_spec. exists sx, sx. auto.
Qed.

Lemma sub_trait_trans (defs : trait_defs) (x y z : trait_id) :
  sub_trait defs x y = true -> sub_trait defs y z = true -> sub_trait defs x z = true.
Proof.
  rewrite !sub_trait_spec.
  intros (sx & sy & Hx & Hy & Hxy) (sy' & sz & Hy' & Hz & Hyz).
  rewrite Hy in Hy'. injection Hy' as <-.
  exists sx, sz. auto.
Qed.

(** The traits of 2.3.2: [p] requires [f] and [g], [q] requires [f]
    and [h], [r] requires only [f]; [a] and [b] both require [f] and
    [g]. [p] and [q] are sub-traits of [r] and not of each other; [a]
    and [b] are equivalent. *)
Section TraitExamples.
  Let sig (name : string) : fn_sig :=
    {| fs_name := name; fs_kind := IfPublic; fs_params := [];
       fs_result := TResponse TBool TUInt |}.
  Let trait (name : string) : trait_id :=
    {| ti_contract := example_contract; ti_name := name |}.
  Let defs : trait_defs := fun x =>
    match ti_name x with
    | "p" | "a" | "b" => Some [sig "f"; sig "g"]
    | "q" => Some [sig "f"; sig "h"]
    | "r" => Some [sig "f"]
    | _ => None
    end%string.

  Example trait_examples :
    sub_trait defs (trait "p") (trait "r") = true
    /\ sub_trait defs (trait "q") (trait "r") = true
    /\ sub_trait defs (trait "p") (trait "q") = false
    /\ sub_trait defs (trait "r") (trait "p") = false
    /\ equivalent_traits defs (trait "a") (trait "b") = true
    /\ sub_trait defs (trait "z") (trait "z") = false.
  Proof. repeat split. Qed.
End TraitExamples.
