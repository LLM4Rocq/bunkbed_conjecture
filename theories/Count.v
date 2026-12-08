(** * Count.v — splitting edge subsets and cardinal arithmetic
    for the bunkbed counterexample. *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement.

(* [path] shadows [fintype.split]: re-import so the ordinal split wins. *)
Import fintype.

Local Open Scope nat_scope.

(** ** Binary split of edge subsets *)

Definition setL (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m1} :=
  [set i | lshift m2 i \in S].

Definition setR (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m2} :=
  [set j | rshift m1 j \in S].

Definition setU (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2})
  : {set 'I_(m1 + m2)} :=
  [set x | match split x with inl i => i \in A | inr j => j \in B end].

Arguments setL {m1 m2} _.
Arguments setR {m1 m2} _.
Arguments setU {m1 m2} _ _.

Lemma split_lshift (m n : nat) (i : 'I_m) : split (lshift n i) = inl i.
Proof. by rewrite -[lshift n i]/(unsplit (inl _ i)) unsplitK. Qed.

Lemma split_rshift (m n : nat) (j : 'I_n) : split (rshift m j) = inr j.
Proof. by rewrite -[rshift m j]/(unsplit (inr _ j)) unsplitK. Qed.

Lemma setUL (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  setL (setU A B) = A.
Proof. by apply/setP => i; rewrite !inE split_lshift. Qed.

Lemma setUR (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  setR (setU A B) = B.
Proof. by apply/setP => j; rewrite !inE split_rshift. Qed.

Lemma setLRK (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) :
  setU (setL S) (setR S) = S.
Proof.
apply/setP => x; rewrite inE.
by case: (split_ordP x) => [i|j] ->; rewrite !inE.
Qed.

Lemma card_split (m1 m2 : nat)
      (P : {set 'I_m1} -> {set 'I_m2} -> bool) :
  #| [set S : {set 'I_(m1 + m2)} | P (setL S) (setR S)] | =
  #| [set p : {set 'I_m1} * {set 'I_m2} | P p.1 p.2] |.
Proof.
have injf : injective (fun p : {set 'I_m1} * {set 'I_m2} => setU p.1 p.2).
  move=> [A1 B1] [A2 B2] eqAB.
  have{eqAB} eqAB : setU A1 B1 = setU A2 B2 := eqAB.
  have eL : A1 = A2.
    by rewrite -[A1](setUL _ _ A1 B1) -[A2](setUL _ _ A2 B2) eqAB.
  have eR : B1 = B2.
    by rewrite -[B1](setUR _ _ A1 B1) -[B2](setUR _ _ A2 B2) eqAB.
  by rewrite eL eR.
rewrite -(card_imset _ injf). apply: eq_card => S.
apply/idP/imsetP => [PS | [[A B] HAB eqS]].
  rewrite inE in PS.
  exists (setL S, setR S); first by rewrite inE /=.
  by rewrite /= setLRK.
rewrite eqS /=.
rewrite inE !setUL !setUR; by rewrite inE in HAB.
Qed.

(** ** Transport of edge sets along an equality of the size bound *)

Definition cast_ord_set (n n' : nat) (e : n = n') (S : {set 'I_n})
  : {set 'I_n'} := (@cast_ord _ _ e) @: S.

Arguments cast_ord_set {n n'} _ _.

(** [imset] of a composition, collapsed form (the stdlib's
    [finset.imset_comp] states the opposite equation; renamed here to
    avoid the shadow) *)
Lemma imset_comp_rev (aT rT sT : finType) (f : aT -> rT) (g : rT -> sT)
      (A : {set aT}) :
  g @: (f @: A) = (g \o f) @: A.
Proof.
apply/setP => y; apply/imsetP/imsetP => [[x /imsetP[z Hz ->] ->] | [x Hx ->]].
  by exists z.
exists (f x); last done.
by apply/imsetP; exists x.
Qed.

Lemma cast_ord_setK (n n' : nat) (e : n = n') :
  cancel (cast_ord_set e) (cast_ord_set (esym e)).
Proof.
have cK : (@cast_ord _ _ (esym e)) \o (@cast_ord _ _ e) =1 fun i => i
  by move=> i; apply: (@cast_ordK _ _ e).
by move=> S; rewrite /cast_ord_set imset_comp_rev (eq_imset _ cK) imset_id.
Qed.

Lemma cast_ord_setKV (n n' : nat) (e : n = n') :
  cancel (cast_ord_set (esym e)) (cast_ord_set e).
Proof.
have cKV : (@cast_ord _ _ e) \o (@cast_ord _ _ (esym e)) =1 fun i => i
  by move=> i; apply: (@cast_ordKV _ _ e).
by move=> S; rewrite /cast_ord_set imset_comp_rev (eq_imset _ cKV) imset_id.
Qed.

Lemma card_cast (n n' : nat) (e : n = n') (P : {set 'I_n'} -> bool) :
  #| [set S : {set 'I_n} | P (cast_ord_set e S)] | =
  #| [set S' : {set 'I_n'} | P S'] |.
Proof.
have inj : injective (cast_ord_set e) := can_inj (@cast_ord_setK _ _ e).
rewrite -(card_imset _ inj). apply: eq_card => S'.
apply/imsetP/idP => [[S HS eqS] | PS].
  by rewrite eqS inE; rewrite inE in HS.
rewrite inE in PS.
exists (cast_ord_set (esym e) S'); last by rewrite cast_ord_setKV.
by rewrite inE cast_ord_setKV.
Qed.

(** ** Edge trees: iterated binary splitting *)

Inductive etree : Type :=
| Leaf (E : ngraph)
| Node (l r : etree).

Fixpoint tflatten (t : etree) : ngraph :=
  match t with
  | Leaf E => E
  | Node l r => tflatten l ++ tflatten r
  end.

Fixpoint tprod (t : etree) : Type :=
  match t with
  | Leaf E => {set 'I_(size E)}
  | Node l r => (tprod l * tprod r)%type
  end.

Fixpoint tsplit (t : etree) : {set 'I_(size (tflatten t))} -> tprod t :=
  match t with
  | Leaf E => fun S => S
  | Node l r =>
      fun S : {set 'I_(size (tflatten (Node l r)))} =>
      let X := cast_ord_set (size_cat (tflatten l) (tflatten r)) S in
      (tsplit l (setL X), tsplit r (setR X))
  end.

Lemma tsplit_Leaf (E : ngraph) (S : {set 'I_(size E)}) :
  tsplit (Leaf E) S = S.
Proof. by []. Qed.

Lemma tsplit_Node (l r : etree)
      (S : {set 'I_(size (tflatten (Node l r)))}) :
  tsplit (Node l r) S =
  (tsplit l (setL (cast_ord_set (size_cat (tflatten l) (tflatten r)) S)),
   tsplit r (setR (cast_ord_set (size_cat (tflatten l) (tflatten r)) S))).
Proof. by []. Qed.

(** ** Instance: the G82 edge tree *)

(** Six gadget blocks in hyperedge order; offsets 10 + 12 * j, j = 0..5. *)
Definition tG82 : etree :=
  Node (Leaf (fan_edges 1 0 2 10))
  (Node (Leaf (fan_edges 1 3 4 22))
  (Node (Leaf (fan_edges 6 4 5 34))
  (Node (Leaf (fan_edges 6 3 7 46))
  (Node (Leaf (fan_edges 8 2 5 58))
        (Leaf (fan_edges 8 7 9 70)))))).

Lemma tflatten_tG82 : tflatten tG82 = G82E.
Proof. by vm_compute. Qed.

Lemma size_fan (a b c off : nat) : size (fan_edges a b c off) = 27.
Proof. by rewrite !size_cat !size_map !size_iota. Qed.
