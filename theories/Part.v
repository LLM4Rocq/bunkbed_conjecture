(** * Part.v — canonical partition codes and their algebra.

    Partitions of 'I_k are represented by canonical codes: c : seq nat
    of length k where c_i is the least element (in enum order) of the
    class of i.  The canonical code of a relation is [c_of_rel]; all
    operations used by the dynamic programs (single-edge merge,
    restriction, join) are proved correct against it. *)

From mathcomp Require Import boot.

Local Open Scope nat_scope.

(** class relation of a code / labeling (positions with the same label) *)
Definition scls (c : seq nat) (i j : nat) : bool := nth 0 c i == nth 0 c j.

(** ... as a relation on 'I_k *)
Definition rcls (k : nat) (c : seq nat) : rel 'I_k :=
  [rel i j : 'I_k | scls c i j].

(** canonical code of a relation on 'I_k: the class representative of i
    is the first vertex connected to i in enum order *)
Definition c_of_rel (k : nat) (r : rel 'I_k) : seq nat :=
  [seq find (connect r i) (enum 'I_k) | i : 'I_k].

Section BaseLemmas.

Lemma size_c_of_rel (k : nat) (r : rel 'I_k) : size (c_of_rel k r) = k.
Proof. by rewrite size_map size_enum_ord. Qed.

(* pointwise-equal predicates have the same find *)
Lemma find_ext (T : Type) (p q : pred T) (s : seq T) :
  p =1 q -> find p s = find q s.
Proof. by move=> hpq; elim: s => //= x s ->; rewrite hpq. Qed.

(* connect of a symmetric relation is symmetric *)
Lemma connect_symmetric (T : finType) (e : rel T) :
  symmetric e -> symmetric (connect e).
Proof.
move=> sym x y.
have hsym : connect e =2 connect (SimplRel (fun z => e^~ z)).
  by apply: eq_connect => a b /=; rewrite sym.
by rewrite hsym connect_rev.
Qed.

(* the code of i is found in enum and satisfies the predicate *)
Lemma find_connect_spec (k : nat) (r : rel 'I_k) (i : 'I_k) :
  connect r i (nth i (enum 'I_k) (find (connect r i) (enum 'I_k))).
Proof.
apply: (nth_find i).
apply/hasP; exists i; first by rewrite mem_enum.
exact: connect0.
Qed.

(* the code only depends on the class *)
Lemma find_connect_same (k : nat) (r : rel 'I_k) :
  symmetric r -> forall x y : 'I_k,
  connect r x y ->
  find (connect r x) (enum 'I_k) = find (connect r y) (enum 'I_k).
Proof.
move=> sym x y hxy.
apply: find_ext => z.
apply/idP/idP => h.
  by apply: connect_trans h; rewrite (@connect_symmetric _ _ sym).
by apply: connect_trans h.
Qed.

Lemma scls_c_of_rel (k : nat) (r : rel 'I_k) :
  symmetric r -> forall x y : 'I_k, scls (c_of_rel k r) x y = connect r x y.
Proof.
move=> sym x y.
rewrite /scls /c_of_rel /=.
have ltk (v : 'I_k) : v < size (enum 'I_k).
  by rewrite size_enum_ord; exact: ltn_ord.
rewrite !(nth_map x _ _ (ltk _)) !nth_ord_enum.
apply/eqP/idP => [h|h]; last exact: find_connect_same.
move/eqP: h => h.
have hx := find_connect_spec k r x.
have hy := find_connect_spec k r y.
have hlt0 (v : 'I_k) : find (connect r v) (enum 'I_k) < size (enum 'I_k).
  by rewrite -has_find; apply/hasP; exists v;
    rewrite ?mem_enum //; exact: connect0.
have hlt (v : 'I_k) : find (connect r v) (enum 'I_k) < k.
  by move: (hlt0 v); rewrite size_enum_ord.
suff hval : nth x (enum 'I_k) (find (connect r x) (enum 'I_k)) =
             nth y (enum 'I_k) (find (connect r y) (enum 'I_k)).
  rewrite hval in hx.
  have hvy : connect r (nth y (enum 'I_k) (find (connect r y) (enum 'I_k))) y.
    by rewrite (@connect_symmetric _ _ sym).
  exact: (connect_trans hx hvy).
move/eqP: h => h; rewrite {}h.
apply: val_inj.
rewrite (nth_ord_enum x (Ordinal (hlt y))) (nth_ord_enum y (Ordinal (hlt y))).
by [].
Qed.

End BaseLemmas.
