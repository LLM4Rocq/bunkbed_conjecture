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

(** extensionality: the code only depends on the connect relation *)
Lemma c_of_rel_ext (k : nat) (r1 r2 : rel 'I_k) :
  connect r1 =2 connect r2 -> c_of_rel k r1 = c_of_rel k r2.
Proof.
move=> h.
apply: eq_map => z.
apply: find_ext => w; exact: h.
Qed.

(** connect over the class relation of a labeling is the labeling itself *)
Lemma connect_rcls (k : nat) (c : seq nat) :
  forall x y : 'I_k, connect (rcls k c) x y = scls c x y.
Proof.
move=> x y.
apply/idP/idP; last exact: connect1.
move/connectP => [p hp hlast].
elim: p x hp hlast => /=; first by move=> x _ ->; rewrite /scls.
move=> a l ih x /andP [hxa hl] hlast.
move: (ih a hl hlast) => h2.
rewrite hlast in h2 |- *.
move/eqP: hxa => e1; move/eqP: h2 => e2.
apply/eqP. by rewrite e1 e2.
Qed.

(** nth entry of a canonical code *)
Lemma nth_c_of_rel (k : nat) (r : rel 'I_k) (i : 'I_k) :
  nth 0 (c_of_rel k r) i = find (connect r i) (enum 'I_k).
Proof.
have ltk : i < size (enum 'I_k) by rewrite size_enum_ord; exact: ltn_ord.
rewrite /c_of_rel (nth_map i _ _ ltk) nth_ord_enum.
by [].
Qed.

(** canonical codes: codes that are the code of their own class relation *)
Definition canon (k : nat) (c : seq nat) : Prop :=
  size c = k /\ 
  forall i : 'I_k, nth 0 c i = find (fun j : 'I_k => scls c i j) (enum 'I_k).

Lemma canon_c_of_rel (k : nat) (r : rel 'I_k) :
  symmetric r -> canon k (c_of_rel k r).
Proof.
move=> sym.
split; first exact: size_c_of_rel.
move=> i.
rewrite nth_c_of_rel.
apply: find_ext => j.
exact: (esym (scls_c_of_rel k r sym i j)).
Qed.

(** two canonical codes with the same classes are equal *)
Lemma canon_eq (k : nat) (c1 c2 : seq nat) :
  canon k c1 -> canon k c2 ->
  (forall i j : 'I_k, scls c1 i j = scls c2 i j) -> c1 = c2.
Proof.
move=> [s1 e1] [s2 e2] h.
apply: (eq_from_nth (x0 := 0)); first by rewrite s1 s2.
move=> i; rewrite s1 => hik.
rewrite (e1 (Ordinal hik)) (e2 (Ordinal hik)) /=.
apply: find_ext => j; exact: (h (Ordinal hik) j).
Qed.

End BaseLemmas.


(** ** Single-edge merge *)

(** merge the classes of positions x and y, keeping min-rep labels *)
Definition pmerge (c : seq nat) (x y : nat) : seq nat :=
  let lx := nth 0 c x in
  let ly := nth 0 c y in
  if lx == ly then c
  else map (fun l => if l == maxn lx ly then minn lx ly else l) c.

(** label algebra of one merge *)
Lemma mrg (lx ly a b : nat) : lx != ly ->
  ((if a == maxn lx ly then minn lx ly else a) ==
   (if b == maxn lx ly then minn lx ly else b))
  = (a == b) || ((a == lx) && (b == ly)) || ((a == ly) && (b == lx)).
Proof.
move=> h.
case: (ltnP lx ly) => hl.
  case: (eqVneq a ly) => [->|hay]; case: (eqVneq b ly) => [->|hby].
  - by rewrite !(eqxx, orbT).
  - by rewrite andbF !orbF andTb eq_sym.
  - by rewrite (negbTE hay) andbT andFb !orbF.
  - by rewrite andbF andFb !orbF.
case: (eqVneq a lx) => [->|hax]; case: (eqVneq b lx) => [->|hbx].
- by rewrite !(eqxx, orbT).
- by rewrite andTb andbF !orbF eq_sym.
- by rewrite andFb andbT (negbTE hax) !orbF.
- by rewrite andFb andbF !orbF.
Qed.

(** classes after one merge (pure label statement, any labeling) *)
Lemma scls_pmerge (c : seq nat) (x y i j : nat) :
  scls (pmerge c x y) i j =
  scls c i j || ((scls c i x) && (scls c j y)) || ((scls c i y) && (scls c j x)).
Proof.
rewrite /pmerge.
case hxy : (nth 0 c x == nth 0 c y) => /=.
  move/eqP: hxy => hxy.
  rewrite /scls.
  case hij : (nth 0 c i == nth 0 c j); first by rewrite !orTb.
  suff -> : ((nth 0 c i == nth 0 c x) && (nth 0 c j == nth 0 c y)) ||
            ((nth 0 c i == nth 0 c y) && (nth 0 c j == nth 0 c x)) = false.
    by [].
  apply/negbTE/negP => /orP [/andP [/eqP e1 /eqP e2]|/andP [/eqP e1 /eqP e2]].
    by rewrite e1 hxy e2 eqxx in hij.
  by rewrite e1 e2 -hxy eqxx in hij.
have hnth z : nth 0 [seq (if l == maxn (nth 0 c x) (nth 0 c y)
                          then minn (nth 0 c x) (nth 0 c y) else l) | l <- c] z =
              (if nth 0 c z == maxn (nth 0 c x) (nth 0 c y)
               then minn (nth 0 c x) (nth 0 c y) else nth 0 c z).
  case: (ltnP z (size c)) => hz.
    by rewrite (nth_map 0 _ _ hz).
  have hzm : size [seq (if l == maxn (nth 0 c x) (nth 0 c y)
                        then minn (nth 0 c x) (nth 0 c y) else l) | l <- c] <= z.
    by rewrite size_map.
  rewrite (@nth_default _ _ _ _ hzm) (@nth_default _ _ _ _ hz).
  set lx := nth 0 c x; set ly := nth 0 c y.
  case h01 : (0 == maxn lx ly); last by [].
  move/eqP: h01 => h01.
  apply/eqP; rewrite eqn_leq leq0n /=; rewrite h01.
  exact: leq_trans (geq_minl _ _) (leq_maxl _ _).
rewrite /scls !hnth.
exact: mrg (negbT hxy).
Qed.

(** ** Pair-closure and merge vs canonical codes *)

(** union of relations and the undirected pair-edge *)
Definition runion (T : finType) (r1 r2 : rel T) : rel T :=
  [rel a b | r1 a b || r2 a b].

Definition rpair (T : finType) (x y : T) : rel T :=
  [rel a b | ((a == x) && (b == y)) || ((a == y) && (b == x))].

Arguments runion {T} r1 r2.
Arguments rpair {T} x y.

Lemma rpair_sym (T : finType) (x y : T) : symmetric (rpair x y).
Proof.
by move=> a b; rewrite /rpair /=; case: (a == x); case: (b == y);
  case: (b == x); case: (a == y).
Qed.

Lemma runion_sym (T : finType) (r1 r2 : rel T) :
  symmetric r1 -> symmetric r2 -> symmetric (runion r1 r2).
Proof. by move=> s1 s2 a b; rewrite /runion /= s1 s2. Qed.

(** closing a symmetric relation by one undirected pair *)
Lemma connect_add_pair (T : finType) (r : rel T) (X Y x y : T) :
  symmetric r ->
  connect (runion r (rpair X Y)) x y =
  connect r x y || ((connect r x X) && (connect r Y y)) ||
                ((connect r x Y) && (connect r X y)).
Proof.
move=> sym.
have srr : subrel r (connect (runion r (rpair X Y))).
  move=> a b hab. apply: connect1. by rewrite /runion /= hab.
have subr := connect_sub srr.
have srp : subrel (rpair X Y) (connect (runion r (rpair X Y))).
  move=> a b hab. apply: connect1. by rewrite /runion /= hab orbT.
apply/idP/idP; last first.
  case/orP => [h|h].
    case/orP: h => h; first exact: (connect_sub srr h).
    move/andP: h => [h1 h2].
    have hxy : connect (runion r (rpair X Y)) X Y.
      by apply: srp; rewrite /rpair /= !(eqxx, orTb).
    exact: (connect_trans (connect_trans (connect_sub srr h1) hxy)
                         (connect_sub srr h2)).
  move/andP: h => [h1 h2].
  have hxy : connect (runion r (rpair X Y)) Y X.
    by apply: srp; rewrite /rpair /= !(eqxx, orbT).
  exact: (connect_trans (connect_trans (connect_sub srr h1) hxy)
                       (connect_sub srr h2)).
move/connectP => [p hp hlast].
elim: p x hp hlast => /=; first by move=> x _ ->; rewrite connect0.
move=> a l ih x /andP [hxa hl] hlast.
move: (ih _ hl hlast) => ihres.
move: hxa; rewrite /runion /= => /orP [hx|hx].
  case/orP: ihres => h1.
    case/orP: h1 => h1.
      by rewrite (connect_trans (connect1 hx) h1) orTb.
    move/andP: h1 => [h1 h2].
    by rewrite (connect_trans (connect1 hx) h1) h2 !(orbT, orTb).
  move/andP: h1 => [h1 h2].
  by rewrite (connect_trans (connect1 hx) h1) h2 !(orbT, orTb).
move: hx; rewrite /rpair /= => /orP [/andP [/eqP ex /eqP ea]|/andP [/eqP ex /eqP ea]].
  rewrite ex; rewrite ea in ihres.
  case/orP: ihres => h1.
    case/orP: h1 => h1.
      by rewrite connect0 h1 !(orbT, orTb).
    move/andP: h1 => [h1 h2].
    rewrite (@connect_symmetric _ _ sym) in h1.
    by rewrite (connect_trans h1 h2) orTb.
  move/andP: h1 => [h1 h2].
  by rewrite h2 orTb.
rewrite ex; rewrite ea in ihres.
case/orP: ihres => h1.
  case/orP: h1 => h1.
    by rewrite connect0 h1 !(orbT, orTb).
  move/andP: h1 => [h1 h2].
  by rewrite h2 orTb.
move/andP: h1 => [h1 h2].
rewrite (@connect_symmetric _ _ sym) in h1.
by rewrite (connect_trans h1 h2) orTb.
Qed.
