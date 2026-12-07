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

(** merge the classes of positions x and y, keeping min-rep labels;
    when lx = ly the map is the identity *)
Definition pmerge (c : seq nat) (x y : nat) : seq nat :=
  let lx := nth 0 c x in
  let ly := nth 0 c y in
  map (fun l => if l == maxn lx ly then minn lx ly else l) c.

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
have hnth z : nth 0 (pmerge c x y) z =
              (if nth 0 c z == maxn (nth 0 c x) (nth 0 c y)
               then minn (nth 0 c x) (nth 0 c y) else nth 0 c z).
  rewrite /pmerge.
  case: (ltnP z (size c)) => hz.
    by rewrite (nth_map 0 _ _ hz).
  rewrite (@nth_default _ _ _ _ hz).
  have hzm : size [seq (if l == maxn (nth 0 c x) (nth 0 c y)
                        then minn (nth 0 c x) (nth 0 c y) else l) | l <- c] <= z.
    by rewrite size_map.
  rewrite (@nth_default _ _ _ _ hzm).
  set lx := nth 0 c x; set ly := nth 0 c y.
  case h01 : (0 == maxn lx ly); last by [].
  move/eqP: h01 => h01.
  apply/eqP; rewrite eqn_leq leq0n /=; rewrite h01.
  exact: leq_trans (geq_minl _ _) (leq_maxl _ _).
rewrite /scls !hnth.
set lx := nth 0 c x; set ly := nth 0 c y.
case hxy : (lx == ly) => /=.
  move/eqP: hxy => hxy.
  rewrite hxy maxnn minnn.
  case: (eqVneq (nth 0 c i) ly) => [->|hi]; case: (eqVneq (nth 0 c j) ly) => [|hj].
  - by move=> _; rewrite !eqxx orTb.
  - by rewrite (eq_sym _ (nth 0 c j)) (negbTE hj) !andbF !orbF.
  - by move=> hj_eq; rewrite hj_eq (negbTE hi) !andFb !orbF.
  - by rewrite !andFb !orbF.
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

(** ** find via minimality *)

Lemma find_eq (T : Type) (x0 : T) (p : pred T) (s : seq T) (m : nat) :
  m <= size s ->
  (m < size s -> p (nth x0 s m)) ->
  (forall j, j < m -> p (nth x0 s j) = false) ->
  find p s = m.
Proof.
move=> hle msat mbelow.
have hfm : find p s <= m.
  case: (ltnP m (size s)) => hms.
    have hsat := msat hms.
    rewrite leqNgt; apply/negP => hmf.
    by have := before_find x0 hmf; rewrite hsat.
  exact: leq_trans (find_size _ _) hms.
have hmf : m <= find p s.
  case: (ltnP m (size s)) => hms.
    rewrite leqNgt; apply/negP => hmf2.
    have hhas : has p s by rewrite has_find; exact: ltn_trans hmf2 hms.
    have hpf := nth_find x0 hhas.
    by rewrite (mbelow _ hmf2) in hpf.
  have hm : m = size s by apply/eqP; rewrite eqn_leq hle hms.
  rewrite hm.
  rewrite leqNgt; apply/negP => hmf2.
  have hhas : has p s by rewrite has_find.
  rewrite -hm in hmf2.
  have hpf := nth_find x0 hhas.
  by rewrite (mbelow _ hmf2) in hpf.
by apply/eqP; rewrite eqn_leq hfm hmf.
Qed.

Lemma find_le_nth (T : Type) (x0 : T) (p : pred T) (s : seq T) (j : nat) :
  p (nth x0 s j) -> j < size s -> find p s <= j.
Proof.
move=> hj hs.
rewrite leqNgt; apply/negP => hf.
by move: (before_find x0 hf); rewrite hj.
Qed.

(** ** merge preserves canonicality *)

Lemma canon_pmerge (k : nat) (c : seq nat) (x y : nat) :
  canon k c -> canon k (pmerge c x y).
Proof.
move=> [hsz hfind].
have hC0 (hk : 0 < k) : nth 0 c (Ordinal hk) = 0.
  rewrite (hfind (Ordinal hk)).
  apply: (@find_eq _ (Ordinal hk) _ _ 0 _ _ _).
  - by [].
  - move=> _.
    rewrite (nth_ord_enum (Ordinal hk) (Ordinal hk)).
    by rewrite /scls eqxx.
  - by move=> j; rewrite ltn0.
have hsp (a : 'I_k) (hml : nth 0 c a < k) : scls c a (Ordinal hml).
  have hh : has (fun j : 'I_k => scls c a j) (enum 'I_k).
    apply/hasP; exists a; first by rewrite mem_enum.
    by rewrite /scls eqxx.
  have hsp0 := @nth_find _ a (fun j : 'I_k => scls c a j) (enum 'I_k) hh.
  rewrite -(hfind a) in hsp0.
  rewrite (nth_ord_enum a (Ordinal hml)) in hsp0.
  exact: hsp0.
have hfl (b : 'I_k) (j : nat) (hj : j < k) :
    scls c b (Ordinal hj) -> nth 0 c b <= j.
  move=> hsat.
  have e3 : nth b (enum 'I_k) j = Ordinal hj.
    exact: (nth_ord_enum b (Ordinal hj)).
  have hsat2 : scls c b (nth b (enum 'I_k) j) by rewrite e3.
  rewrite (hfind b).
  have hjs : j < size (enum 'I_k) by rewrite size_enum_ord.
  exact: (@find_le_nth _ b _ _ _ hsat2 hjs).
have hfix (a : 'I_k) : nth 0 c (nth 0 c a) = nth 0 c a.
  set mi := nth 0 c a.
  have hfs : find (fun j : 'I_k => scls c a j) (enum 'I_k) < k.
    rewrite -[X in _ < X]size_enum_ord -has_find.
    apply/hasP; exists a; first by rewrite mem_enum.
    by rewrite /scls eqxx.
  have hml : mi < k by rewrite /mi (hfind a); exact: hfs.
  rewrite (_ : nth 0 c mi = nth 0 c (Ordinal hml)) //.
  rewrite (hfind (Ordinal hml)).
  apply: (@find_eq _ (Ordinal hml) _ _ mi _ _ _).
  - rewrite size_enum_ord; exact: ltnW hml.
  - move=> _.
    rewrite (nth_ord_enum (Ordinal hml) (Ordinal hml)).
    by rewrite /scls eqxx.
  - move=> j hj.
    have hj2 : j < k by exact: ltn_trans hj hml.
    rewrite (nth_ord_enum (Ordinal hml) (Ordinal hj2)).
    apply/negbTE/negP => hsat.
    move: (hsp a hml). move/eqP => e2.
    move/eqP: hsat => e1.
    have hsA : scls c a (Ordinal hj2) by rewrite /scls e2 e1.
    have := hfl a j hj2 hsA.
    move=> hge. have hjj := ltn_leq_trans hj hge.
    by rewrite ltnn in hjj.
split; first by rewrite /pmerge size_map hsz.
move=> i.
have hk : 0 < k by exact: leq_ltn_trans (leq0n i) (ltn_ord i).
have hbound (z : nat) : nth 0 c z < k.
  case: (ltnP z k) => hz.
  - have hle : nth 0 c (Ordinal hz) <= z.
      by apply: (hfl (Ordinal hz) z hz); rewrite /scls eqxx.
    exact: leq_ltn_trans hle hz.
  - rewrite -hsz in hz.
    by rewrite (@nth_default _ _ _ _ hz).
have hfixv (z : nat) : nth 0 c (nth 0 c z) = nth 0 c z.
  case: (ltnP z k) => hz.
  - exact: hfix (Ordinal hz).
  - rewrite -hsz in hz.
    rewrite (@nth_default _ _ _ _ hz).
    exact: hC0 hk.
have hminv (z : nat) (j0 : 'I_k) : scls c z j0 -> nth 0 c z <= j0.
  case: (ltnP z k) => hz.
  - move=> h.
    exact: (hfl (Ordinal hz) j0 (ltn_ord j0) h).
  - move=> _.
    rewrite -hsz in hz.
    rewrite (@nth_default _ _ _ _ hz).
    exact: leq0n.
set lx := nth 0 c x.
set ly := nth 0 c y.
have hlxK : lx < k by exact: hbound x.
have hlyK : ly < k by exact: hbound y.
have hlxfix : nth 0 c lx = lx by exact: hfixv x.
have hlyfix : nth 0 c ly = ly by exact: hfixv y.
have hmK : minn lx ly < k.
  exact: leq_ltn_trans (geq_minl lx ly) hlxK.
have hnth (z : nat) : nth 0 (pmerge c x y) z =
    if nth 0 c z == maxn lx ly then minn lx ly else nth 0 c z.
  rewrite /pmerge.
  case: (ltnP z (size c)) => hz.
  - by rewrite (nth_map 0 _ _ hz).
  - rewrite (@nth_default _ _ _ _ hz).
    have hzm : size [seq (if l == maxn (nth 0 c x) (nth 0 c y)
                          then minn (nth 0 c x) (nth 0 c y) else l)
                        | l <- c] <= z.
      by rewrite size_map.
    rewrite (@nth_default _ _ _ _ hzm).
    case h01 : (0 == maxn lx ly); last by [].
    move/eqP: h01 => h01.
    apply/eqP; rewrite eqn_leq leq0n /=; rewrite h01.
    exact: leq_trans (geq_minl _ _) (leq_maxl _ _).
rewrite hnth.
set li := nth 0 c i.
have hliK : li < k by exact: hbound i.
have hlifix : nth 0 c li = li by exact: hfixv i.
case hliM : (li == maxn lx ly) => /=.
- symmetry.
  apply: (find_eq _ i _ _ (minn lx ly)).
  + rewrite size_enum_ord; exact: ltnW hmK.
  + move=> _.
    rewrite (nth_ord_enum i (Ordinal hmK)) /= scls_pmerge.
    case: (ltnP lx ly) => hcmp.
    * have eM : maxn lx ly = ly.
        by apply/maxn_idPr; exact: ltnW hcmp.
      apply/orP; right; apply/andP; split.
      -- rewrite /scls -/li -/ly.
         move: hliM; rewrite eM => /eqP ->.
         by rewrite eqxx.
      -- rewrite /scls -/lx.
         by rewrite hlxfix eqxx.
    * have eM : maxn lx ly = lx by apply/maxn_idPl.
      apply/orP; left; apply/orP; right; apply/andP; split.
      -- rewrite /scls -/li -/lx.
         move: hliM; rewrite eM => /eqP ->.
         by rewrite eqxx.
      -- rewrite /scls -/ly.
         by rewrite hlyfix eqxx.
  + move=> j hj.
    have hj2 : j < k by exact: ltn_trans hj hmK.
    rewrite (nth_ord_enum i (Ordinal hj2)) /= scls_pmerge.
    have hmle : minn lx ly <= li.
      move: hliM => /eqP ->.
      exact: leq_trans (geq_minl _ _) (leq_maxl _ _).
    have hf1 : scls c i j = false.
      apply/negbTE/negP => h.
      have hlij : li <= j by exact: hminv i (Ordinal hj2) h.
      have h0 : j < j.
        exact: ltn_leq_trans hj (leq_trans hmle hlij).
      by rewrite ltnn in h0.
    have hf2 : scls c i x && scls c j y = false.
      apply/negbTE/negP; move/andP => [_ hoy].
      have hlyj : ly <= j.
        have hsyo : scls c y j.
          move: hoy; rewrite /scls -/ly; move/eqP => e.
          by rewrite e eqxx.
        exact: hminv y (Ordinal hj2) hsyo.
      have h0 : j < j.
        exact: ltn_leq_trans hj (leq_trans (geq_minr lx ly) hlyj).
      by rewrite ltnn in h0.
    have hf3 : scls c i y && scls c j x = false.
      apply/negbTE/negP; move/andP => [_ hox].
      have hlxj : lx <= j.
        have hsxo : scls c x j.
          move: hox; rewrite /scls -/lx; move/eqP => e.
          by rewrite e eqxx.
        exact: hminv x (Ordinal hj2) hsxo.
      have h0 : j < j.
        exact: ltn_leq_trans hj (leq_trans (geq_minl lx ly) hlxj).
      by rewrite ltnn in h0.
    by rewrite hf1 hf2 hf3.
- symmetry.
  apply: (find_eq _ i _ _ li).
  + rewrite size_enum_ord; exact: ltnW hliK.
  + move=> _.
    rewrite (nth_ord_enum i (Ordinal hliK)) /= scls_pmerge.
    apply/orP; left; apply/orP; left.
    rewrite /scls -/li.
    by rewrite hlifix eqxx.
  + move=> j hj.
    have hj2 : j < k by exact: ltn_trans hj hliK.
    rewrite (nth_ord_enum i (Ordinal hj2)) /= scls_pmerge.
    have hf1 : scls c i j = false.
      apply/negbTE/negP => h.
      have hlij : li <= j by exact: hminv i (Ordinal hj2) h.
      have h0 : j < j by exact: ltn_leq_trans hj hlij.
      by rewrite ltnn in h0.
    have hf2 : scls c i x && scls c j y = false.
      apply/negbTE/negP; move/andP => [hix hoy].
      have elx : li = lx by move: hix; rewrite /scls -/li -/lx => /eqP.
      have hlyj : ly <= j.
        have hsyo : scls c y j.
          move: hoy; rewrite /scls -/ly; move/eqP => e.
          by rewrite e eqxx.
        exact: hminv y (Ordinal hj2) hsyo.
      rewrite elx in hj.
      have h1 : ly < lx by exact: leq_ltn_trans hlyj hj.
      have eM : maxn lx ly = lx.
        by apply/maxn_idPl; exact: ltnW h1.
      by rewrite elx eM eqxx in hliM.
    have hf3 : scls c i y && scls c j x = false.
      apply/negbTE/negP; move/andP => [hiy hox].
      have ely : li = ly by move: hiy; rewrite /scls -/li -/ly => /eqP.
      have hlxj : lx <= j.
        have hsxo : scls c x j.
          move: hox; rewrite /scls -/lx; move/eqP => e.
          by rewrite e eqxx.
        exact: hminv x (Ordinal hj2) hsxo.
      rewrite ely in hj.
      have h1 : lx < ly by exact: leq_ltn_trans hlxj hj.
      have eM : maxn lx ly = ly.
        by apply/maxn_idPr; exact: ltnW h1.
      by rewrite ely eM eqxx in hliM.
    by rewrite hf1 hf2 hf3.
Qed.

(** merge is the canonical code of the one-pair closure *)
Lemma pmerge_c_of_rel (k : nat) (r : rel 'I_k) (X Y : 'I_k) :
  symmetric r ->
  c_of_rel k (runion r (rpair X Y)) = pmerge (c_of_rel k r) X Y.
Proof.
move=> sym.
have sym2 : symmetric (runion r (rpair X Y)).
  exact: (@runion_sym _ _ _ sym (@rpair_sym _ X Y)).
apply: canon_eq.
- exact: (canon_c_of_rel _ _ sym2).
- apply: canon_pmerge.
  exact: (canon_c_of_rel _ _ sym).
- move=> i j.
  rewrite (scls_c_of_rel _ _ sym2 i j).
  rewrite scls_pmerge !(scls_c_of_rel _ _ sym).
  rewrite (connect_add_pair _ _ X Y i j sym).
  by rewrite (@connect_symmetric _ _ sym Y j)
             (@connect_symmetric _ _ sym X j).
Qed.

(** ** Restriction of a partition code to a subset of keys *)

Section Restriction.

(** nat value of the i-th key (total: no ordinal default needed) *)
Definition kval (k : nat) (keys : seq 'I_k) (i : nat) : nat :=
  nth 0 (map val keys) i.

Lemma kval_lt (k : nat) (keys : seq 'I_k) (i : nat) :
  i < size keys -> kval k keys i < k.
Proof.
move=> hi.
have hi' : i < size (map val keys) by rewrite size_map.
have hm := mem_nth 0 hi'.
rewrite /kval.
by move/mapP: hm => [u _ ->]; exact: ltn_ord.
Qed.

Lemma key_bnd (k k' : nat) (keys : seq 'I_k) :
  k' = size keys -> forall i : 'I_k', i < size keys.
Proof. by move=> hk' i; rewrite -hk'; exact: ltn_ord. Qed.

(** the i-th key as an ordinal, given the size hypothesis *)
Definition kget (k k' : nat) (keys : seq 'I_k) (hk' : k' = size keys)
  (i : 'I_k') : 'I_k :=
  Sub (kval k keys i) (kval_lt _ _ _ (key_bnd _ _ _ hk' i)).
Arguments kget {k k'} keys hk' i.

(** key-restricted relation: connect r through the key images;
    out-of-range indices (absent when k' = size keys) fall back to
    a diagonal edge so that the relation stays reflexive there *)
Definition rel_rest (k k' : nat) (keys : seq 'I_k) (r : rel 'I_k)
  : rel 'I_k' :=
  [rel i j : 'I_k' |
   match insub (kval k keys i), insub (kval k keys j) with
   | Some u, Some v => connect r u v
   | _, _ => i == j
   end].

(** on-range behavior of the restricted relation *)
Lemma rel_restE (k k' : nat) (keys : seq 'I_k) (r : rel 'I_k)
  (hk' : k' = size keys) (i j : 'I_k') :
  rel_rest k k' keys r i j = connect r (kget keys hk' i) (kget keys hk' j).
Proof.
rewrite /rel_rest /= /kget.
rewrite (insubT (fun m : nat => m < k)
                (kval_lt _ _ _ (key_bnd _ _ _ hk' i))).
rewrite (insubT (fun m : nat => m < k)
                (kval_lt _ _ _ (key_bnd _ _ _ hk' j))).
by [].
Qed.

Lemma rel_rest_sym (k k' : nat) (keys : seq 'I_k) (r : rel 'I_k)
  (hk' : k' = size keys) :
  symmetric r -> symmetric (rel_rest k k' keys r).
Proof.
move=> sym i j.
by rewrite !rel_restE (@connect_symmetric _ _ sym).
Qed.

(** connect of the restricted relation collapses to connect r *)
Lemma connect_rel_rest (k k' : nat) (keys : seq 'I_k) (r : rel 'I_k)
  (hk' : k' = size keys) (i j : 'I_k') :
  connect (rel_rest k k' keys r) i j =
  connect r (kget keys hk' i) (kget keys hk' j).
Proof.
apply/idP/idP; last first.
  move=> h. apply: connect1. by rewrite rel_restE.
move/connectP => [p hp hlast].
elim: p i hp hlast => /=.
  move=> a _ ->. exact: connect0.
move=> a l ih b /andP [hba hl] hlast.
rewrite rel_restE in hba.
exact: (connect_trans hba (ih a hl hlast)).
Qed.

Lemma rcls_sym (k : nat) (c : seq nat) : symmetric (rcls k c).
Proof. by move=> i j; rewrite /rcls /= /scls eq_sym. Qed.

(** re-canonicalized restriction of a code to the key positions *)
Definition prest (k k' : nat) (keys : seq 'I_k) (c : seq nat)
  : seq nat :=
  c_of_rel k' (rel_rest k k' keys (rcls k c)).

Lemma canon_prest (k k' : nat) (keys : seq 'I_k) (c : seq nat) :
  canon k c -> k' = size keys -> canon k' (prest k k' keys c).
Proof.
move=> _ hk'.
exact: (canon_c_of_rel _ _ (rel_rest_sym _ _ _ _ hk' (rcls_sym _ _))).
Qed.

(** classes of the restriction = classes restricted to the keys *)
Lemma scls_prest (k k' : nat) (keys : seq 'I_k) (c : seq nat) :
  canon k c -> forall (hk' : k' = size keys) (i j : 'I_k'),
  scls (prest k k' keys c) i j =
  scls c (kget keys hk' i) (kget keys hk' j).
Proof.
move=> _ hk' i j.
rewrite /prest
  (scls_c_of_rel _ _ (rel_rest_sym _ _ _ _ hk' (rcls_sym _ _)) i j)
  (connect_rel_rest _ _ _ _ hk' i j).
exact: (connect_rcls _ _ _ _).
Qed.

(** restriction commutes with c_of_rel *)
Lemma prest_c_of_rel (k k' : nat) (keys : seq 'I_k) (r : rel 'I_k) :
  symmetric r -> k' = size keys ->
  prest k k' keys (c_of_rel k r) = c_of_rel k' (rel_rest k k' keys r).
Proof.
move=> sym hk'.
have sym2 : symmetric (rel_rest k k' keys r).
  exact: (rel_rest_sym _ _ _ _ hk' sym).
apply: canon_eq.
- exact: (canon_prest _ _ _ _ (canon_c_of_rel _ _ sym) hk').
- exact: (canon_c_of_rel _ _ sym2).
- move=> i j.
  rewrite (scls_prest _ _ _ _ (canon_c_of_rel _ _ sym) hk' i j).
  rewrite (scls_c_of_rel _ _ sym).
  rewrite (scls_c_of_rel _ _ sym2 i j).
  rewrite (connect_rel_rest _ _ _ _ hk' i j).
  by [].
Qed.

End Restriction.
