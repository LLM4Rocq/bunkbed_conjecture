(** * Bunkbed.v — two layers + posts; the bunkbed objective

    Reduction of [count_bb] (Statement.v; the number of horizontal
    configurations connecting (u,i) to (v,j) in the bunkbed) to a
    function of the per-copy restricted coherence patterns, in the
    form computed by the DP (Outer.v). *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Perc.

(** ** Splitting booleans over 'I_(2*m) along (k, b) ↔ 2k+b *)

Section Split2.

Variable m : nat.

Lemma ltn_ord2 (k : 'I_m) (b : bool) : 2 * k + b < 2 * m.
Proof.
have hk := ltn_ord k.
rewrite mulnC muln2.
case: b.
  rewrite addn1 mulnC muln2 -doubleS.
  rewrite leqNgt; apply/negP => habs.
  have hm2 : (k.+1).*2 <= m.*2 by rewrite leq_double.
  have := ltn_leq_trans habs hm2. by rewrite ltnn.
by rewrite addn0 mulnC muln2 ltn_double.
Qed.

(** the ordinal 2k+b *)
Definition ord2 (k : 'I_m) (b : bool) : 'I_(2 * m) :=
  Ordinal (ltn_ord2 k b).

Lemma has_split2 (P : 'I_(2 * m) -> bool) :
  [exists i : 'I_(2 * m), P i] =
  [exists k : 'I_m, P (ord2 k false)] ||
  [exists k : 'I_m, P (ord2 k true)].
Proof.
apply/idP/idP.
  move=> /existsP [i hi].
  have hi2m : (i : nat) < 2 * m := ltn_ord i.
  have hk : (i./2)%N < m.
    rewrite ltnNge; apply/negP => hge.
    have hm2 : m.*2 <= (i : nat)./2.*2 by rewrite leq_double.
    have hi3 : 2 * m <= (i : nat).
      set J := (i : nat).
      have m2 : 2 * m = m.*2 by rewrite mulnC muln2.
      rewrite -(odd_double_half J) m2.
      apply: (leq_trans hm2).
      by rewrite (addnC (odd J)) leq_addr.
    by rewrite leqNgt hi2m in hi3.
  have hE : ord2 (Ordinal hk) (odd (i : nat)) = i.
    apply: ord_inj.
    have decomp := odd_double_half (i : nat).
    rewrite /= mulnC muln2 addnC. exact: decomp.
  case hb0 : (odd (i : nat)).
    apply/orP; right. apply/existsP. exists (Ordinal hk).
    rewrite hb0 in hE. by rewrite hE.
  apply/orP; left. apply/existsP. exists (Ordinal hk).
  rewrite hb0 in hE. by rewrite hE.
move=> /orP [/existsP [k hk] | /existsP [k hk]].
  apply/existsP. by exists (ord2 k false).
apply/existsP. by exists (ord2 k true).
Qed.

End Split2.

(** has over the full enumeration is an exists *)
Lemma has_enum (T : finType) (P : pred T) :
  has (fun i => P i) (enum T) = [exists i, P i].
Proof.
apply/hasP/existsP => [[x [_ px]] | [x px]].
  by exists x.
by exists x => //; apply: mem_enum.
Qed.

(** ** The horizontal edge list of the bunkbed *)

Section Horiz.

Variable n : nat.  (* base vertex count *)
Variable E : ngraph.

Lemma size_horiz : size (horiz_of E) = 2 * size E.
Proof.
rewrite /horiz_of. elim: E => //= e E2 ->.
by rewrite [in X in X = _]mulnC muln2 [in X in _ = X]mulnC muln2 doubleS.
Qed.

(** pure-nat variant of [nth_horiz] (induction over the edge list) *)
Lemma nth_horiz_aux (E' : ngraph) (k : nat) (b : bool) (hk : k < size E') :
  nth (0,0) (horiz_of E') (2 * k + b) =
  (enc (nth (0,0) E' k).1 b, enc (nth (0,0) E' k).2 b).
Proof.
move: b k hk.
elim: E' => [|e E2 IH] //=.
  move=> b2 k.
  case: k => [|k'].
    case: e => [u v]. move=> _. by case: b2.
  move=> hk'.
  have hk2 : k' < size E2 by rewrite ltnS in hk'.
  have ar : 2 * k'.+1 + b2 = (2 * k' + b2).+2.
    by rewrite (mulnC 2 k'.+1) muln2 doubleS [in X in _ = X]mulnC muln2.
  rewrite ar.
  rewrite {1}/horiz_of /= /=.
  rewrite (IH b2 k' hk2).
  by rewrite /=.
Qed.

Lemma ltn_hord2 (k : 'I_(size E)) (b : bool) :
  2 * k + b < size (horiz_of E).
Proof. rewrite size_horiz. exact: ltn_ord2. Qed.

(** the ordinal at position (k, b) of the horizontal edge list *)
Definition hord2 (k : 'I_(size E)) (b : bool) : 'I_(size (horiz_of E)) :=
  Ordinal (ltn_hord2 k b).

Lemma val_hord2 (k : 'I_(size E)) (b : bool) : (hord2 k b : nat) = 2 * k + b.
Proof. by []. Qed.

Lemma nth_horiz (k : 'I_(size E)) (b : bool) :
  nth (0,0) (horiz_of E) (hord2 k b) =
  (enc (nth (0,0) E k).1 b, enc (nth (0,0) E k).2 b).
Proof.
rewrite val_hord2. exact: nth_horiz_aux (ltn_ord k).
Qed.

(** edge subsets of copy b of the bunkbed *)
Definition copyset (S : {set 'I_(size (horiz_of E))}) (b : bool)
  : {set 'I_(size E)} :=
  [set k : 'I_(size E) | hord2 k b \in S].

(** adjacency using the edges of copy b selected by Sb *)
Definition adj_copy (b : bool) (Sb : {set 'I_(size E)}) : rel 'I_(2 * n) :=
  [rel x y | has (fun k : 'I_(size E) =>
      (k \in Sb) &&
      @edge_has (2*n) (enc (nth (0,0) E k).1 b, enc (nth (0,0) E k).2 b)
      x y)
    (enum 'I_(size E))].

(** worthiness lemma: the (k,b) point as seen from 'I_(2 * size E) *)
Lemma hord2_ord2_cast (k : 'I_(size E)) (b : bool) :
  cast_ord (esym size_horiz) (ord2 (size E) k b) = hord2 k b.
Proof. apply: ord_inj. by []. Qed.

Lemma exists_cast (n1 n2 : nat) (e : n1 = n2) (P : 'I_n1 -> bool) :
  [exists i : 'I_n1, P i] = [exists j : 'I_n2, P (cast_ord (esym e) j)].
Proof.
apply/existsP/existsP => [[i hi] | [j hj]].
  exists (cast_ord e i). by rewrite cast_ordK.
by exists (cast_ord (esym e) j).
Qed.

Lemma has_hsplit (P : 'I_(size (horiz_of E)) -> bool) :
  [exists i : 'I_(size (horiz_of E)), P i] =
  [exists k : 'I_(size E), P (hord2 k false)] ||
  [exists k : 'I_(size E), P (hord2 k true)].
Proof.
rewrite (exists_cast _ _ size_horiz P).
rewrite (has_split2 (size E) (fun j => P (cast_ord (esym size_horiz) j))).
congr (_ || _); apply: eq_existsb => k; by rewrite hord2_ord2_cast.
Qed.

Lemma adj_bb_split (T : seq nat) (S : {set 'I_(size (horiz_of E))})
      (x y : 'I_(2 * n)) :
  adj_bb n E T S x y =
  adj_copy false (copyset S false) x y ||
  adj_copy true (copyset S true) x y ||
  has (fun p => @edge_has (2*n) p x y) (posts_of T).
Proof.
rewrite /adj_bb /= has_enum.
set QA := (fun i : 'I_(size (horiz_of E)) =>
             (i \in S) && @edge_has (2*n) (nth (0,0) (horiz_of E) i) x y).
have Kb (b : bool) :
    [exists k : 'I_(size E), QA (hord2 k b)] =
    adj_copy b (copyset S b) x y.
  have pt (k : 'I_(size E)) : QA (hord2 k b) =
    ((k \in copyset S b) &&
     @edge_has (2*n) (enc (nth (0,0) E k).1 b, enc (nth (0,0) E k).2 b)
     x y).
    by rewrite /QA nth_horiz /copyset inE.
  rewrite /adj_copy /= has_enum.
  apply/idP/idP; move=> /existsP [k hk2]; apply/existsP; exists k.
    by rewrite pt in hk2.
  by rewrite -pt in hk2.
rewrite (has_hsplit QA).
congr (_ || _).
  congr (_ || _).
  exact: Kb false.
exact: Kb true.
Qed.

End Horiz.

(** ** The pair bijection: configurations of the bunkbed as pairs of
    copy configurations *)

Section PairCard.

Variable E : ngraph.

Definition joinset (A B : {set 'I_(size E)}) : {set 'I_(size (horiz_of E))} :=
  [set hord2 E k false | k in A] :|: [set hord2 E k true | k in B].

Lemma hord2_inj (b : bool) : injective (fun k => hord2 E k b).
Proof.
move=> k1 k2 h.
have ev : 2 * k1 + b = 2 * k2 + b.
  by move/(congr1 val) : h => /=; rewrite ?val_hord2.
have e3 : (k1 : nat) = (k2 : nat).
  move/(congr1 (fun x => x - b)): ev.
  rewrite !addnK => ev2.
  have e5 : k1.*2 = k2.*2 by rewrite -!mul2n ev2.
  move/eqP: e5. move/eqP => hd.
  exact: double_inj hd.
apply: val_inj. exact: e3.
Qed.

(** joint injectivity of the (k, b) encoding *)
Lemma hord2_pair_inj (k1 k2 : 'I_(size E)) (b1 b2 : bool) :
  hord2 E k1 b1 = hord2 E k2 b2 -> k1 = k2 /\ b1 = b2.
Proof.
move=> h.
have ev : 2 * k1 + b1 = 2 * k2 + b2.
  by move/(congr1 val) : h => /=; rewrite ?val_hord2.
have ek : k1 = k2.
  have ue1 : (k1 : nat) = (2 * k1 + b1)./2.
    by rewrite mul2n addnC half_bit_double.
  have ue2 : (k2 : nat) = (2 * k2 + b2)./2.
    by rewrite mul2n addnC half_bit_double.
  apply: ord_inj. by rewrite ue1 ue2 ev.
have eb : (b1 : nat) = (b2 : nat).
  move/(congr1 (fun x => x - (2 * k1))): ev.
  by rewrite -ek !addKn.
split.
- exact: ek.
clear h ev.
by move: eb; case: b1; case: b2 => eb //=; discriminate eb.
Qed.

(** membership in an imset along one copy bit *)
Lemma hord2_img (A : {set 'I_(size E)}) (b : bool) (k : 'I_(size E)) :
  (hord2 E k b \in [set hord2 E k0 b | k0 in A]) = (k \in A).
Proof.
apply/idP/idP.
  move/imsetP => [k0 hIn hE].
  have [ek _] := hord2_pair_inj _ _ _ _ hE.
  by rewrite ek.
move=> hIn. apply/imsetP. by exists k.
Qed.

(** membership in an imset of the OTHER copy bit is impossible *)
Lemma hord2_img_neq (A : {set 'I_(size E)}) (b b2 : bool)
      (k : 'I_(size E)) :
  b != b2 ->
  (hord2 E k b \in [set hord2 E k0 b2 | k0 in A]) = false.
Proof.
move=> hneq.
apply/negbTE/negP => /imsetP [k0 hIn hE].
have [_ hb] := hord2_pair_inj _ _ _ _ hE.
by move: hneq; rewrite hb eqxx.
Qed.

Lemma copyset_joinset (A B : {set 'I_(size E)}) (b : bool) :
  copyset E (joinset A B) b = (if b then B else A).
Proof.
apply/setP => k.
case: b; rewrite inE /joinset !inE /=.
  rewrite (hord2_img_neq _ true false _ isT) orFb hord2_img.
  by [].
rewrite hord2_img (hord2_img_neq _ false true _ isT) orbF.
by [].
Qed.

(** every horizontal-edge position is a (copy, edge) pair *)
Lemma hord2_surj (i : 'I_(size (horiz_of E))) :
  exists k b, i = hord2 E k b.
Proof.
have hi2m : (i : nat) < 2 * size E.
  by rewrite -size_horiz; exact: ltn_ord.
have hk : (i./2)%N < size E.
  rewrite ltnNge; apply/negP => hge.
  have hm2 : (size E).*2 <= (i : nat)./2.*2 by rewrite leq_double.
  have hi3 : 2 * size E <= (i : nat).
    set J := (i : nat).
    have m2 : 2 * size E = (size E).*2 by rewrite mulnC muln2.
    rewrite -(odd_double_half J) m2.
    apply: (leq_trans hm2).
    by rewrite (addnC (odd J)) leq_addr.
  by rewrite leqNgt hi2m in hi3.
exists (Ordinal hk), (odd (i : nat)).
apply: ord_inj.
have decomp := odd_double_half (i : nat).
by rewrite /= mulnC muln2 addnC.
Qed.

Lemma joinset_copyset (S : {set 'I_(size (horiz_of E))}) :
  joinset (copyset E S false) (copyset E S true) = S.
Proof.
apply/setP => i.
have [k [b0 ->]] := hord2_surj i.
case: b0; rewrite /joinset ?inE /=.
  rewrite (hord2_img_neq _ true false _ isT) orFb hord2_img.
  by rewrite ?inE.
rewrite hord2_img (hord2_img_neq _ false true _ isT) orbF.
by rewrite ?inE.
Qed.

Lemma card_pair (P : {set 'I_(size E)} -> {set 'I_(size E)} -> bool) :
  #| [set S : {set 'I_(size (horiz_of E))} |
      P (copyset E S false) (copyset E S true)] | =
  #| [set p : {set 'I_(size E)} * {set 'I_(size E)} | P p.1 p.2] |.
Proof.
have jinj : injective (fun ab : {set 'I_(size E)} * {set 'I_(size E)} =>
                         joinset ab.1 ab.2).
  move=> [A B] [A' B'] e /=.
  have e1 : A = A'.
    have := congr1 (fun S0 => copyset E S0 false) e.
    by rewrite !copyset_joinset.
  have e2 : B = B'.
    have := congr1 (fun S0 => copyset E S0 true) e.
    by rewrite !copyset_joinset.
  by rewrite e1 e2.
have -> : [set S | P (copyset E S false) (copyset E S true)] =
  [set joinset ab.1 ab.2 | ab in [set ab | P ab.1 ab.2]].
  apply/setP => S0; rewrite inE.
  apply/idP/imsetP => [hP | [[A B] hP ->]].
    exists (copyset E S0 false, copyset E S0 true) => //=.
      by rewrite inE.
    apply: esym. exact: (joinset_copyset S0).
  move: hP; rewrite inE => hP2.
  by rewrite !copyset_joinset; exact: hP2.
by rewrite card_imset //; exact: jinj.
Qed.

End PairCard.

(** ** Copy lifting: one bunkbed copy's adjacency as a lifted base
    relation *)

Section CopyLift.

Variable m : nat.  (* vertices of the base graph *)

Lemma half_lt (x : 'I_(2 * m)) : (x./2)%N < m.
Proof.
have hi2m : (x : nat) < 2 * m := ltn_ord x.
rewrite ltnNge; apply/negP => hge.
have hm2 : m.*2 <= (x : nat)./2.*2 by rewrite leq_double.
have hi3 : 2 * m <= (x : nat).
  set J := (x : nat).
  have m2 : 2 * m = m.*2 by rewrite mulnC muln2.
  rewrite -(odd_double_half J) m2.
  apply: (leq_trans hm2).
  by rewrite (addnC (odd J)) leq_addr.
by rewrite leqNgt hi2m in hi3.
Qed.

(** the base vertex of a bunkbed vertex *)
Definition half_ord (x : 'I_(2 * m)) : 'I_m := Ordinal (half_lt x).

Lemma val_half_ord (x : 'I_(2 * m)) : (half_ord x : nat) = (x./2)%N.
Proof. by []. Qed.

Lemma half_ord_ord2 (k : 'I_m) (b : bool) : half_ord (ord2 m k b) = k.
Proof. apply: ord_inj. by rewrite /= mul2n addnC half_bit_double. Qed.

(** a base relation lifted to copy b of the bunkbed *)
Definition blift (b : bool) (r : rel 'I_m) : rel 'I_(2 * m) :=
  [rel x y : 'I_(2 * m) |
   (b == odd x) && (b == odd y) && r (half_ord x) (half_ord y)].

Lemma odd_enc (u : nat) (b : bool) : odd (enc u b) = b.
Proof.
rewrite /enc oddD.
have -> : odd (2 * u) = false; last by rewrite addFb; case: b.
by rewrite mulnC muln2 odd_double.
Qed.

Lemma half_enc (u : nat) (b : bool) : (enc u b)./2 = u.
Proof. by rewrite /enc mul2n addnC half_bit_double. Qed.

(** nat-level characterization of equality with an encoded vertex *)
Lemma enc_eq (u : nat) (b : bool) (x : nat) :
  (enc u b == x) = (b == odd x) && (u == x./2).
Proof.
apply/eqP/andP.
  move=> h. rewrite -h odd_enc half_enc. by rewrite !eqxx.
move=> [hb hu]. move/eqP: hb => hb. move/eqP: hu => hu.
rewrite hb hu. apply/eqP.
by rewrite /enc mul2n addnC odd_double_half.
Qed.

(** edges of copy b lift exactly the base-edge test on halves *)
Lemma edge_has_enc (e : nedge) (b : bool) (x y : 'I_(2 * m)) :
  @edge_has (2 * m) (enc e.1 b, enc e.2 b) x y =
  (b == odd x) && (b == odd y) &&
  @edge_has m e (half_ord x) (half_ord y).
Proof.
rewrite /edge_has /= !enc_eq ?val_half_ord /=.
by case: (b == odd x); case: (b == odd y);
  case: (e.1 == x./2); case: (e.2 == y./2);
  case: (e.1 == y./2); case: (e.2 == x./2).
Qed.

(** the adjacency of copy b is the b-lift of the selected adjacency *)
Lemma adj_copy_blift (E : ngraph) (b : bool) (Sb : {set 'I_(size E)}) :
  adj_copy m E b Sb =2 blift b (@adj_sel m E Sb).
Proof.
move=> x y. rewrite /adj_copy /= /blift /= /adj_sel /=.
apply/idP/idP.
  move/hasP => [k _ hk]. move/andP: hk => [hS he].
  rewrite edge_has_enc in he. move: he => /andP [hpar hh].
  move: hpar => /andP [hx hy].
  rewrite hx hy /=.
  apply/hasP. exists k. exact: mem_enum.
  by rewrite hS hh.
move/andP => [hpar hh]. move: hpar => /andP [hx hy].
move/hasP: hh => [k _ hk]. move: hk => /andP [hS hh2].
apply/hasP. exists k. exact: mem_enum.
rewrite edge_has_enc hS hx hy /=. exact: hh2.
Qed.

End CopyLift.

(** ** Connectivity of a lifted relation *)

Section BConnect.

Variable m : nat.

(** a bunkbed vertex is the (half, parity) pair *)
Lemma ord2_half (b : bool) (w : 'I_(2 * m)) :
  b = odd w -> ord2 m (half_ord m w) b = w.
Proof.
move=> hb. apply: ord_inj. by rewrite /= mul2n addnC hb odd_double_half.
Qed.

(** paths in copy b project to paths in the base *)
Lemma connect_blift_fwd (b : bool) (r : rel 'I_m)
      (x : 'I_(2 * m)) (p : seq 'I_(2 * m)) :
  b = odd x ->
  path (blift m b r) x p ->
  path r (half_ord m x) (map (half_ord m) p)
  /\ (forall z, z \in x :: p -> b = odd z).
Proof.
move: x. elim: p => [|z p IHp] x hb hp //=.
  split. by [].
  by move=> z0; rewrite mem_seq1 => /eqP ->.
move/andP: hp => [hbz hpp].
simpl in hpp.
rewrite /blift /= in hbz.
move: hbz => /andP [hbz2 hrr]. move: hbz2 => /andP [hbx2 hzb].
have hzbe : b = odd z by apply/eqP.
have [hpath hall] := IHp z hzbe hpp.
split.
  by rewrite /= hrr hpath.
move=> z0. rewrite in_cons => /orP [/eqP -> | hin].
  exact: hb.
exact: (hall _ hin).
Qed.

(** paths in the base lift to paths in copy b *)
Lemma connect_blift_bwd (b : bool) (r : rel 'I_m)
      (x y : 'I_m) (p : seq 'I_m) :
  path r x p ->
  path (blift m b r) (ord2 m x b)
      [seq ord2 m z b | z <- p].
Proof.
move: x. elim: p => [|z p IHp] x hp //=.
move/andP: hp => [hxz hpp].
rewrite /blift /= !odd_enc !half_ord_ord2 !eqxx hxz /=.
exact: IHp z hpp.
Qed.

(** connectivity of a copy-lifted relation on 'I_(2*m) *)
Lemma connect_blift (b : bool) (r : rel 'I_m) (x y : 'I_(2 * m)) :
  connect (blift m b r) x y =
  ((b == odd x) && (b == odd y) && connect r (half_ord m x) (half_ord m y))
  || (~~ ((b == odd x) && (b == odd y)) && (x == y)).
Proof.
case hx : (b == odd x); case hy : (b == odd y) => /=.
- (* both in copy b *)
  apply/idP/idP.
    case/connectP => [p hp ->].
    have hbx : b = odd x by apply/eqP.
    have [hpath hall] := connect_blift_fwd b r x p hbx hp.
    rewrite orbF.
    apply/connectP. exists [seq half_ord m i | i <- p] => //=.
    by rewrite last_map.
  move=> /orP [/connectP [p hp hlast] | //].
  apply/connectP.
  have hbx : b = odd x by apply/eqP.
  have hby : b = odd y by apply/eqP.
  have e1 : x = ord2 m (half_ord m x) b.
    apply: esym. exact: ord2_half hbx.
  have e2 : y = ord2 m (half_ord m y) b.
    apply: esym. exact: ord2_half hby.
  exists [seq ord2 m z b | z <- p].
    rewrite e1.
    exact: (connect_blift_bwd b r (half_ord m x) (half_ord m y) p hp).
  rewrite e1 (last_map (fun z => ord2 m z b) p (half_ord m x)) -hlast.
  exact: e2.
- (* x in copy b, y not *)
  have hnc : ~~ connect (blift m b r) x y.
    apply/negP => /connectP [p hp hyl].
    have hbx : b = odd x by apply/eqP.
    have [hpath hall] := connect_blift_fwd b r x p hbx hp.
    have hlm := hall (last x p) (mem_last _ _).
    have hyb : b = odd y by rewrite hyl.
    move/eqP: hyb => hyb2. by rewrite hyb2 in hy.
  have hne : ~~ (x == y).
    apply/negP => /eqP hxy. rewrite -hxy in hy. by rewrite hx in hy.
  by rewrite (negbTE hnc) (negbTE hne).
- (* x not in copy b, y in copy b *)
  have hnc : ~~ connect (blift m b r) x y.
    apply/negP => /connectP [p hp hyl].
    case: p hp hyl => [|z p hp hyl] /=.
      move=> _ hyl. rewrite hyl in hy. by rewrite hx in hy.
    move/andP: hp => [hbz _]. rewrite /blift /= hx in hbz. by [].
  have hne : ~~ (x == y).
    apply/negP => /eqP hxy. rewrite -hxy in hy. by rewrite hx in hy.
  by rewrite (negbTE hnc) (negbTE hne).
- (* neither in copy b *)
  apply/idP/idP.
    case/connectP => [p hp hyl].
    case: p hp hyl => [|z p hp hyl] /=.
      move=> _ hyl. rewrite hyl. exact: eqxx.
    move/andP: hp => [hbz _]. rewrite /blift /= in hbz.
    move: hbz => /andP [hxb _]. rewrite hx in hxb. by [].
  case/eqP => ->. apply/connectP. by exists [::].
Qed.

End BConnect.

(** ** Posts as a union of pair relations *)

Section BBposts.

Variable n : nat.  (* vertices of the base graph *)

(** one post as a relation *)
Definition postR (t : nat) : rel 'I_(2 * n) :=
  [rel x y | @edge_has (2 * n) (enc t false, enc t true) x y].

Lemma posts_hasE (T : seq nat) (x y : 'I_(2 * n)) :
  has (fun p => @edge_has (2 * n) p x y) (posts_of T) =
  has (fun t => postR t x y) T.
Proof.
rewrite /posts_of has_map.
apply: eq_has => t.
by rewrite /postR /=.
Qed.

End BBposts.
