(** * Score.v — from bunkbed connectivity to the DP partition score

    For [S] a subset of the 324 horizontal edge positions of the
    bunkbed of the 82-vertex graph, with per-copy selections
    [copyset G82E S b], we prove

      connect (adj_bb n82 G82E T82 S) src dst0
        = scls (merge3 (combine (rcode S false) (rcode S true))) 0 8
      connect (adj_bb n82 G82E T82 S) src dst1
        = scls (merge3 (combine (rcode S false) (rcode S true))) 0 9

    i.e. reachability in the bunkbed reduces to the partition-code
    predicate computed by the dynamic program (see proto_dp.v). *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement Part Perc Bunkbed Sanity.
From Bunkbed Require Import AdjG82 GadgetS.

Local Open Scope nat_scope.

(** ** Kept keys and slot encodings *)

(** kept keys of the DP (prototype [keys]) *)
Definition keys5 : seq nat := [:: 0; 1; 6; 8; 9]. (* u1,u2,u7,u9,u10 *)

(** the kept keys as ordinals over the 10 key vertices *)
Definition keys10 : seq 'I_10 := [seq inord k | k <- keys5].

Lemma map_val_keys10 : map val keys10 = keys5.
Proof. by rewrite /keys10 /= !val_insubd /=. Qed.

Lemma size_keys10 : size keys10 = 5.
Proof. by []. Qed.

Lemma hk5 : 5 = size keys10.
Proof. by rewrite size_keys10. Qed.

(** the 10 combined slots: (key k, layer l) at nat position 2k+l *)
Definition keys20N : seq nat :=
  flatten [seq [:: k.*2; k.*2.+1] | k <- keys5].

Lemma keys20NE : keys20N = [:: 0; 1; 2; 3; 12; 13; 16; 17; 18; 19].
Proof. by vm_compute. Qed.

(** the combined slots as ordinals over the bunkbed vertices *)
Definition keys20o : seq 'I_(2*n82) := [seq inord k | k <- keys20N].

Lemma map_val_keys20o : map val keys20o = keys20N.
Proof. by rewrite /keys20o keys20NE /= !val_insubd /=. Qed.

Lemma size_keys20o : size keys20o = 10.
Proof. by rewrite size_map keys20NE. Qed.

Lemma hk10 : 10 = size keys20o.
Proof. by rewrite size_keys20o. Qed.

Lemma uniq_keys20N : uniq keys20N.
Proof. by rewrite keys20NE. Qed.

(** val of a kept key image *)
Lemma val_kget_keys10 (i : 'I_5) :
  (@kget 10 5 keys10 hk5 i : nat) = nth 0 keys5 i.
Proof. by rewrite [LHS]/= /kval map_val_keys10. Qed.

(** val of a combined-slot image *)
Lemma val_kget_keys20 (i : 'I_10) :
  (@kget (2*n82) 10 keys20o hk10 i : nat) = nth 0 keys20N i.
Proof. by rewrite [LHS]/= /kval map_val_keys20o. Qed.

(** injectivity of the combined-slot map *)
Lemma kget_keys20_inj : injective (@kget (2*n82) 10 keys20o hk10).
Proof.
move=> i j h.
have hv : (@kget (2*n82) 10 keys20o hk10 i : nat) =
          (@kget (2*n82) 10 keys20o hk10 j : nat) by rewrite h.
rewrite !val_kget_keys20 in hv.
have hnot : (nth 0 keys20N i == nth 0 keys20N j) = (i == j).
  apply: nth_uniq; last exact: uniq_keys20N;
    by rewrite keys20NE; exact: ltn_ord.
by move/eqP: hv; rewrite hnot; move/eqP => ->.
Qed.

(** ** The DP's code operations (mirroring proto_dp.v) *)

(** merging the three post slots *)
Definition merge3 (c : seq nat) : seq nat :=
  pmerge (pmerge (pmerge c 2 3) 4 5) 6 7.   (* the 3 posts *)

(** per-slot read *)
Definition ithd (c : seq nat) (i : nat) : nat := nth 0 c i.

(** interleaved disjoint union of two restricted codes:
    slot (key i, layer l) at 2i+l, second copy labels shifted by 10 *)
Definition combine (q1 q2 : seq nat) : seq nat :=
  flatten [seq [:: ithd q1 i; ithd q2 i + 10] | i <- iota 0 5].

(** ordinals of ['I_10] used by the posts and the score slots *)
Definition o0 : 'I_10 := Ordinal (isT : 0 < 10).
Definition o2 : 'I_10 := Ordinal (isT : 2 < 10).
Definition o3 : 'I_10 := Ordinal (isT : 3 < 10).
Definition o4 : 'I_10 := Ordinal (isT : 4 < 10).
Definition o5 : 'I_10 := Ordinal (isT : 5 < 10).
Definition o6 : 'I_10 := Ordinal (isT : 6 < 10).
Definition o7 : 'I_10 := Ordinal (isT : 7 < 10).
Definition o8 : 'I_10 := Ordinal (isT : 8 < 10).
Definition o9 : 'I_10 := Ordinal (isT : 9 < 10).

(** [iota 0 k.+1] as a rcons *)
Lemma iota_Sr (k : nat) : iota 0 k.+1 = rcons (iota 0 k) k.
Proof. by rewrite -(addn1 k) (iotaD 0 k 1) add0n cats1. Qed.

(** nth of a flatten of uniformly-sized blocks of size 2 *)
Lemma nth_flatten2 (T : Type) (d : T) (B : nat -> seq T) (i j k : nat) :
  (forall j0, size (B j0) = 2) -> i < 2 -> j < k ->
  nth d (flatten [seq B n | n <- iota 0 k]) (2 * j + i) = nth d (B j) i.
Proof.
move=> hsz hi.
have hlen : forall k0, size (flatten [seq B n | n <- iota 0 k0]) = 2 * k0.
  elim=> [|k0 IH] //.
  by rewrite iota_Sr map_rcons flatten_rcons size_cat IH hsz mulnS addnC.
move: j i hi; elim: k => [|k IH] j i hi; first by rewrite ltn0.
rewrite iota_Sr map_rcons flatten_rcons.
rewrite ltnS leq_eqVlt => /orP [/eqP -> | hjk].
  by rewrite nth_cat hlen ltnNge leq_addr /= addnC addnK.
rewrite nth_cat hlen.
have hlt : 2 * j + i < 2 * k.
  apply: (@ltn_leq_trans (2 * j.+1)).
    by rewrite mulnS (addnC 2 _) ltn_add2l.
  by rewrite leq_mul2l; exact: hjk.
by rewrite hlt; exact: IH.
Qed.

(** nth entry of the combined code *)
Lemma nth_combine (q1 q2 : seq nat) (m : nat) : m < 10 ->
  nth 0 (combine q1 q2) m =
  (if odd m then nth 0 q2 m./2 + 10 else nth 0 q1 m./2).
Proof.
move=> hm.
have hm2 : m = 2 * m./2 + odd m.
  by rewrite (mulnC 2 m./2) muln2 addnC odd_double_half.
have ho : (odd m : nat) < 2 by case: (odd m).
have hj : m./2 < 5.
  rewrite -ltn_double.
  have h2 : (m./2).*2 <= m by rewrite -[X in _ <= X](odd_double_half m)
                                    leq_addl.
  exact: (leq_ltn_trans h2 hm).
have hsz : forall j0, size [:: ithd q1 j0; ithd q2 j0 + 10] = 2 by [].
rewrite {1}hm2 /combine.
by rewrite (nth_flatten2 _ _ _ _ _ _ hsz ho hj); case: (odd m).
Qed.

(** entries of a canonical code are below their index *)
Lemma canon_nth_le (k : nat) (c : seq nat) (i : 'I_k) :
  canon k c -> nth 0 c i <= i.
Proof.
move=> [_ hfind]. rewrite (hfind i). apply: (find_le_nth _ i).
  by rewrite (nth_ord_enum i i) /scls eqxx.
by rewrite size_enum_ord; exact: ltn_ord.
Qed.

(** classes of the interleaved code: no cross-copy labels *)
Lemma scls_combine (q1 q2 : seq nat) (s t : 'I_10) :
  canon 5 q1 -> canon 5 q2 ->
  scls (combine q1 q2) s t =
  (odd s == odd t) && scls (if odd s then q2 else q1)
                           (@half_ord 5 s) (@half_ord 5 t).
Proof.
move=> h1 h2.
have hcross (qa qb : seq nat) (hb : canon 5 qb) (a b : 'I_10) :
    (ithd qb b./2 == ithd qa a./2 + 10) = false.
  apply/negbTE/negP => /eqP he.
  have hle : ithd qb b./2 <= b./2.
    exact: (canon_nth_le _ _ (Ordinal (@half_lt 5 b)) hb).
  have h10 : 10 <= ithd qb b./2 by rewrite he; exact: leq_addl.
  have hlt : b./2 < 10 by exact: ltn_trans (@half_lt 5 b) (isT : 5 < 10).
  by have := leq_ltn_trans h10 (leq_ltn_trans hle hlt); rewrite ltnn.
rewrite /scls (nth_combine q1 q2 s (ltn_ord s))
        (nth_combine q1 q2 t (ltn_ord t)).
case: (odd s); case: (odd t) => /=.
- by rewrite eqn_add2r.
- by rewrite eq_sym; exact: (hcross q2 q1 h1 s t).
- exact: (hcross q2 q1 h1 t s).
- by [].
Qed.
(** ** merge3 computes the post-closure of the class relation *)

(** one merge step adds the corresponding pair edge to connectivity *)
Lemma scls_pmerge_conn (c : seq nat) (a b : nat) (ha : a < 10)
      (hb : b < 10) (i j : 'I_10) :
  scls (pmerge c a b) i j =
  connect (runion (rcls 10 c) (rpair (Ordinal ha) (Ordinal hb))) i j.
Proof.
have sY : scls c (Ordinal hb) j = scls c j b by rewrite /scls eq_sym.
have sX : scls c (Ordinal ha) j = scls c j a by rewrite /scls eq_sym.
by rewrite scls_pmerge (connect_add_pair _ _ _ _ _ _ (rcls_sym _ _))
   !connect_rcls sX sY.
Qed.

(** connect of a union only depends on connect of the varying part *)
Lemma connect_runion_eq (T : finType) (r r' p : rel T) :
  connect r =2 connect r' ->
  connect (runion r p) =2 connect (runion r' p).
Proof.
move=> h x y; apply/idP/idP; apply: connect_subT.
- move=> a b; rewrite /runion /= => /orP [hab | hab].
    have hc : connect r' a b by rewrite -h; exact: connect1 hab.
    exact: (connect_monoT _ _ (sub_sunion_l r' p) _ _ hc).
  apply: connect1. exact: ((sub_sunion_r r' p) _ _ hab).
- move=> a b; rewrite /runion /= => /orP [hab | hab].
    have hc : connect r a b by rewrite h; exact: connect1 hab.
    exact: (connect_monoT _ _ (sub_sunion_l r p) _ _ hc).
  apply: connect1. exact: ((sub_sunion_r r p) _ _ hab).
Qed.

(** iterated: three merges = adding the three post pairs to the class
    relation *)
Lemma scls_merge3_posts (c : seq nat) (i j : 'I_10) :
  scls (merge3 c) i j =
  connect (runion (runion (runion (rcls 10 c) (rpair o2 o3))
                    (rpair o4 o5)) (rpair o6 o7)) i j.
Proof.
have h23 : connect (rcls 10 (pmerge c 2 3)) =2
           connect (runion (rcls 10 c) (rpair o2 o3)).
  by move=> u v; rewrite connect_rcls
     (scls_pmerge_conn _ _ _ (isT : 2 < 10) (isT : 3 < 10) u v).
have h45 : connect (rcls 10 (pmerge (pmerge c 2 3) 4 5)) =2
           connect (runion (runion (rcls 10 c) (rpair o2 o3))
                     (rpair o4 o5)).
  move=> u v; rewrite connect_rcls
    (scls_pmerge_conn _ _ _ (isT : 4 < 10) (isT : 5 < 10) u v).
  apply: connect_runion_eq. exact: h23.
have h67 : connect (rcls 10 (pmerge (pmerge (pmerge c 2 3) 4 5) 6 7)) =2
           connect (runion (runion (runion (rcls 10 c) (rpair o2 o3))
                     (rpair o4 o5)) (rpair o6 o7)).
  move=> u v; rewrite connect_rcls
    (scls_pmerge_conn _ _ _ (isT : 6 < 10) (isT : 7 < 10) u v).
  apply: connect_runion_eq. exact: h45.
by rewrite -(connect_rcls 10 (merge3 c) i j) /merge3 h67.
Qed.

(** ** The I-state cliques (bridged from GadgetS.v) *)

(** clique of an I-state [s] at fan [j]: the tcliq of GadgetS as a
    relation on the base graph (the attachment-vertex form) *)
Definition tcliq82 (j : 'I_6) (s : nat) : rel 'I_82 :=
  [rel u v : 'I_82 |
   [exists i : 'I_3, [exists k : 'I_3,
      (vtx6 j i == u) && (vtx6 j k == v) && tcliq s i k]]].

(** the I-state code of a fan edge selection *)
Definition istate6 (j : 'I_6) (S : {set 'I_27}) : nat :=
  GadgetS.istate6 j S.

Lemma tcliq82_sym (j : 'I_6) (s : nat) : symmetric (tcliq82 j s).
Proof.
move=> u v; rewrite /tcliq82 /=.
apply/idP/idP => /existsP [i /existsP [k /andP [/andP [h1 h2] ht]]];
  apply/existsP; exists k; apply/existsP; exists i;
  by rewrite h1 h2; rewrite (tcliq_sym s i k) in ht; exact: ht.
Qed.

(** attachment vertices of a hyperedge are below 10 *)
Lemma fa_lt10 (j : 'I_6) : fa j < 10.
Proof.
have hint := tH_mem j.
move/allP: hyperedges_lt10 => hpt.
by move: (hpt _ hint) => /andP [/andP [hfa _] _].
Qed.

Lemma fb_lt10 (j : 'I_6) : fb j < 10.
Proof.
have hint := tH_mem j.
move/allP: hyperedges_lt10 => hpt.
by move: (hpt _ hint) => /andP [/andP [_ hfb] _].
Qed.

Lemma fc_lt10 (j : 'I_6) : fc j < 10.
Proof.
have hint := tH_mem j.
move/allP: hyperedges_lt10 => hpt.
by move: (hpt _ hint) => /andP [_ hfc].
Qed.

(** the attachment labels compute to the three attachment vertices *)
Lemma val_vtx6 (j : 'I_6) (i : 'I_3) :
  (vtx6 j i : nat) = nth (fa j) [:: fa j; fb j; fc j] i.
Proof.
rewrite /vtx6.
by case: i => [[|[|[|i']]] hi] //=.
Qed.

Lemma vtx6_lt10 (j : 'I_6) (i : 'I_3) : (vtx6 j i : nat) < 10.
Proof.
rewrite val_vtx6.
by case: i => [[|[|[|i']]] hi] //=;
  [exact: fa_lt10 | exact: fb_lt10 | exact: fc_lt10].
Qed.

Lemma tcliq82_support (j : 'I_6) (s : nat) (u v : 'I_82) :
  tcliq82 j s u v -> ((u : nat) < 10) && ((v : nat) < 10).
Proof.
rewrite /tcliq82 /= =>
  /existsP [i /existsP [k /andP [/andP [/eqP hu /eqP hv] _]]].
by rewrite -hu -hv !vtx6_lt10.
Qed.

(** the gadget edge list of AdjG82 is the one of GadgetS *)
Lemma fanE6_eq (j : 'I_6) : fanE6 j = AdjG82.fanE j.
Proof. case: j => [[|[|[|[|[|[|j']]]]]]] hj; by vm_compute. Qed.

(** the 27-slot has-form of the fan adjacency *)
Lemma has_fanR6 (j : 'I_6) (Sj : {set 'I_27}) (x y : 'I_82) :
  fanR6 j Sj x y = has (fun k : 'I_27 => (k \in Sj) &&
     @edge_has n82 (nth (0,0) (fanE6 j) k) x y) (enum 'I_27).
Proof. by rewrite /fanR6 /adj_sel /=. Qed.

(** the fan adjacency via the 27-selection: GadgetS form *)
Lemma adjE_fanR6 (j : 'I_6) (Sj : {set 'I_27}) (x y : 'I_82) :
  adj_sel n82 (AdjG82.fanE j) (fset_of j Sj) x y = fanR6 j Sj x y.
Proof.
by rewrite has_fanR6 (adj_sel_fan j Sj x y) fanE6_eq.
Qed.

Lemma connect_adjE (j : 'I_6) (Sj : {set 'I_27}) (x y : 'I_82) :
  connect (@adj_sel n82 (AdjG82.fanE j) (fset_of j Sj)) x y =
  connect (fanR6 j Sj) x y.
Proof. by rewrite (eq_connect (fun u v => adjE_fanR6 j Sj u v) x y). Qed.

(** adjacency of an edge selection is symmetric *)
Lemma adj_sel_sym (E : ngraph) (S : {set 'I_(size E)}) :
  symmetric (@adj_sel n82 E S).
Proof.
by move=> x y; rewrite /adj_sel /=; apply: eq_has => i;
   rewrite /edge_has orbC.
Qed.

Lemma fanR6_sym (j : 'I_6) (S : {set 'I_27}) : symmetric (fanR6 j S).
Proof. exact: adj_sel_sym. Qed.

(** edges of the fan placement at a <10 endpoint are attachment edges *)
Lemma fanE6_triple_lt10 (j : 'I_6) :
  all (fun e : nedge =>
        (((e.1 : nat) < 10) ==> (e.1 \in [:: fa j; fb j; fc j])) &&
        (((e.2 : nat) < 10) ==> (e.2 \in [:: fa j; fb j; fc j])))
      (fanE6 j).
Proof. case: j => [[|[|[|[|[|[|j']]]]]]] hj; by vm_compute. Qed.

(** a <10 vertex outside the attachment triple has no fan edges *)
Lemma fanR6_not_triple (j : 'I_6) (S : {set 'I_27}) (x y : 'I_82) :
  fanR6 j S x y -> ((x : nat) < 10) ->
  ((x : nat) == fa j) || (((x : nat) == fb j) || ((x : nat) == fc j)).
Proof.
rewrite /fanR6 /adj_sel /= has_enum => /existsP [k /andP [_ hedge]] hx.
have hvin := @mem_nth _ (0,0) (fanE6 j) k (ltn_ord k).
move/allP: (fanE6_triple_lt10 j) => /(_ _ hvin) /andP [hc1 hc2].
have memb3 (w t1 t2 t3 : nat) :
  (w \in [:: t1; t2; t3]) = (w == t1) || ((w == t2) || (w == t3)).
  by rewrite !inE.
move: hedge; rewrite /edge_has /= => /orP [/andP [/eqP h1 _]
                                          | /andP [_ /eqP h1]].
  by move: hc1; rewrite h1 hx /= memb3 => ->.
by move: hc2; rewrite h1 hx /= memb3 => ->.
Qed.

(** below-10 non-attachment vertices are connect-isolated in the fan *)
Lemma connect_fanR6_not_triple (j : 'I_6) (S : {set 'I_27}) (u v : 'I_82) :
  ((u : nat) < 10) ->
  ~~ ((u == va6 j) || ((u == vb6 j) || (u == vc6 j))) ->
  connect (fanR6 j S) u v -> u = v.
Proof.
move=> hu10 hnot /connectP [p hp].
case: p hp => //= z p' /andP [huz _] hl.
have hto : ((u : nat) == fa j) || (((u : nat) == fb j) ||
            ((u : nat) == fc j)).
  exact: fanR6_not_triple huz hu10.
have hva : (u == va6 j) = ((u : nat) == fa j).
  by rewrite -(val_eqE u (va6 j)).
have hvb : (u == vb6 j) = ((u : nat) == fb j).
  by rewrite -(val_eqE u (vb6 j)).
have hvc : (u == vc6 j) = ((u : nat) == fc j).
  by rewrite -(val_eqE u (vc6 j)).
by rewrite hva hvb hvc hto /= in hnot; discriminate hnot.
Qed.

(** ** The I-state cliques *)

(** the clique of fan j at istate [s], lifted to copy [b] *)
Definition cliqof (S : {set 'I_(size (horiz_of G82E))})
      (jb : 'I_6 * bool) : rel 'I_164 :=
  blift n82 jb.2
    (tcliq82 jb.1 (istate6 jb.1 (fan_sel (copyset G82E S jb.2) jb.1))).

(** the W82 half of a clique-lifted vertex *)
Lemma blift_tcliq_W (b : bool) (j : 'I_6) (s : nat) (u v : 'I_164) :
  blift n82 b (tcliq82 j s) u v -> W82 u && W82 v.
Proof.
rewrite /blift /= => /andP [_ htcl].
move/andP: (tcliq82_support _ _ _ _ htcl) => [hu hv].
rewrite !W82E. by rewrite -(val_half_ord n82 u) -(val_half_ord n82 v) hu hv.
Qed.

(** clique edges only touch W82 vertices *)
Lemma cliqof_W (S : {set 'I_(size (horiz_of G82E))}) (jb : 'I_6 * bool)
      (u v : 'I_164) :
  cliqof S jb u v -> W82 u && W82 v.
Proof. exact: blift_tcliq_W. Qed.

(** phantom-diagonal: self-loops inside W82 (absorbed by connect) *)
Definition pdiag (j : 'I_6) (b : bool) : rel 'I_164 :=
  [rel u v : 'I_164 | W82 u && W82 v && (u == v)].

(** connect of a piece decomposes by copy parity *)
Lemma connect_piece_split (j : 'I_6) (b : bool) (Sj : {set 'I_27})
      (u v : 'I_164) :
  connect (piece j b Sj) u v =
  (((b == odd u) && (b == odd v)) &&
   connect (@adj_sel n82 (AdjG82.fanE j) (fset_of j Sj)) (half_ord n82 u)
           (half_ord n82 v))
  || ((u == v) && ~~ ((b == odd u) && (b == odd v))).
Proof.
by rewrite /piece (connect_blift n82 b _ u v) [X in _ || X]andbC.
Qed.

(** from same-half and same-copy to vertex equality *)
Lemma half_odd_eq (u v : 'I_164) :
  half_ord n82 u = half_ord n82 v -> odd u = odd v -> u = v.
Proof.
move=> hhalf hodd.
have hhalfv : ((u./2)%N = (v./2)%N).
  by rewrite -(val_half_ord n82 u) -(val_half_ord n82 v) hhalf.
apply: ord_inj.
have -> : (u : nat) = odd u + (u./2).*2 by rewrite odd_double_half.
by rewrite hodd hhalfv odd_double_half.
Qed.

(** the W6-pred at an attachment vertex *)
Lemma W6_of_vtx (j : 'I_6) (w : 'I_82) (i : 'I_3) :
  vtx6 j i == w -> W6 j w.
Proof.
move=> /eqP <-.
by rewrite /W6 /=; case: i => [[|[|[|i']]] hi] //=;
  rewrite eqxx !(orbT,orTb).
Qed.

(** unfolding the W6-pred to the attachment triple *)
Lemma W6E (j : 'I_6) (x : 'I_82) :
  W6 j x = (x == va6 j) || ((x == vb6 j) || (x == vc6 j)).
Proof. by rewrite /W6 /= orbA. Qed.

(** the outer summary of fan [j]'s piece: the clique up to diagonal *)
Lemma Summ_piece (j : 'I_6) (b : bool) (Sj : {set 'I_27}) :
  Summ 164 W82 (piece j b Sj) =2
  sunion (blift n82 b (tcliq82 j (istate6 j Sj))) (pdiag j b).
Proof.
move=> u v. rewrite /Summ /= /pdiag /sunion /=.
case hW : (W82 u && W82 v); last first.
  case hB : (blift n82 b (tcliq82 j (istate6 j Sj)) u v) => /=.
    by move: hW; rewrite (blift_tcliq_W _ _ _ _ _ hB).
  by [].
move/andP: hW => [hu hv].
have hb1 : ((half_ord n82 u : nat) < 10).
  by rewrite val_half_ord -W82E.
have hb2 : ((half_ord n82 v : nat) < 10).
  by rewrite val_half_ord -W82E.
rewrite (connect_piece_split j b Sj u v).
rewrite (connect_adjE j Sj (half_ord n82 u) (half_ord n82 v)).
set E := tcliq82 j (istate6 j Sj).
case hpar : ((b == odd u) && (b == odd v)) => /=; last first.
- (* ~PAR: the lift vanishes, both sides reduce to (u == v) *)
  have -> : blift n82 b E u v = false by rewrite /blift /= hpar.
  by rewrite andbT orFb.
- (* PAR *)
  rewrite andbF orbF.
  have hbl : blift n82 b E u v = E (half_ord n82 u) (half_ord n82 v).
    by rewrite /blift /= hpar.
  rewrite hbl.
  case heq : (u == v) => /=.
  + (* u = v: connect holds by reflexivity *)
    rewrite (eqP heq).
    have hself : connect (fanR6 j Sj) (half_ord n82 v) (half_ord n82 v)
               = true by exact: connect0.
    by rewrite hself orbT.
  + (* u <> v *)
    rewrite orbF.
    case hW6b : (W6 j (half_ord n82 u) && W6 j (half_ord n82 v)) => /=.
    * (* both W6: connect is the selected clique *)
      move: hW6b => /andP [hu6 hv6].
      have h6 := fan_summ6 j Sj (half_ord n82 u) (half_ord n82 v).
      rewrite /Summ /= in h6.
      rewrite hu6 in h6.
      rewrite hv6 in h6.
      exact: h6.
    * (* not both W6: both sides false *)
      have hEf : E (half_ord n82 u) (half_ord n82 v) = false.
        apply/negbTE/negP. rewrite /E /tcliq82 /=.
        move=> /existsP [i /existsP [k /andP [/andP [hw1 hw2] _]]].
        by rewrite (W6_of_vtx _ _ _ hw1) (W6_of_vtx _ _ _ hw2) in hW6b.
      case hconn : (connect (fanR6 j Sj) (half_ord n82 u)
                            (half_ord n82 v)) => /=; last first.
      { by rewrite hEf. }
      have heqf : half_ord n82 u = half_ord n82 v.
      { case hu6 : (W6 j (half_ord n82 u));
          case hv6 : (W6 j (half_ord n82 v)).
        - by rewrite hu6 hv6 in hW6b.
        - have hnot : ~~ ((half_ord n82 v == va6 j) ||
                          ((half_ord n82 v == vb6 j) ||
                           (half_ord n82 v == vc6 j))).
            by rewrite -W6E hv6.
          have hsym : connect (fanR6 j Sj) (half_ord n82 v)
                              (half_ord n82 u).
            by rewrite (@connect_symmetric _ _ (fanR6_sym j Sj)).
          have hvu := connect_fanR6_not_triple j Sj _ _ hb2 hnot hsym.
          exact: esym hvu.
        - have hnot : ~~ ((half_ord n82 u == va6 j) ||
                          ((half_ord n82 u == vb6 j) ||
                           (half_ord n82 u == vc6 j))).
            by rewrite -W6E hu6.
          exact: (connect_fanR6_not_triple j Sj _ _ hb1 hnot hconn).
        - have hnot : ~~ ((half_ord n82 u == va6 j) ||
                          ((half_ord n82 u == vb6 j) ||
                           (half_ord n82 u == vc6 j))).
            by rewrite -W6E hu6.
          exact: (connect_fanR6_not_triple j Sj _ _ hb1 hnot hconn). }
      move: hpar => /andP [/eqP hbo1 /eqP hbo2].
      have hodd : odd u = odd v by rewrite -hbo1 hbo2.
      have huv : u = v by exact: half_odd_eq heqf hodd.
      by rewrite huv eqxx in heq.
Qed.

(** ** One-piece fan compression at connect level *)

(** a diagonally-supported relation is invisible to connect *)
Lemma connect_sunion_diag (T : finType) (X D : rel T) :
  (forall u v, D u v -> u = v) ->
  connect (sunion X D) =2 connect X.
Proof.
move=> hdiag x y; apply/idP/idP; last first.
  by move=> h; exact: (connect_monoT _ _ (sub_sunion_l X D) _ _ h).
apply: connect_subT.
move=> a b; rewrite /sunion /= => /orP [hab | hab].
  exact: connect1 hab.
by rewrite (hdiag _ _ hab) connect0.
Qed.

(** one fan piece can be replaced by its clique summary in any
    supported union context *)
Lemma fan_compress (j : 'I_6) (b : bool) (Sj : {set 'I_27})
      (X : rel 'I_164) (I1 : pred 'I_164) (u v : 'I_164) :
  (forall u0 v0 : 'I_164, X u0 v0 ->
     (W82 u0 || I1 u0) && (W82 v0 || I1 v0)) ->
  (forall u0 : 'I_164, W82 u0 -> I1 u0 = false) ->
  (forall u0 : 'I_164, I82 j b u0 -> I1 u0 = false) ->
  W82 u -> W82 v ->
  connect (sunion (piece j b Sj) X) u v =
  connect (sunion (blift n82 b (tcliq82 j (istate6 j Sj))) X) u v.
Proof.
move=> hXV hWI hII hu hv.
have hC := summ_compress 164 W82 (piece j b Sj) X (I82 j b) I1
             (piece_vertices j b Sj) hXV hWI hII u v hu hv.
have hD : sunion (Summ 164 W82 (piece j b Sj)) X =2
          sunion (sunion (blift n82 b (tcliq82 j (istate6 j Sj)))
                   (pdiag j b)) X.
  by move=> a b0; rewrite /sunion /= (Summ_piece j b Sj).
rewrite hC (eq_connect hD u v).
have shuf : sunion (sunion (blift n82 b (tcliq82 j (istate6 j Sj)))
                     (pdiag j b)) X =2
            sunion (sunion (blift n82 b (tcliq82 j (istate6 j Sj))) X)
              (pdiag j b).
  by move=> a b0; rewrite /sunion /= orbAC.
rewrite (eq_connect shuf u v).
apply: connect_sunion_diag.
by move=> a b0 /andP [/andP [_ _] /eqP].
Qed.

(** ** Compression of the whole bunkbed adjacency *)

(** the posts relation of the bunkbed graph *)
Definition postsrel : rel 'I_164 :=
  [rel u v : 'I_164 | has (fun p => @edge_has 164 p u v) (posts_of T82)].

(** posts edges are W-supported *)
Lemma postsrel_W (u v : 'I_164) :
  postsrel u v -> W82 u && W82 v.
Proof. exact: post_vertices. Qed.

(** the union of the fan clique summaries (a W-supported relation) *)
Definition clamq (S : {set 'I_(size (horiz_of G82E))}) : rel 'I_164 :=
  foldr (fun jb r =>
    sunion (blift n82 jb.2 (tcliq82 jb.1 (istate6 jb.1
      (fan_sel (copyset G82E S jb.2) jb.1)))) r)
    [rel _ _ | false] jblist.

(** the 12 fan pieces are distinct *)
Lemma uniq_jblist : uniq jblist.
Proof.
rewrite /jblist; apply: allpairs_uniq; last first.
  by move=> [b1 j1] [b2 j2] _ _ [-> ->].
  by rewrite /jseq6 enum_uniq.
by [].
Qed.

(** fold of fan pieces compresses to the fold of fan cliques,
    in any W-supported context *)
Lemma compress_list (S : {set 'I_(size (horiz_of G82E))})
      (l : seq ('I_6 * bool)) (X : rel 'I_164) (u v : 'I_164) :
  uniq l ->
  (forall u0 v0 : 'I_164, X u0 v0 -> W82 u0 && W82 v0) ->
  W82 u -> W82 v ->
  connect (sunion X (foldr (fun jb r =>
    sunion (piece jb.1 jb.2 (fan_sel (copyset G82E S jb.2) jb.1)) r)
    [rel _ _ | false] l)) u v =
  connect (sunion X (foldr (fun jb r =>
    sunion (blift n82 jb.2 (tcliq82 jb.1 (istate6 jb.1
      (fan_sel (copyset G82E S jb.2) jb.1)))) r)
    [rel _ _ | false] l)) u v.
Proof.
elim: l X u v => [|jb l IHl] X u v huniq hXW hu hv /=; first by [].
move: huniq => /andP [hjb huniq].
have shuf (P Y : rel 'I_164) :
  sunion X (sunion P Y) =2 sunion P (sunion X Y).
  by move=> a b; rewrite /sunion /=;
     case: (X a b) (P a b) (Y a b) => [] [] [].
have shuf2 (P Y : rel 'I_164) :
  sunion X (sunion P Y) =2 sunion (sunion X P) Y.
  by move=> a b; rewrite /sunion /=;
     case: (X a b) (P a b) (Y a b) => [] [] [].
set Pt := foldr (fun jc r =>
  sunion (piece jc.1 jc.2 (fan_sel (copyset G82E S jc.2) jc.1)) r)
  [rel _ _ | false] l.
have hXV : forall u0 v0 : 'I_164, sunion X Pt u0 v0 ->
    (W82 u0 || has (fun jc => I82 jc.1 jc.2 u0) l) &&
    (W82 v0 || has (fun jc => I82 jc.1 jc.2 v0) l).
  have hI (w : 'I_164) (jb' : 'I_6 * bool) : jb' \in l ->
    (W82 w || I82 jb'.1 jb'.2 w) ->
    W82 w || has (fun jc => I82 jc.1 jc.2 w) l.
    move=> hin /orP [hwI | hwI]; first by rewrite hwI.
    suff hh : has (fun jc => I82 jc.1 jc.2 w) l by rewrite hh orbT.
    by apply/hasP; exists jb'.
  move=> u0 v0; rewrite /sunion /= => /orP [hX | hf].
    by move: (hXW _ _ hX) => /andP [hu0 hv0]; rewrite hu0 hv0.
  move: hf; rewrite /Pt fold_sunion_has => /hasP [jb' hin hp].
  move: (piece_vertices _ _ _ _ _ hp) => /andP [hv1 hv2].
  by rewrite (hI _ _ hin hv1) (hI _ _ hin hv2).
have hdWI : forall u0 : 'I_164, W82 u0 ->
    has (fun jc => I82 jc.1 jc.2 u0) l = false.
  move=> u0 hw; apply/negbTE/negP => /hasP [jb' _ hI0].
  by rewrite (W82_I82 _ _ _ hw) in hI0.
have hdII : forall u0 : 'I_164, I82 jb.1 jb.2 u0 ->
    has (fun jc => I82 jc.1 jc.2 u0) l = false.
  move=> u0 hI0; apply/negbTE/negP => /hasP [jb' hin hI1].
  have hne : jb' != jb.
    apply/negP => /eqP hjj.
    by move: hin; rewrite hjj => hin; rewrite hin in hjb.
  case hj : (jb'.1 == jb.1); last first.
    have hjn' : jb.1 != jb'.1 by rewrite eq_sym hj.
    by rewrite (I82_neq _ _ _ _ _ hjn' hI0) in hI1.
  have hbn' : jb'.2 != jb.2.
    apply/negP => hb2E.
    have hpq : jb' = jb.
      by rewrite [jb']surjective_pairing [jb]surjective_pairing
         (eqP hj) (eqP hb2E).
    by rewrite hpq eqxx in hne.
  rewrite (eqP hj) in hI1.
  have hbn'' : jb.2 != jb'.2 by rewrite eq_sym.
  by rewrite (I82_odd_neq _ _ _ _ hbn'' hI0) in hI1.
have hfc := fan_compress jb.1 jb.2
  (fan_sel (copyset G82E S jb.2) jb.1) (sunion X Pt)
  (fun w => has (fun jc => I82 jc.1 jc.2 w) l) u v
  hXV hdWI hdII hu hv.
have hX2W : forall u0 v0 : 'I_164,
    sunion X (blift n82 jb.2 (tcliq82 jb.1 (istate6 jb.1
      (fan_sel (copyset G82E S jb.2) jb.1)))) u0 v0 ->
    W82 u0 && W82 v0.
  move=> u0 v0; rewrite /sunion /= => /orP [hX | hB].
    exact: hXW.
  exact: (blift_tcliq_W _ _ _ _ _ hB).
rewrite (eq_connect (shuf _ _) u v) hfc -(eq_connect (shuf _ _) u v)
  (eq_connect (shuf2 _ _) u v) /Pt
  (IHl (sunion X (blift n82 jb.2 (tcliq82 jb.1 (istate6 jb.1
     (fan_sel (copyset G82E S jb.2) jb.1))))) u v huniq hX2W hu hv)
  (eq_connect (shuf2 _ _) u v).
by [].
Qed.

(** the bridge: bunkbed connectivity between W-points is that of the
    fan-clique summaries plus the posts *)
Lemma bb12_compress (S : {set 'I_(size (horiz_of G82E))}) (x y : 'I_164) :
  W82 x -> W82 y ->
  connect (adj_bb n82 G82E T82 S) x y =
  connect (sunion (clamq S) postsrel) x y.
Proof.
move=> hx hy.
rewrite (eq_connect (adj_bb_decomp S) x y).
rewrite -/postsrel.
have hc := compress_list S jblist postsrel x y uniq_jblist postsrel_W
             hx hy.
rewrite (eq_connect (sunionC _ (pieces S) _) x y).
rewrite (eq_connect (sunionC _ (clamq S) _) x y).
by rewrite /pieces /clamq hc.
Qed.

(** ** Phase 3 — the ten-key summary relations and the DP code *)

(** the ten key vertices as vertices of the 82-graph *)
Definition w10 : 'I_10 -> 'I_82 := widen_ord (isT : 10 <= 82).

Lemma w10_val (x : 'I_10) : (w10 x : nat) = x.
Proof. by []. Qed.

Lemma w10_inj : injective w10.
Proof.
move=> x y h. apply: ord_inj.
have hv : (w10 x : nat) = (w10 y : nat) by rewrite h.
by rewrite !w10_val in hv.
Qed.

(** per-copy fan-clique summary on the 82-graph *)
Definition RB82 (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
  : rel 'I_82 :=
  [rel u v | [exists j : 'I_6,
     tcliq82 j (istate6 j (fan_sel (copyset G82E S b) j)) u v]].

(** its support is within the ten keys *)
Lemma RB82_support (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (u v : 'I_82) :
  RB82 S b u v -> ((u : nat) < 10) && ((v : nat) < 10).
Proof.
by rewrite /RB82 /= => /existsP [j hj]; exact: tcliq82_support _ _ _ _ hj.
Qed.

(** its restriction to the ten keys *)
Definition SZ10 (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
  : rel 'I_10 :=
  [rel x y | RB82 S b (w10 x) (w10 y)].

Lemma SZ10_sym (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  symmetric (SZ10 S b).
Proof.
move=> x y; rewrite /SZ10 /= /RB82 /=.
apply/idP/idP => /existsP [j hj]; apply/existsP; exists j;
  by rewrite tcliq82_sym.
Qed.

(** canonical code of one copy's clique summary on the ten keys *)
Definition ccopy (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
  : seq nat :=
  c_of_rel 10 (SZ10 S b).

Lemma canon_ccopy (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  canon 10 (ccopy S b).
Proof. exact: (canon_c_of_rel _ _ (SZ10_sym S b)). Qed.

(** restriction to the five kept keys (the per-copy DP code) *)
Definition rcode (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
  : seq nat :=
  prest 10 5 keys10 (ccopy S b).

Lemma canon_rcode (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  canon 5 (rcode S b).
Proof. exact: (canon_prest _ _ _ _ (canon_ccopy S b) hk5). Qed.

(** classes of the restricted code: per-copy clique connectivity *)
Lemma scls_rcode (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (i j : 'I_5) :
  scls (rcode S b) i j =
  connect (SZ10 S b) (@kget 10 5 keys10 hk5 i)
                    (@kget 10 5 keys10 hk5 j).
Proof.
rewrite /rcode (scls_prest 10 5 keys10 _ (canon_ccopy S b) hk5 i j).
exact: (scls_c_of_rel _ _ (SZ10_sym S b) _ _).
Qed.

(** the per-copy part of the clique summary union *)
Definition cedge (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
  : rel 'I_164 :=
  foldr (fun j r =>
    sunion (blift n82 b (tcliq82 j
      (istate6 j (fan_sel (copyset G82E S b) j)))) r)
    [rel _ _ | false] jseq6.

(** the 12 pieces split by copy *)
Lemma jblist_chunks :
  jblist = [seq (j, false) | j <- jseq6] ++
           [seq (j, true) | j <- jseq6].
Proof. by rewrite /jblist /= cats0. Qed.

(** fold of sunions over an arbitrary list is the has of the
    pointwise disjunction *)
Lemma fold_sunion_has_seq (T : Type) (m : nat) (l : seq T)
      (g : T -> rel 'I_m) (x y : 'I_m) :
  foldr (fun i r => sunion (g i) r) [rel _ _ | false] l x y =
  has (fun i => g i x y) l.
Proof.
elim: l => //= i l IHl.
by rewrite /sunion /= IHl.
Qed.

(** has-form of the clique summary union *)
Lemma clamq_has (S : {set 'I_(size (horiz_of G82E))}) (u v : 'I_164) :
  clamq S u v =
  has (fun jb => blift n82 jb.2 (tcliq82 jb.1 (istate6 jb.1
    (fan_sel (copyset G82E S jb.2) jb.1))) u v) jblist.
Proof. by rewrite /clamq fold_sunion_has. Qed.

(** has-form of one copy's part *)
Lemma cedge_has (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (u v : 'I_164) :
  cedge S b u v =
  has (fun j => blift n82 b (tcliq82 j
    (istate6 j (fan_sel (copyset G82E S b) j))) u v) jseq6.
Proof. exact: (fold_sunion_has_seq _ _ _ _ u v). Qed.

(** the clique summary union splits into its two copies *)
Lemma clamq_split (S : {set 'I_(size (horiz_of G82E))}) :
  clamq S =2 sunion (cedge S false) (cedge S true).
Proof.
move=> u v. rewrite /sunion /=.
rewrite clamq_has !cedge_has.
by rewrite jblist_chunks has_cat
  (@has_map _ _ (fun j : 'I_6 => (j, false)) _ _)
  (@has_map _ _ (fun j : 'I_6 => (j, true)) _ _).
Qed.

(** ** Phase 3b — the collapsed macro relation *)

(** existential with a constant guard distributes over the guard *)
Lemma exists_gate (T : finType) (g : bool) (p : T -> bool) :
  [exists i, g && p i] = g && [exists i, p i].
Proof.
apply/idP/idP; last first.
  move=> /andP [hg /existsP [i hpi]].
  by apply/existsP; exists i; rewrite hg hpi.
move=> /existsP [i /andP [hg hpi]].
by rewrite hg; apply/existsP; exists i.
Qed.

(** one copy's cedge is the copy-lift of the key-clique summary *)
Lemma cedge_blift (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  cedge S b =2 blift n82 b (RB82 S b).
Proof.
move=> u v. rewrite cedge_has /jseq6 has_enum.
have he : [exists j : 'I_6, blift n82 b (tcliq82 j
      (istate6 j (fan_sel (copyset G82E S b) j))) u v] =
  [exists j : 'I_6, (b == odd u) && (b == odd v) &&
    tcliq82 j (istate6 j (fan_sel (copyset G82E S b) j))
      (half_ord n82 u) (half_ord n82 v)].
  by apply: eq_existsb => j; rewrite /blift /=.
rewrite he exists_gate.
by rewrite /blift /= /RB82 /=.
Qed.

(** one copy's cedge is part of the clique union *)
Lemma cedge_mem_clamq (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (u v : 'I_164) :
  cedge S b u v -> clamq S u v.
Proof.
move=> hc. rewrite clamq_split /sunion /=.
by case: b hc => ->; rewrite ?orbT.
Qed.

(** the collapsed macro relation: per-copy clique connectivities
    lifted to the bunkbed, plus the posts *)
Definition Mstar (S : {set 'I_(size (horiz_of G82E))}) : rel 'I_164 :=
  sunion (sunion (blift n82 false (connect (RB82 S false)))
                 (blift n82 true (connect (RB82 S true)))) postsrel.

(** lift of a key-clique path: macro-edges are R164-connections *)
Lemma R164_Mstar_sub1 (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (u v : 'I_164) :
  blift n82 b (connect (RB82 S b)) u v ->
  connect (sunion (clamq S) postsrel) u v.
Proof.
rewrite /blift /= => /andP [hpar hconn].
move: hpar => /andP [/eqP hou /eqP hov].
have huq : u = ord2 n82 (half_ord n82 u) b.
  exact: esym (ord2_half n82 b u hou).
have hvq : v = ord2 n82 (half_ord n82 v) b.
  exact: esym (ord2_half n82 b v hov).
rewrite {}huq {}hvq.
move: hconn => /connectP [p hp] hl.
have hsub : forall a b0 : 'I_164, blift n82 b (RB82 S b) a b0 ->
  connect (sunion (clamq S) postsrel) a b0.
  move=> a b0 hab.
  apply: connect1.
  have hc : cedge S b a b0 by rewrite cedge_blift.
  have hq : clamq S a b0 by exact: cedge_mem_clamq hc.
  by rewrite /sunion /= hq.
have hconnect : connect (blift n82 b (RB82 S b))
  (ord2 n82 (half_ord n82 u) b) (ord2 n82 (half_ord n82 v) b).
  apply/connectP. exists [seq ord2 n82 z b | z <- p]; last first.
    by rewrite (@last_map _ _ (fun z => ord2 n82 z b) p
                  (half_ord n82 u)) hl.
  exact: (connect_blift_bwd n82 b (RB82 S b)
            (half_ord n82 u) (half_ord n82 v) p hp).
exact: (connect_subT _ _ hsub _ _ hconnect).
Qed.

(** macro-edges are R164-connections *)
Lemma Mstar_sub_R164 (S : {set 'I_(size (horiz_of G82E))})
      (u v : 'I_164) :
  Mstar S u v -> connect (sunion (clamq S) postsrel) u v.
Proof.
rewrite /Mstar /sunion /= => /orP [/orP [h | h] | h]; last first.
  apply: connect1. by rewrite /sunion /= h orbT.
  exact: R164_Mstar_sub1 h.
exact: R164_Mstar_sub1 h.
Qed.

(** cedge edges are blifted connect edges *)
Lemma blift_connRB82_edge (S : {set 'I_(size (horiz_of G82E))})
      (b : bool) (u v : 'I_164) :
  blift n82 b (RB82 S b) u v ->
  blift n82 b (connect (RB82 S b)) u v.
Proof.
rewrite /blift /= => /andP [hg hr].
by rewrite hg (connect1 hr).
Qed.

(** R164-edges are macro connections *)
Lemma R164_sub_Mstar (S : {set 'I_(size (horiz_of G82E))})
      (u v : 'I_164) :
  sunion (clamq S) postsrel u v ->
  connect (Mstar S) u v.
Proof.
rewrite /sunion /= => /orP [h | h]; last first.
  apply: connect1.
  exact: sub_sunion_r _ _ _ _ h.
move: h; rewrite clamq_split /sunion /= => /orP [h | h].
  have hb : blift n82 false (connect (RB82 S false)) u v.
    by apply: blift_connRB82_edge; rewrite -cedge_blift; exact: h.
  apply: connect1.
  apply: (sub_sunion_l _ _).
  exact: (sub_sunion_l _ _ _ _ hb).
have hb : blift n82 true (connect (RB82 S true)) u v.
  by apply: blift_connRB82_edge; rewrite -cedge_blift; exact: h.
apply: connect1.
apply: (sub_sunion_l _ _).
exact: (sub_sunion_r _ _ _ _ hb).
Qed.

(** the collapsed relation has the same connectivity as the
    clique-summary union *)
Lemma R164_Mstar (S : {set 'I_(size (horiz_of G82E))}) :
  connect (sunion (clamq S) postsrel) =2 connect (Mstar S).
Proof.
move=> u v; apply/idP/idP; apply: connect_subT;
  [exact: R164_sub_Mstar | exact: Mstar_sub_R164].
Qed.

(** connectivity along <10-supported edges pulls back to the ten
    keys *)
Lemma connect_w10_pull (r : rel 'I_82) (p q : 'I_10) :
  (forall u v : 'I_82, r u v -> ((u : nat) < 10) && ((v : nat) < 10)) ->
  connect r (w10 p) (w10 q) =
  connect [rel x y : 'I_10 | r (w10 x) (w10 y)] p q.
Proof.
move=> hsup. apply/idP/idP; last first.
  move/connectP => [path0 hp] hl.
  apply/connectP. exists [seq w10 x | x <- path0]; last first.
    by rewrite hl (@last_map _ _ w10 path0 p).
  clear hl.
  move: p hp. elim: path0 => [|z path1 IHpath] p0 //=.
  move=> /andP [he hp1]. apply/andP; split; last exact: IHpath _ hp1.
  exact: he.
move/connectP => [path0 hp] hl.
elim: path0 p hp hl => [|z path1 IHpath] p0 //=.
  move=> _ hl. have -> : q = p0 by apply: w10_inj; rewrite -hl.
  exact: connect0.
move=> /andP [hp0 hp1] hl.
have hzlt : ((z : nat) < 10) by move: (hsup _ _ hp0) => /andP [].
set z' : 'I_10 := Ordinal hzlt.
have hz'eq : z = w10 z' by apply: ord_inj; rewrite /z' w10_val.
have he0 : [rel x y : 'I_10 | r (w10 x) (w10 y)] p0 z'.
  by rewrite /= -hz'eq hp0.
have hstep : connect [rel x y : 'I_10 | r (w10 x) (w10 y)] p0 z'.
  exact: connect1 he0.
have htail : connect [rel x y : 'I_10 | r (w10 x) (w10 y)] z' q.
  apply: (IHpath z'); by rewrite -hz'eq.
exact: (connect_trans hstep htail).
Qed.

(** key-connectivity of the clique summary is pull-back connectivity *)
Lemma connectRB82_w10 (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (p q : 'I_10) :
  connect (RB82 S b) (w10 p) (w10 q) = connect (SZ10 S b) p q.
Proof.
rewrite /SZ10.
exact: (connect_w10_pull _ _ _ (RB82_support S b)).
Qed.

(** ** Phase 3c — the combined-slot side of the DP *)

(** combined-slot map into the bunkbed vertices *)
Definition gk : 'I_10 -> 'I_164 := @kget (2*n82) 10 keys20o hk10.

Lemma gk_inj : injective gk.
Proof. exact: kget_keys20_inj. Qed.

Lemma val_gk (i : 'I_10) : (gk i : nat) = nth 0 keys20N i.
Proof. exact: val_kget_keys20. Qed.

(** parity of the slot image *)
Lemma gk_odd (i : 'I_10) : odd (gk i : nat) = odd i.
Proof.
rewrite val_gk.
by case: i => [[|[|[|[|[|[|[|[|[|[|i']]]]]]]]]] hi] //=.
Qed.

(** kept-key map into the ten keys *)
Definition k10 : 'I_5 -> 'I_10 := @kget 10 5 keys10 hk5.

Lemma val_k10 (i : 'I_5) : (k10 i : nat) = nth 0 keys5 i.
Proof. exact: val_kget_keys10. Qed.

(** half of the slot image *)
Lemma val_gk_half (i : 'I_10) : (gk i : nat)./2 = nth 0 keys5 (i./2).
Proof.
rewrite val_gk.
by case: i => [[|[|[|[|[|[|[|[|[|[|i']]]]]]]]]] hi] //=.
Qed.

(** half of the slot image, as a key vertex *)
Lemma gk_half (i : 'I_10) :
  half_ord n82 (gk i) = w10 (k10 (@half_ord 5 i)).
Proof.
apply: ord_inj.
by rewrite val_half_ord val_gk_half w10_val val_k10 val_half_ord.
Qed.

(** the DP-side slot relation: interleaved per-copy codes plus the
    three post pairs *)
Definition R10p (S : {set 'I_(size (horiz_of G82E))}) : rel 'I_10 :=
  runion (runion (runion (rcls 10 (combine (rcode S false)
                                            (rcode S true)))
                   (rpair o2 o3)) (rpair o4 o5)) (rpair o6 o7).

(** a post pair is always an edge *)
Lemma rpair_hit (T : finType) (x y : T) : rpair x y x y.
Proof. by rewrite /rpair /= !eqxx. Qed.

Lemma rpair_hitC (T : finType) (x y : T) : rpair x y y x.
Proof. by rewrite /rpair /= !eqxx ?orbT. Qed.

(** per-copy clique connectivity gives a class edge at the slots *)
Lemma rcomb_edge (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (i j : 'I_10) :
  odd i = b -> odd j = b ->
  connect (SZ10 S b) (k10 (@half_ord 5 i)) (k10 (@half_ord 5 j)) ->
  rcls 10 (combine (rcode S false) (rcode S true)) i j.
Proof.
move=> hbi hbj hconn.
rewrite /rcls /= (scls_combine _ _ _ _ (canon_rcode S false)
                                   (canon_rcode S true)).
rewrite {}hbi {}hbj eqxx /=.
case: b hconn => hconn /=;
  rewrite (scls_rcode _ _ (@half_ord 5 i) (@half_ord 5 j));
  exact: hconn.
Qed.

(** vals of the six post slots *)
Lemma val_gk2 : (gk o2 : nat) = 2.
Proof. by rewrite val_gk keys20NE. Qed.
Lemma val_gk3 : (gk o3 : nat) = 3.
Proof. by rewrite val_gk keys20NE. Qed.
Lemma val_gk4 : (gk o4 : nat) = 12.
Proof. by rewrite val_gk keys20NE. Qed.
Lemma val_gk5 : (gk o5 : nat) = 13.
Proof. by rewrite val_gk keys20NE. Qed.
Lemma val_gk6 : (gk o6 : nat) = 16.
Proof. by rewrite val_gk keys20NE. Qed.
Lemma val_gk7 : (gk o7 : nat) = 17.
Proof. by rewrite val_gk keys20NE. Qed.

(** the post columns are bunkbed posts *)
Lemma gk_post23 : postsrel (gk o2) (gk o3).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o2) (gk o3))
          = true by [].
by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
Qed.
Lemma gk_post32 : postsrel (gk o3) (gk o2).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o3) (gk o2))
          = true by [].
by rewrite /edge_has /= /kval map_val_keys20o keys20NE /= /enc /= !eqxx.
Qed.
Lemma gk_post45 : postsrel (gk o4) (gk o5).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 6 false, enc 6 true) (gk o4) (gk o5))
          = true; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o4) (gk o5))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 8 false, enc 8 true) (gk o4) (gk o5))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
by [].
Qed.
Lemma gk_post54 : postsrel (gk o5) (gk o4).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 6 false, enc 6 true) (gk o5) (gk o4))
          = true; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /= /enc /= !eqxx.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o5) (gk o4))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 8 false, enc 8 true) (gk o5) (gk o4))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
by [].
Qed.
Lemma gk_post67 : postsrel (gk o6) (gk o7).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 8 false, enc 8 true) (gk o6) (gk o7))
          = true; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o6) (gk o7))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 6 false, enc 6 true) (gk o6) (gk o7))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
by [].
Qed.
Lemma gk_post76 : postsrel (gk o7) (gk o6).
Proof.
rewrite /postsrel /posts_of /=.
suff -> : (@edge_has 164 (enc 8 false, enc 8 true) (gk o7) (gk o6))
          = true; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /= /enc /= !eqxx.
suff -> : (@edge_has 164 (enc 1 false, enc 1 true) (gk o7) (gk o6))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
suff -> : (@edge_has 164 (enc 6 false, enc 6 true) (gk o7) (gk o6))
          = false; last first.
  by rewrite /edge_has /= /kval map_val_keys20o keys20NE /=.
by [].
Qed.

(** byte-level identifications: nth of keys20N is injective *)
Lemma nth_keys20N_eq (a b : 'I_10) :
  (nth 0 keys20N a == nth 0 keys20N b) = (a == b).
Proof.
apply: nth_uniq; last exact: uniq_keys20N;
  by rewrite keys20NE; exact: ltn_ord.
Qed.

(** identification of an edge incident at a slot *)
Lemma slot_pair_of_edge (i : 'I_10) (z : 'I_164) (a b : 'I_10)
      (n1 n2 : nat) :
  @edge_has 164 (n1, n2) (gk i) z ->
  nth 0 keys20N a = n1 -> nth 0 keys20N b = n2 ->
  (i = a /\ z = gk b) \/ (i = b /\ z = gk a).
Proof.
move=> h ha hb. rewrite /edge_has /= /kval map_val_keys20o in h.
move: h => /orP [/andP [/eqP h1 /eqP h2] | /andP [/eqP h3 /eqP h4]].
  left. split; last first.
    by apply: ord_inj; rewrite val_gk hb; exact: esym h2.
  apply/eqP. by rewrite -(nth_keys20N_eq i a) -h1 ha eqxx.
right. split; last first.
  by apply: ord_inj; rewrite val_gk ha; exact: esym h3.
apply/eqP. by rewrite -(nth_keys20N_eq i b) -h4 hb eqxx.
Qed.

(** gk is nat-injective at fixed value *)
Lemma gk_of_nat (a : 'I_10) (z : 'I_164) (m : nat) :
  (gk a : nat) = m -> (z : nat) = m -> gk a = z.
Proof. move=> ham hzm. apply: ord_inj. by rewrite ham -hzm. Qed.

(** a posts edge at a slot is one of the six twin pairs *)
Lemma postsrel_slot (i : 'I_10) (z : 'I_164) :
  postsrel (gk i) z ->
  (i = o2 /\ z = gk o3) \/ (i = o3 /\ z = gk o2) \/
  (i = o4 /\ z = gk o5) \/ (i = o5 /\ z = gk o4) \/
  (i = o6 /\ z = gk o7) \/ (i = o7 /\ z = gk o6).
Proof.
have h2q : nth 0 keys20N o2 = 2 by rewrite keys20NE.
have h3q : nth 0 keys20N o3 = 3 by rewrite keys20NE.
have h4q : nth 0 keys20N o4 = 12 by rewrite keys20NE.
have h5q : nth 0 keys20N o5 = 13 by rewrite keys20NE.
have h6q : nth 0 keys20N o6 = 16 by rewrite keys20NE.
have h7q : nth 0 keys20N o7 = 17 by rewrite keys20NE.
rewrite /postsrel /posts_of /= orbF; move=> /orP [h | /orP [h | h]].
- have := slot_pair_of_edge _ _ _ _ _ _ h h2q h3q.
  case => [[hi hz] | [hi hz]]; [by left; exact: conj hi hz |
                                by right; left; exact: conj hi hz].
- have := slot_pair_of_edge _ _ _ _ _ _ h h4q h5q.
  case => [[hi hz] | [hi hz]]; [by right; right; left;
                                exact: conj hi hz |
                                by right; right; right; left;
                                exact: conj hi hz].
- have := slot_pair_of_edge _ _ _ _ _ _ h h6q h7q.
  case => [[hi hz] | [hi hz]]; [by right; right; right; right; left;
                                exact: conj hi hz |
                                by right; right; right; right; right;
                                exact: conj hi hz].
Qed.

(** ** Phase 4 — run consumption and the final score lemmas *)

(** the slot images lie in the W region *)
Lemma W82_gk (i : 'I_10) : W82 (gk i).
Proof.
rewrite W82E val_gk_half.
by case: i => [[|[|[|[|[|[|[|[|[|[|i']]]]]]]]]] hi] //=.
Qed.

(** posts edges are macro edges *)
Lemma Mstar_post (S : {set 'I_(size (horiz_of G82E))}) (u v : 'I_164) :
  postsrel u v -> Mstar S u v.
Proof. move=> h. by rewrite /Mstar /sunion /= h !orbT. Qed.

(** lifted clique edges are macro edges *)
Lemma Mstar_bliftF (S : {set 'I_(size (horiz_of G82E))})
      (u v : 'I_164) :
  blift n82 false (connect (RB82 S false)) u v -> Mstar S u v.
Proof. move=> h. by rewrite /Mstar /sunion /= h. Qed.

Lemma Mstar_bliftT (S : {set 'I_(size (horiz_of G82E))})
      (u v : 'I_164) :
  blift n82 true (connect (RB82 S true)) u v -> Mstar S u v.
Proof. move=> h. by rewrite /Mstar /sunion /= h !orbT. Qed.

(** the six post pairs are DP-side edges *)
Lemma R10p_23 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o2 o3.
Proof. by rewrite /R10p /runion /= rpair_hit orbT. Qed.

Lemma R10p_32 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o3 o2.
Proof. by rewrite /R10p /runion /= rpair_hitC orbT. Qed.

Lemma R10p_45 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o4 o5.
Proof. by rewrite /R10p /runion /= rpair_hit orbT. Qed.

Lemma R10p_54 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o5 o4.
Proof. by rewrite /R10p /runion /= rpair_hitC orbT. Qed.

Lemma R10p_67 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o6 o7.
Proof. by rewrite /R10p /runion /= rpair_hit orbT. Qed.

Lemma R10p_76 (S : {set 'I_(size (horiz_of G82E))}) : R10p S o7 o6.
Proof. by rewrite /R10p /runion /= rpair_hitC orbT. Qed.

(** the post-source of a post edge is a slot *)
Lemma post_source_slot (z z' : 'I_164) :
  postsrel z z' -> exists iw : 'I_10, gk iw = z.
Proof.
have h2q : nth 0 keys20N o2 = enc 1 false by rewrite keys20NE.
have h3q : nth 0 keys20N o3 = enc 1 true by rewrite keys20NE.
have h4q : nth 0 keys20N o4 = enc 6 false by rewrite keys20NE.
have h5q : nth 0 keys20N o5 = enc 6 true by rewrite keys20NE.
have h6q : nth 0 keys20N o6 = enc 8 false by rewrite keys20NE.
have h7q : nth 0 keys20N o7 = enc 8 true by rewrite keys20NE.
have hcell (m : nat) (c : bool) (a : 'I_10) :
  (z : nat) = enc m c -> nth 0 keys20N a = enc m c -> gk a = z.
  move=> hz ham.
  have hgk : (gk a : nat) = enc m c by rewrite val_gk ham.
  exact: gk_of_nat hgk hz.
rewrite /postsrel /posts_of /= orbF => /orP [he | /orP [he | he]];
  move: he; rewrite /edge_has /= => /orP [/andP [/eqP h1 _] |
                                          /andP [_ /eqP h2]].
- exists o2. exact: hcell 1 false o2 (esym h1) h2q.
- exists o3. exact: hcell 1 true o3 (esym h2) h3q.
- exists o4. exact: hcell 6 false o4 (esym h1) h4q.
- exists o5. exact: hcell 6 true o5 (esym h2) h5q.
- exists o6. exact: hcell 8 false o6 (esym h1) h6q.
- exists o7. exact: hcell 8 true o7 (esym h2) h7q.
Qed.

(** run consumption: a maximal same-copy macro-run ends at a slot
    (or at the end of the path) *)
Lemma eat_run (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (a : 'I_82) (j : 'I_10) (z : 'I_164) (q : seq 'I_164) :
  connect (RB82 S b) a (half_ord n82 z) -> odd z = b ->
  path (Mstar S) z q -> last z q = gk j ->
  exists (w : 'I_164) (iw : 'I_10) (q2 : seq 'I_164),
    [/\ connect (RB82 S b) a (half_ord n82 w), gk iw = w,
        path (Mstar S) w q2 /\ last w q2 = gk j, odd w = b &
        size q2 <= size q].
Proof.
move=> hacc hob hp hl.
move: z a hacc hob hp hl.
elim: q => [|z' q IHq] z a hacc hob hp hl.
- (* empty tail: z is already the slot j *)
  have hzj : z = gk j := hl.
  exists z, j, [::].
  split; [exact: hacc | exact: esym hzj | | exact: hob | exact: leqnn].
  split; [by [] | exact: hl].
- move: hp => /andP [hxz hp'].
  move: hxz; rewrite /Mstar /sunion /= => /orP [/orP [hF | hT] | hP].
  + (* first edge in copy false *)
    move: hF; rewrite /blift /= => /andP [hpar hcf].
    move: hpar => /andP [/eqP hoz /eqP hoz'].
    have hb : b = false by rewrite -hob; exact: esym hoz.
    rewrite hb in IHq hacc. rewrite hb.
    have hacc' : connect (RB82 S false) a (half_ord n82 z').
      exact: connect_trans hacc hcf.
    have [w [iw [q2 [haccw hgw [hpw hlw] hobw hszw]]]] :=
      IHq z' a hacc' (esym hoz') hp' hl.
    exists w, iw, q2.
    split; [exact: haccw | exact: hgw | | exact: hobw |
            exact: leq_trans hszw (leqnSn (size q))].
    split; [exact: hpw | exact: hlw].
  + (* first edge in copy true *)
    move: hT; rewrite /blift /= => /andP [hpar hct].
    move: hpar => /andP [/eqP hoz /eqP hoz'].
    have hb : b = true by rewrite -hob; exact: esym hoz.
    rewrite hb in IHq hacc. rewrite hb.
    have hacc' : connect (RB82 S true) a (half_ord n82 z').
      exact: connect_trans hacc hct.
    have [w [iw [q2 [haccw hgw [hpw hlw] hobw hszw]]]] :=
      IHq z' a hacc' (esym hoz') hp' hl.
    exists w, iw, q2.
    split; [exact: haccw | exact: hgw | | exact: hobw |
            exact: leq_trans hszw (leqnSn (size q))].
    split; [exact: hpw | exact: hlw].
  + (* first edge is a post: the run stops here *)
    have [iw hiw] := post_source_slot z z' hP.
    have hmz : Mstar S z z' := Mstar_post S z z' hP.
    exists z, iw, (z' :: q).
    split; [exact: hacc | exact: hiw | | exact: hob | exact: leqnn].
    split; [ | exact: hl].
    exact: (introT andP (conj hmz hp')).
Qed.

(** every macro-path between slots projects to a DP-side connection *)
Lemma Mstar_to_R10p (S : {set 'I_(size (horiz_of G82E))}) :
  forall (n : nat) (x : 'I_164) (q : seq 'I_164) (i j : 'I_10),
  size q <= n -> path (Mstar S) x q -> x = gk i -> last x q = gk j ->
  connect (R10p S) i j.
Proof.
move=> n; elim: n => [|n IHn] x q i j hsz hp hxi hlj.
- (* no fuel: the path is empty *)
  case: q hsz hp hlj => [|z q] hsz hp hlj //.
  have hxj : x = gk j := hlj.
  have -> : i = j by apply: gk_inj; rewrite -hxi; exact: hxj.
  exact: connect0.
- case: q hsz hp hlj => [|z q] hsz hp hlj.
    have hxj : x = gk j := hlj.
    have -> : i = j by apply: gk_inj; rewrite -hxi; exact: hxj.
    exact: connect0.
  move: hp => /andP [hxz hp'].
  move: hxz; rewrite /Mstar /sunion /= => /orP [/orP [hF | hT] | hP].
  + (* first edge in copy false *)
    move: hF; rewrite /blift /= => /andP [/andP [/eqP hxE /eqP hzE] h0c].
    have hoz : odd z = false := esym hzE.
    have hoi : odd i = false by rewrite -(gk_odd i) -hxi;
                                 exact: esym hxE.
    have hszn : size q <= n := hsz.
    have [w [iw [q2 [haccw hgw [hpw hlw] hobw hsqw]]]] :=
      eat_run S false (half_ord n82 x) j z q h0c hoz hp' hlj.
    have hoiw : odd iw = false by rewrite -(gk_odd iw) hgw;
                                  exact: hobw.
    have hsz2 : connect (SZ10 S false) (k10 (@half_ord 5 i))
                                       (k10 (@half_ord 5 iw)).
      move: haccw. rewrite hxi -hgw !gk_half connectRB82_w10.
      by [].
    have hri : R10p S i iw.
      rewrite /R10p /runion /= (rcomb_edge S false i iw hoi hoiw
                                           hsz2).
      by [].
    have hsq2n : size q2 <= n := leq_trans hsqw hszn.
    exact: (connect_trans (connect1 hri)
             (IHn w q2 iw j hsq2n hpw (esym hgw) hlw)).
  + (* first edge in copy true *)
    move: hT; rewrite /blift /= => /andP [/andP [/eqP hxE /eqP hzE] h0c].
    have hoz : odd z = true := esym hzE.
    have hoi : odd i = true by rewrite -(gk_odd i) -hxi;
                               exact: esym hxE.
    have hszn : size q <= n := hsz.
    have [w [iw [q2 [haccw hgw [hpw hlw] hobw hsqw]]]] :=
      eat_run S true (half_ord n82 x) j z q h0c hoz hp' hlj.
    have hoiw : odd iw = true by rewrite -(gk_odd iw) hgw;
                                 exact: hobw.
    have hsz2 : connect (SZ10 S true) (k10 (@half_ord 5 i))
                                      (k10 (@half_ord 5 iw)).
      move: haccw. rewrite hxi -hgw !gk_half connectRB82_w10.
      by [].
    have hri : R10p S i iw.
      rewrite /R10p /runion /= (rcomb_edge S true i iw hoi hoiw
                                           hsz2).
      by [].
    have hsq2n : size q2 <= n := leq_trans hsqw hszn.
    exact: (connect_trans (connect1 hri)
             (IHn w q2 iw j hsq2n hpw (esym hgw) hlw)).
  + (* first edge is a post *)
    have hszn : size q <= n := hsz.
    rewrite hxi in hP.
    have := postsrel_slot i z hP.
    case => [[hi hz] | [[hi hz] | [[hi hz] | [[hi hz] |
             [[hi hz] | [hi hz]]]]]].
    * have hri : R10p S i o3 by rewrite hi; exact: R10p_23.
      exact: (connect_trans (connect1 hri)
               (IHn z q o3 j hszn hp' hz hlj)).
    * have hri : R10p S i o2 by rewrite hi; exact: R10p_32.
      exact: (connect_trans (connect1 hri)
               (IHn z q o2 j hszn hp' hz hlj)).
    * have hri : R10p S i o5 by rewrite hi; exact: R10p_45.
      exact: (connect_trans (connect1 hri)
               (IHn z q o5 j hszn hp' hz hlj)).
    * have hri : R10p S i o4 by rewrite hi; exact: R10p_54.
      exact: (connect_trans (connect1 hri)
               (IHn z q o4 j hszn hp' hz hlj)).
    * have hri : R10p S i o7 by rewrite hi; exact: R10p_67.
      exact: (connect_trans (connect1 hri)
               (IHn z q o7 j hszn hp' hz hlj)).
    * have hri : R10p S i o6 by rewrite hi; exact: R10p_76.
      exact: (connect_trans (connect1 hri)
               (IHn z q o6 j hszn hp' hz hlj)).
Qed.

(** the reverse inclusion: DP-side connections lift to macro
    connections *)
Lemma R10p_to_Mstar (S : {set 'I_(size (horiz_of G82E))})
      (i j : 'I_10) :
  connect (R10p S) i j -> connect (Mstar S) (gk i) (gk j).
Proof.
have hrcls (a b : 'I_10) :
    rcls 10 (combine (rcode S false) (rcode S true)) a b ->
    connect (Mstar S) (gk a) (gk b).
  rewrite /rcls /= (scls_combine _ _ _ _ (canon_rcode S false)
                                         (canon_rcode S true)).
  move=> /andP [/eqP hpar hscls].
  case hoa : (odd a).
  - (* copy true *)
    rewrite hoa /= in hscls.
    rewrite (scls_rcode S true (@half_ord 5 a) (@half_ord 5 b))
      in hscls.
    have hm : blift n82 true (connect (RB82 S true)) (gk a) (gk b).
      rewrite /blift /= gk_odd (gk_odd b) hoa -hpar hoa !eqxx
              !gk_half connectRB82_w10.
      exact: hscls.
    exact: (connect1 (Mstar_bliftT S _ _ hm)).
  - (* copy false *)
    rewrite hoa /= in hscls.
    rewrite (scls_rcode S false (@half_ord 5 a) (@half_ord 5 b))
      in hscls.
    have hm : blift n82 false (connect (RB82 S false)) (gk a) (gk b).
      rewrite /blift /= gk_odd (gk_odd b) hoa -hpar hoa !eqxx
              !gk_half connectRB82_w10.
      exact: hscls.
    exact: (connect1 (Mstar_bliftF S _ _ hm)).
have h23 (a b : 'I_10) : rpair o2 o3 a b ->
    connect (Mstar S) (gk a) (gk b).
  rewrite /rpair /= => /orP [/andP [/eqP -> /eqP ->] |
                             /andP [/eqP -> /eqP ->]].
    exact: (connect1 (Mstar_post S _ _ gk_post23)).
  exact: (connect1 (Mstar_post S _ _ gk_post32)).
have h45 (a b : 'I_10) : rpair o4 o5 a b ->
    connect (Mstar S) (gk a) (gk b).
  rewrite /rpair /= => /orP [/andP [/eqP -> /eqP ->] |
                             /andP [/eqP -> /eqP ->]].
    exact: (connect1 (Mstar_post S _ _ gk_post45)).
  exact: (connect1 (Mstar_post S _ _ gk_post54)).
have h67 (a b : 'I_10) : rpair o6 o7 a b ->
    connect (Mstar S) (gk a) (gk b).
  rewrite /rpair /= => /orP [/andP [/eqP -> /eqP ->] |
                             /andP [/eqP -> /eqP ->]].
    exact: (connect1 (Mstar_post S _ _ gk_post67)).
  exact: (connect1 (Mstar_post S _ _ gk_post76)).
have hmap (R : rel 'I_10) :
    (forall x y : 'I_10, R x y -> connect (Mstar S) (gk x) (gk y)) ->
    forall x y : 'I_10, connect R x y ->
                       connect (Mstar S) (gk x) (gk y).
  move=> hR x y /connectP [p hp ->].
  move: x hp.
  elim: p => [|z p IHp] x /= => hp.
    exact: connect0.
  move: hp => /andP [hz hp'].
  exact: (connect_trans (hR _ _ hz) (IHp _ hp')).
have hedge (x y : 'I_10) :
    runion (runion (runion (rcls 10 (combine (rcode S false)
                                              (rcode S true)))
                            (rpair o2 o3))
                    (rpair o4 o5))
            (rpair o6 o7) x y ->
    connect (Mstar S) (gk x) (gk y).
  rewrite /runion /= => /orP [/orP [/orP [hrc | h23e] | h45e] | h67e].
  - exact: hrcls _ _ hrc.
  - exact: h23 _ _ h23e.
  - exact: h45 _ _ h45e.
  - exact: h67 _ _ h67e.
move=> h. rewrite /R10p in h.
exact: (hmap _ hedge _ _ h).
Qed.

(** macro connectivity between slots is exactly the DP-side
    connection *)
Lemma connect_Mstar_R10p (S : {set 'I_(size (horiz_of G82E))})
      (i j : 'I_10) :
  connect (Mstar S) (gk i) (gk j) = connect (R10p S) i j.
Proof.
apply/idP/idP.
  move/connectP => [p hp hl].
  have hsz : size p <= size p by exact: leqnn.
  exact: (Mstar_to_R10p S (size p) (gk i) p i j hsz hp
           (erefl (gk i)) (esym hl)).
exact: R10p_to_Mstar.
Qed.

(** the source and target vertices are slots *)
Lemma W82_src : W82 src.
Proof. by rewrite W82E val_src. Qed.

Lemma W82_dst0 : W82 dst0.
Proof. by rewrite W82E val_dst0. Qed.

Lemma W82_dst1 : W82 dst1.
Proof. by rewrite W82E val_dst1. Qed.

Lemma src_gk : src = gk o0.
Proof. by apply: ord_inj; rewrite val_src val_gk keys20NE. Qed.

Lemma dst0_gk : dst0 = gk o8.
Proof. by apply: ord_inj; rewrite val_dst0 val_gk keys20NE. Qed.

Lemma dst1_gk : dst1 = gk o9.
Proof. by apply: ord_inj; rewrite val_dst1 val_gk keys20NE. Qed.

(** the score lemmas: bunkbed reachability = DP partition code *)
Lemma score_dst0 (S : {set 'I_(size (horiz_of G82E))}) :
  connect (adj_bb n82 G82E T82 S) src dst0 =
  scls (merge3 (combine (rcode S false) (rcode S true))) 0 8.
Proof.
rewrite (bb12_compress S src dst0 W82_src W82_dst0)
        (R164_Mstar S src dst0)
        src_gk dst0_gk
        (connect_Mstar_R10p S o0 o8)
        /R10p
        -(scls_merge3_posts _ o0 o8).
by [].
Qed.

Lemma score_dst1 (S : {set 'I_(size (horiz_of G82E))}) :
  connect (adj_bb n82 G82E T82 S) src dst1 =
  scls (merge3 (combine (rcode S false) (rcode S true))) 0 9.
Proof.
rewrite (bb12_compress S src dst1 W82_src W82_dst1)
        (R164_Mstar S src dst1)
        src_gk dst1_gk
        (connect_Mstar_R10p S o0 o9)
        /R10p
        -(scls_merge3_posts _ o0 o9).
by [].
Qed.
