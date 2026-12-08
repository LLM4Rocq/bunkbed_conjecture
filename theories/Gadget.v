(** * Gadget.v — the fan gadget G_14 (paper Sections 4-5)

    Analysis of the fan gadget [fan_edges a b c off]: attachment
    vertices [a], [b = v_1], [c = v_14], interior vertices
    [off .. off+11 = v_2 .. v_13], 27 edges (14 spokes (a, v_k) and
    13 path edges (v_k, v_{k+1})).

    Main results:
    - the I-state [istate S] of an edge subset S: the partition of
      {a, b, c} induced by connectivity, encoded 0..4 as
      [abc | a|bc | ab|c | ac|b | a|b|c];
    - the five masses (paper Lemmas 5.1-5.3, p = 1/2, over 2^27):
      #istate0 = 59652328, #istate1 = 1, #istate2 = 29826157,
      #istate3 = 29826157, #istate4 = 14913085;
    - the clique-replacement summary for the outer DP.

    Method: chain DP.  The 27 edges are reordered into "chain order"
    [xspk 1, ypath 1, xspk 2, ..., ypath 13, xspk 14] (each ypath
    edge (v_k, v_{k+1}) paired with the next spoke (a, v_{k+1})).
    The Markov state is the partition of {a, b, current path vertex};
    the transitions are justified by [connect_add_pair] (Part.v) and
    the counts by [gcard_split] (binary split of edge index sets,
    inlined here from Count.v's stable interface). *)

From mathcomp Require Import boot fintype finset path.
From Bunkbed Require Import Statement Part Perc.

(* [path] shadows [fintype.split]: re-import so the ordinal split wins. *)
Import fintype.

Local Open Scope nat_scope.

(** ** Inlined Count.v stable interface (binary splits and casts)

    Kept under the local names [gsetL]/[gsetR]/[gsetU] so this file
    is independent of Count.v while that file is being finalized. *)

Definition gsetL (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m1} :=
  [set i | lshift m2 i \in S].

Definition gsetR (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m2} :=
  [set j | rshift m1 j \in S].

Definition gsetU (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2})
  : {set 'I_(m1 + m2)} :=
  [set x | match split x with inl i => i \in A | inr j => j \in B end].

Arguments gsetL {m1 m2} _.
Arguments gsetR {m1 m2} _.
Arguments gsetU {m1 m2} _ _.

Lemma gsplit_lshift (m n : nat) (i : 'I_m) : split (lshift n i) = inl i.
Proof. by rewrite -[lshift n i]/(unsplit (inl _ i)) unsplitK. Qed.

Lemma gsplit_rshift (m n : nat) (j : 'I_n) : split (rshift m j) = inr j.
Proof. by rewrite -[rshift m j]/(unsplit (inr _ j)) unsplitK. Qed.

Lemma gsetUL (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  gsetL (gsetU A B) = A.
Proof. by apply/setP => i; rewrite !inE gsplit_lshift. Qed.

Lemma gsetUR (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  gsetR (gsetU A B) = B.
Proof. by apply/setP => j; rewrite !inE gsplit_rshift. Qed.

Lemma gsetLRK (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) :
  gsetU (gsetL S) (gsetR S) = S.
Proof.
apply/setP => x; rewrite inE.
case: (split_ordP x) => [j -> | k ->]; by rewrite !inE ?gsplit_lshift ?gsplit_rshift.
Qed.

Lemma gcard_split (m1 m2 : nat)
      (P : {set 'I_m1} -> {set 'I_m2} -> bool) :
  #| [set S : {set 'I_(m1 + m2)} | P (gsetL S) (gsetR S)] | =
  #| [set p : {set 'I_m1} * {set 'I_m2} | P p.1 p.2] |.
Proof.
have injf : injective (fun p : {set 'I_m1} * {set 'I_m2} => gsetU p.1 p.2).
  move=> [A1 B1] [A2 B2] eqAB.
  have eL : A1 = A2.
    by rewrite -[A1](gsetUL _ _ A1 B1) -[A2](gsetUL _ _ A2 B2) eqAB.
  have eR : B1 = B2.
    by rewrite -[B1](gsetUR _ _ A1 B1) -[B2](gsetUR _ _ A2 B2) eqAB.
  by rewrite eL eR.
have -> : [set S | P (gsetL S) (gsetR S)] =
  (fun p : {set 'I_m1} * {set 'I_m2} => gsetU p.1 p.2) @:
    [set p | P p.1 p.2].
  apply/setP => S.
  apply/idP/idP => [PS | /imsetP [[A B] HAB ->]]; last first.
    by rewrite inE /= !gsetUL !gsetUR; rewrite inE in HAB.
  apply/imsetP. rewrite inE in PS.
  exists (gsetL S, gsetR S); first by rewrite inE /=.
  by rewrite /= gsetLRK.
by rewrite (card_imset _ injf).
Qed.

(** Transport of edge sets along an equality of the size bound *)

Definition gcast_ord_set (n n' : nat) (e : n = n') (S : {set 'I_n})
  : {set 'I_n'} := (@cast_ord _ _ e) @: S.

Arguments gcast_ord_set {n n'} e _.

Lemma gimset_comp (aT rT sT : finType) (f : aT -> rT) (g : rT -> sT)
      (A : {set aT}) :
  g @: (f @: A) = (g \o f) @: A.
Proof.
apply/setP => y; apply/imsetP/imsetP => [[x /imsetP[z Hz ->] ->] | [x Hx ->]].
  by exists z.
exists (f x); last done.
by apply/imsetP; exists x.
Qed.

Lemma gcast_ord_setE (n n' : nat) (e : n = n') (S : {set 'I_n})
      (t : 'I_n') :
  (t \in gcast_ord_set e S) = (@cast_ord _ _ (esym e) t \in S).
Proof.
apply/imsetP/idP => [[i Hi ixt] | Ht].
  by rewrite ixt (@cast_ordK _ _ e).
by exists (@cast_ord _ _ (esym e) t) => //; rewrite (@cast_ordKV _ _ e).
Qed.

Lemma gcast_ord_setK (n n' : nat) (e : n = n') :
  cancel (gcast_ord_set e) (gcast_ord_set (esym e)).
Proof.
have cK : (@cast_ord _ _ (esym e)) \o (@cast_ord _ _ e) =1 fun i => i
  by move=> i; apply: (@cast_ordK _ _ e).
by move=> S; rewrite /gcast_ord_set gimset_comp (eq_imset _ cK) imset_id.
Qed.

Lemma gcast_ord_setKV (n n' : nat) (e : n = n') :
  cancel (gcast_ord_set (esym e)) (gcast_ord_set e).
Proof.
have cKV : (@cast_ord _ _ e) \o (@cast_ord _ _ (esym e)) =1 fun i => i
  by move=> i; apply: (@cast_ordKV _ _ e).
by move=> S; rewrite /gcast_ord_set gimset_comp (eq_imset _ cKV) imset_id.
Qed.

Lemma gcard_cast (n n' : nat) (e : n = n') (P : {set 'I_n'} -> bool) :
  #| [set S : {set 'I_n} | P (gcast_ord_set e S)] | =
  #| [set S' : {set 'I_n'} | P S'] |.
Proof.
have inj : injective (gcast_ord_set e) := can_inj (@gcast_ord_setK _ _ e).
have hset : [set S' : {set 'I_n'} | P S'] =
            gcast_ord_set e @: [set S | P (gcast_ord_set e S)].
  apply/setP => S'; apply/idP/idP => [PS' | /imsetP [S HS ->]]; last first.
    by rewrite inE; rewrite inE in HS.
  rewrite inE in PS'.
  apply/imsetP; exists (gcast_ord_set (esym e) S'); last first.
    by rewrite gcast_ord_setKV.
  by rewrite inE gcast_ord_setKV.
by rewrite hset (card_imset _ inj).
Qed.

(** ** Small boolean/index utilities *)

(** [has] over the full enumeration is an [exists] (cf. Bunkbed.v) *)
Lemma has_enum (T : finType) (P : pred T) :
  has (fun i => P i) (enum T) = [exists i, P i].
Proof.
apply/hasP/existsP => [[x [_ px]] | [x px]].
  by exists x.
by exists x => //; apply: mem_enum.
Qed.

(** reindexing an [exists] along a type equality (cf. Bunkbed.v) *)
Lemma exists_cast (n1 n2 : nat) (e : n1 = n2) (P : 'I_n1 -> bool) :
  [exists i : 'I_n1, P i] = [exists j : 'I_n2, P (cast_ord (esym e) j)].
Proof.
apply/existsP/existsP => [[i hi] | [j hj]].
  exists (cast_ord e i). by rewrite cast_ordK.
by exists (cast_ord (esym e) j).
Qed.

(** splitting an [exists] over ['I_(m1+m2)] *)
Lemma exists_split (m1 m2 : nat) (Q : 'I_(m1 + m2) -> bool) :
  [exists i : 'I_(m1 + m2), Q i] =
  [exists i : 'I_m1, Q (lshift m2 i)] ||
  [exists j : 'I_m2, Q (rshift m1 j)].
Proof.
apply/existsP/idP => [[i hi] | ].
  case: (split_ordP i) => [i' ei | j' ej].
    apply/orP; left; apply/existsP; exists i'. by rewrite ei in hi.
  apply/orP; right; apply/existsP; exists j'. by rewrite ej in hi.
move/orP => [/existsP [i hi] | /existsP [j hj]].
  by exists (lshift m2 i).
by exists (rshift m1 j).
Qed.

(** every element of ['I_1] is [ord0] *)
Lemma ord1E (y : 'I_1) : y = ord0.
Proof. by apply: ord_inj; case: y => [[|y'] //=]; rewrite ltnS ltn0. Qed.

(** [exists] over ['I_2] splits into the two points *)
Lemma exists_I2 (P : 'I_2 -> bool) :
  [exists i : 'I_2, P i] = P ord0 || P (Ordinal (ltnSn 1)).
Proof.
apply/idP/idP; last first.
  move=> h; apply/existsP.
  case/orP: h => [h | h]; [exists ord0 | exists (Ordinal (ltnSn 1))];
    done.
move/existsP => [i hi].
have e : i = ord0 \/ i = Ordinal (ltnSn 1).
  have hb := ltn_ord i.
  have hv : val i = 0 \/ val i = 1.
    case: (ltnP (val i) 1) => h0.
      left. rewrite ltnS leqn0 in h0. by rewrite (eqP h0).
    right. apply/eqP. by rewrite eqn_leq h0 andbT -ltnS.
  case: hv => [h0 | h1].
    left. apply: ord_inj. by rewrite h0.
  right. apply: ord_inj. by rewrite h1.
case: e => [ei | ei]; rewrite ei in hi;
  [apply/orP; left | apply/orP; right]; exact: hi.
Qed.

(** ** Adjacency indexed by an arbitrary finite index set

    [adjs n m0 E S]: like [adj_sel n E S] but with S over ['I_m0];
    avoids size-cast bookkeeping when cutting edge lists. *)

Definition adjs (n m0 : nat) (E : ngraph) (S : {set 'I_m0}) : rel 'I_n :=
  [rel x y | has (fun i : 'I_m0 =>
                (i \in S) && edge_has n (nth (0,0) E i) x y) (enum 'I_m0)].

Lemma adj_sel_adjs (n : nat) (E : ngraph) (S : {set 'I_(size E)}) :
  adj_sel n E S =2 adjs n (size E) E S.
Proof. by []. Qed.

Lemma adjs_sym (n m0 : nat) (E : ngraph) (S : {set 'I_m0}) :
  symmetric (adjs n m0 E S).
Proof.
move=> x y. rewrite /adjs /=.
by apply: eq_has => i; rewrite /edge_has orbC.
Qed.

Lemma val_cast_ord (n n' : nat) (e : n = n') (i : 'I_n) :
  val (cast_ord e i) = i.
Proof. by []. Qed.

Lemma adjs_cast (n m1 m2 : nat) (E : ngraph) (e : m1 = m2)
      (A : {set 'I_m1}) :
  adjs n m1 E A =2 adjs n m2 E (gcast_ord_set e A).
Proof.
move=> x y. rewrite /adjs /=.
rewrite (has_enum _ (fun i : 'I_m1 =>
  (i \in A) && edge_has n (nth (0,0) E i) x y)).
rewrite (has_enum _ (fun i : 'I_m2 =>
  (i \in gcast_ord_set e A) && edge_has n (nth (0,0) E i) x y)).
apply: esym.
rewrite (exists_cast _ _ e
  (fun i => (i \in A) && edge_has n (nth (0,0) E i) x y)).
apply: eq_existsb => j.
rewrite gcast_ord_setE.
by rewrite (_ : val (cast_ord (esym e) j) = j).
Qed.

Lemma adjs_cat (n m1 m2 : nat) (E1 E2 : ngraph) (hE1 : m1 = size E1)
      (A : {set 'I_m1}) (B : {set 'I_m2}) :
  adjs n (m1 + m2) (E1 ++ E2) (gsetU A B) =2
  [rel x y | adjs n m1 E1 A x y || adjs n m2 E2 B x y].
Proof.
move=> x y. rewrite /adjs /= !has_enum exists_split.
congr (_ || _).
  apply: eq_existsb => i.
  have vl : (lshift m2 i : nat) = i by [].
  rewrite inE gsplit_lshift vl nth_cat -hE1 ltn_ord /=.
  by [].
apply: eq_existsb => j.
have vr : (rshift m1 j : nat) = m1 + j by [].
rewrite inE gsplit_rshift vr nth_cat -hE1 ltnNge leq_addr /= addKn.
by [].
Qed.

Lemma adjs_pair (n : nat) (e1 e2 : nedge) (B : {set 'I_2}) :
  adjs n 2 [:: e1; e2] B =2
  [rel x y | ((ord0 \in B) && edge_has n e1 x y) ||
             ((Ordinal (ltnSn 1) \in B) && edge_has n e2 x y)].
Proof.
move=> x y. rewrite /adjs /=.
rewrite (has_enum _ (fun i : 'I_2 =>
  (i \in B) && edge_has n (nth (0,0) [:: e1; e2] i) x y)).
rewrite exists_I2. by [].
Qed.

(** ** Boolean pair-edges and one-pair closure *)

Definition rpempty (n : nat) : rel 'I_n := [rel _ _ | false].

Definition rpif (n : nat) (X Y : 'I_n) (b : bool) : rel 'I_n :=
  if b then rpair X Y else rpempty n.

Lemma rpempty_sym (n : nat) : symmetric (@rpempty n).
Proof. by move=> x y. Qed.

Lemma rpif_sym (n : nat) (X Y : 'I_n) (b : bool) :
  symmetric (@rpif n X Y b).
Proof. by case: b => //=; exact: rpair_sym. Qed.

Lemma connect_runion_empty (n : nat) (r : rel 'I_n) (x y : 'I_n) :
  connect (runion r (@rpempty n)) x y = connect r x y.
Proof.
have e : runion r (@rpempty n) =2 r.
  by move=> a b; rewrite /runion /= orbF.
exact: (eq_connect e x y).
Qed.

(** adding a boolean pair-edge to a relation *)
Lemma rpif_true (n : nat) (X Y : 'I_n) :
  @rpif n X Y true = rpair X Y.
Proof. by []. Qed.

Lemma rpif_false (n : nat) (X Y : 'I_n) :
  @rpif n X Y false = @rpempty n.
Proof. by []. Qed.

Lemma connect_rpif_pair (n : nat) (r : rel 'I_n) (hsym : symmetric r)
      (X Y x y : 'I_n) (b : bool) :
  connect (runion r (@rpif n X Y b)) x y =
  connect r x y ||
  (b && ((connect r x X && connect r Y y) ||
         (connect r x Y && connect r X y))).
Proof.
case: b; last by rewrite rpif_false connect_runion_empty orbF.
by rewrite rpif_true connect_add_pair //= orbA.
Qed.

(** ordinal equality vs nat equality *)
Lemma ord_eqE (n : nat) (u : nat) (hu : u < n) (x : 'I_n) :
  (x == Ordinal hu) = (val x == u).
Proof.
apply/eqP/eqP => [-> // | h].
by apply: val_inj; rewrite h.
Qed.

(** an edge (u, v) is the rpair of its ordinal endpoints *)
Lemma edge_has_rpair (n : nat) (u v : nat) (hu : u < n) (hv : v < n) :
  edge_has n (u, v) =2 rpair (Ordinal hu) (Ordinal hv).
Proof.
move=> x y; case: x y => [x0 hx0] [y0 hy0].
rewrite /edge_has /rpair /= !ord_eqE /=.
rewrite !(eq_sym u) !(eq_sym v).
by rewrite (andbC (y0 == u) (x0 == v)).
Qed.

(** ** The partition code of a triple and the chain transition *)

(** partition of three elements (z, u, w) encoded 0..4 as
    0 = together, 1 = z | u~w, 2 = z~u | w, 3 = z~w | u, 4 = all apart *)
Definition pcode (b1 b2 b3 : bool) : nat :=
  if b1 then (if b2 then 0 else 2)
  else (if b2 then 3 else (if b3 then 1 else 4)).

(** chain transition: from the partition of (z, u, v) add the path
    edge (v, w) [p] and the spoke (z, w) [s]; read the new partition
    of (z, u, w) *)
Definition gstep (t : nat) (p s : bool) : nat :=
  match t with
  | 0 => if p then 0 else if s then 0 else 2
  | 1 => if p then (if s then 0 else 1) else (if s then 3 else 4)
  | 2 => if p then (if s then 0 else 2) else (if s then 0 else 2)
  | 3 => if p then 3 else (if s then 3 else 4)
  | 4 => if p then (if s then 3 else 4) else (if s then 3 else 4)
  | _ => t
  end.

(** the algebraic heart of the chain DP: adding the path edge (v, w)
    and the spoke (z, w) to a relation in which [w] is fresh updates
    the partition code by [gstep] *)
Lemma pcode_step (n : nat) (r : rel 'I_n) (hsym : symmetric r)
      (z u v w : 'I_n) (p s : bool)
      (hw : forall x : 'I_n, connect r w x = (w == x))
      (hzw : w != z) (huw : w != u) (hvw : w != v) :
  pcode (connect (runion (runion r (@rpif n v w p)) (@rpif n z w s)) z u)
        (connect (runion (runion r (@rpif n v w p)) (@rpif n z w s)) z w)
        (connect (runion (runion r (@rpif n v w p)) (@rpif n z w s)) u w)
  = gstep (pcode (connect r z u) (connect r z v) (connect r u v)) p s.
Proof.
have hsym1 : symmetric (runion r (@rpif n v w p)).
  exact: runion_sym hsym (rpif_sym _ _ _ _).
pose c1 := connect (runion r (@rpif n v w p)).
have h1 : forall x y : 'I_n,
    connect (runion (runion r (@rpif n v w p)) (@rpif n z w s)) x y =
    c1 x y || (s && ((c1 x z && c1 w y) || (c1 x w && c1 z y))).
  by move=> x y; rewrite /c1; apply: connect_rpif_pair.
have h2 : forall x y : 'I_n,
    c1 x y = connect r x y ||
    (p && ((connect r x v && connect r w y) ||
           (connect r x w && connect r v y))).
  by move=> x y; rewrite /c1; apply: connect_rpif_pair.
have hsw : forall x : 'I_n, connect r x w = (w == x).
  by move=> x; rewrite (connect_symmetric _ _ hsym x w).
have hT1 : connect r z v -> connect r u v -> connect r z u.
  move=> hz huv.
  have hvu : connect r v u.
    by move: huv; rewrite (@connect_symmetric _ _ hsym u v).
  exact: connect_trans hz hvu.
have hT2 : connect r z u -> connect r u v -> connect r z v.
  by move=> hz huv; exact: connect_trans hz huv.
have hT3 : connect r z u -> connect r z v -> connect r u v.
  move=> hz hzv.
  have huz : connect r u z.
    by move: hz; rewrite (@connect_symmetric _ _ hsym u z).
  exact: connect_trans huz hzv.
rewrite !h1 !h2 !hw !hsw !connect0.
rewrite !(connect_symmetric _ _ hsym u z).
rewrite !(connect_symmetric _ _ hsym v z).
rewrite !(connect_symmetric _ _ hsym v u).
rewrite eqxx (negbTE hzw) (negbTE huw) (negbTE hvw).
case: p {hsym1 c1 h1 h2}; case: s;
  case htzu : (connect r z u); case htzv : (connect r z v);
  case htuv : (connect r u v).
all: try done.
all: try (have hh := hT1 htzv htuv; rewrite htzu in hh; done).
all: try (have hh := hT2 htzu htuv; rewrite htzv in hh; done).
all: try (have hh := hT3 htzu htzv; rewrite htuv in hh; done).
Qed.

(** ** The fan gadget G_14 and the chain order of its edges *)

Section FanGadget.

(** [n]: vertex universe; the attachments [ga], [gb], [gc] and the
    interior offset [goff] are placed inside ['I_n]. *)
Variables (n ga gb gc goff : nat).

Notation fanE := (fan_edges ga gb gc goff).

Hypothesis hbga : ga < n.
Hypothesis hbgb : gb < n.
Hypothesis hbgc : gc < n.
Hypothesis hboff : goff + 12 <= n.
Hypothesis hU : uniq fanE.
Hypothesis hgai : ga \notin [seq goff + t | t <- iota 0 12].
Hypothesis hbgi : gb \notin [seq goff + t | t <- iota 0 12].
Hypothesis hgcint : gc \notin [seq goff + t | t <- iota 0 12].
Hypothesis hgac : ga != gc.

(** the gadget vertex naturals: v_1 = b, v_14 = c, v_j = off+(j-2) *)
Definition vnat (j : nat) : nat :=
  match j with
  | 1 => gb
  | 14 => gc
  | _ => goff + (j - 2)
  end.

(** the middle 22 edges: Y_2, X_3, ..., Y_12, X_13 *)
Definition midE : ngraph :=
  flatten [seq [:: (goff + t, (goff + t).+1); (ga, goff + t.+1)]
           | t <- iota 0 11].

(** the 27 edges in chain order: X_1, Y_1, X_2, ..., Y_13, X_14 *)
Definition chainE : ngraph :=
  [:: (ga, gb); (gb, goff); (ga, goff)] ++ midE
  ++ [:: (goff + 11, gc); (ga, gc)].

(** the sub-chain on {a, v_1 .. v_k}: X_1, Y_1, X_2, .., Y_{k-1}, X_k *)
Definition preE (k : nat) : ngraph := take ((k.*2).-1) chainE.

(** the edge pair (Y_k, X_{k+1}) processed at step k *)
Definition pedge (k : nat) : ngraph := take 2 (drop ((k.*2).-1) chainE).

(** attachment ordinals *)
Definition AO : 'I_n := Ordinal hbga.
Definition BO : 'I_n := Ordinal hbgb.
Definition CO : 'I_n := Ordinal hbgc.

(** small bound: interior naturals are < n when t <= 11 *)
Lemma goff_t_lt (t : nat) (ht : t <= 11) : goff + t < n.
Proof.
have hlt : goff + 11 < goff + 12 by rewrite ltn_add2l.
have h11 : goff + 11 < n by exact: ltn_leq_trans hlt hboff.
have hle : goff + t <= goff + 11 by rewrite leq_add2l.
exact: leq_ltn_trans hle h11.
Qed.

(** interior-bound for [vnat j], j in [1, 14] *)
Lemma vnat_lt (j : nat) (hj : (1 <= j <= 14)) : vnat j < n.
Proof.
case: j hj => [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j']]]]]]]]]]]]]]] hj //=.
all: apply: goff_t_lt; by [].
Qed.

(** the v_j as ordinals *)
Definition VO (j : nat) (hj : 1 <= j <= 14) : 'I_n := Ordinal (vnat_lt j hj).

(** proofs are irrelevant for the ordinal values and types *)
Lemma VO_irrel (j : nat) (hj hj' : 1 <= j <= 14) : VO j hj = VO j hj'.
Proof. by apply: ord_inj. Qed.

(** distinctness of the attachment/interior naturals *)
Lemma hgab : ga != gb.
Proof.
apply/negP => /eqP hgab.
have h2 : nth (0,0) fanE 2 = (ga, goff + 0) by vm_compute.
have h14 : nth (0,0) fanE 14 = (gb, goff) by vm_compute.
have heq : nth (0,0) fanE 2 == nth (0,0) fanE 14.
  by rewrite h2 h14 addn0 hgab eqxx.
have hnu := nth_uniq (0,0) (isT : 2 < size fanE) (isT : 14 < size fanE) hU.
rewrite heq in hnu.
by [].
Qed.

Lemma hgbc : gb != gc.
Proof.
apply/negP => /eqP hgbc.
have h0 : nth (0,0) fanE 0 = (ga, gb) by vm_compute.
have h1 : nth (0,0) fanE 1 = (ga, gc) by vm_compute.
have heq : nth (0,0) fanE 0 == nth (0,0) fanE 1.
  by rewrite h0 h1 hgbc eqxx.
have hnu := nth_uniq (0,0) (isT : 0 < size fanE) (isT : 1 < size fanE) hU.
rewrite heq in hnu.
by [].
Qed.

(** [goff + t] is never an attachment (t < 12) *)
Lemma off_ne_ga (t : nat) (ht : t < 12) : goff + t != ga.
Proof.
apply/negP => /eqP h.
move/negP: hgai; apply.
apply/mapP; exists t; last by rewrite h.
by rewrite mem_iota add0n.
Qed.

Lemma off_ne_gb (t : nat) (ht : t < 12) : goff + t != gb.
Proof.
apply/negP => /eqP h.
move/negP: hbgi; apply.
apply/mapP; exists t; last by rewrite h.
by rewrite mem_iota add0n.
Qed.

Lemma off_ne_gc (t : nat) (ht : t < 12) : goff + t != gc.
Proof.
apply/negP => /eqP h.
move/negP: hgcint; apply.
apply/mapP; exists t; last by rewrite h.
by rewrite mem_iota add0n.
Qed.

(** region of a gadget index *)
Lemma vnat_region (i : nat) (hi : (1 <= i <= 14)) :
  [\/ i = 1, i = 14 | (2 <= i <= 13)].
Proof.
move: hi; case: i => [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i']]]]]]]]]]]]]]] hi;
  try by [].
all: first [by [] | by apply: Or31 | by apply: Or32 | by apply: Or33].
Qed.

(** arithmetic: mid-region offset is < 12 *)
Lemma mid_lt12 (j : nat) (hj : (2 <= j <= 13)) : j - 2 < 12.
Proof.
move: hj => /andP [_ h13].
rewrite ltnS.
exact: leq_sub2r h13.
Qed.

(** [vnat j] simplifies in the mid region *)
Lemma vnat_of_mid (j : nat) (hj : (2 <= j <= 13)) : vnat j = goff + (j - 2).
Proof.
by case: j hj => [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j']]]]]]]]]]]]]]] hj //.
Qed.

(** [goff] cancel: (goff + x) == (goff + y) reduces to x == y *)
Lemma off_eq : forall x y : nat, (goff + x == goff + y) = (x == y).
Proof. by move=> x y; rewrite eqn_add2l. Qed.

(** v_j are pairwise distinct *)
Lemma vnat_ne (i j : nat) (hi : (1 <= i <= 14)) (hj : (1 <= j <= 14)) :
  i != j -> vnat i != vnat j.
Proof.
move=> hij.
have [ei | ei | hir] := vnat_region i hi;
  have [ej | ej | hjr] := vnat_region j hj;
  try by rewrite ei ej !eqxx in hij.
- rewrite ei ej /=; exact: hgbc.
- rewrite ei (vnat_of_mid _ hjr) eq_sym; exact: off_ne_gb _ (mid_lt12 _ hjr).
- rewrite ei ej /= eq_sym; exact: hgbc.
- rewrite ei (vnat_of_mid _ hjr) eq_sym; exact: off_ne_gc _ (mid_lt12 _ hjr).
- rewrite ej (vnat_of_mid _ hir); exact: off_ne_gb _ (mid_lt12 _ hir).
- rewrite ej (vnat_of_mid _ hir); exact: off_ne_gc _ (mid_lt12 _ hir).
rewrite (vnat_of_mid _ hir) (vnat_of_mid _ hjr) !off_eq.
move: hir hjr => /andP [hi2 _] /andP [hj2 _].
apply/negP => /eqP hxy.
have heqj : i = j by rewrite -(subnKC hi2) hxy subnKC.
by rewrite heqj eqxx in hij.
Qed.

(** ** Chain list arithmetic *)

Lemma size_chainE : size chainE = 27.
Proof. by vm_compute. Qed.

Lemma size_preE (k : nat) (hk : (1 <= k <= 14)) : size (preE k) = (k.*2).-1.
Proof.
move: hk => /andP [_ h14].
have hd : k.*2 <= 28.
  have -> : 28 = 14.*2 by [].
  by rewrite leq_double; exact: h14.
have hle : (k.*2).-1 <= 27 by case: (k.*2) hd => [|[|m]].
rewrite /preE size_take size_chainE.
case hb : ((k.*2).-1 < 27); first by [].
have hx : 27 <= (k.*2).-1 by rewrite leqNgt hb.
by apply/eqP; rewrite eqn_leq hle andbT.
Qed.

(** take at (m + p) splits *)
Lemma takeD (T : Type) (m p : nat) (s : seq T) :
  take (m + p) s = take m s ++ take p (drop m s).
Proof.
move: m p.
elim: s => [|x s IH] m p.
  by case: m; case: p.
case: m => [|m'].
  by [].
case: p => [|p'].
  by rewrite addn0 take0 cats0.
rewrite addSn !take_cons.
by rewrite (IH m' p'.+1).
Qed.

(** the doubled bound and its shift *)
Lemma esz_step (k : nat) (hk : 1 <= k) : (k.*2).-1 + 2 = ((k.+1).*2).-1.
Proof.
have h0 : 0 < k.*2 by case: k hk => [|k'].
have h1 : ((k.+1).*2).-1 = (k.*2).+1 by rewrite doubleS.
have h2 : (k.*2).-1 + 2 = (k.*2).+1 by rewrite addn2 prednK.
by rewrite h2 h1.
Qed.

Lemma preS (k : nat) (hk : 1 <= k) : preE k.+1 = preE k ++ pedge k.
Proof.
rewrite /preE /pedge -esz_step // takeD.
done.
Qed.

(** dropping a pair-flatten *)
Lemma drop_flatten_pairs (T : Type) (f g : nat -> T) (s : seq nat) (p : nat) :
  drop (2 * p) (flatten [seq [:: f i; g i] | i <- s]) =
  flatten [seq [:: f i; g i] | i <- drop p s].
Proof.
move: p; elim: s => [|a s IH] p; first by [].
case: p => [|p']; first by [].
have -> : 2 * p'.+1 = (2 * p').+2 by rewrite mulnS add2n.
rewrite /=.
exact: IH.
Qed.

Lemma nth_flatten_pair0 (T : Type) (x0 : T) (f g : nat -> T) (s : seq nat)
      (p : nat) (hp : p < size s) :
  nth x0 (flatten [seq [:: f i; g i] | i <- s]) (2 * p) = f (nth 0 s p).
Proof.
rewrite -(addn0 (2 * p)) -nth_drop drop_flatten_pairs.
case hds : (drop p s) => [|b bs] /=.
- have hp' : 0 < size s - p by rewrite subn_gt0.
  by rewrite -size_drop hds in hp'.
by rewrite -(addn0 p) -nth_drop hds.
Qed.

Lemma nth_flatten_pair1 (T : Type) (x0 : T) (f g : nat -> T) (s : seq nat)
      (p : nat) (hp : p < size s) :
  nth x0 (flatten [seq [:: f i; g i] | i <- s]) (2 * p).+1 = g (nth 0 s p).
Proof.
rewrite -(addn1 (2 * p)) -nth_drop drop_flatten_pairs.
case hds : (drop p s) => [|b bs] /=.
- have hp' : 0 < size s - p by rewrite subn_gt0.
  by rewrite -size_drop hds in hp'.
by rewrite -(addn0 p) -nth_drop hds.
Qed.

(** ** Dropping into the chain edge list *)

Lemma size_midE : size midE = 22.
Proof. by vm_compute. Qed.

(** skipping the prefix edges [size 3] when k >= 2 *)
Lemma drop_chain2 (k : nat) (hk : 2 <= k) :
  drop (k.*2).-1 chainE =
  drop ((k.*2).-1 - 3) (midE ++ [:: (goff + 11, gc); (ga, gc)]).
Proof.
rewrite /chainE drop_cat ltnNge.
have h4 : 4 <= k.*2.
  have -> : 4 = (2).*2 by []. by rewrite leq_double.
have h3 : 3 <= (k.*2).-1.
  have hle : 4 - 1 <= k.*2 - 1 := leq_sub2r 1 h4.
  by rewrite !subn1 in hle.
have hA : size [:: (ga, gb); (gb, goff); (ga, goff)] <= (k.*2).-1.
  exact: h3.
by rewrite hA /=.
Qed.

(** dropping into the middle block exposes one (Y, X) pair at r <= 10 *)
Lemma drop_midE_pair (r : nat) (hr : r <= 10) :
  drop (2 * r) midE =
  (goff + r, (goff + r).+1) :: (ga, goff + r.+1) ::
  flatten [seq [:: (goff + t, (goff + t).+1); (ga, goff + t.+1)]
           | t <- drop r.+1 (iota 0 11)].
Proof.
rewrite /midE drop_flatten_pairs !drop_iota.
have hpos : 0 < 11 - r by rewrite subn_gt0.
have hm : 11 - r = (11 - r).-1.+1 by rewrite prednK.
by rewrite hm !subnS /=.
Qed.

(** small successor/subtraction arithmetic at k >= 1 *)
Lemma addsub22 (k : nat) (hk : k != 0) : k.+2 - 2 = (k.+1 - 2).+1.
Proof. by case: k hk => [|[|k0]] //. Qed.

(** the edge pair processed at step k is (Y_k, X_{k+1}) *)
Lemma pedgeE (k : nat) (hk : (1 <= k <= 13)) :
  pedge k = [:: (vnat k, vnat k.+1); (ga, vnat k.+1)].
Proof.
rewrite /pedge.
case: k hk => [|k'] hk; first by [].
case hk0 : (k' == 0).
  move/eqP: hk0 => ->.
  by rewrite /= subnn addn0.
move/negbT: hk0 => hk1.
have hk' : 0 < k' by rewrite lt0n.
have hk2 : 2 <= k'.+1 by [].
rewrite drop_chain2 //.
have hd : ((k'.+1).*2).-1 - 3 = 2 * ((k'.+1) - 2).
  by rewrite mulnBr mul2n -subn1 -subnDA.
rewrite hd drop_cat.
case hk13 : (k'.+1 == 13).
  move/eqP: hk13 => ->.
  have hcf : (2 * (13 - 2) < size midE) = false by rewrite size_midE.
  by rewrite hcf size_midE.
move/negbT: hk13 => hk13.
have [_ h13] := andP hk.
have hlt : k'.+1 < 13 by rewrite ltn_neqAle hk13 h13.
have hk12 : k'.+1 <= 12. exact: hlt.
have hr10 : k'.+1 - 2 <= 10 := leq_sub2r 2 hk12.
have hkR1 : (2 <= k'.+1 <= 13) by rewrite hk2 /=.
have hle : 2 <= k'.+2 := leqW hk2.
have hkR2 : (2 <= k'.+2 <= 13) by rewrite hle /=; exact: hlt.
have he : k'.+2 - 2 = (k'.+1 - 2).+1 := addsub22 k' hk1.
have h20 : 2 * (k'.+1 - 2) <= 2 * 10.
  by rewrite leq_mul2l /=.
have hcl : 2 * (k'.+1 - 2) < size midE.
  rewrite size_midE.
  exact: leq_ltn_trans h20 (isT : is_true (2 * 10 < 22)).
rewrite hcl drop_midE_pair //.
rewrite (vnat_of_mid (k'.+1) hkR1) (vnat_of_mid (k'.+2) hkR2) he.
rewrite !addnS !cat_cons !take_cons /= take0.
by [].
Qed.

(** ** Freshness of the new path vertex *)

(** k.+1 - 2 collapses to k - 1 *)
Lemma ssk1 (k : nat) : k.+1 - 2 = k - 1.
Proof. by case: k => [|[|k0]]. Qed.

(** comparing against the bare offset *)
Lemma off_eq0 (x : nat) : (goff + x == goff) = (x == 0).
Proof. by rewrite -{2}(addn0 goff) off_eq. Qed.

(** v_2 is the zeroth interior vertex *)
Lemma vnat2 : vnat 2 = goff + 0.
Proof. by []. Qed.

(** (k.*2).-1 >= 3 when k >= 2 *)
Lemma esz3 (k : nat) (hk : 2 <= k) : 3 <= (k.*2).-1.
Proof.
have h4 : 4 <= k.*2.
  have -> : 4 = (2).*2 by []. by rewrite leq_double.
have hle : 4 - 1 <= k.*2 - 1 := leq_sub2r 1 h4.
by rewrite !subn1 in hle.
Qed.

(** (k.*2).-1 - 3 in doubled form *)
Lemma dsub3 (k : nat) : (k.*2).-1 - 3 = 2 * (k - 2).
Proof. by rewrite mulnBr mul2n -subn1 -subnDA. Qed.

(** taking the first pairs of a pair-flatten *)
Lemma take_flatten_pairs (T : Type) (f g : nat -> T) (s : seq nat) (p : nat) :
  take (2 * p) (flatten [seq [:: f i; g i] | i <- s]) =
  flatten [seq [:: f i; g i] | i <- take p s].
Proof.
have htk1 (T0 : Type) (n0 : nat) (x0 : T0) (s0 : seq T0) :
  take n0.+1 (x0 :: s0) = x0 :: take n0 s0.
  by rewrite take_cons.
have htk2 (T0 : Type) (n0 : nat) (x0 y0 : T0) (s0 : seq T0) :
  take n0.+2 (x0 :: y0 :: s0) = [:: x0; y0] ++ take n0 s0.
  by rewrite !take_cons /=.
move: p; elim: s => [|a s IH] p; first by [].
case: p => [|p']; first by [].
have -> : 2 * p'.+1 = (2 * p').+2 by rewrite mulnS add2n.
have -> : flatten [seq [:: f i; g i] | i <- a :: s] =
          [:: f a; g a] ++ flatten [seq [:: f i; g i] | i <- s] by [].
rewrite !cat_cons htk2 cat0s IH htk1.
by [].
Qed.

(** the base sub-chain is the single edge X_1 *)
Lemma preE1 : preE 1 = [:: (ga, gb)].
Proof. by []. Qed.

(** the sub-chain at [2 <= k <= 12] is A3 plus k-2 pair pieces *)
Lemma preE_flatten (k : nat) (hk : (2 <= k <= 12)) :
  preE k = [:: (ga, gb); (gb, goff); (ga, goff)]
            ++ flatten [seq [:: (goff + t, (goff + t).+1); (ga, goff + t.+1)]
                        | t <- iota 0 (k - 2)].
Proof.
have [h2 h12] := andP hk.
have hleA : 3 <= (k.*2).-1 := esz3 k h2.
have sz3 : size [:: (ga, gb); (gb, goff); (ga, goff)] = 3 by [].
rewrite /preE /chainE take_cat ltnNge sz3 hleA dsub3 take_cat.
have hkr : k - 2 <= 10 := leq_sub2r 2 h12.
have hm2 : 2 * (k - 2) <= 2 * 10 by rewrite leq_mul2l /=.
have hlt22 : 2 * (k - 2) < size midE.
  by rewrite size_midE; exact: leq_ltn_trans hm2 (isT : is_true (2 * 10 < 22)).
rewrite hlt22 /midE take_flatten_pairs take_iota.
have -> : minn (k - 2) 11 = k - 2.
  by apply/minn_idPl; exact: leq_trans hkr (isT : is_true (10 <= 11)).
by [].
Qed.

(** endpoints of the sub-chain at k avoid v_{k+1} *)
Lemma preE_ep_fresh (k : nat) (hk : (1 <= k <= 12)) :
  vnat (k.+1) \notin flatten [seq [:: e.1; e.2] | e <- preE k].
Proof.
have [h1 h12] := andP hk.
case hk11 : (k == 1).
  move/eqP: hk11 => ->.
  have h012 : (0 < 12) := isT.
  apply/negP => /flattenP [s hs hxs].
  have /mapP [e he es] := hs.
  move: es hxs => -> hxs.
  move: he hxs; rewrite preE1 !inE => /eqP -> hxs.
  move: hxs; rewrite /= subnn
    (negbTE (off_ne_ga 0 h012)) (negbTE (off_ne_gb 0 h012)) => hxs.
  by [].
move/negbT: hk11 => hk1.
have hk2 : 2 <= k by case: k hk h1 h12 hk1 => [|[|k0]].
have hkf : (2 <= k <= 12) by rewrite hk2 h12.
have hkm : (2 <= k.+1 <= 13) by rewrite (leqW hk2) /=; exact: h12.
have hkm1 : k - 1 < 12.
  exact: leq_ltn_trans (leq_sub2r 1 h12) (isT : is_true (11 < 12)).
have hk1n : k - 1 != 0 by rewrite subn_eq0 -ltnNge hk2.
have hxmid2 : vnat (k.+1) = goff + (k - 1) by rewrite (vnat_of_mid _ hkm) ssk1.
have hga : (vnat (k.+1) == ga) = false.
  by rewrite hxmid2 (negbTE (off_ne_ga (k - 1) hkm1)).
have hgb : (vnat (k.+1) == gb) = false.
  by rewrite hxmid2 (negbTE (off_ne_gb (k - 1) hkm1)).
have hgo : (vnat (k.+1) == goff) = false.
  by rewrite hxmid2 off_eq0 (negbTE hk1n).
rewrite (preE_flatten k hkf) map_cat flatten_cat mem_cat negb_or.
apply/andP; split.
  apply/negP => /flattenP [s hs hxs].
  have /mapP [e he es] := hs.
  move: es hxs => -> hxs.
  move: he hxs; rewrite !inE ?orbF
    => /orP [/eqP -> | /orP [/eqP -> | /eqP ->]] hxs.
  - move: hxs; rewrite /= hga hgb => hxs. by [].
  - move: hxs; rewrite /= hgb hgo => hxs. by [].
  move: hxs; rewrite /= hga hgo => hxs. by [].
apply/negP => /flattenP [s hs hxs].
have /mapP [e he es] := hs.
have /flattenP [l hl hel] := he.
have /mapP [t ht le] := hl.
move: ht; rewrite mem_iota => /andP [_ ht].
have hot : k - 2 < k - 1.
  have -> : k - 2 = (k - 1) - 1 by rewrite -subnDA.
  by rewrite ltn_subrL !lt0n hk1n andbT.
have htA : t < k - 1 := ltn_trans ht hot.
have htB : t.+1 < k - 1 := leq_ltn_trans ht hot.
move: hel hxs; rewrite es le !inE ?orbF => /orP [/eqP -> | /eqP ->] hxs.
- move: hxs; rewrite hxmid2 /= -addnS !off_eq (gtn_eqF htA) (gtn_eqF htB)
    => hxs.
  by [].
move: hxs; rewrite hxmid2 /= (negbTE (off_ne_ga (k - 1) hkm1))
  off_eq (gtn_eqF htB) => hxs.
by [].
Qed.

(** the fresh-vertex lemma: v_{k+1} is isolated in the sub-chain rel *)
Lemma freshE (k : nat) (hk : (1 <= k <= 12)) (hk14 : (1 <= k.+1 <= 14))
      (S0 : {set 'I_((k.*2).-1)}) (x : 'I_n) :
  connect (adjs n (k.*2).-1 (preE k) S0) (VO (k.+1) hk14) x =
  ((VO (k.+1) hk14) == x).
Proof.
have hno := preE_ep_fresh k hk.
have [h1 h12] := andP hk.
have hkA : (1 <= k <= 14) by rewrite h1 (leq_trans h12 (isT : is_true (12 <= 14))).
suff h0 : forall z : 'I_n,
    adjs n (k.*2).-1 (preE k) S0 (VO (k.+1) hk14) z = false.
  case hwx : ((VO (k.+1) hk14) == x).
    move/eqP: hwx => ->.
    by rewrite connect0.
  apply/negbTE; apply/negP => /connectP [p hp hl].
  case: p hp hl => [|y p'] hp hl /=.
    by rewrite hl eqxx in hwx.
  move: hp => /andP [hWy _].
  by rewrite h0 in hWy.
move=> z. rewrite /adjs /= has_enum.
apply/negbTE; apply/negP => /existsP [i /andP [_ heh]].
have hei : nth (0,0) (preE k) i \in preE k.
  by rewrite mem_nth // size_preE // ltn_ord.
move: (nth (0,0) (preE k) i) heh hei => [e1 e2] heh hei.
have hmem : vnat (k.+1) \in flatten [seq [:: e0.1; e0.2] | e0 <- preE k].
  apply/flattenP; exists [:: e1; e2]; first by apply/mapP; exists (e1, e2).
  rewrite !inE ?orbF.
  move: heh; rewrite /edge_has /=.
  move=> /orP [/andP [hh _] | /andP [_ hh]].
  - by apply/orP; left; move/eqP: hh => hh; rewrite hh.
  by apply/orP; right; move/eqP: hh => hh; rewrite hh.
by rewrite hmem in hno.
Qed.

(** ** The chain markov state and the one-step transition *)

(** ordinal-level equalities of the special vertices *)
Lemma voeqa (j : nat) (hj : (1 <= j <= 14)) :
  (VO j hj == AO) = (vnat j == ga).
Proof. by rewrite (ord_eqE n ga hbga (VO j hj)) /=. Qed.

Lemma voeqb (j : nat) (hj : (1 <= j <= 14)) :
  (VO j hj == BO) = (vnat j == gb).
Proof. by rewrite (ord_eqE n gb hbgb (VO j hj)) /=. Qed.

Lemma voeqv (i j : nat) (hi : (1 <= i <= 14)) (hj : (1 <= j <= 14)) :
  (VO i hi == VO j hj) = (vnat i == vnat j).
Proof. by rewrite (ord_eqE n (vnat j) (vnat_lt j hj) (VO i hi)) /=. Qed.

(** the Markov state after the first 2k-1 chain edges:
    the partition of {a, b, v_k} *)
Definition ptype (k : nat) (hk : (1 <= k <= 14)) (S : {set 'I_((k.*2).-1)})
  : nat :=
  pcode (connect (adjs n (k.*2).-1 (preE k) S) AO BO)
        (connect (adjs n (k.*2).-1 (preE k) S) AO (VO k hk))
        (connect (adjs n (k.*2).-1 (preE k) S) BO (VO k hk)).

(** partition codes are in [0, 4] *)
Lemma pcode5 (b1 b2 b3 : bool) : pcode b1 b2 b3 < 5.
Proof. by case: b1; case: b2; case: b3. Qed.

Lemma runionA (r1 r2 r3 : rel 'I_n) :
  runion r1 (runion r2 r3) =2 runion (runion r1 r2) r3.
Proof. by move=> x y; rewrite /runion /= orbA. Qed.

(** a masked pair edge is an rpif *)
Lemma rpif_and (X Y x y : 'I_n) (b : bool) :
  (b && rpair X Y x y) = rpif n X Y b x y.
Proof. by case: b. Qed.

(** the one-step transition: peel Y_k and X_{k+1} onto the sub-chain *)
Lemma qstep (k : nat) (h1 : 1 <= k) (hk : (1 <= k <= 12))
      (hkA : (1 <= k <= 14)) (hk14 : (1 <= k.+1 <= 14))
      (A : {set 'I_((k.*2).-1)}) (q : {set 'I_2}) :
  ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1) (gsetU A q)) =
  gstep (ptype k hkA A) (ord0 \in q) (Ordinal (ltnSn 1) \in q).
Proof.
rewrite /ptype.
have hk13 : (1 <= k <= 13) by rewrite h1 (leqW (andP hk).2).
have hk12 : k <= 12 := (andP hk).2.
have hkm1a : 2 <= k.+1. exact: h1.
have hkm : (2 <= k.+1 <= 13) by rewrite hkm1a /=; exact: hk12.
have hkm1 : k.+1 - 2 < 12.
  exact: leq_ltn_trans (leq_sub2r 1 hk12) (isT : is_true (11 < 12)).
have hkn : k.+1 != k by rewrite (gtn_eqF (ltnSn k)).
have hzw : VO (k.+1) hk14 != AO.
  rewrite voeqa (vnat_of_mid _ hkm).
  exact: off_ne_ga (k.+1 - 2) hkm1.
have huw : VO (k.+1) hk14 != BO.
  rewrite voeqb (vnat_of_mid _ hkm).
  exact: off_ne_gb (k.+1 - 2) hkm1.
have hvw : VO (k.+1) hk14 != VO k hkA.
  by rewrite voeqv; apply: vnat_ne hkn.
have e : adjs n ((k.+1).*2).-1 (preE (k.+1))
           (gcast_ord_set (esz_step k h1) (gsetU A q))
         =2 runion (runion (adjs n (k.*2).-1 (preE k) A)
                     (@rpif n (VO k hkA) (VO (k.+1) hk14) (ord0 \in q)))
                   (@rpif n AO (VO (k.+1) hk14) (Ordinal (ltnSn 1) \in q)).
  move=> x y.
  rewrite
    -(adjs_cast n ((k.*2).-1 + 2) ((k.+1).*2).-1 (preE (k.+1))
        (esz_step k h1) (gsetU A q))
    (preS k h1)
    (adjs_cat n ((k.*2).-1) 2 (preE k) (pedge k)
        (esym (size_preE k hkA)) A q)
    (pedgeE k hk13)
    !unlock /=
    (adjs_pair n (vnat k, vnat (k.+1)) (ga, vnat (k.+1)) q x y)
    /=
    (edge_has_rpair n (vnat k) (vnat (k.+1)) (vnat_lt k hkA)
        (vnat_lt (k.+1) hk14) x y)
    (edge_has_rpair n ga (vnat (k.+1)) hbga (vnat_lt (k.+1) hk14) x y)
    !rpif_and !unlock /= orbA.
  by [].
rewrite !(eq_connect e).
apply: (pcode_step n (adjs n (k.*2).-1 (preE k) A) (adjs_sym n _ _ _)
           AO BO (VO k hkA) (VO (k.+1) hk14) (ord0 \in q)
           (Ordinal (ltnSn 1) \in q) (freshE k hk hk14 A) hzw huw hvw).
Qed.

(** ** The chain dynamic program *)

(** transition matrix and iterate *)
Definition dstep (d : seq nat) : seq nat :=
  [:: 3 * nth 0 d 0 + nth 0 d 1 + 2 * nth 0 d 2;
      nth 0 d 1;
      nth 0 d 0 + 2 * nth 0 d 2;
      nth 0 d 1 + 3 * nth 0 d 3 + 2 * nth 0 d 4;
      nth 0 d 1 + nth 0 d 3 + 2 * nth 0 d 4].

(** DP seed: state counts at k = 1 *)
Definition dseed : seq nat := [:: 1; 1; 0; 0; 0].

(** DP state-sequence after m steps *)
Definition dseq (m : nat) : seq nat := iter m dstep dseed.

(** cardinal of a pred vs its set counterpart *)
Lemma card_pred_set (T : finType) (P : pred T) :
  #|[pred x | P x]| = #|[set x | P x]|.
Proof. by apply: eq_card => x; rewrite inE. Qed.

(** constant summand over a filter *)
Lemma sum_pred_const (T : finType) (P : pred T) (c : nat) :
  \sum_(i : T | P i) c = c * #|[pred i | P i]|.
Proof.
have -> : \sum_(i : T | P i) c = \sum_(i : T | P i) (1 * c).
  by apply: eq_bigr => i _; rewrite mul1n.
by rewrite -big_distrl sum1dep_card mulnC card_pred_set.
Qed.

(** big over a two-element set *)
Lemma big_pair (T : finType) (a b : T) (hb : a != b) (F : T -> nat) :
  \sum_(i in [set a; b]) F i = F a + F b.
Proof.
have ha : a \in [set a; b] by rewrite in_set2 eqxx.
rewrite (big_setD1 a ha).
have -> : [set a; b] :\ a = [set b].
  apply/setP => x. rewrite !inE.
  case hxa : (x == a); last by [].
  move/eqP: hxa => xa. case hbx : (x == b); last by [].
  move/eqP: hbx => xb. by rewrite -xa -xb eqxx in hb.
by rewrite big_set1.
Qed.

(** the two singleton subsets of ['I_1] are distinct *)
Lemma set01_ne : (set0 : {set 'I_1}) != ([set ord0] : {set 'I_1}).
Proof.
apply/negP => /eqP hh.
have h := congr1 (fun S : {set 'I_1} => (ord0 : 'I_1) \in S) hh.
by rewrite !inE eqxx /= in h.
Qed.

(** indicator as a natural number *)
Definition inat (b : bool) : nat := if b then 1 else 0.

(** sum of an indicator is the cardinal of the support *)
Lemma sum_inat_card (m : nat) (P : {set 'I_m} -> bool) :
  \sum_(S : {set 'I_m}) inat (P S) = #|[pred S | P S]|.
Proof.
by rewrite /inat -big_mkcond sum1dep_card -card_pred_set.
Qed.

(** sums over subsets of ['I_1] *)
Lemma sum_setI1 (F : {set 'I_1} -> nat) :
  \sum_(q : {set 'I_1}) F q = F set0 + F [set ord0].
Proof.
pose h : bool -> {set 'I_1}
  := fun b => if b then [set ord0] else set0.
pose h' := fun q : {set 'I_1} => ord0 \in q.
have hc : forall q : {set 'I_1}, predT q -> h (h' q) = q.
  move=> q _; apply/setP => j.
  rewrite (ord1E j) /h /h'.
  case hq : (ord0 \in q).
    by rewrite /= !inE eqxx.
  by rewrite /= !inE.
rewrite (reindex_onto h h' hc).
have hl : (fun b : bool => predT (h b) && (h' (h b) == b)) =1 predT.
  move=> [|]; rewrite /h /h' /=.
    by rewrite in_set1 eqxx.
  by rewrite in_set0 eqxx.
by rewrite (eq_bigl _ _ hl) big_bool addnC.
Qed.

(** transport of sums through an index cast *)
Lemma sum_cast (m1 m2 : nat) (e : m1 = m2) (F : {set 'I_m2} -> nat) :
  \sum_(S : {set 'I_m2}) F S = \sum_(S' : {set 'I_m1}) F (gcast_ord_set e S').
Proof.
have hc : forall S : {set 'I_m2}, predT S ->
  gcast_ord_set e (gcast_ord_set (esym e) S) = S.
  by move=> S _; apply: gcast_ord_setKV.
rewrite (reindex_onto (gcast_ord_set e) (gcast_ord_set (esym e)) hc).
have hl : (fun S : {set 'I_m1} =>
           predT (gcast_ord_set e S) &&
           (gcast_ord_set (esym e) (gcast_ord_set e S) == S)) =1 predT.
  by move=> S; rewrite gcast_ord_setK eqxx.
by rewrite (eq_bigl _ _ hl).
Qed.

(** binary-split currying of sums over subsets *)
Lemma gset_curry (m1 m2 : nat) (F : {set 'I_(m1 + m2)} -> nat) :
  \sum_(S : {set 'I_(m1 + m2)}) F S =
  \sum_(A : {set 'I_m1}) \sum_(q : {set 'I_m2}) F (gsetU A q).
Proof.
pose h := fun p : {set 'I_m1} * {set 'I_m2} => gsetU p.1 p.2.
pose h' := fun S : {set 'I_(m1 + m2)} => (gsetL S, gsetR S).
have hc : forall S : {set 'I_(m1 + m2)}, predT S -> h (h' S) = S.
  by move=> S _; apply: gsetLRK.
rewrite (reindex_onto h h' hc).
have hl : (fun p : {set 'I_m1} * {set 'I_m2} =>
           predT (h p) && (h' (h p) == p)) =1 predT.
  by move=> [A q]; rewrite /h /h' /= gsetUL gsetUR ?eqxx.
by rewrite (eq_bigl _ _ hl) pair_big.
Qed.

(** sum of an equality indicator is the cardinal of the fiber *)
Lemma sum_percentE (m : nat) (P : {set 'I_m} -> bool) :
  \sum_(S : {set 'I_m}) inat (P S) = #|[pred S | P S]|.
Proof.
by apply: sum_inat_card.
Qed.

(** the two ordinals of ['I_2] *)
Lemma ord2E (j : 'I_2) : (j == ord0) || (j == Ordinal (ltnSn 1)).
Proof.
by case: j => [] [|[|x]] hx.
Qed.

(** sums over subsets of ['I_2], indexed by their two bits *)
Lemma sum_setI2 (F : bool -> bool -> nat) :
  \sum_(q : {set 'I_2}) F (ord0 \in q) (Ordinal (ltnSn 1) \in q)
  = F true true + F true false + (F false true + F false false).
Proof.
pose h : bool * bool -> {set 'I_2} := fun p =>
  (if p.1 then [set ord0] else set0) :|:
  (if p.2 then [set Ordinal (ltnSn 1)] else set0).
pose h' : {set 'I_2} -> bool * bool :=
  fun q => (ord0 \in q, Ordinal (ltnSn 1) \in q).
have hc : forall q : {set 'I_2}, predT q -> h (h' q) = q.
  move=> q _; apply/setP => j.
  rewrite /h /h' /=.
  case: (orP (ord2E j)) => [/eqP -> | /eqP ->];
    case: (ord0 \in q); case: (Ordinal (ltnSn 1) \in q);
    by rewrite /= !inE ?eqxx ?orbT ?orbF ?orTb ?orFb.
have hl : (fun p : bool * bool =>
           predT (h p) && (h' (h p) == p)) =1 predT.
  case=> [b0 b1]; rewrite /h /h' /=.
  case: b0; case: b1; rewrite /eq_op /= !inE ?eqxx ?orbT ?orbF
    ?orTb ?orFb ?ord_eqE //.
have hb : forall p : bool * bool,
  F (ord0 \in h p) (Ordinal (ltnSn 1) \in h p) = F p.1 p.2.
  case=> [b0 b1]; case: b0; case: b1;
    by rewrite /h /= !inE ?eqxx ?orbT ?orbF ?orTb ?orFb ?ord_eqE.
have hbP : forall p : bool * bool, predT p ->
  F (ord0 \in h p) (Ordinal (ltnSn 1) \in h p) = F p.1 p.2.
  by move=> p _; apply: hb.
rewrite (reindex_onto h h' hc) (eq_bigl _ _ hl) (eq_bigr _ hbP).
by rewrite -(pair_bigA _ F) !big_bool.
Qed.

(** transition multiplicity: number of bit pairs moving [t] to [s] *)
Definition gmul (t s : nat) : nat :=
  inat (gstep t true true == s) + inat (gstep t true false == s) +
  (inat (gstep t false true == s) + inat (gstep t false false == s)).

(** the DP step: masses at layer [k.+1] from masses at layer [k],
    given the transition equation for this boundary *)
Lemma dp_step (k : nat) (h1 : 1 <= k) (hkA : (1 <= k <= 14))
      (hk14 : (1 <= k.+1 <= 14))
      (htrans : forall (A : {set 'I_((k.*2).-1)}) (q : {set 'I_2}),
         ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1) (gsetU A q))
         = gstep (ptype k hkA A) (ord0 \in q)
                  (Ordinal (ltnSn 1) \in q))
      (s : nat) :
  #|[pred S : {set 'I_(((k.+1).*2).-1)} |
      ptype (k.+1) hk14 S == s]| =
  \sum_(tau : 'I_5) gmul (nat_of_ord tau) s *
    #|[pred A : {set 'I_((k.*2).-1)} |
        ptype k hkA A == nat_of_ord tau]|.
Proof.
pose pA : {set 'I_((k.*2).-1)} -> 'I_5 :=
  fun A => @Ordinal 5 (ptype k hkA A) (pcode5 _ _ _).
have hsum :
  #|[pred S : {set 'I_(((k.+1).*2).-1)} | ptype (k.+1) hk14 S == s]|
  = \sum_(S : {set 'I_(((k.+1).*2).-1)})
      inat (ptype (k.+1) hk14 S == s).
  by rewrite sum_inat_card.
have hcast :
  \sum_(S : {set 'I_(((k.+1).*2).-1)}) inat (ptype (k.+1) hk14 S == s)
  = \sum_(S : {set 'I_((k.*2).-1 + 2)})
      inat (ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1) S) == s).
  by rewrite (sum_cast _ _ (esz_step k h1)
       (fun S => inat (ptype (k.+1) hk14 S == s))).
have hcurry :
  \sum_(S : {set 'I_((k.*2).-1 + 2)})
    inat (ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1) S) == s)
  = \sum_(A : {set 'I_((k.*2).-1)}) \sum_(q : {set 'I_2})
      inat (ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1)
                     (gsetU A q)) == s).
  by rewrite (gset_curry _ 2
    (fun S => inat (ptype (k.+1) hk14
                  (gcast_ord_set (esz_step k h1) S) == s))).
have hstep :
  \sum_(A : {set 'I_((k.*2).-1)}) \sum_(q : {set 'I_2})
    inat (ptype (k.+1) hk14 (gcast_ord_set (esz_step k h1)
                   (gsetU A q)) == s)
  = \sum_(A : {set 'I_((k.*2).-1)}) \sum_(q : {set 'I_2})
      inat (gstep (ptype k hkA A) (ord0 \in q)
             (Ordinal (ltnSn 1) \in q) == s).
  apply: eq_bigr => A _. apply: eq_bigr => q _.
  by rewrite (htrans A q).
have hgmulA : forall A : {set 'I_((k.*2).-1)},
  \sum_(q : {set 'I_2})
    inat (gstep (ptype k hkA A) (ord0 \in q)
           (Ordinal (ltnSn 1) \in q) == s)
  = gmul (ptype k hkA A) s.
  move=> A.
  rewrite (sum_setI2 (fun b0 b1 =>
    inat (gstep (ptype k hkA A) b0 b1 == s))).
  by rewrite /gmul.
have hpart :
  \sum_(A : {set 'I_((k.*2).-1)}) gmul (ptype k hkA A) s
  = \sum_(tau : 'I_5) \sum_(A : {set 'I_((k.*2).-1)} |
      predT A && (pA A == tau)) gmul (ptype k hkA A) s.
  rewrite (partition_big pA predT (fun _ _ => isT)).
  by [].
have htau : forall tau : 'I_5,
  \sum_(A : {set 'I_((k.*2).-1)} | predT A && (pA A == tau))
    gmul (ptype k hkA A) s
  = gmul (nat_of_ord tau) s *
    #|[pred A : {set 'I_((k.*2).-1)} |
        ptype k hkA A == nat_of_ord tau]|.
  move=> tau.
  have hconst : forall A : {set 'I_((k.*2).-1)},
      predT A && (pA A == tau) ->
      gmul (ptype k hkA A) s = gmul (nat_of_ord tau) s.
    move=> A /andP [_] /eqP hA'.
    have e2 : ptype k hkA A = nat_of_ord tau
      := congr1 (@nat_of_ord 5) hA'.
    by rewrite e2.
  transitivity (\sum_(A : {set 'I_((k.*2).-1)} |
      predT A && (pA A == tau)) gmul (nat_of_ord tau) s).
    by apply: eq_bigr => A hA; exact: hconst A hA.
  rewrite sum_pred_const.
  have hcard :
    #|[pred A : {set 'I_((k.*2).-1)} | predT A && (pA A == tau)]|
    = #|[pred A : {set 'I_((k.*2).-1)} |
         ptype k hkA A == nat_of_ord tau]|.
    have hpw : (fun A : {set 'I_((k.*2).-1)} =>
                predT A && (pA A == tau))
      =1 (fun A => ptype k hkA A == nat_of_ord tau).
      move=> A. case hp : (pA A == tau).
      - have e : ptype k hkA A = nat_of_ord tau
          := congr1 (@nat_of_ord 5) (eqP hp).
        by rewrite e eqxx.
      have e : (ptype k hkA A == nat_of_ord tau) = false.
        apply/negbTE; apply/negP => /eqP hcc.
        have hpA : pA A = tau by apply: val_inj; exact: hcc.
        by rewrite hpA eqxx in hp.
      by rewrite e.
    by apply: eq_card; exact: hpw.
  by rewrite hcard.
rewrite hsum hcast hcurry hstep.
transitivity (\sum_(A : {set 'I_((k.*2).-1)}) gmul (ptype k hkA A) s).
  by apply: eq_bigr => A _; rewrite hgmulA.
rewrite hpart.
by apply: eq_bigr => tau _; rewrite htau.
Qed.

(** the one-step recurrence in algebraic form *)
Lemma dstep_eq (d : seq nat) (hd : size d = 5) (s : nat) (hs : s < 5) :
  \sum_(tau : 'I_5) gmul (nat_of_ord tau) s * nth 0 d (nat_of_ord tau)
  = nth 0 (dstep d) s.
Proof.
case: d hd => [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 dl]]]]]] //= _.
have n0 : nth 0 [:: d0; d1; d2; d3; d4] (ord0 : 'I_5) = d0 by [].
have n1 : nth 0 [:: d0; d1; d2; d3; d4] (lift ord0 ord0 : 'I_5) = d1
  by [].
have n2 : nth 0 [:: d0; d1; d2; d3; d4]
  (lift ord0 (lift ord0 ord0) : 'I_5) = d2 by [].
have n3 : nth 0 [:: d0; d1; d2; d3; d4]
  (lift ord0 (lift ord0 (lift ord0 ord0)) : 'I_5) = d3 by [].
have n4 : nth 0 [:: d0; d1; d2; d3; d4]
  (lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) = d4
  by [].
case: s hs => [|[|[|[|[|s']]]]] //= _;
  rewrite big_ord_recl big_ord_recl big_ord_recl big_ord_recl big_ord1
    n0 n1 n2 n3 n4.
- have g0 : gmul ((ord0 : 'I_5)) 0 = 3 by [].
  have g1 : gmul ((lift ord0 ord0) : 'I_5) 0 = 1 by [].
  have g2 : gmul ((lift ord0 (lift ord0 ord0)) : 'I_5) 0 = 2 by [].
  have g3 : gmul ((lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) 0 = 0 by [].
  have g4 :
    gmul ((lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0)))) : 'I_5) 0 = 0
    by [].
  by rewrite g0 g1 g2 g3 g4 !mul1n !mul0n !add0n !addn0 !addnA.
- have g0 : gmul ((ord0 : 'I_5)) 1 = 0 by [].
  have g1 : gmul ((lift ord0 ord0) : 'I_5) 1 = 1 by [].
  have g2 : gmul ((lift ord0 (lift ord0 ord0)) : 'I_5) 1 = 0 by [].
  have g3 : gmul ((lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) 1 = 0 by [].
  have g4 :
    gmul ((lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0)))) : 'I_5) 1 = 0
    by [].
  by rewrite g0 g1 g2 g3 g4 mul1n !mul0n !add0n !addn0.
- have g0 : gmul ((ord0 : 'I_5)) 2 = 1 by [].
  have g1 : gmul ((lift ord0 ord0) : 'I_5) 2 = 0 by [].
  have g2 : gmul ((lift ord0 (lift ord0 ord0)) : 'I_5) 2 = 2 by [].
  have g3 : gmul ((lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) 2 = 0 by [].
  have g4 :
    gmul ((lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0)))) : 'I_5) 2 = 0
    by [].
  by rewrite g0 g1 g2 g3 g4 mul1n !mul0n !add0n !addn0.
- have g0 : gmul ((ord0 : 'I_5)) 3 = 0 by [].
  have g1 : gmul ((lift ord0 ord0) : 'I_5) 3 = 1 by [].
  have g2 : gmul ((lift ord0 (lift ord0 ord0)) : 'I_5) 3 = 0 by [].
  have g3 : gmul ((lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) 3 = 3 by [].
  have g4 :
    gmul ((lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0)))) : 'I_5) 3 = 2
    by [].
  by rewrite g0 g1 g2 g3 g4 !mul1n !mul0n !add0n !addnA.
- have g0 : gmul ((ord0 : 'I_5)) 4 = 0 by [].
  have g1 : gmul ((lift ord0 ord0) : 'I_5) 4 = 1 by [].
  have g2 : gmul ((lift ord0 (lift ord0 ord0)) : 'I_5) 4 = 0 by [].
  have g3 : gmul ((lift ord0 (lift ord0 (lift ord0 ord0))) : 'I_5) 4 = 1 by [].
  have g4 :
    gmul ((lift ord0 (lift ord0 (lift ord0 (lift ord0 ord0)))) : 'I_5) 4 = 2
    by [].
  by rewrite g0 g1 g2 g3 g4 !mul1n !mul0n !add0n !addnA.
Qed.

(** [ptype] does not depend on the proof of the bounds *)
Lemma ptype_irr (k : nat) (hk hk' : (1 <= k <= 14))
  (S : {set 'I_((k.*2).-1)}) : ptype k hk S = ptype k hk' S.
Proof. by rewrite /ptype (VO_irrel k hk hk'). Qed.

(** the masses do not depend on the proof of the bounds *)
Lemma mass_irr (k : nat) (hk hk' : (1 <= k <= 14)) (s : nat) :
  #|[pred S : {set 'I_((k.*2).-1)} | ptype k hk S == s]| =
  #|[pred S : {set 'I_((k.*2).-1)} | ptype k hk' S == s]|.
Proof.
have hpw : (fun S : {set 'I_((k.*2).-1)} => ptype k hk S == s)
  =1 (fun S => ptype k hk' S == s).
  by move=> S; rewrite (ptype_irr k hk hk' S).
by apply: eq_card; exact: hpw.
Qed.

(** connectivity of the empty relation *)
Lemma connect_rpempty (m0 : nat) (x y : 'I_m0) :
  connect (@rpempty m0) x y = (x == y).
Proof.
apply/idP/idP.
  case/connectP => [] p; case: p => [|z p] //=.
  by move=> _ ->.
by move/eqP ->; apply: connect0.
Qed.

(** [dseq] stays a five-element vector *)
Lemma dseq_size (m : nat) : size (dseq m) = 5.
Proof. by elim: m => // m _; rewrite /dseq /=. Qed.

(** the base case k = 1: two subsets give the seed masses *)
Lemma dp_base (hk : (1 <= 1 <= 14)) (s : nat) (hs : s < 5) :
  #|[pred S : {set 'I_((1.*2).-1)} | ptype 1 hk S == s]|
  = nth 0 dseed s.
Proof.
have hv1 : VO 1 hk = BO by apply: val_inj.
have hABe : (AO == BO) = false.
  apply/negbTE/negP => /eqP hVO.
  have hAB : ga = gb := congr1 (@nat_of_ord n) hVO.
  have hgg := hgab.
  by rewrite hAB eqxx in hgg.
have hr : forall S0 : {set 'I_1},
  adjs n 1 [:: (ga, gb)] S0
  =2 rpif n AO BO ((ord0 : 'I_1) \in S0).
  move=> S0 x y. rewrite /adjs /= has_enum /=.
  have hP : [exists i : 'I_1,
      (i \in S0) && edge_has n (nth (0,0) [:: (ga, gb)] i) x y]
    = (ord0 \in S0) && edge_has n (ga, gb) x y.
    apply/idP/idP.
      by move/existsP => [i hi]; rewrite (ord1E i) in hi; exact: hi.
    by move=> h; apply/existsP; exists ord0.
  rewrite hP.
  rewrite (edge_has_rpair n ga gb hbga hbgb x y)
    (rpif_and AO BO x y ((ord0 : 'I_1) \in S0)).
  by [].
have hz0 : ((ord0 : 'I_1) \in (set0 : {set 'I_1})) = false
  by rewrite inE.
have hz1 : ((ord0 : 'I_1) \in ([set ord0] : {set 'I_1})) = true
  by rewrite inE eqxx.
have hptE : ptype 1 hk (set0 : {set 'I_1}) = 1.
  rewrite /ptype hv1 preE1 !(eq_connect (hr set0)) hz0.
  rewrite !rpif_false !connect_rpempty hABe eqxx.
  by [].
have hptS : ptype 1 hk ([set ord0] : {set 'I_1}) = 0.
  rewrite /ptype hv1 preE1 !(eq_connect (hr _)) hz1.
  rewrite !rpif_true.
  have tt : connect (rpair AO BO) AO BO.
    by apply: connect1; rewrite /rpair /= !eqxx.
  have tb : connect (rpair AO BO) BO BO := connect0 _ _.
  by rewrite !tt tb.
have hmass : #|[pred S : {set 'I_((1.*2).-1)} | ptype 1 hk S == s]|
  = inat (ptype 1 hk (set0 : {set 'I_1}) == s)
    + inat (ptype 1 hk ([set ord0] : {set 'I_1}) == s).
  rewrite -sum_inat_card
    (sum_setI1 (fun S => inat (ptype 1 hk S == s))).
  by [].
have hdse : forall t : nat,
  inat (1 == t) + inat (0 == t) = nth 0 dseed t.
  move=> t; case: t => [|[|[|[|[|]]]]] //=.
  by move=> t5; rewrite nth_default.
by rewrite hmass hptE hptS (hdse s).
Qed.

(** the sub-chain at k = 13 is A3 plus the whole midE *)
Lemma preE13A : preE 13
  = [:: (ga, gb); (gb, goff); (ga, goff)] ++ midE.
Proof.
have sA : size [:: (ga, gb); (gb, goff); (ga, goff)] = 3 by [].
have h25 : (13.*2).-1 = 25 by [].
have h2213 : (25 < 3) = false by [].
have h22 : 25 - 3 = 22 by [].
have h2222 : (22 < 22) = false by [].
have h220 : 22 - 22 = 0 by [].
rewrite /preE h25 /chainE take_cat sA h2213 h22 take_cat size_midE
  h2222 h220 take0 cats0.
by [].
Qed.

(** gc avoids the endpoints of the sub-chain at k = 13 *)
Lemma preE_ep_fresh_last :
  vnat 14 \notin flatten [seq [:: e.1; e.2] | e <- preE 13].
Proof.
have hvc : vnat 14 = gc by [].
have hgaC : (gc == ga) = false.
  by rewrite (eq_sym gc ga); apply/negbTE; exact: hgac.
have hgbC : (gc == gb) = false.
  by rewrite (eq_sym gc gb); apply/negbTE; exact: hgbc.
have hoffCR : forall t : nat, t < 12 -> (gc == goff + t) = false.
  move=> t ht; rewrite (eq_sym gc (goff + t)).
  apply/negbTE. exact: off_ne_gc t ht.
have hgofC : (gc == goff) = false
  by rewrite -(addn0 goff); exact: hoffCR 0 (isT : is_true (0 < 12)).
rewrite preE13A map_cat flatten_cat mem_cat negb_or.
apply/andP; split.
  apply/negP => /flattenP [s hs hxs].
  have /mapP [e he es] := hs.
  move: es hxs => -> hxs.
  move: he hxs; rewrite !inE ?orbF
    => /orP [/eqP -> | /orP [/eqP -> | /eqP ->]] hxs.
  - move: hxs; rewrite hvc /= hgaC hgbC => hxs. by [].
  - move: hxs; rewrite hvc /= hgbC hgofC => hxs. by [].
  move: hxs; rewrite hvc /= hgaC hgofC => hxs. by [].
apply/negP => /flattenP [s hs hxs].
have /mapP [e he es] := hs.
have /flattenP [l hl hel] := he.
have /mapP [t ht le] := hl.
move: ht; rewrite mem_iota => /andP [_ ht].
have ht12 : t < 12 by exact: ltn_trans ht (isT : is_true (11 < 12)).
have ht112 : t.+1 < 12
  by exact: leq_ltn_trans ht (isT : is_true (11 < 12)).
move: hel hxs; rewrite es le !inE ?orbF => /orP [/eqP -> | /eqP ->] hxs.
- move: hxs; rewrite hvc /= -addnS (hoffCR t ht12) (hoffCR t.+1 ht112)
    => hxs.
  by [].
move: hxs; rewrite hvc /= hgaC (hoffCR t.+1 ht112) => hxs.
by [].
Qed.

(** the fresh-vertex lemma at the last boundary: gc is isolated *)
Lemma freshE_last (hkA : (1 <= 13 <= 14)) (hk14 : (1 <= 14 <= 14))
      (S0 : {set 'I_((13.*2).-1)}) (x : 'I_n) :
  connect (adjs n (13.*2).-1 (preE 13) S0) (VO 14 hk14) x =
  ((VO 14 hk14) == x).
Proof.
have hno := preE_ep_fresh_last.
suff h0 : forall z : 'I_n,
    adjs n (13.*2).-1 (preE 13) S0 (VO 14 hk14) z = false.
  case hwx : ((VO 14 hk14) == x).
    move/eqP: hwx => ->.
    by rewrite connect0.
  apply/negbTE; apply/negP => /connectP [p hp hl].
  case: p hp hl => [|y p'] hp hl /=.
    by rewrite hl eqxx in hwx.
  move: hp => /andP [hWy _].
  by rewrite h0 in hWy.
move=> z. rewrite /adjs /= has_enum.
apply/negbTE; apply/negP => /existsP [i /andP [_ heh]].
have hei : nth (0,0) (preE 13) i \in preE 13.
  by rewrite mem_nth // size_preE // ltn_ord.
move: (nth (0,0) (preE 13) i) heh hei => [e1 e2] heh hei.
have hmem : vnat 14 \in flatten [seq [:: e0.1; e0.2] | e0 <- preE 13].
  apply/flattenP; exists [:: e1; e2]; first by apply/mapP; exists (e1, e2).
  rewrite !inE ?orbF.
  move: heh; rewrite /edge_has /=.
  move=> /orP [/andP [hh _] | /andP [_ hh]].
  - by apply/orP; left; move/eqP: hh => hh; rewrite hh.
  by apply/orP; right; move/eqP: hh => hh; rewrite hh.
by rewrite hmem in hno.
Qed.

(** the one-step transition at the last boundary k = 13:
    X_14 = (a, c) and Y_13 = (v_13, c) onto the terminal vertex c *)
Lemma qstep_last (h1 : 1 <= 13)
      (hkA : (1 <= 13 <= 14)) (hk14 : (1 <= 14 <= 14))
      (A : {set 'I_((13.*2).-1)}) (q : {set 'I_2}) :
  ptype 14 hk14 (gcast_ord_set (esz_step 13 h1) (gsetU A q))
  = gstep (ptype 13 hkA A) (ord0 \in q) (Ordinal (ltnSn 1) \in q).
Proof.
have hk13 : (1 <= 13 <= 13) by [].
have hm13 : (2 <= 13 <= 13) by [].
have hv14 : VO 14 hk14 = CO by apply: ord_inj.
have hgaC : (gc == ga) = false.
  by rewrite (eq_sym gc ga); apply/negbTE; exact: hgac.
have hgbC : (gc == gb) = false.
  by rewrite (eq_sym gc gb); apply/negbTE; exact: hgbc.
have hoffCR : forall t : nat, t < 12 -> (gc == goff + t) = false.
  move=> t ht; rewrite (eq_sym gc (goff + t)).
  apply/negbTE. exact: off_ne_gc t ht.
have h92 : 13 - 2 = 11 by [].
have hzwe : (CO == AO) = false.
  by rewrite (ord_eqE n ga hbga CO) /= hgaC.
have huwe : (CO == BO) = false.
  by rewrite (ord_eqE n gb hbgb CO) /= hgbC.
have hvwe : (CO == VO 13 hkA) = false.
  rewrite (ord_eqE n (vnat 13) (vnat_lt 13 hkA) CO) /=.
  by rewrite h92 (hoffCR 11 (isT : is_true (11 < 12))).
have hzw : CO != AO by rewrite hzwe.
have huw : CO != BO by rewrite huwe.
have hvw : CO != VO 13 hkA by rewrite hvwe.
have hwC : forall x : 'I_n,
  connect (adjs n (13.*2).-1 (preE 13) A) CO x = (CO == x).
  move=> x; rewrite -hv14; apply: (freshE_last hkA hk14 A x).
have e : adjs n ((13.+1).*2).-1 (preE (13.+1))
           (gcast_ord_set (esz_step 13 h1) (gsetU A q))
         =2 runion (runion (adjs n (13.*2).-1 (preE 13) A)
                      (@rpif n (VO 13 hkA) (VO 14 hk14) (ord0 \in q)))
                    (@rpif n AO (VO 14 hk14)
                              (Ordinal (ltnSn 1) \in q)).
  move=> x' y'.
  rewrite
    -(adjs_cast n ((13.*2).-1 + 2) ((13.+1).*2).-1 (preE 13.+1)
        (esz_step 13 h1) (gsetU A q))
    (preS 13 h1)
    (adjs_cat n ((13.*2).-1) 2 (preE 13) (pedge 13)
        (esym (size_preE 13 hkA)) A q)
    (pedgeE 13 hk13)
    !unlock /=
    (adjs_pair n (vnat 13, vnat 14) (ga, vnat 14) q x' y')
    /=
    (edge_has_rpair n (vnat 13) (vnat 14) (vnat_lt 13 hkA)
        (vnat_lt 14 hk14) x' y')
    (edge_has_rpair n ga (vnat 14) hbga (vnat_lt 14 hk14) x' y')
    !rpif_and !unlock /= orbA.
  by [].
have eC := e. rewrite hv14 in eC.
rewrite /ptype !(eq_connect eC) !hv14.
apply: (pcode_step n (adjs n (13.*2).-1 (preE 13) A) (adjs_sym n _ _ _)
           AO BO (VO 13 hkA) CO (ord0 \in q)
           (Ordinal (ltnSn 1) \in q) hwC hzw huw hvw).
Qed.

(** the chain DP invariant: mass of code [s] at layer [m.+1],
    for intermediate layers [m.+1 <= 13] *)
Lemma dp_main (m : nat) (hk : (1 <= m.+1 <= 14)) (hm13 : m.+1 <= 13)
      (s : nat) (hs : s < 5) :
  #|[pred S : {set 'I_(((m.+1).*2).-1)} | ptype (m.+1) hk S == s]|
  = nth 0 (dseq m) s.
Proof.
elim: m hk hm13 s hs => [|m IHm] hk hm13 s hs.
  by apply: dp_base hk s hs.
have hm12 : m.+1 <= 12 := leq_sub2r 1 hm13.
have hmq : (1 <= m.+1 <= 12) by rewrite hm12 andbT.
have hkA : (1 <= m.+1 <= 14).
  have h14 := leq_trans (leq_trans (leqnSn m.+1) hm13)
    (isT : is_true (13 <= 14)).
  by rewrite h14 andbT.
have hkG : (1 <= m.+2 <= 14).
  have h := leq_trans hm13 (isT : is_true (13 <= 14)).
  by rewrite h andbT.
have h1 : (1 <= m.+1) by [].
have hmA13 : m.+1 <= 13 := leq_trans (leqnSn m.+1) hm13.
have hds : nth 0 (dseq m.+1) s = nth 0 (dstep (dseq m)) s by [].
have htrans : forall (A : {set 'I_(((m.+1).*2).-1)}) (q : {set 'I_2}),
  ptype (m.+2) hkG (gcast_ord_set (esz_step (m.+1) h1) (gsetU A q))
  = gstep (ptype (m.+1) hkA A) (ord0 \in q)
           (Ordinal (ltnSn 1) \in q).
  by move=> A q; exact: qstep (m.+1) h1 hmq hkA hkG A q.
rewrite (mass_irr m.+2 hk hkG s) hds
  -(dstep_eq (dseq m) (dseq_size m) s hs).
rewrite (dp_step (m.+1) h1 hkA hkG htrans s).
apply: eq_bigr => tau _.
by rewrite (IHm hkA hmA13 (nat_of_ord tau) (ltn_ord tau)).
Qed.

(** the last layer: the full 27-edge chain, code masses at k = 14 *)
Lemma dp_last (hk : (1 <= 14 <= 14)) (s : nat) (hs : s < 5) :
  #|[pred S : {set 'I_((14.*2).-1)} | ptype 14 hk S == s]|
  = nth 0 (dseq 13) s.
Proof.
have hkA : (1 <= 13 <= 14) by [].
have hm13 : (13 <= 13) by [].
have h1 : (1 <= 13) by [].
have hds : nth 0 (dseq 13) s = nth 0 (dstep (dseq 12)) s by [].
have htrans : forall (A : {set 'I_((13.*2).-1)}) (q : {set 'I_2}),
  ptype 14 hk (gcast_ord_set (esz_step 13 h1) (gsetU A q))
  = gstep (ptype 13 hkA A) (ord0 \in q) (Ordinal (ltnSn 1) \in q).
  by move=> A q; exact: qstep_last h1 hkA hk A q.
rewrite hds -(dstep_eq (dseq 12) (dseq_size 12) s hs).
rewrite (dp_step 13 h1 hkA hk htrans s).
apply: eq_bigr => tau _.
by rewrite (dp_main 12 hkA hm13 (nat_of_ord tau) (ltn_ord tau)).
Qed.

(** ** Stage 3C: the fan ↔ chain reindexing

    The fan's 27 edges in fan order, reindexed into chain order.
    [fperm] maps a fan position [i] to the chain position of the
    fan edge [nth fanE i]; concretely (chain index ↦ fan index) is the
    inverse: 0,1(X1,Y1),2(X2), (15+t, 3+t) for the mid pairs at
    3+2t/4+2t, 26(Y13), 1(X14). *)

(** fan position ↦ chain position, as a table *)
Definition fperm_tab : seq nat :=
  [:: 0; 26; 2; 4; 6; 8; 10; 12; 14; 16; 18; 20; 22; 24;
      1; 3; 5; 7; 9; 11; 13; 15; 17; 19; 21; 23; 25].

(** every table entry is a valid chain position *)
Lemma fperm_tab_lt (i : 'I_27) : nth 0 fperm_tab i < 27.
Proof.
have hin : nth 0 fperm_tab i \in fperm_tab.
  apply: mem_nth. exact: ltn_ord i.
have hall := allP (isT : all (fun m => m < 27) fperm_tab).
exact: hall _ hin.
Qed.

(** the reindexing map *)
Definition fperm (i : 'I_27) : 'I_27 := Ordinal (fperm_tab_lt i).

(** [fperm] is injective: the table has no duplicate *)
Lemma fperm_inj : injective fperm.
Proof.
move=> i1 i2 h.
have hv := congr1 (@nat_of_ord 27) h.
have hnu := nth_uniq 0 (s := fperm_tab) (ltn_ord i1) (ltn_ord i2)
  (isT : uniq fperm_tab).
apply: ord_inj. apply/eqP.
rewrite -hnu. apply/eqP. exact: hv.
Qed.

(** the chain edge at position [fperm i] is the fan edge at [i] *)
Lemma fperm_nth (i : 'I_27) :
  nth (0,0) chainE (fperm i) = nth (0,0) fanE i.
Proof.
case: i => m hm.
case: m hm => [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|m]]]]]]]]]]]]]]]]]]]]]]]]]]]] hm; try by [].
by rewrite /= addn0.
Qed.

(** adjacency of the fan's selected edges reindexed to chain order *)
Lemma adj_bridge (Sf : {set 'I_(size fanE)}) (x y : 'I_n) :
  adjs n (size fanE) fanE Sf x y
  = adjs n ((14.*2).-1) chainE (fperm @: Sf) x y.
Proof.
rewrite /adjs /=.
rewrite
  (has_enum _ (fun i : 'I_(size fanE) =>
    (i \in Sf) && edge_has n (nth (0,0) fanE i) x y))
  (has_enum _ (fun j : 'I_((14.*2).-1) =>
    (j \in fperm @: Sf) && edge_has n (nth (0,0) chainE j) x y)).
have [g hfg hgf] := injF_bij fperm_inj.
have hfK : forall (i : 'I_27) (A : {set 'I_27}),
  (fperm i \in fperm @: A) = (i \in A).
  move=> i A; apply/imsetP/idP => [[z hz hzfx]|hx].
    by move: hzfx => /fperm_inj ->.
  by exists i.
have hpt : forall i : 'I_27,
  ((i \in Sf) && edge_has n (nth (0,0) fanE i) x y)
  = ((fperm i \in fperm @: Sf)
     && edge_has n (nth (0,0) chainE (fperm i)) x y).
  move=> i. by rewrite hfK (fperm_nth i).
apply/existsP/existsP => [[i hi] | [j hj]].
  exists (fperm i). by rewrite -(hpt i).
exists (g j).
have hj' := hj. rewrite -(hgf j) -(hpt (g j)) in hj'.
exact: hj'.
Qed.

(** ** The fan istate and its mass distribution (\S 2, issue table row 2)

    [istate] of an edge subset of [fanE]: the partition code of the
    attachments (a, b, c) under the selection-induced adjacency, with
    codes 0 = all connected, 1 = a|bc, 2 = ab|c, 3 = ac|b, 4 = none *)

Definition istate (S : {set 'I_(size fanE)}) : nat :=
  pcode (connect (adj_sel n fanE S) AO BO)
        (connect (adj_sel n fanE S) AO CO)
        (connect (adj_sel n fanE S) BO CO).

(** bridge: the fan istate is the chain Markov state of the reindexed
    subset *)
Lemma istate_coh (hk : (1 <= 14 <= 14)) (S : {set 'I_(size fanE)}) :
  istate S = ptype 14 hk (fperm @: S).
Proof.
have hpre14 : preE 14 = chainE by [].
have hv14 : VO 14 hk = CO by apply: ord_inj.
have adjf : forall x y : 'I_n,
  adj_sel n fanE S x y
  = adjs n ((14.*2).-1) chainE (fperm @: S) x y.
  move=> x y. by rewrite (adj_sel_adjs n fanE S) (adj_bridge S).
rewrite /istate /ptype hpre14 !hv14 !(eq_connect adjf).
by [].
Qed.

(** transport of edge subsets along the reindexing *)
Definition fsetmap (A : {set 'I_27}) : {set 'I_27} := fperm @: A.

(** the fan istate-fibers have the same cardinality as the chain
    ptype-fibers *)
Lemma fan_card (hk : (1 <= 14 <= 14)) (s : nat) :
  #|{: {Sf : {set 'I_(size fanE)} | istate Sf == s}}|
  = #|[pred Sc : {set 'I_((14.*2).-1)} | ptype 14 hk Sc == s]|.
Proof.
have hinj : injective fsetmap := imset_inj fperm_inj.
rewrite card_sig card_pred_set
  -(card_imset [set Sf : {set 'I_(size fanE)} | istate Sf == s] hinj).
have [g hfg hgf] := injF_bij fperm_inj.
have hset :
  [set fsetmap A | A in [set Sf : {set 'I_(size fanE)} |
                           istate Sf == s]]
  = [set Sc : {set 'I_27} | ptype 14 hk Sc == s].
  apply/setP => Sc; apply/imsetP/idP => [[A hPA ->]|hPSc].
    rewrite inE /fsetmap -(istate_coh hk A).
    by move: hPA; rewrite inE.
  have hSc : fperm @: (g @: Sc) = Sc.
    apply/setP => z; apply/imsetP/idP => [[w hw ->]|hz].
      move: hw => /imsetP [u hu hwu]. by rewrite hwu (hgf u).
    exists (g z); first exact: imset_f hz.
    by rewrite (hgf z).
  exists (g @: Sc).
    rewrite inE (istate_coh hk (g @: Sc)) hSc.
    by move: hPSc; rewrite inE.
  exact: esym hSc.
rewrite hset. by rewrite -card_pred_set.
Qed.

(** * The five mass identities (issue table, section 2) *)

Lemma fan_mass0 :
  #|{: {S : {set 'I_(size fanE)} | istate S == 0}}| = 59652328.
Proof.
have hk : (1 <= 14 <= 14) by [].
rewrite (fan_card hk) (dp_last hk 0 (isT : is_true (0 < 5))).
apply/eqP. by vm_compute.
Qed.

Lemma fan_mass1 :
  #|{: {S : {set 'I_(size fanE)} | istate S == 1}}| = 1.
Proof.
have hk : (1 <= 14 <= 14) by [].
rewrite (fan_card hk) (dp_last hk 1 (isT : is_true (1 < 5))).
apply/eqP. by vm_compute.
Qed.

Lemma fan_mass2 :
  #|{: {S : {set 'I_(size fanE)} | istate S == 2}}| = 29826157.
Proof.
have hk : (1 <= 14 <= 14) by [].
rewrite (fan_card hk) (dp_last hk 2 (isT : is_true (2 < 5))).
apply/eqP. by vm_compute.
Qed.

Lemma fan_mass3 :
  #|{: {S : {set 'I_(size fanE)} | istate S == 3}}| = 29826157.
Proof.
have hk : (1 <= 14 <= 14) by [].
rewrite (fan_card hk) (dp_last hk 3 (isT : is_true (3 < 5))).
apply/eqP. by vm_compute.
Qed.

Lemma fan_mass4 :
  #|{: {S : {set 'I_(size fanE)} | istate S == 4}}| = 14913085.
Proof.
have hk : (1 <= 14 <= 14) by [].
rewrite (fan_card hk) (dp_last hk 4 (isT : is_true (4 < 5))).
apply/eqP. by vm_compute.
Qed.

(** the full cube has [2^27] subsets *)
Lemma cube_total :
  #|[pred Sc : {set 'I_((14.*2).-1)} | true]| = 2^27.
Proof.
have -> : #|[pred Sc : {set 'I_((14.*2).-1)} | true]|
        = #|[set: {set 'I_((14.*2).-1)}]|.
  by apply: eq_card => Sc; rewrite in_setT.
by rewrite -(powersetT ('I_((14.*2).-1))) card_powerset cardsT card_ord.
Qed.

(** the fibers of [ptype 14] partition the universe *)
Lemma ptype_total (hk : (1 <= 14 <= 14)) :
  \sum_(sigma < 5) #|[pred Sc : {set 'I_((14.*2).-1)} |
                       ptype 14 hk Sc == sigma]|
  = #|[pred Sc : {set 'I_((14.*2).-1)} | true]|.
Proof.
pose pb : {set 'I_((14.*2).-1)} -> 'I_5 :=
  fun Sc => @Ordinal 5 (ptype 14 hk Sc) (pcode5 _ _ _).
transitivity (\sum_(tau : 'I_5)
    \sum_(Sc : {set 'I_((14.*2).-1)} | ptype 14 hk Sc == tau) 1).
  apply: eq_bigr => tau _.
  rewrite card_pred_set -(sum1dep_card
    (fun Sc : {set 'I_((14.*2).-1)} => ptype 14 hk Sc == tau)).
  by [].
transitivity (\sum_(Sc : {set 'I_((14.*2).-1)}) 1);
  last by rewrite card_pred_set -(sum1dep_card
    (fun _ : {set 'I_((14.*2).-1)} => true)).
rewrite (partition_big pb predT (fun _ _ => isT)).
apply: eq_bigr => tau _.
apply: eq_bigl => Sc. rewrite andTb.
rewrite /pb (eq_sym (Ordinal (pcode5 _ _ _)) tau)
  (ord_eqE 5 _ (pcode5 _ _ _) tau) (eq_sym (val tau) (ptype 14 hk Sc)).
by [].
Qed.

(** sanity check: the five masses sum to all 2^27 edge subsets *)
Lemma fan_total :
  \sum_(sigma < 5) #|{: {S : {set 'I_(size fanE)} | istate S == sigma}}|
  = 2^27.
Proof.
have hk : (1 <= 14 <= 14) by [].
transitivity (\sum_(sigma < 5) #|[pred Sc : {set 'I_((14.*2).-1)} |
                                  ptype 14 hk Sc == sigma]|).
  apply: eq_bigr => sigma _. exact: fan_card hk sigma.
by rewrite ptype_total cube_total.
Qed.

End FanGadget.
