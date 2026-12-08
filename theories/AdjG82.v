(** * AdjG82.v — the 82-vertex graph as a union of its 6 fans

    Decomposition of [G82E] into its 6 gadget fans (one per
    hyperedge), the corresponding decomposition of the bunkbed
    adjacency into 12 pieces (6 fans × 2 copies), and the
    vertex-support/disjointness arithmetic used for the Perc summary
    compression: each piece's edges stay within the attachment
    vertices [W82] (halves < 10) or inside its own interior block
    [I82 j b] (halves in [10+12j, 22+12j) of copy b). *)

From mathcomp Require Import boot finset fintype.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Perc.
From Bunkbed Require Import Bunkbed.

(** the six hyperedges of Hollom's Figure 3.1 (moved here from
    Statement.v: the trusted file shows [G82E] literally; this cited
    table is only an internal construction view, consumed by [fanN]
    below and by GadgetS.v) *)
Definition hyperedges : seq (nat * nat * nat) :=
  [:: (1,0,2)   (* (u_1,u_2,u_3) : transversal u_2 *)
  ;   (1,3,4)   (* (u_2,u_4,u_5) : transversal u_2 *)
  ;   (6,4,5)   (* (u_5,u_6,u_7) : transversal u_7 *)
  ;   (6,3,7)   (* (u_4,u_7,u_8) : transversal u_7 *)
  ;   (8,2,5)   (* (u_3,u_6,u_9) : transversal u_9 *)
  ;   (8,7,9)   (* (u_8,u_9,u_10): transversal u_9 *)
  ].

(** ** Fan splitting of G82E *)

(** fan j (as a nat-indexed list, matching the body of G82E) *)
Definition fanN (j : nat) : ngraph :=
  let '(a,b,c) := nth (0,0,0) hyperedges j in fan_edges a b c (10 + 12 * j).
Definition fanE (j : 'I_6) : ngraph := fanN j.

Lemma size_G82E : size G82E = 162.
Proof. by vm_compute. Qed.

Lemma size_fanE (j : 'I_6) : size (fanE j) = 27.
Proof. case: j => [[|[|[|[|[|[|jj]]]]]]] hb; by vm_compute. Qed.

Lemma G82E_flatten : G82E = flatten [seq fanN j | j <- iota 0 6].
Proof. by []. Qed.

(** position 27*j + k of G82E as an ordinal *)
Lemma fan_pos_lt (j : 'I_6) (k : 'I_27) : 27 * j + k < size G82E.
Proof.
rewrite size_G82E.
have hk := ltn_ord k. have hj := ltn_ord j.
have h162 : 162 = 27 * 6 by [].
apply: (ltn_leq_trans (n := 27 * j.+1));
  first by rewrite mulnS (addnC 27 (27 * j)) ltn_add2l.
by rewrite h162 leq_mul2l.
Qed.

Definition fan_ord (j : 'I_6) (k : 'I_27) : 'I_(size G82E) :=
  Ordinal (fan_pos_lt j k).

Lemma val_fan_ord (j : 'I_6) (k : 'I_27) : (fan_ord j k : nat) = 27 * j + k.
Proof. by []. Qed.

(** the selection of fan j inside a global selection *)
Definition fan_sel (A : {set 'I_(size G82E)}) (j : 'I_6) : {set 'I_27} :=
  [set k : 'I_27 | fan_ord j k \in A].

(** generic nth of a flatten of 27-sized blocks *)
Lemma nth_flatten27 (B : seq ngraph) (j k : nat) :
  all (fun s => size s == 27) B -> k < 27 ->
  nth (0,0) (flatten B) (27 * j + k) = nth (0,0) (nth [::] B j) k.
Proof.
elim: B j => [|s B' IH] j //=.
  by move=> _ hk; rewrite !nth_nil.
move=> /andP [/eqP hs hB'] hk.
case: j => [|j'].
  by rewrite muln0 add0n nth_cat hs hk.
have hh : (27 + (27 * j' + k) < 27) = false by rewrite ltnNge leq_addr.
by rewrite mulnS -addnA nth_cat hs hh addKn (IH _ hB' hk).
Qed.

(** nth edge of G82E within fan j is the k-th edge of the fan *)
Lemma nth_G82E_fan (j : 'I_6) (k : 'I_27) :
  nth (0,0) G82E (fan_ord j k) = nth (0,0) (fanE j) k.
Proof.
rewrite val_fan_ord G82E_flatten.
have hseq : [seq fanN j0 | j0 <- iota 0 6] =
    [:: fanN 0; fanN 1; fanN 2; fanN 3; fanN 4; fanN 5] by [].
rewrite hseq.
have hs : all (fun s => size s == 27)
    [:: fanN 0; fanN 1; fanN 2; fanN 3; fanN 4; fanN 5] by vm_compute.
rewrite (nth_flatten27 _ _ _ hs (ltn_ord k)).
case: j => [[|[|[|[|[|[|jj]]]]]]] hb; by [].
Qed.

(** the fan sel exactly matches at shared positions *)
Lemma fan_selE (A : {set 'I_(size G82E)}) (j : 'I_6) (k : 'I_27) :
  (k \in fan_sel A j) = (fan_ord j k \in A).
Proof. by rewrite inE. Qed.

(** transport of 27-selections to the (propositionally) 27-sized fan *)
Definition fset_of (j : 'I_6) (S : {set 'I_27}) : {set 'I_(size (fanE j))} :=
  [set i : 'I_(size (fanE j)) | cast_ord (size_fanE j) i \in S].

(** adjacency of a fan from a 27-selection, in has form *)
Lemma adj_sel_fan (j : 'I_6) (S : {set 'I_27}) (x y : 'I_82) :
  adj_sel n82 (fanE j) (fset_of j S) x y =
  has (fun k : 'I_27 =>
         (k \in S) && @edge_has n82 (nth (0,0) (fanE j) k) x y)
      (enum 'I_27).
Proof.
rewrite /adj_sel /= has_enum.
rewrite (exists_cast _ _ (size_fanE j)
  (fun i => (i \in fset_of j S) && edge_has n82 (nth (0,0) (fanE j) i) x y)).
rewrite -has_enum.
apply: eq_has => k.
rewrite inE.
have hck : cast_ord (size_fanE j) (cast_ord (esym (size_fanE j)) k) = k.
  by apply: ord_inj; by [].
by rewrite hck.
Qed.

(** every position of G82E is a (fan, slot) pair *)
Lemma fan_ord_surj (i : 'I_(size G82E)) : exists j k, i = fan_ord j k.
Proof.
have hi : (i:nat) < 162 by rewrite -size_G82E; exact: ltn_ord.
have hj : (i %/ 27) < 6 by rewrite ltn_divLR //.
have hk : (i %% 27) < 27 by rewrite ltn_mod.
exists (Ordinal hj), (Ordinal hk).
apply: ord_inj. by rewrite /= mulnC -(divn_eq (i:nat) 27).
Qed.

(** exists over positions = exists over fans and slots *)
Lemma fan_exists_split (P : 'I_(size G82E) -> bool) :
  [exists i, P i] = [exists j : 'I_6, [exists k : 'I_27, P (fan_ord j k)]].
Proof.
apply/idP/idP.
  move=> /existsP [i hi]. have [j [k hkeq]] := fan_ord_surj i.
  rewrite hkeq in hi.
  apply/existsP. exists j. apply/existsP. by exists k.
move=> /existsP [j /existsP [k hk]].
apply/existsP. by exists (fan_ord j k).
Qed.

(** ** Adjacency: G82E = union of its 6 fans *)

(** right-nested sunion chain over the 6 fans *)
Definition jseq6 : seq 'I_6 := enum 'I_6.
Definition fanfold {m : nat} (f : 'I_6 -> rel 'I_m) : rel 'I_m :=
  foldr (fun j r => sunion (f j) r) [rel _ _ | false] jseq6.

Lemma fanfoldE (m : nat) (f : 'I_6 -> rel 'I_m) (x y : 'I_m) :
  fanfold f x y = has (fun j => f j x y) jseq6.
Proof.
rewrite /fanfold /jseq6.
elim: (enum 'I_6) => [|a l IHl] //=.
by rewrite /sunion /= IHl.
Qed.

Lemma adj_G82E_split (A : {set 'I_(size G82E)}) :
  @adj_sel n82 G82E A =2
  fanfold (fun j => adj_sel n82 (fanE j) (fset_of j (fan_sel A j))).
Proof.
move=> x y.
rewrite [adj_sel n82 G82E A]/adj_sel /= has_enum.
rewrite (fan_exists_split
  (fun i => (i \in A) && edge_has n82 (nth (0,0) G82E i) x y)).
rewrite (fanfoldE n82 _ x y) has_enum.
apply: eq_existsb => j.
rewrite adj_sel_fan has_enum.
apply: eq_existsb => k.
by rewrite fan_selE nth_G82E_fan.
Qed.

(** ** The 12-piece decomposition of the bunkbed adjacency *)

Lemma blift_eqr (m : nat) (b : bool) (r1 r2 : rel 'I_m) :
  r1 =2 r2 -> blift m b r1 =2 blift m b r2.
Proof. by move=> h x y; rewrite /blift /= h. Qed.

Lemma blift_sunion (m : nat) (b : bool) (r1 r2 : rel 'I_m) (x y : 'I_(2*m)) :
  blift m b (sunion r1 r2) x y = (blift m b r1 x y || blift m b r2 x y).
Proof. by rewrite /blift /sunion /= andb_orr. Qed.

Lemma blift0 (m : nat) (b : bool) (x y : 'I_(2*m)) :
  blift m b [rel _ _ | false] x y = false.
Proof. by rewrite /blift /= andbF. Qed.

Lemma blift_fanfold (m : nat) (b : bool) (f : 'I_6 -> rel 'I_m) :
  blift m b (fanfold f) =2 fanfold (fun j => blift m b (f j)).
Proof.
move=> x y. rewrite /fanfold /jseq6.
elim: (enum 'I_6) => [|a l IHl] /=.
  exact: blift0.
by rewrite blift_sunion IHl.
Qed.

Definition piece (j : 'I_6) (b : bool) (Sj : {set 'I_27}) : rel 'I_164 :=
  blift n82 b (adj_sel n82 (fanE j) (fset_of j Sj)).

Definition jblist : seq ('I_6 * bool) :=
  [seq (j, b) | b <- [:: false; true], j <- jseq6].

Definition pieces (S : {set 'I_(size (horiz_of G82E))}) : rel 'I_164 :=
  foldr (fun jb r =>
    sunion (piece jb.1 jb.2 (fan_sel (copyset G82E S jb.2) jb.1)) r)
    [rel _ _ | false] jblist.

Lemma fold_sunion_has (m : nat) (l : seq ('I_6 * bool))
      (g : 'I_6 * bool -> rel 'I_m) (x y : 'I_m) :
  foldr (fun jb r => sunion (g jb) r) [rel _ _ | false] l x y =
  has (fun jb => g jb x y) l.
Proof. elim: l => [|a l IHl] //=; by rewrite /sunion /= IHl. Qed.

Lemma jblist_cat (l : seq 'I_6) :
  [seq (j, b) | b <- [:: false; true], j <- l] =
  [seq (j, false) | j <- l] ++ [seq (j, true) | j <- l].
Proof. by rewrite /= cats0. Qed.

Lemma piecesE (S : {set 'I_(size (horiz_of G82E))}) (x y : 'I_164) :
  pieces S x y =
  fanfold (fun j => piece j false (fan_sel (copyset G82E S false) j)) x y ||
  fanfold (fun j => piece j true (fan_sel (copyset G82E S true) j)) x y.
Proof.
have hP (b0 : bool) :
  has (fun jb => piece jb.1 jb.2 (fan_sel (copyset G82E S jb.2) jb.1) x y)
      [seq (j, b0) | j <- jseq6] =
  has (fun j => piece j b0 (fan_sel (copyset G82E S b0) j) x y) jseq6.
  by rewrite has_map.
rewrite /pieces (fold_sunion_has _ _ _ x y) /jblist.
rewrite jblist_cat has_cat (hP false) (hP true).
rewrite -(fanfoldE 164
  (fun j => piece j false (fan_sel (copyset G82E S false) j)) x y).
rewrite -(fanfoldE 164
  (fun j => piece j true (fan_sel (copyset G82E S true) j)) x y).
by [].
Qed.

Lemma adj_bb_decomp (S : {set 'I_(size (horiz_of G82E))}) (x y : 'I_164) :
  adj_bb n82 G82E T82 S x y =
  sunion (pieces S)
    [rel u v : 'I_164 | has (fun p => @edge_has 164 p u v) (posts_of T82)]
    x y.
Proof.
(* Each step below is a named intermediate equation: the rewrite  *)
(* rules then target the explicitly stated LHS, and no step       *)
(* depends on a positional occurrence in the goal.                *)
have hcopy (b : bool) :
    adj_copy n82 G82E b (copyset G82E S b) x y =
    blift n82 b (adj_sel n82 G82E (copyset G82E S b)) x y.
  exact: (adj_copy_blift n82 G82E b (copyset G82E S b) x y).
have hlfan (b : bool) :
    blift n82 b (adj_sel n82 G82E (copyset G82E S b)) x y =
    blift n82 b (fanfold (fun j =>
      adj_sel n82 (fanE j) (fset_of j (fan_sel (copyset G82E S b) j))))
      x y.
  exact: (blift_eqr n82 b _ _ (adj_G82E_split (copyset G82E S b)) x y).
have hbfan (b : bool) :
    blift n82 b (fanfold (fun j =>
      adj_sel n82 (fanE j) (fset_of j (fan_sel (copyset G82E S b) j))))
      x y =
    fanfold (fun j => blift n82 b
      (adj_sel n82 (fanE j) (fset_of j (fan_sel (copyset G82E S b) j))))
      x y.
  exact: (blift_fanfold n82 b _ x y).
have hpf (b0 : bool) :
  fanfold (fun j => blift n82 b0
    (adj_sel n82 (fanE j) (fset_of j (fan_sel (copyset G82E S b0) j)))) =
  fanfold (fun j => piece j b0 (fan_sel (copyset G82E S b0) j)) by [].
rewrite (adj_bb_split n82 G82E T82 S x y).
rewrite (hcopy false) (hcopy true).
rewrite (hlfan false) (hlfan true).
rewrite (hbfan false) (hbfan true).
rewrite (hpf false) (hpf true).
rewrite -(piecesE S x y).
by rewrite /sunion /=.
Qed.

(** ** Vertex predicates and support *)

(** attachment vertices: halves below 10 *)
Definition W82 : pred 'I_164 := [pred x : 'I_164 | (x./2)%N < 10].

(** interior of fan j of copy b: halves in [10+12j, 22+12j), parity b *)
Definition I82 (j : 'I_6) (b : bool) : pred 'I_164 :=
  [pred x : 'I_164 |
   (b == odd x) && (10 + 12 * j <= (x./2)%N) && ((x./2)%N < 22 + 12 * j)].

Lemma W82E (x : 'I_164) : W82 x = ((x./2)%N < 10).
Proof. by []. Qed.

Lemma I82E (j : 'I_6) (b : bool) (x : 'I_164) :
  I82 j b x = (b == odd x) && (10 + 12 * j <= (x./2)%N)
              && ((x./2)%N < 22 + 12 * j).
Proof. by []. Qed.

Lemma h22k (k : nat) : 22 + 12 * k = 10 + 12 * k.+1.
Proof. by rewrite mulnS addnA addnAC. Qed.

Lemma W82_I82 (j : 'I_6) (b : bool) (x : 'I_164) :
  W82 x -> I82 j b x = false.
Proof.
rewrite W82E I82E => hw.
have hle : 10 <= 10 + 12 * j by rewrite -[10]addn0 leq_add2l leq0n.
have h10 : (10 + 12 * j <= (x./2)%N) = false.
  by rewrite leqNgt (ltn_leq_trans hw hle).
by rewrite h10 !andbF.
Qed.

Lemma I82_neq (j j' : 'I_6) (b b' : bool) (x : 'I_164) :
  j != j' -> I82 j b x -> I82 j' b' x = false.
Proof.
move=> hjj' hI.
have hI' : (b == odd x) && (10 + 12 * j <= (x./2)%N)
           && ((x./2)%N < 22 + 12 * j) by rewrite -I82E.
move: hI' => /andP [] /andP [_ hlo] hhi.
have hltj : j < j' \/ j' < j.
  by move: hjj'; rewrite neq_ltn => /orP [] h; [left|right].
case: hltj => [hlt | hlt].
  have hlo' : 22 + 12 * j <= 10 + 12 * j'.
    by rewrite h22k leq_add2l leq_mul2l.
  have hmid : (10 + 12 * j' <= (x./2)%N) = false.
    by rewrite leqNgt (ltn_leq_trans hhi hlo').
  by rewrite I82E hmid andbF andFb.
have hzt : 22 + 12 * j' <= (x./2)%N.
  rewrite (h22k j').
  apply: (leq_trans _ hlo).
  by rewrite leq_add2l leq_mul2l.
have hlast : ((x./2)%N < 22 + 12 * j') = false by rewrite ltnNge hzt.
by rewrite I82E hlast andbF.
Qed.

Lemma I82_odd_neq (j : 'I_6) (b b' : bool) (x : 'I_164) :
  b != b' -> I82 j b x -> I82 j b' x = false.
Proof.
move=> hbb' hI.
have hI' : (b == odd x) && (10 + 12 * j <= (x./2)%N)
           && ((x./2)%N < 22 + 12 * j) by rewrite -I82E.
move: hI' => /andP [] /andP [hb _] _.
by rewrite I82E -(eqP hb) eq_sym (negbTE hbb').
Qed.

(** every endpoint of a fan edge is an attachment (< 10) or interior *)
Definition vclass (j : 'I_6) (w : nat) : bool :=
  (w < 10) || ((10 + 12 * j <= w) && (w < 22 + 12 * j)).

Lemma fanE_vclass (j : 'I_6) :
  all (fun e => vclass j e.1 && vclass j e.2) (fanE j).
Proof.
case: j => [[|[|[|[|[|[|jj]]]]]]] hb; by vm_compute.
Qed.

Lemma piece_vertices (j : 'I_6) (b : bool) (Sj : {set 'I_27})
      (u v : 'I_164) :
  piece j b Sj u v -> (W82 u || I82 j b u) && (W82 v || I82 j b v).
Proof.
have side (w : 'I_164) (hbw : b == odd w) (hcw : vclass j (w./2)) :
    W82 w || I82 j b w.
  move: hcw => /orP [hwlo | /andP [hmlo hmhi]].
    by rewrite W82E hwlo.
  by rewrite I82E hbw hmlo hmhi orbT.
rewrite /piece /blift /=.
move=> /andP [hpar hadj]. move: hpar => /andP [hbu hbv].
move: hadj. rewrite /adj_sel /= has_enum.
move=> /existsP [i /andP [_ hedge]].
have hvin := mem_nth (0,0) (ltn_ord i).
move/allP : (fanE_vclass j) => hvc. move: (hvc _ hvin) => /andP [hc1 hc2].
move: hedge. rewrite /edge_has /=.
move=> /orP [/andP [/eqP h1 /eqP h2] | /andP [/eqP h2 /eqP h1]].
  rewrite h1 in hc1. rewrite h2 in hc2.
  by rewrite (side u hbu hc1) (side v hbv hc2).
rewrite h1 in hc2. rewrite h2 in hc1.
by rewrite (side u hbu hc2) (side v hbv hc1).
Qed.

Lemma post_vertices (u v : 'I_164) :
  has (fun p => @edge_has 164 p u v) (posts_of T82) -> W82 u && W82 v.
Proof.
rewrite (posts_hasE n82 T82 u v).
move=> /hasP [t htE hpost].
move: htE; rewrite !inE => htE'.
move/or3P: htE' => [/eqP hte | /eqP hte | /eqP hte];
  subst t;
  move: hpost; rewrite /postR /= /edge_has /=;
  move=> /orP [/andP [/eqP h1 /eqP h2] | /andP [/eqP h2 /eqP h1]];
  by rewrite !W82E -?h1 -?h2 ?half_enc.
Qed.
