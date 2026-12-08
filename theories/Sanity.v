(** * Sanity.v — connectivity sanity checks for the bunkbed graph.

    mathcomp's [connect] does not evaluate by [vm_compute] on the
    164-vertex bunkbed graph, so reachability is re-encoded as a BFS
    over 164-bit masks in [N], proved equivalent to [connect]
    (theorem [connect_testbit]).  Main facts ([sanity_H0],
    [sanity_H1]): in the all-open configuration (all horizontal edges
    retained by [setT], all posts present), the source [src] is
    connected both to [dst0] (same copy) and [dst1] (other copy). *)

From mathcomp Require Import boot fintype path finset.
Require Import NArith.
From Bunkbed Require Import Statement.

Local Open Scope nat_scope.

(** Adjacency using every edge of E (§1: retained subgraph); lives
    here since the trusted theorem only needs [adj_bb] directly. *)
Definition adj_all (m : nat) (E : ngraph) : rel 'I_m :=
  [rel x y : 'I_m | has (fun e => @edge_has m e x y) E].

(** ** Bitmask reachability

    [bit v] is the singleton mask {v}; [nbrm E v] the mask of the
    neighbors of [v] in [E]; [stepm E m] adds to [m] the neighbors of
    all its set bits; [reachm E m k] iterates [stepm E] [k] times. *)

Section Reach.

Definition bit (v : nat) : N := N.shiftl 1%N (N.of_nat v).

Fixpoint nbrm (E : ngraph) (v : nat) : N :=
  if E is e :: s
  then N.lor (nbrm s v) (N.lor (if e.1 == v then bit e.2 else 0%N)
                              (if e.2 == v then bit e.1 else 0%N))
  else 0%N.

Definition updm (E : ngraph) (m : N) (v : nat) (acc : N) : N :=
  if N.testbit m (N.of_nat v) then N.lor acc (nbrm E v) else acc.

Definition stepm (E : ngraph) (m : N) : N :=
  foldr (updm E m) m (iota 0 164).

Definition reachm (E : ngraph) (m : N) (k : nat) : N := iter k (stepm E) m.

(** Bit-level correctness of the mask operations. *)

Lemma of_nat_eqb (a b : nat) : (N.of_nat a =? N.of_nat b)%N = (a == b).
Proof.
apply/idP/idP => [/N.eqb_eq h | /eqP ->]; last by apply/N.eqb_eq.
by rewrite (Nat2N.inj _ _ h) eqxx.
Qed.

Lemma testbit_bit (v u : nat) : N.testbit (bit v) (N.of_nat u) = (v == u).
Proof. by rewrite /bit N.shiftl_1_l N.pow2_bits_eqb of_nat_eqb. Qed.

Lemma testbit_if (b : bool) (x : N) (u : nat) :
  N.testbit (if b then x else 0%N) (N.of_nat u) =
  b && N.testbit x (N.of_nat u).
Proof. by case: b; rewrite ?N.bits_0. Qed.

(** [nbrm] computes exactly the [adj_all] adjacency relation. *)

Lemma testbit_nbrm (E : ngraph) (v u : nat) :
  N.testbit (nbrm E v) (N.of_nat u) =
  has (fun e => ((e.1 == v) && (e.2 == u)) ||
                ((e.1 == u) && (e.2 == v))) E.
Proof.
elim: E => [|e s IH] //=.
rewrite !N.lor_spec !testbit_if !testbit_bit IH.
by case: (e.1 == v); case: (e.2 == v); case: (e.2 == u); case: (e.1 == u);
  case: (has _ s).
Qed.

Lemma testbit_nbrm_adj (E : ngraph) (x y : 'I_164) :
  N.testbit (nbrm E x) (N.of_nat y) = adj_all _ E x y.
Proof. exact: testbit_nbrm E x y. Qed.

(** One-step [foldr] over the update function. *)

Lemma testbit_foldr_mono (E : ngraph) (l : seq nat) (m : N) (u : nat) :
  N.testbit m (N.of_nat u) ->
  N.testbit (foldr (updm E m) m l) (N.of_nat u).
Proof.
move=> hm; elim: l => //= v l IH; rewrite /updm; case: ifP => _;
  by rewrite ?N.lor_spec ?IH.
Qed.

Lemma testbit_foldr_sound (E : ngraph) (l : seq nat) (m : N) (u : nat) :
  N.testbit (foldr (updm E m) m l) (N.of_nat u) ->
  N.testbit m (N.of_nat u) \/
  exists v : nat, [/\ v \in l, N.testbit m (N.of_nat v) &
                     N.testbit (nbrm E v) (N.of_nat u)].
Proof.
elim: l => /=; first by left.
move=> v l IH; rewrite /updm; case: ifP => hv /=.
  rewrite N.lor_spec => /orP[| hnb]; last first.
    by right; exists v; rewrite mem_head hv hnb.
  move=> /IH [hu | [w [hin hmw hnb]]]; first by left.
  by right; exists w; rewrite in_cons hin orbT.
move=> /IH [hu | [w [hin hmw hnb]]]; first by left.
by right; exists w; rewrite in_cons hin orbT.
Qed.

Lemma testbit_foldr_intro (E : ngraph) (l : seq nat) (m : N) (v t : nat) :
  v \in l ->
  N.testbit m (N.of_nat v) ->
  N.testbit (nbrm E v) (N.of_nat t) ->
  N.testbit (foldr (updm E m) m l) (N.of_nat t).
Proof.
elim: l => //= w l IH; rewrite in_cons => /orP[hvw | hin] hm hn.
  rewrite (eqP hvw) in hm hn; rewrite /updm hm /= N.lor_spec hn orbT //.
rewrite /updm; case: ifP => _ /=; first by rewrite N.lor_spec (IH hin hm hn).
exact: IH hin hm hn.
Qed.

(** Iterated reachability vs. [connect]. *)

Lemma reach_mono (E : ngraph) (k : nat) (m : N) (u : nat) :
  N.testbit m (N.of_nat u) ->
  N.testbit (reachm E m k) (N.of_nat u).
Proof.
move=> hm; elim: k => // k IH.
have -> : reachm E m k.+1 = stepm E (reachm E m k) by [].
rewrite /stepm; exact: testbit_foldr_mono IH.
Qed.

Lemma testbit_stepm (E : ngraph) (m : N) (v t : 'I_164) :
  N.testbit m (N.of_nat v) -> adj_all _ E v t ->
  N.testbit (stepm E m) (N.of_nat t).
Proof.
move=> hm hadj; rewrite -testbit_nbrm_adj in hadj.
rewrite /stepm; apply: testbit_foldr_intro hm hadj.
by rewrite mem_iota add0n ltn_ord andbT.
Qed.

(** Every reached bit is connected to some seed bit. *)

Lemma reach_sound (E : ngraph) (k : nat) (t : 'I_164) (m : N) :
  N.testbit (reachm E m k) (N.of_nat t) ->
  exists u : 'I_164, [/\ N.testbit m (N.of_nat u) &
                         connect (adj_all _ E) u t].
Proof.
elim: k t m => [|k IH] t m; first by move=> hm; exists t; rewrite connect0.
move=> hstep.
have hstep' : reachm E m k.+1 = stepm E (reachm E m k) by [].
rewrite hstep' /stepm in hstep.
move/testbit_foldr_sound: hstep => [/(IH t m) [u [hmu hcut]] |
                                    [v [hin hkv hnb]]]; first by exists u.
have hlt: v < 164 by move: hin; rewrite mem_iota add0n => /andP[].
have hkv' : N.testbit (reachm E m k) (N.of_nat (Ordinal hlt)) := hkv.
have [u [hmu hcut]] := IH _ _ hkv'.
exists u; split => //.
apply: (connect_trans hcut).
apply: connect1; rewrite -testbit_nbrm_adj; exact: hnb.
Qed.

(** Every path endpoint is reached once [k] exceeds the path length. *)

Lemma reach_conn (E : ngraph) (k : nat) (p : seq 'I_164) (s t : 'I_164)
    (m : N) :
  path (adj_all _ E) s p -> last s p = t ->
  N.testbit m (N.of_nat s) ->
  size p <= k ->
  N.testbit (reachm E m k) (N.of_nat t).
Proof.
elim: p k s m => [|v p IH] k s m /=.
  by move=> _ -> hm _; exact: reach_mono hm.
move=> /andP[hsv hp] hl hm; case: k => // k' hk.
rewrite /reachm iterSr -/reachm.
apply: IH hp hl _ hk.
exact: testbit_stepm hm hsv.
Qed.

(** Every connected vertex is reached in at most [k] steps when
    [k >= #|'I_164|] (paths shorten to simple paths on 164 vertices). *)

Lemma reach_complete (E : ngraph) (s t : 'I_164) (m : N) (k : nat) :
  connect (adj_all _ E) s t ->
  N.testbit m (N.of_nat s) ->
  #|'I_164| <= k ->
  N.testbit (reachm E m k) (N.of_nat t).
Proof.
move=> /connectP[p hp hl] hm hk.
move: hl; case/shortenP: hp => sp hsp huniq _ hl.
have hcard: size sp < #|'I_164|.
  rewrite -ltnS cardE; apply: uniq_leq_size huniq _ => z _.
  by rewrite mem_enum inE.
exact: reach_conn hsp (esym hl) hm (leq_trans (ltnW hcard) hk).
Qed.

(** The bridge: [connect] over [adj_all E] is decidable in 164 steps. *)

Theorem connect_testbit (E : ngraph) (s t : 'I_164) :
  connect (adj_all _ E) s t =
  N.testbit (reachm E (bit s) 164) (N.of_nat t).
Proof.
apply/idP/idP => [hconn | htb]; last first.
  have [u [hbit hcut]] := reach_sound _ _ _ _ htb.
  rewrite testbit_bit in hbit.
  by move/eqP/val_inj: hbit => ->.
apply: (reach_complete _ _ _ _ _ hconn); first by rewrite testbit_bit eqxx.
by rewrite card_ord leqnn.
Qed.

End Reach.

(** ** The all-open bunkbed configuration

    All horizontal edges retained ([setT]) together with all posts:
    this is exactly adjacency in [E164 := horiz ++ posts]. *)

Lemma has_enum_ord {T0 : Type} (d : T0) (P : T0 -> bool) (s : seq T0) :
  has (fun i : 'I_(size s) => P (nth d s i)) (enum 'I_(size s)) = has P s.
Proof.
have -> : has P s = has P [seq nth d s j | j <- iota 0 (size s)]
  by rewrite (map_nth_iota0 _ (leqnn _)) take_size.
rewrite has_map -val_enum_ord has_map.
apply: eq_has => i; by rewrite /preim.
Qed.

Lemma adj_all_cat {m} (s1 s2 : ngraph) (x y : 'I_m) :
  adj_all _ (s1 ++ s2) x y = adj_all _ s1 x y || adj_all _ s2 x y.
Proof. by rewrite /adj_all [LHS]/= has_cat. Qed.

Lemma adj_all_edge_nth {m} (E' : ngraph) (x y : 'I_m) :
  adj_all _ E' x y =
  has (fun i : 'I_(size E') => edge_has _ (nth (0,0) E' i) x y)
      (enum 'I_(size E')).
Proof. by rewrite /adj_all [LHS]/= -(has_enum_ord (0,0)). Qed.

Definition E164 : ngraph := horiz_of G82E ++ posts_of T82.

Lemma adj_bb_setT (x y : 'I_(2 * n82)) :
  adj_bb n82 G82E T82 setT x y = adj_all _ E164 x y.
Proof.
rewrite /adj_bb [LHS]/= /E164 (adj_all_cat _ _ x y); congr (_ || _).
rewrite adj_all_edge_nth.
have -> : size (horiz_of G82E) = 324 by vm_compute.
apply: eq_has => i; by rewrite in_setT.
Qed.

(** ** Sanity facts (computed by [vm_compute]) *)

(** [src], [dst0], [dst1] are literal [Ordinal]s: their values are
    immediate. *)

Lemma val_src : (src = 0 :> nat).
Proof. by []. Qed.

Lemma val_dst0 : (dst0 = 18 :> nat).
Proof. by []. Qed.

Lemma val_dst1 : (dst1 = 19 :> nat).
Proof. by []. Qed.

Lemma sanity_edges : size G82E = 162.
Proof. by vm_compute. Qed.

Lemma sanity_horiz : size (horiz_of G82E) = 324.
Proof. by vm_compute. Qed.

Lemma sanity_posts : size (posts_of T82) = 3.
Proof. by vm_compute. Qed.

Lemma sanity_T : size T82 = 3.
Proof. by vm_compute. Qed.

(** In the all-open configuration, [src] reaches its target in the
    same copy ([dst0]) ... *)

Lemma sanity_H0 : connect (adj_bb n82 G82E T82 setT) src dst0.
Proof.
rewrite (eq_connect adj_bb_setT) (connect_testbit E164 src dst0).
by rewrite val_src val_dst0; vm_compute.
Qed.

(** ... and in the other copy ([dst1], via the posts). *)

Lemma sanity_H1 : connect (adj_bb n82 G82E T82 setT) src dst1.
Proof.
rewrite (eq_connect adj_bb_setT) (connect_testbit E164 src dst1).
by rewrite val_src val_dst1; vm_compute.
Qed.
