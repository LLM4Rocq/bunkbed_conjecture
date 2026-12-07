(** * Perc.v — boolean gluing / clique-replacement core

    This file is self-contained (stdlib only) and proves the boolean
    content of [GPZ24]'s Lemma C' (hyperedge → clique replacement,
    informally §2/§3 of the paper): connectivity between attachment
    ("outer") vertices of a graph made of edge-disjoint pieces that
    only share outer vertices equals connectivity of the summary
    (transitive closure restricted to outer vertices) of each piece. *)

From mathcomp Require Import boot fintype path.

(** ** connect / union toolkit *)

Section CToolkit.

Variable T : finType.

(** union of relations (local; Part.v has its own copy) *)
Definition sunion (r1 r2 : rel T) : rel T := [rel a b | r1 a b || r2 a b].

Lemma sunionC (r1 r2 : rel T) : sunion r1 r2 =2 sunion r2 r1.
Proof. by move=> a b; rewrite /sunion /= orbC. Qed.

Lemma sunionA (r1 r2 r3 : rel T) :
  sunion r1 (sunion r2 r3) =2 sunion (sunion r1 r2) r3.
Proof. by move=> a b; rewrite /sunion /= orbA. Qed.

Lemma sub_sunion_l (r1 r2 : rel T) : subrel r1 (sunion r1 r2).
Proof. by move=> a b h; rewrite /sunion /= h. Qed.

Lemma sub_sunion_r (r1 r2 : rel T) : subrel r2 (sunion r1 r2).
Proof. by move=> a b h; rewrite /sunion /= h orbT. Qed.

Lemma sunion_sub (r1 r2 r : rel T) :
  subrel r1 r -> subrel r2 r -> subrel (sunion r1 r2) r.
Proof.
by move=> s1 s2 a b; rewrite /sunion /= => /orP [] h; auto.
Qed.

Lemma connect_sunion_sub (r1 r2 r : rel T) :
  subrel r1 (connect r) -> subrel r2 (connect r) ->
  subrel (connect (sunion r1 r2)) (connect r).
Proof.
move=> s1 s2. apply: connect_sub.
exact: sunion_sub s1 s2.
Qed.

(** connect is idempotent (closure of a closure) *)
Lemma connect_idemp_sub (r : rel T) :
  subrel (connect (connect r)) (connect r).
Proof.
apply: connect_sub. by move=> a b h.
Qed.

(** monotone transport along paths *)
Lemma sub_pathT (e e' : rel T) :
  (forall x y, e x y -> e' x y) ->
  forall x p, path e x p -> path e' x p.
Proof.
move=> sub x p hp. move: x hp.
elim: p => [|c q IHp] x //=.
by move=> /andP [h1 h2]; rewrite (sub _ _ h1) (IHp _ h2).
Qed.

(** monotone transport of connect *)
Lemma connect_monoT (e e' : rel T) :
  (forall x y, e x y -> e' x y) ->
  forall x y, connect e x y -> connect e' x y.
Proof.
move=> sub x y /connectP [p hp] hl.
apply/connectP. exists p; last exact: hl.
exact: sub_pathT _ _ sub _ _ hp.
Qed.

(** closure subsumption at connect level *)
Lemma connect_subT (e e' : rel T) :
  (forall x y, e x y -> connect e' x y) ->
  forall x y, connect e x y -> connect e' x y.
Proof.
move=> sub x y /connectP [p hp] ->.
move: x hp.
elim: p => [|c q IHp] x //=.
move=> /andP [h1 h2].
exact: connect_trans (sub _ _ h1) (IHp _ h2).
Qed.

(** connect of a union of relations into a common closure *)
Lemma connect_sunion_subT (r1 r2 r : rel T) :
  (forall x y, r1 x y -> connect r x y) ->
  (forall x y, r2 x y -> connect r x y) ->
  forall x y, connect (sunion r1 r2) x y -> connect r x y.
Proof.
move=> s1 s2. apply: connect_subT.
by move=> a b; rewrite /sunion /= => /orP [] h; auto.
Qed.

(** connect is idempotent *)
Lemma connect_idempT (r : rel T) (x y : T) :
  connect (connect r) x y = connect r x y.
Proof.
apply/idP/idP; last exact: connect1.
apply: connect_subT. by move=> a b h.
Qed.

End CToolkit.

Arguments sunion {T} r1 r2.
Arguments sub_sunion_l {T} r1 r2.
Arguments sub_sunion_r {T} r1 r2.
Arguments sunion_sub {T} r1 r2 r _ _.
Arguments connect_sunion_sub {T} r1 r2 r _ _.
Arguments sub_pathT {T} e e' _ _ _ _.
Arguments connect_monoT {T} e e' _ _ _ _.
Arguments connect_subT {T} e e' _ _ _ _.
Arguments connect_sunion_subT {T} r1 r2 r _ _ _ _ _.
Arguments connect_idempT {T} r x y.

(** ** Summary compression (Lemma C', boolean form)

    Vertices are partitioned into outer vertices [W] and the
    interiors [I0] (of the already-summarized part R0) and [I1] (of
    the new piece R1); edges of R0 stay in W ∪ I0, edges of R1 stay
    in W ∪ I1, and W, I0, I1 are disjoint.  Then, between outer
    vertices, connectivity of the union equals connectivity with R0
    replaced by its outer summary. *)

Section SummCompress.

Variable n : nat.
Variable W : pred 'I_n.
Variable R0 R1 : rel 'I_n.
Variable I0 I1 : pred 'I_n.

Hypothesis R0V : forall u v, R0 u v -> (W u || I0 u) && (W v || I0 v).
Hypothesis R1V : forall u v, R1 u v -> (W u || I1 u) && (W v || I1 v).
Hypothesis dWI0 : forall u, W u -> I0 u = false.
Hypothesis dWI1 : forall u, W u -> I1 u = false.
Hypothesis dI01 : forall u, I0 u -> I1 u = false.

(** outer summary of a relation *)
Definition Summ (R : rel 'I_n) : rel 'I_n :=
  [rel u v | W u && W v && connect R u v].

(** peel the maximal R0-prefix off a sunion-path *)
Lemma splitR0 (x : 'I_n) (p : seq 'I_n) :
  path (sunion R0 R1) x p -> (W x || I0 x) -> W (last x p) ->
  exists p0 q, [/\ path R0 x p0, W (last x p0),
                  path (sunion R0 R1) (last x p0) q, p = p0 ++ q
                & (forall b s, p = b :: s -> p0 = [::] -> R1 x b)].
Proof.
elim: p x => [|a s IH] x /=.
  move=> _ hG hW.
  exists [::], [::].
  by split => //; move=> b s0 [].
move=> /andP [e0 ps] hG hW.
case hR0 : (R0 x a).
  have hGa : W a || I0 a by have := R0V _ _ hR0 => /andP [_ h].
  have [p0 [q [hp0 hz hq dp hx]]] := IH a ps hGa hW.
  exists (a :: p0), q.
  split => //.
  - by rewrite /= hR0 hp0.
  by rewrite dp.
have hR1 : R1 x a.
  move/orP : e0 => [h | //].
  by rewrite hR0 in h.
have hWx : W x.
  case hx : (W x) => //.
  move: hG; rewrite hx /= => hI0.
  have := R1V _ _ hR1 => /andP [hWI _].
  move: hWI; rewrite hx /= => hI1.
  by rewrite (dI01 _ hI0) in hI1.
exists [::], (a :: s).
split => //.
- by rewrite /= e0 ps.
by move=> b s0 [<- _] _.
Qed.

(** peel the maximal R1-prefix off a sunion-path whose tail vertices
    stay in I1 until W is reached *)
Lemma peelI1 (a : 'I_n) (r : seq 'I_n) :
  path (sunion R0 R1) a r -> I1 a -> W (last a r) ->
  exists r0 q, [/\ path R1 a r0, W (last a r0),
                  path (sunion R0 R1) (last a r0) q, r = r0 ++ q
                & size q < size r].
Proof.
elim: r a => [|b r' IH] a /=.
  move=> _ hI1 hW.
  by rewrite (dWI1 _ hW) in hI1.
move=> /andP [e0 pr] hI1a hW.
have hR1 : R1 a b.
  move/orP : e0 => [h0 | //].
  have := R0V _ _ h0 => /andP [hWI _].
  move: hWI => /orP [hWa | hI0a].
    by rewrite (dWI1 _ hWa) in hI1a.
  by rewrite (dI01 _ hI0a) in hI1a.
have := R1V _ _ hR1 => /andP [_ hGb].
move: hGb => /orP [hWb | hI1b].
  exists [:: b], r'.
  split => //.
  by rewrite /= hR1.
have [r0 [q [hr0 hz hq dr hs]]] := IH b pr hI1b hW.
exists (b :: r0), q.
split => //.
- by rewrite /= hR1 hr0.
- by rewrite dr.
by rewrite ltnS; exact: ltnW hs.
Qed.

(** the compression lemma, inclusion direction *)
Lemma summ_compress_in (u v : 'I_n) :
  W u -> W v ->
  connect (sunion R0 R1) u v -> connect (sunion (Summ R0) R1) u v.
Proof.
have step N : forall u0 p0, size p0 <= N ->
    path (sunion R0 R1) u0 p0 -> W u0 -> W (last u0 p0) ->
    connect (sunion (Summ R0) R1) u0 (last u0 p0).
  elim: N => [|N IH] u0 p0.
    rewrite leqn0 => /eqP /size0nil -> _ hWu _.
    exact: connect0.
  move=> hsz hp hWu hWv.
  have addl_bound (a b : nat) : 0 < a -> b < a + b.
    move=> h. by rewrite (addnC a) -{1}(addn0 b) ltn_add2l.
  case hp0 : p0 => [|b p1] /=.
    exact: connect0.
  rewrite hp0 in hp hsz hWv => {hp0}.
  have Gw : W u0 || I0 u0 by rewrite hWu.
  have [pfx [q [hpfx hz hq dp hx]]] := splitR0 _ _ hp Gw hWv.
  have hcu : connect R0 u0 (last u0 pfx).
    apply/connectP. by exists pfx.
  have hSu : connect (sunion (Summ R0) R1) u0 (last u0 pfx).
    apply: connect1. by rewrite /sunion /= /Summ /= hWu hz hcu orTb.
  case hpfxE : (pfx == [::]).
    move/eqP: hpfxE => hpfxE.
    have e1 : R1 u0 b by apply: hx.
    have subR1S : subrel R1 (connect (sunion (Summ R0) R1)).
      move=> a2 b2 h2. apply: connect1. by rewrite /sunion /= h2 orbT.
    have hSub : connect (sunion (Summ R0) R1) u0 b.
      exact: subR1S _ _ e1.
    have := R1V _ _ e1 => /andP [_ hGb].
    move: hGb => /orP [hWb | hI1b].
      move/andP: hp => [_ pt].
      have sN : size p1 <= N by rewrite -ltnS.
      have hSc := IH b p1 sN pt hWb hWv.
      exact: connect_trans hSub hSc.
    move/andP: hp => [_ pt].
    have [r0 [q0 [hr0 hz0 hq0 dr hs0]]] := peelI1 _ _ pt hI1b hWv.
    have hcb : connect R1 b (last b r0).
      apply/connectP. by exists r0.
    have hSb : connect (sunion (Summ R0) R1) b (last b r0).
      move/connectP : hcb => [pth hth hl].
      apply/connectP. exists pth; last exact: hl.
      apply: (sub_pathT R1).
        exact: sub_sunion_r.
      exact: hth.
    have hsp : size p1 <= N by rewrite -ltnS.
    have sN : size q0 <= N by exact: leq_trans (ltnW hs0) hsp.
    have hWt : W (last (last b r0) q0) by rewrite -last_cat -dr.
    have hSc := IH (last b r0) q0 sN hq0 hz0 hWt.
    have -> : last b p1 = last (last b r0) q0 by rewrite dr last_cat.
    exact: (@connect_trans _ _ _ _ _ hSub
              (@connect_trans _ _ _ _ _ hSb hSc)).
  have hs0' : 0 < size pfx by case: pfx hpfxE dp hq hpfx hz hcu hSu hx.
  have sq : size q < size (b :: p1).
    by rewrite dp size_cat; exact: addl_bound _ _ hs0'.
  have sN : size q <= N by rewrite -ltnS; exact: ltn_leq_trans sq hsz.
  have hWt : W (last (last u0 pfx) q) by rewrite -last_cat -dp.
  have hSc := IH (last u0 pfx) q sN hq hz hWt.
  have -> : last b p1 = last u0 (b :: p1) by [].
  have -> : last u0 (b :: p1) = last (last u0 pfx) q.
    by rewrite dp last_cat.
  exact: (@connect_trans _ _ _ _ _ hSu hSc).
move=> hu hv /connectP [p hp] hl.
rewrite hl in hv *.
exact: (step (size p) u p (leqnn (size p)) hp hu hv).
Qed.

(** the compression lemma *)
Lemma summ_compress (u v : 'I_n) :
  W u -> W v ->
  connect (sunion R0 R1) u v = connect (sunion (Summ R0) R1) u v.
Proof.
move=> hu hv. apply/idP/idP; first exact: summ_compress_in.
move=> hc.
have subR1 : forall x y, R1 x y -> connect (sunion R0 R1) x y.
  move=> a b h; apply: connect1. by rewrite /sunion /= h orbT.
have subSm : forall x y, Summ R0 x y -> connect (sunion R0 R1) x y.
  move=> a b; rewrite /Summ /= => /andP [/andP [_ _] hcab].
  exact: connect_monoT _ _ (sub_sunion_l R0 R1) _ _ hcab.
have sube : forall x y, sunion (Summ R0) R1 x y ->
                        connect (sunion R0 R1) x y.
  move=> a b; rewrite /sunion /= => /orP [] h; auto.
have := connect_idempT (sunion R0 R1) u v.
move=> hidem. rewrite -hidem.
exact: (@connect_subT _ _ _
          (fun a b h => connect1 (sube a b h)) _ _ hc).
Qed.

End SummCompress.

(** ** Twin compression: replace BOTH pieces by summaries *)

Section SummCompress2.

Variable n : nat.
Variable W : pred 'I_n.
Variable R0 R1 : rel 'I_n.
Variable I0 I1 : pred 'I_n.

Hypothesis R0V : forall u v, R0 u v -> (W u || I0 u) && (W v || I0 v).
Hypothesis R1V : forall u v, R1 u v -> (W u || I1 u) && (W v || I1 v).
Hypothesis dWI0 : forall u, W u -> I0 u = false.
Hypothesis dWI1 : forall u, W u -> I1 u = false.
Hypothesis dI01 : forall u, I0 u -> I1 u = false.

(** a summary only involves outer vertices *)
Lemma SummW (a b : 'I_n) :
  Summ n W R0 a b -> W a && W b.
Proof.
move=> h. move/andP: h => [/andP [hwa hwb] _].
by rewrite hwa hwb.
Qed.

(** connect through the union with the empty relation *)
Lemma connect_sunion_empty (r : rel 'I_n) (u v : 'I_n) :
  connect (sunion r [rel _ _ | false]) u v = connect r u v.
Proof.
apply: eq_connect => a b. by rewrite /sunion /= orbF.
Qed.

(** connect between outer vertices through a summary equals connect
    through the original relation *)
Lemma connect_SummW (u v : 'I_n) :
  W u -> W v ->
  connect (Summ n W R0) u v = connect R0 u v.
Proof.
move=> hu hv.
have R1Ve : forall x y : 'I_n, [rel _ _ | false] x y ->
  (W x || xpred0 x) && (W y || xpred0 y) by [].
have dWI1e : forall x, W x -> xpred0 x = false by [].
have dI01e : forall x, I0 x -> xpred0 x = false by [].
have h2 := @summ_compress n W R0 [rel _ _ | false] I0 xpred0
             R0V R1Ve dWI1e dI01e u v hu hv.
rewrite -(connect_sunion_empty (Summ n W R0) u v) -h2.
exact: connect_sunion_empty.
Qed.

(** summarize BOTH sides: connectivity between outer vertices of the
    union equals connectivity of the summaries *)
Lemma summ_compress2 (u v : 'I_n) :
  W u -> W v ->
  connect (sunion R0 R1) u v =
  connect (sunion (Summ n W R0) (Summ n W R1)) u v.
Proof.
move=> hu hv.
have hA : connect (sunion R0 R1) u v =
          connect (sunion (Summ n W R0) R1) u v.
  exact: (@summ_compress n W R0 R1 I0 I1 R0V R1V dWI1 dI01 u v hu hv).
have hB : connect (sunion (Summ n W R0) R1) u v =
          connect (sunion R1 (Summ n W R0)) u v.
  apply: eq_connect => a b. exact: sunionC.
have R1Ve : forall x y : 'I_n, Summ n W R0 x y ->
  (W x || xpred0 x) && (W y || xpred0 y).
  move=> x y hs. move/andP: (SummW _ _ hs) => [-> ->].
  by rewrite !orTb.
have dWI1e : forall x, W x -> xpred0 x = false by [].
have dI01e : forall x, I1 x -> xpred0 x = false by [].
have hC : connect (sunion R1 (Summ n W R0)) u v =
          connect (sunion (Summ n W R1) (Summ n W R0)) u v.
  exact: (@summ_compress n W R1 (Summ n W R0) I1 xpred0
           R1V R1Ve dWI1e dI01e u v hu hv).
have hD : connect (sunion (Summ n W R1) (Summ n W R0)) u v =
          connect (sunion (Summ n W R0) (Summ n W R1)) u v.
  apply: eq_connect => a b. exact: sunionC.
by rewrite hA hB hC hD.
Qed.

End SummCompress2.

(** ** Reindexing onto the outer vertex type *)

Section Reindex.

Variable (k n : nat).
Variable g : 'I_k -> 'I_n.
Hypothesis g_inj : injective g.

(** a relation on 'I_k lifted to the image of g in 'I_n *)
Definition Olift (RO : rel 'I_k) : rel 'I_n :=
  [rel u v | [exists i, [exists j, (g i == u) && (g j == v) && RO i j]]].

(** an RO-path lifts to an Olift-path through g *)
Lemma Olift_pathRel (RO : rel 'I_k) (i : 'I_k) (p : seq 'I_k) :
  path RO i p -> path (Olift RO) (g i) (map g p).
Proof.
elim: p i => [|c q IHp] i //=.
move=> /andP [h1 h2]. apply/andP. split => //.
  rewrite /Olift /=.
  apply/existsP. exists i. apply/existsP. exists c.
  by rewrite !eqxx h1.
exact: IHp _ h2.
Qed.

Lemma connect_Olift_sub (RO : rel 'I_k) :
  subrel (connect RO)
         (fun i j => connect (Olift RO) (g i) (g j)).
Proof.
move=> i j /connectP [p hp] hl.
apply/connectP. exists (map g p); last by rewrite hl last_map.
exact: Olift_pathRel _ _ _ hp.
Qed.

Lemma connect_Olift (RO : rel 'I_k) (i j : 'I_k) :
  connect (Olift RO) (g i) (g j) = connect RO i j.
Proof.
apply/idP/idP.
  move/connectP => [p hp hl].
  move: i hp hl.
  elim: p => [|c q IHp] i //=.
    move=> _ hji.
    have -> : j = i by exact: g_inj hji.
    exact: connect0.
  move=> /andP [h1 h2] hl.
  move: h1; rewrite /Olift /= => /existsP [a /existsP [b2 hab]].
  move: hab => /andP [/andP [hga hgc] hRO].
  move/eqP: hga => hga; move/eqP: hgc => hgc.
  have ai : a = i by exact: g_inj hga.
  rewrite -hgc in h2.
  have ci : connect RO b2 j.
    rewrite -hgc in hl.
    exact: IHp _ h2 hl.
  rewrite ai in hRO.
  exact: connect_trans (connect1 hRO) ci.
exact: connect_Olift_sub.
Qed.

End Reindex.
