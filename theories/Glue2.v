(** * Glue2.v — the [rconsist] bridge

    Aggregate's [crep] (the DP fold-code of per-fan istate cliques over
    the tG82 product tree) equals Score's [ccopy] (the c_of_rel of the
    copy's clique-union on the ten keys), for each bunkbed copy.  Both
    codes are canonical partitions of the ten keys whose classes are
    the connected components of the same clique-union; equality
    follows from [Part.canon_eq]. *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Part.
From Bunkbed Require Import Perc.
From Bunkbed Require Import Count.
From Bunkbed Require Import Bunkbed.
From Bunkbed Require Import AdjG82.
From Bunkbed Require Import Gadget.
From Bunkbed Require Import GadgetS.
From Bunkbed Require Import Score.
From Bunkbed Require Import Aggregate.
From Bunkbed Require Import Glue.

(** ** Phase A — single-placement merge semantics

    One-fan clique insertion (Aggregate's [hmerge]) adds, on the class
    relation, exactly the pair edges of the istate-clique over the
    attachment keys. *)

(** the pair-union of the istate-clique σ on the attachment keys
    (nats < 10 coerced into 'I_10) *)
Definition kord (k : nat) : 'I_10 := inord k.

Definition iclq (ga gb gc σ : nat) : rel 'I_10 :=
  match σ with
  | 1 => rpair (kord gb) (kord gc)
  | 2 => rpair (kord ga) (kord gb)
  | 3 => rpair (kord ga) (kord gc)
  | 0 => runion (rpair (kord ga) (kord gb)) (rpair (kord ga) (kord gc))
  | _ => [rel _ _ | false]
  end.

(** a pmerge merge extends the class relation by one pair edge *)
Lemma hmerge_one (p : seq nat) (ga gb : nat)
      (ha : ga < 10) (hb : gb < 10) (i j : 'I_10) :
  scls (pmerge p ga gb) i j =
  connect (runion (rcls 10 p) (rpair (kord ga) (kord gb))) i j.
Proof.
have ega : kord ga = Ordinal ha.
  apply: val_inj. by rewrite /= (inordK ha).
have egb : kord gb = Ordinal hb.
  apply: val_inj. by rewrite /= (inordK hb).
rewrite ega egb. exact: (Score.scls_pmerge_conn p ga gb ha hb i j).
Qed.

(** sunion/runion are the same operator *)
Lemma sunionE (T : finType) (r s : rel T) : sunion r s = runion r s.
Proof. by []. Qed.

(** idempotence of the left connect under a union *)
Lemma connect_runion_idemL (k : nat) (r s : rel 'I_k) :
  connect (runion (connect r) s) =2 connect (runion r s).
Proof.
move=> u v. apply/idP/idP.
- move=> h.
  have sA : forall x y : 'I_k, connect r x y -> connect (runion r s) x y.
    move=> x y hxy.
    exact: (connect_monoT _ _ (sub_sunion_l r s) x y hxy).
  have sB : forall x y : 'I_k, s x y -> connect (runion r s) x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy orbT.
  exact: (connect_sunion_subT (connect r) s (runion r s) sA sB u v h).
- move=> h.
  have sA : forall x y : 'I_k, r x y -> connect (runion (connect r) s) x y.
    move=> x y hxy. apply: connect1. rewrite /runion /=.
    have h1 : connect r x y by apply: connect1.
    by rewrite h1.
  have sB : forall x y : 'I_k, s x y -> connect (runion (connect r) s) x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy orbT.
  exact: (connect_sunion_subT r s (runion (connect r) s) sA sB u v h).
Qed.

(** congruence of connect-union in the left argument *)
Lemma connect_runion_congrL (k : nat) (R R' P : rel 'I_k) :
  (forall x y, connect R x y = connect R' x y) ->
  connect (runion R P) =2 connect (runion R' P).
Proof.
move=> hRC u v. apply/idP/idP.
- move=> h.
  have sA : forall x y : 'I_k, R x y -> connect (runion R' P) x y.
    move=> x y hxy. have h1 : connect R x y by apply: connect1.
    have h2 : connect R' x y by rewrite -(hRC x y).
    exact: (connect_monoT _ _ (sub_sunion_l R' P) x y h2).
  have sB : forall x y : 'I_k, P x y -> connect (runion R' P) x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy orbT.
  exact: (connect_sunion_subT R P (runion R' P) sA sB u v h).
- move=> h.
  have sA : forall x y : 'I_k, R' x y -> connect (runion R P) x y.
    move=> x y hxy. have h1 : connect R' x y by apply: connect1.
    have h2 : connect R x y by rewrite (hRC x y).
    exact: (connect_monoT _ _ (sub_sunion_l R P) x y h2).
  have sB : forall x y : 'I_k, P x y -> connect (runion R P) x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy orbT.
  exact: (connect_sunion_subT R' P (runion R P) sA sB u v h).
Qed.

(** associativity of union at the connect level *)
Lemma connect_runion_assoc (k : nat) (r s t : rel 'I_k) :
  connect (runion r (runion s t)) =2 connect (runion (runion r s) t).
Proof.
move=> u v. apply/idP/idP; move=> h.
- have sA : forall x y : 'I_k, r x y ->
      connect (runion (runion r s) t) x y.
    move=> x y hxy.
    have hx : runion r s x y by rewrite /runion /= hxy.
    have h1 : connect (runion r s) x y by apply: connect1.
    exact: (connect_monoT _ _ (sub_sunion_l (runion r s) t) x y h1).
  have sB : forall x y : 'I_k, runion s t x y ->
      connect (runion (runion r s) t) x y.
    move=> x y hxy.
    move: hxy; rewrite /runion /= => /orP [hs | ht].
    + have hx : runion r s x y by rewrite /runion /= hs orbT.
      have h1 : connect (runion r s) x y by apply: connect1.
      exact: (connect_monoT _ _ (sub_sunion_l (runion r s) t) x y h1).
    + apply: connect1. by rewrite /runion /= ht orbT.
  exact: (connect_sunion_subT r (runion s t) (runion (runion r s) t)
          sA sB u v h).
- have sA : forall x y : 'I_k, runion r s x y ->
      connect (runion r (runion s t)) x y.
    move=> x y hxy.
    move: hxy; rewrite /runion /= => /orP [hr | hs].
    + apply: connect1. by rewrite /runion /= hr.
    + have hx : runion s t x y by rewrite /runion /= hs.
      have h1 : connect (runion s t) x y by apply: connect1.
      exact: (connect_monoT _ _ (sub_sunion_r r (runion s t)) x y h1).
  have sB : forall x y : 'I_k, t x y ->
      connect (runion r (runion s t)) x y.
    move=> x y hxy.
    have hx : runion s t x y by rewrite /runion /= hxy orbT.
    have h1 : connect (runion s t) x y by apply: connect1.
    exact: (connect_monoT _ _ (sub_sunion_r r (runion s t)) x y h1).
  exact: (connect_sunion_subT (runion r s) t (runion r (runion s t))
          sA sB u v h).
Qed.

(** [hmerge] at σ: the class relation of the extended code is the
    connectivity of [rcls p] together with the σ-pairs *)
Lemma hmerge_scls (p : seq nat) (ga gb gc σ : nat)
      (ha : ga < 10) (hb : gb < 10) (hc : gc < 10) (i j : 'I_10) :
  scls (hmerge p ga gb gc σ) i j =
  connect (runion (rcls 10 p) (iclq ga gb gc σ)) i j.
Proof.
set PAB := rpair (kord ga) (kord gb).
set PAC := rpair (kord ga) (kord gc).
set PBC := rpair (kord gb) (kord gc).
case: σ => [|[|[|[|σ']]]]; rewrite /hmerge.
- rewrite /iclq.
  set Q1 := pmerge p ga gb.
  rewrite (hmerge_one Q1 ga gc ha hc i j).
  rewrite -(connect_runion_idemL 10 (rcls 10 Q1) PAC i j).
  have H1 : forall x y : 'I_10, connect (connect (rcls 10 Q1)) x y =
      connect (runion (rcls 10 p) PAB) x y.
    move=> x y. rewrite connect_idempT connect_rcls.
    exact: (hmerge_one p ga gb ha hb x y).
  rewrite (connect_runion_congrL 10 _ _ _ H1 i j).
  by rewrite (connect_runion_assoc 10 (rcls 10 p) PAB PAC i j).
- by rewrite (hmerge_one p gb gc hb hc i j) /iclq.
- by rewrite (hmerge_one p ga gb ha hb i j) /iclq.
- by rewrite (hmerge_one p ga gc ha hc i j) /iclq.
- rewrite /iclq.
  have hfalse : forall x y : 'I_10,
    connect (runion (rcls 10 p) [rel _ _ | false]) x y =
    connect (rcls 10 p) x y.
    move=> x y. apply/idP/idP.
    + move=> h.
      have sA : forall u v : 'I_10, rcls 10 p u v ->
          connect (rcls 10 p) u v.
        move=> u0 v0 huv. exact: (connect1 huv).
      have sB : forall u v : 'I_10, [rel _ _ | false] u v ->
          connect (rcls 10 p) u v.
        by [].
      exact: (connect_sunion_subT (rcls 10 p) [rel _ _ | false]
              (rcls 10 p) sA sB x y h).
    + move=> h.
      exact: (connect_monoT _ _
              (sub_sunion_l (rcls 10 p) [rel _ _ | false]) x y h).
  by rewrite hfalse connect_rcls.
Qed.

(** ** Phase B — per-leaf class relations and the ftree fold *)

(** the σ-clique pair-union of each leaf, in hyperedge order *)
Fixpoint iclqf (t : ftree) : tprod (etree_of t) -> rel 'I_10 :=
  match t with
  | FLeaf a b c o j =>
      fun A => iclq a b c
        (GadgetS.istate6 j (cast_ord_set (size_fan a b c o) A))
  | FNode l r => fun p => runion (iclqf l p.1) (iclqf r p.2)
  end.

(** attachment keys of every leaf are below 10 *)
Fixpoint tSAFE (t : ftree) : bool :=
  match t with
  | FLeaf a b c _ _ => (a < 10) && (b < 10) && (c < 10)
  | FNode l r => tSAFE l && tSAFE r
  end.

(** the classes of the code folded over a fan tree *)
Lemma tcode_scls (t : ftree) (c0 : seq nat)
      (p : tprod (etree_of t)) (i j : 'I_10) :
  tSAFE t ->
  scls (Aggregate.tcode GadgetS.istate6 t c0 p) i j =
  connect (runion (rcls 10 c0) (iclqf t p)) i j.
Proof.
elim: t c0 p i j => [a b c o jf|l IHl r IHr] c0 p i j /= hsafe.
- move: hsafe => /andP [/andP [ha hb] hc].
  exact: (hmerge_scls c0 a b c _ ha hb hc i j).
- move: hsafe => /andP [hsl hsr].
  rewrite (IHr (Aggregate.tcode GadgetS.istate6 l c0 p.1) p.2 i j hsr).
  rewrite -(connect_runion_idemL 10
              (rcls 10 (Aggregate.tcode GadgetS.istate6 l c0 p.1))
              (iclqf r p.2) i j).
  have Hl : forall x y : 'I_10,
      connect (connect
        (rcls 10 (Aggregate.tcode GadgetS.istate6 l c0 p.1))) x y =
      connect (runion (rcls 10 c0) (iclqf l p.1)) x y.
    move=> x y. rewrite connect_idempT connect_rcls.
    exact: (IHl c0 p.1 x y hsl).
  rewrite (connect_runion_congrL 10 _ _ _ Hl i j).
  by rewrite (connect_runion_assoc 10 (rcls 10 c0) (iclqf l p.1)
              (iclqf r p.2) i j).
Qed.
