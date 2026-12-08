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

(** ** Phase C — from the DP fold to the copy's clique-union *)

(** pointwise-equal relations have the same connectivity *)
Lemma connect_congr (k : nat) (r r' : rel 'I_k) :
  (forall x y, r x y = r' x y) -> connect r =2 connect r'.
Proof.
move=> heq u v. apply/idP/idP; move=> h.
- have sub : forall x y : 'I_k, r x y -> connect r' x y.
    move=> x y hxy. rewrite (heq x y) in hxy. exact: connect1 hxy.
  exact: (connect_subT _ _ sub u v h).
- have sub : forall x y : 'I_k, r' x y -> connect r x y.
    move=> x y hxy. rewrite -(heq x y) in hxy. exact: connect1 hxy.
  exact: (connect_subT _ _ sub u v h).
Qed.

(** congruence of connect-union in the right argument *)
Lemma connect_runion_congrR (k : nat) (P R R' : rel 'I_k) :
  (forall x y, connect R x y = connect R' x y) ->
  connect (runion P R) =2 connect (runion P R').
Proof.
move=> hRC u v. apply/idP/idP.
- move=> h.
  have sA : forall x y : 'I_k, P x y -> connect (runion P R') x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy.
  have sB : forall x y : 'I_k, R x y -> connect (runion P R') x y.
    move=> x y hxy. have h1 : connect R x y by apply: connect1.
    have h2 : connect R' x y by rewrite -(hRC x y).
    exact: (connect_monoT _ _ (sub_sunion_r P R') x y h2).
  exact: (connect_sunion_subT P R (runion P R') sA sB u v h).
- move=> h.
  have sA : forall x y : 'I_k, P x y -> connect (runion P R) x y.
    move=> x y hxy. apply: connect1. by rewrite /runion /= hxy.
  have sB : forall x y : 'I_k, R' x y -> connect (runion P R) x y.
    move=> x y hxy. have h1 : connect R' x y by apply: connect1.
    have h2 : connect R x y by rewrite (hRC x y).
    exact: (connect_monoT _ _ (sub_sunion_r P R) x y h2).
  exact: (connect_sunion_subT P R' (runion P R) sA sB u v h).
Qed.

(** the discrete code has diagonal classes *)
Lemma scls_disc10 (x y : 'I_10) : scls Outer.disc10 x y = (x == y).
Proof.
rewrite /scls /Outer.disc10.
rewrite (nth_iota 0 0 (ltn_ord x)) (nth_iota 0 0 (ltn_ord y)).
by [].
Qed.

(** the discrete base code is absorbed in a union *)
Lemma connect_runion_disc (X : rel 'I_10) (i j : 'I_10) :
  connect (runion (rcls 10 Outer.disc10) X) i j = connect X i j.
Proof.
apply/idP/idP.
- move=> h.
  have sA : forall x y : 'I_10, rcls 10 Outer.disc10 x y ->
      connect X x y.
    move=> x y hxy.
    have hx : x = y.
      move: hxy; rewrite /rcls /= scls_disc10 => /eqP hx.
      exact: hx.
    rewrite hx. exact: connect0.
  have sB : forall x y : 'I_10, X x y -> connect X x y.
    move=> x y hxy. exact: connect1 hxy.
  exact: (connect_sunion_subT (rcls 10 Outer.disc10) X X sA sB i j h).
- move=> h.
  exact: (connect_monoT _ _ (sub_sunion_r (rcls 10 Outer.disc10) X)
          i j h).
Qed.

(** nat-level attachment vertices of hyperedge jf *)
Definition avtx (jf : 'I_6) (ix : 'I_3) : nat :=
  nth (GadgetS.fa jf)
      [:: GadgetS.fa jf; GadgetS.fb jf; GadgetS.fc jf] ix.

(** the tcliq clique of leaf jf transported to the ten keys *)
Definition keyTcliq (jf : 'I_6) (s : nat) : rel 'I_10 :=
  [rel x y : 'I_10 | [exists ix : 'I_3,
     [exists kx : 'I_3,
        (kord (avtx jf ix) == x) && (kord (avtx jf kx) == y)
        && tcliq s ix kx]]].

Lemma iclq_tcliq_conn0 (jf : 'I_6) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) 0) i j =
  connect (keyTcliq jf 0) i j.
Proof.
set VA := GadgetS.fa jf. set VB := GadgetS.fb jf. set VC := GadgetS.fc jf.
set R := runion (rpair (kord VA) (kord VB)) (rpair (kord VA) (kord VC)).
have ktE (ix kx : 'I_3) :
    keyTcliq jf 0 (kord (avtx jf ix)) (kord (avtx jf kx)).
  apply/existsP. exists ix. apply/existsP. exists kx.
  rewrite !eqxx /=. by rewrite /tcliq /= orbT.
have eR : iclq VA VB VC 0 = R by [].
rewrite eR.
apply/idP/idP.
- move=> h.
  have sA : forall x y : 'I_10, rpair (kord VA) (kord VB) x y ->
      connect (keyTcliq jf 0) x y.
    move=> x y. rewrite /rpair /= => /orP [/andP [hx hy]|/andP [hx hy]].
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE o30 o31).
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE o31 o30).
  have sB : forall x y : 'I_10, rpair (kord VA) (kord VC) x y ->
      connect (keyTcliq jf 0) x y.
    move=> x y. rewrite /rpair /= => /orP [/andP [hx hy]|/andP [hx hy]].
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE o30 o32).
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE o32 o30).
  exact: (connect_sunion_subT (rpair (kord VA) (kord VB))
          (rpair (kord VA) (kord VC)) (keyTcliq jf 0) sA sB i j h).
- move=> h.
  have sub : forall x y : 'I_10, keyTcliq jf 0 x y -> connect R x y.
    move=> x y. rewrite /keyTcliq /= => /existsP [ix /existsP [kx hxk]].
    move: hxk => /andP [/andP [hx hy] ht].
    rewrite -(eqP hx) -(eqP hy).
    move: (ord3E ix) (ord3E kx) => [->|[->|->]] [->|[->|->]] /=.
    + exact: connect0.
    + apply: connect1. by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
    + apply: connect1. by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
    + apply: connect1. by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
    + exact: connect0.
    + have h1 : connect R (kord VB) (kord VA).
        apply: connect1.
        by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
      have h2 : connect R (kord VA) (kord VC).
        apply: connect1.
        by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
      exact: (connect_trans (y:=kord VA) h1 h2).
    + apply: connect1. by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
    + have h1 : connect R (kord VC) (kord VA).
        apply: connect1.
        by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
      have h2 : connect R (kord VA) (kord VB).
        apply: connect1.
        by rewrite /R /runion /= /rpair /= !eqxx ?orbT ?orTb.
      exact: (connect_trans (y:=kord VA) h1 h2).
    + exact: connect0.
  exact: (connect_subT _ _ sub i j h).
Qed.

Lemma ktE1 (jf : 'I_6) :
  keyTcliq jf 1 (kord (GadgetS.fb jf)) (kord (GadgetS.fc jf)).
Proof.
apply/existsP. exists GadgetS.o31. apply/existsP. exists GadgetS.o32.
by rewrite !eqxx.
Qed.

Lemma ktE1s (jf : 'I_6) :
  keyTcliq jf 1 (kord (GadgetS.fc jf)) (kord (GadgetS.fb jf)).
Proof.
apply/existsP. exists GadgetS.o32. apply/existsP. exists GadgetS.o31.
by rewrite !eqxx.
Qed.

Lemma ktE2 (jf : 'I_6) :
  keyTcliq jf 2 (kord (GadgetS.fa jf)) (kord (GadgetS.fb jf)).
Proof.
apply/existsP. exists GadgetS.o30. apply/existsP. exists GadgetS.o31.
by rewrite !eqxx.
Qed.

Lemma ktE2s (jf : 'I_6) :
  keyTcliq jf 2 (kord (GadgetS.fb jf)) (kord (GadgetS.fa jf)).
Proof.
apply/existsP. exists GadgetS.o31. apply/existsP. exists GadgetS.o30.
by rewrite !eqxx.
Qed.

Lemma ktE3 (jf : 'I_6) :
  keyTcliq jf 3 (kord (GadgetS.fa jf)) (kord (GadgetS.fc jf)).
Proof.
apply/existsP. exists GadgetS.o30. apply/existsP. exists GadgetS.o32.
by rewrite !eqxx.
Qed.

Lemma ktE3s (jf : 'I_6) :
  keyTcliq jf 3 (kord (GadgetS.fc jf)) (kord (GadgetS.fa jf)).
Proof.
apply/existsP. exists GadgetS.o32. apply/existsP. exists GadgetS.o30.
by rewrite !eqxx.
Qed.

Lemma iclq_tcliq_conn1 (jf : 'I_6) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) 1) i j =
  connect (keyTcliq jf 1) i j.
Proof.
set VA := GadgetS.fa jf. set VB := GadgetS.fb jf. set VC := GadgetS.fc jf.
set R := rpair (kord VB) (kord VC).
have eR : iclq VA VB VC 1 = R by [].
rewrite eR.
apply/idP/idP.
- move=> h.
  have sub : forall x y : 'I_10, R x y -> connect (keyTcliq jf 1) x y.
    move=> x y. rewrite /R /rpair /= => /orP [/andP [hx hy]|/andP [hx hy]].
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE1 jf).
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE1s jf).
  exact: (connect_subT _ _ sub i j h).
- move=> h.
  have sub : forall x y : 'I_10, keyTcliq jf 1 x y -> connect R x y.
    move=> x y. rewrite /keyTcliq /= => /existsP [ix /existsP [kx hxk]].
    move: hxk => /andP [/andP [hx hy] ht].
    rewrite -(eqP hx) -(eqP hy).
    move: ht; move: (ord3E ix) (ord3E kx) => [->|[->|->]] [->|[->|->]] => ht.
    + rewrite /avtx /=. exact: connect0.
    + discriminate ht.
    + discriminate ht.
    + discriminate ht.
    + rewrite /avtx /=. exact: connect0.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + discriminate ht.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + rewrite /avtx /=. exact: connect0.
  exact: (connect_subT _ _ sub i j h).
Qed.

Lemma iclq_tcliq_conn2 (jf : 'I_6) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) 2) i j =
  connect (keyTcliq jf 2) i j.
Proof.
set VA := GadgetS.fa jf. set VB := GadgetS.fb jf. set VC := GadgetS.fc jf.
set R := rpair (kord VA) (kord VB).
have eR : iclq VA VB VC 2 = R by [].
rewrite eR.
apply/idP/idP.
- move=> h.
  have sub : forall x y : 'I_10, R x y -> connect (keyTcliq jf 2) x y.
    move=> x y. rewrite /R /rpair /= => /orP [/andP [hx hy]|/andP [hx hy]].
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE2 jf).
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE2s jf).
  exact: (connect_subT _ _ sub i j h).
- move=> h.
  have sub : forall x y : 'I_10, keyTcliq jf 2 x y -> connect R x y.
    move=> x y. rewrite /keyTcliq /= => /existsP [ix /existsP [kx hxk]].
    move: hxk => /andP [/andP [hx hy] ht].
    rewrite -(eqP hx) -(eqP hy).
    move: ht; move: (ord3E ix) (ord3E kx) => [->|[->|->]] [->|[->|->]] => ht.
    + rewrite /avtx /=. exact: connect0.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + discriminate ht.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + rewrite /avtx /=. exact: connect0.
    + discriminate ht.
    + discriminate ht.
    + discriminate ht.
    + rewrite /avtx /=. exact: connect0.
  exact: (connect_subT _ _ sub i j h).
Qed.

Lemma iclq_tcliq_conn3 (jf : 'I_6) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) 3) i j =
  connect (keyTcliq jf 3) i j.
Proof.
set VA := GadgetS.fa jf. set VB := GadgetS.fb jf. set VC := GadgetS.fc jf.
set R := rpair (kord VA) (kord VC).
have eR : iclq VA VB VC 3 = R by [].
rewrite eR.
apply/idP/idP.
- move=> h.
  have sub : forall x y : 'I_10, R x y -> connect (keyTcliq jf 3) x y.
    move=> x y. rewrite /R /rpair /= => /orP [/andP [hx hy]|/andP [hx hy]].
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE3 jf).
    + rewrite (eqP hx) (eqP hy). exact: connect1 (ktE3s jf).
  exact: (connect_subT _ _ sub i j h).
- move=> h.
  have sub : forall x y : 'I_10, keyTcliq jf 3 x y -> connect R x y.
    move=> x y. rewrite /keyTcliq /= => /existsP [ix /existsP [kx hxk]].
    move: hxk => /andP [/andP [hx hy] ht].
    rewrite -(eqP hx) -(eqP hy).
    move: ht; move: (ord3E ix) (ord3E kx) => [->|[->|->]] [->|[->|->]] => ht.
    + rewrite /avtx /=. exact: connect0.
    + discriminate ht.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + discriminate ht.
    + rewrite /avtx /=. exact: connect0.
    + discriminate ht.
    + rewrite /avtx /=.
      apply: connect1. by rewrite /R /rpair /= !eqxx ?orbT ?orTb.
    + discriminate ht.
    + rewrite /avtx /=. exact: connect0.
  exact: (connect_subT _ _ sub i j h).
Qed.

Lemma iclq_tcliq_conn4 (jf : 'I_6) (σ : nat) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) (σ.+4)) i j =
  connect (keyTcliq jf (σ.+4)) i j.
Proof.
have eR : iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) (σ.+4)
        = [rel _ _ | false] by [].
rewrite eR.
apply/idP/idP.
- move=> h.
  have sub : forall x y : 'I_10, [rel _ _ | false] x y ->
      connect (keyTcliq jf σ.+4) x y.
    by [].
  exact: (connect_subT _ _ sub i j h).
- move=> h.
  have sub : forall x y : 'I_10, keyTcliq jf σ.+4 x y ->
      connect [rel _ _ : 'I_10 | false] x y.
    move=> x y. rewrite /keyTcliq /= => /existsP [ix /existsP [kx hxk]].
    move: hxk => /andP [/andP [hx hy] ht].
    move: ht; rewrite /tcliq /= => /orP [/eqP hik | htf]; last by [].
    move: hy; rewrite -{1}hik => hy.
    rewrite -(eqP hx) -(eqP hy). exact: connect0.
  exact: (connect_subT _ _ sub i j h).
Qed.

(** every σ: the leaf pair-relation and the transported tcliq have the
    same connectivity *)
Lemma iclq_tcliq_conn (jf : 'I_6) (σ : nat) (i j : 'I_10) :
  connect (iclq (GadgetS.fa jf) (GadgetS.fb jf) (GadgetS.fc jf) σ) i j =
  connect (keyTcliq jf σ) i j.
Proof.
case: σ => [|[|[|[|σ']]]].
- exact: iclq_tcliq_conn0.
- exact: iclq_tcliq_conn1.
- exact: iclq_tcliq_conn2.
- exact: iclq_tcliq_conn3.
- exact: iclq_tcliq_conn4.
Qed.

(** attachment vertices are keys (below 10) *)
Lemma avtx_lt10 (jf : 'I_6) (ix : 'I_3) : avtx jf ix < 10.
Proof.
move: ix => [[|[|[|ii]]] hi] /=.
- exact: (Glue.hyperedge_lt10_a jf).
- exact: (Glue.hyperedge_lt10_b jf).
- exact: (Glue.hyperedge_lt10_c jf).
by exfalso; move: hi; rewrite !ltnS ltn0.
Qed.

(** the w10-lifted tcliq82 attachment test equals the keyTcliq one *)
(** ordinal equality is value equality *)
Lemma ord_eq_val (n : nat) (u v : 'I_n) :
  (u == v) = ((u : nat) == (v : nat)).
Proof. by []. Qed.

(** the w10-lifted tcliq82 attachment test equals the keyTcliq one *)
Lemma vtx6_w10 (jf : 'I_6) (ix : 'I_3) (x : 'I_10) :
  (GadgetS.vtx6 jf ix == Score.w10 x) = (kord (avtx jf ix) == x).
Proof.
have hv1 : (GadgetS.vtx6 jf ix : nat) = avtx jf ix.
  move: (ord3E ix) => [->|[->|->]] /=; by [].
have hv2 : (Score.w10 x : nat) = x by [].
have hv3 : (kord (avtx jf ix) : nat) = avtx jf ix.
  rewrite /kord.
  move: (ord3E ix) => [->|[->|->]] /=.
  - exact: (inordK (Glue.hyperedge_lt10_a jf)).
  - exact: (inordK (Glue.hyperedge_lt10_b jf)).
  - exact: (inordK (Glue.hyperedge_lt10_c jf)).
by rewrite !ord_eq_val hv1 hv2 hv3.
Qed.

(** the six ordinals of 'I_6 *)
Lemma ord6E (jf : 'I_6) :
  jf = inord 0 \/ jf = inord 1 \/ jf = inord 2 \/
  jf = inord 3 \/ jf = inord 4 \/ jf = inord 5.
Proof.
case: jf => [[|[|[|[|[|[|jj]]]]]]] hb.
- left. by rewrite (inord_val (Ordinal hb)).
- right; left. by rewrite (inord_val (Ordinal hb)).
- right; right; left. by rewrite (inord_val (Ordinal hb)).
- right; right; right; left. by rewrite (inord_val (Ordinal hb)).
- right; right; right; right; left. by rewrite (inord_val (Ordinal hb)).
- right; right; right; right; right. by rewrite (inord_val (Ordinal hb)).
by exfalso; move: hb; rewrite !ltnS ltn0.
Qed.

(** exists over 'I_6 as an explicit disjunction *)
Lemma exists6 (F : 'I_6 -> bool) :
  [exists jf : 'I_6, F jf] =
  (F (inord 0) || F (inord 1) || F (inord 2) ||
   F (inord 3) || F (inord 4) || F (inord 5)).
Proof.
apply/idP/idP.
- move/existsP => [jf hj].
  move: (ord6E jf) => [e|[e|[e|[e|[e|e]]]]]; rewrite e in hj;
    by rewrite hj ?orTb ?orbT.
- move=> h. move/orP: h => [h0| h5]; last first.
    apply/existsP; exists (inord 5); exact: h5.
  move/orP: h0 => [hk| h4]; last by
    (apply/existsP; exists (inord 4); exact: h4).
  move/orP: hk => [hk| h3]; last by
    (apply/existsP; exists (inord 3); exact: h3).
  move/orP: hk => [hk| h2]; last by
    (apply/existsP; exists (inord 2); exact: h2).
  move/orP: hk => [h0x| h1x].
  + apply/existsP; exists (inord 0); exact: h0x.
  + apply/existsP; exists (inord 1); exact: h1x.
Qed.

(** membership in a cast set *)
Lemma mem_cast_ord_set (n n' : nat) (e : n = n') (S : {set 'I_n})
      (k : 'I_n') :
  (k \in cast_ord_set e S) = (cast_ord (esym e) k \in S).
Proof.
rewrite /cast_ord_set.
have -> : k = cast_ord e (cast_ord (esym e) k) by rewrite cast_ordKV.
rewrite mem_imset //. exact: (can_inj (cast_ordK e)).
by rewrite cast_ordKV.
Qed.

(** the j-th leaf of the tG82 product split is the j-th fan selection *)
Lemma piece_eq0 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 1 0 2 10)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).1 = fan_sel Y (inord 0).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite tsplit_Node tsplit_Leaf /= inE.
rewrite mem_cast_ord_set mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 0 < 6)). by [].
Qed.

Lemma piece_eq1 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 1 3 4 22)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).2.1 =
  fan_sel Y (inord 1).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite !tsplit_Node !tsplit_Leaf /= !inE.
rewrite !mem_cast_ord_set.
rewrite inE mem_cast_ord_set mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 1 < 6)). by [].
Qed.

Lemma piece_eq2 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 6 4 5 34)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).2.2.1 =
  fan_sel Y (inord 2).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite !tsplit_Node !tsplit_Leaf /= !inE.
rewrite !mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 2 < 6)). by [].
Qed.

Lemma piece_eq3 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 6 3 7 46)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).2.2.2.1 =
  fan_sel Y (inord 3).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite !tsplit_Node !tsplit_Leaf /= !inE.
rewrite !mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 3 < 6)). by [].
Qed.

Lemma piece_eq4 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 8 2 5 58)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).2.2.2.2.1 =
  fan_sel Y (inord 4).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite !tsplit_Node !tsplit_Leaf /= !inE.
rewrite !mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 4 < 6)). by [].
Qed.

Lemma piece_eq5 (Y : {set 'I_(size G82E)}) :
  cast_ord_set (size_fan 8 7 9 70)
    (tsplit tG82 (cast_ord_set Aggregate.esz Y)).2.2.2.2.2 =
  fan_sel Y (inord 5).
Proof.
apply/setP => k.
rewrite mem_cast_ord_set fan_selE.
rewrite !tsplit_Node !tsplit_Leaf /= !inE.
rewrite !mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite inE mem_cast_ord_set.
rewrite mem_cast_ord_set.
congr (_ \in Y).
apply: ord_inj.
rewrite !val_cast_ord /=.
rewrite (inordK (isT : 5 < 6)). by [].
Qed.

(** the leaf-relations of the G82 fan tree, unrolled *)
Lemma iclqf_ftG82_any (P : tprod (etree_of Aggregate.ftG82)) :
  iclqf Aggregate.ftG82 P =
  runion (iclq 1 0 2 (GadgetS.istate6 (inord 0)
           (cast_ord_set (size_fan 1 0 2 10) P.1)))
  (runion (iclq 1 3 4 (GadgetS.istate6 (inord 1)
           (cast_ord_set (size_fan 1 3 4 22) P.2.1)))
  (runion (iclq 6 4 5 (GadgetS.istate6 (inord 2)
           (cast_ord_set (size_fan 6 4 5 34) P.2.2.1)))
  (runion (iclq 6 3 7 (GadgetS.istate6 (inord 3)
           (cast_ord_set (size_fan 6 3 7 46) P.2.2.2.1)))
  (runion (iclq 8 2 5 (GadgetS.istate6 (inord 4)
           (cast_ord_set (size_fan 8 2 5 58) P.2.2.2.2.1)))
          (iclq 8 7 9 (GadgetS.istate6 (inord 5)
           (cast_ord_set (size_fan 8 7 9 70) P.2.2.2.2.2))))))).
Proof. by []. Qed.

(** attachment naturals of the six placements, literally *)
Lemma hfa0 : GadgetS.fa (inord 0 : 'I_6) = 1.
Proof. by rewrite (inord_val (Ordinal (isT : 0 < 6))). Qed.
Lemma hfa1 : GadgetS.fa (inord 1 : 'I_6) = 1.
Proof. by rewrite (inord_val (Ordinal (isT : 1 < 6))). Qed.
Lemma hfa2 : GadgetS.fa (inord 2 : 'I_6) = 6.
Proof. by rewrite (inord_val (Ordinal (isT : 2 < 6))). Qed.
Lemma hfa3 : GadgetS.fa (inord 3 : 'I_6) = 6.
Proof. by rewrite (inord_val (Ordinal (isT : 3 < 6))). Qed.
Lemma hfa4 : GadgetS.fa (inord 4 : 'I_6) = 8.
Proof. by rewrite (inord_val (Ordinal (isT : 4 < 6))). Qed.
Lemma hfa5 : GadgetS.fa (inord 5 : 'I_6) = 8.
Proof. by rewrite (inord_val (Ordinal (isT : 5 < 6))). Qed.

Lemma hfb0 : GadgetS.fb (inord 0 : 'I_6) = 0.
Proof. by rewrite (inord_val (Ordinal (isT : 0 < 6))). Qed.
Lemma hfb1 : GadgetS.fb (inord 1 : 'I_6) = 3.
Proof. by rewrite (inord_val (Ordinal (isT : 1 < 6))). Qed.
Lemma hfb2 : GadgetS.fb (inord 2 : 'I_6) = 4.
Proof. by rewrite (inord_val (Ordinal (isT : 2 < 6))). Qed.
Lemma hfb3 : GadgetS.fb (inord 3 : 'I_6) = 3.
Proof. by rewrite (inord_val (Ordinal (isT : 3 < 6))). Qed.
Lemma hfb4 : GadgetS.fb (inord 4 : 'I_6) = 2.
Proof. by rewrite (inord_val (Ordinal (isT : 4 < 6))). Qed.
Lemma hfb5 : GadgetS.fb (inord 5 : 'I_6) = 7.
Proof. by rewrite (inord_val (Ordinal (isT : 5 < 6))). Qed.

Lemma hfc0 : GadgetS.fc (inord 0 : 'I_6) = 2.
Proof. by rewrite (inord_val (Ordinal (isT : 0 < 6))). Qed.
Lemma hfc1 : GadgetS.fc (inord 1 : 'I_6) = 4.
Proof. by rewrite (inord_val (Ordinal (isT : 1 < 6))). Qed.
Lemma hfc2 : GadgetS.fc (inord 2 : 'I_6) = 5.
Proof. by rewrite (inord_val (Ordinal (isT : 2 < 6))). Qed.
Lemma hfc3 : GadgetS.fc (inord 3 : 'I_6) = 7.
Proof. by rewrite (inord_val (Ordinal (isT : 3 < 6))). Qed.
Lemma hfc4 : GadgetS.fc (inord 4 : 'I_6) = 5.
Proof. by rewrite (inord_val (Ordinal (isT : 4 < 6))). Qed.
Lemma hfc5 : GadgetS.fc (inord 5 : 'I_6) = 9.
Proof. by rewrite (inord_val (Ordinal (isT : 5 < 6))). Qed.

(** ** the class correspondence *)

Lemma ClassE (S : {set 'I_(size (horiz_of G82E))}) (b : bool)
      (i j : 'I_10) :
  scls (Aggregate.crep GadgetS.istate6 S b) i j =
  scls (Score.ccopy S b) i j.
Proof.
rewrite /Aggregate.crep /Aggregate.ccode /Score.ccopy.
have hsf : tSAFE Aggregate.ftG82 by [].
set COP := copyset G82E S b.
set PTS := tsplit tG82 (cast_ord_set Aggregate.esz COP).
rewrite (tcode_scls Aggregate.ftG82 Outer.disc10 PTS i j hsf).
rewrite (connect_runion_disc _ i j).
rewrite (iclqf_ftG82_any PTS).
rewrite (piece_eq0 COP) (piece_eq1 COP) (piece_eq2 COP)
        (piece_eq3 COP) (piece_eq4 COP) (piece_eq5 COP).
have e0 : forall s, iclq 1 0 2 s =
    iclq (GadgetS.fa (inord 0)) (GadgetS.fb (inord 0))
         (GadgetS.fc (inord 0)) s.
  move=> s. by rewrite hfa0 hfb0 hfc0.
have e1 : forall s, iclq 1 3 4 s =
    iclq (GadgetS.fa (inord 1)) (GadgetS.fb (inord 1))
         (GadgetS.fc (inord 1)) s.
  move=> s. by rewrite hfa1 hfb1 hfc1.
have e2 : forall s, iclq 6 4 5 s =
    iclq (GadgetS.fa (inord 2)) (GadgetS.fb (inord 2))
         (GadgetS.fc (inord 2)) s.
  move=> s. by rewrite hfa2 hfb2 hfc2.
have e3 : forall s, iclq 6 3 7 s =
    iclq (GadgetS.fa (inord 3)) (GadgetS.fb (inord 3))
         (GadgetS.fc (inord 3)) s.
  move=> s. by rewrite hfa3 hfb3 hfc3.
have e4 : forall s, iclq 8 2 5 s =
    iclq (GadgetS.fa (inord 4)) (GadgetS.fb (inord 4))
         (GadgetS.fc (inord 4)) s.
  move=> s. by rewrite hfa4 hfb4 hfc4.
have e5 : forall s, iclq 8 7 9 s =
    iclq (GadgetS.fa (inord 5)) (GadgetS.fb (inord 5))
         (GadgetS.fc (inord 5)) s.
  move=> s. by rewrite hfa5 hfb5 hfc5.
rewrite e0 e1 e2 e3 e4 e5.
set σ0 := GadgetS.istate6 (inord 0) (fan_sel COP (inord 0)).
set σ1 := GadgetS.istate6 (inord 1) (fan_sel COP (inord 1)).
set σ2 := GadgetS.istate6 (inord 2) (fan_sel COP (inord 2)).
set σ3 := GadgetS.istate6 (inord 3) (fan_sel COP (inord 3)).
set σ4 := GadgetS.istate6 (inord 4) (fan_sel COP (inord 4)).
set σ5 := GadgetS.istate6 (inord 5) (fan_sel COP (inord 5)).
set KT0 := keyTcliq (inord 0) σ0.
set KT1 := keyTcliq (inord 1) σ1.
set KT2 := keyTcliq (inord 2) σ2.
set KT3 := keyTcliq (inord 3) σ3.
set KT4 := keyTcliq (inord 4) σ4.
set KT5 := keyTcliq (inord 5) σ5.
set L0 := iclq (GadgetS.fa (inord 0)) (GadgetS.fb (inord 0))
             (GadgetS.fc (inord 0)) σ0.
set L1 := iclq (GadgetS.fa (inord 1)) (GadgetS.fb (inord 1))
             (GadgetS.fc (inord 1)) σ1.
set L2 := iclq (GadgetS.fa (inord 2)) (GadgetS.fb (inord 2))
             (GadgetS.fc (inord 2)) σ2.
set L3 := iclq (GadgetS.fa (inord 3)) (GadgetS.fb (inord 3))
             (GadgetS.fc (inord 3)) σ3.
set L4 := iclq (GadgetS.fa (inord 4)) (GadgetS.fb (inord 4))
             (GadgetS.fc (inord 4)) σ4.
set L5 := iclq (GadgetS.fa (inord 5)) (GadgetS.fb (inord 5))
             (GadgetS.fc (inord 5)) σ5.
have E4 : forall x y : 'I_10, connect (runion L4 L5) x y =
    connect (runion KT4 KT5) x y.
  move=> x y.
  rewrite (connect_runion_congrL 10 _ _ _
           (iclq_tcliq_conn (inord 4) σ4) x y).
  exact: (connect_runion_congrR 10 _ _ _
          (iclq_tcliq_conn (inord 5) σ5) x y).
have E3 : forall x y : 'I_10, connect (runion L3 (runion L4 L5)) x y =
    connect (runion KT3 (runion KT4 KT5)) x y.
  move=> x y.
  rewrite (connect_runion_congrL 10 _ _ _
           (iclq_tcliq_conn (inord 3) σ3) x y).
  exact: (connect_runion_congrR 10 _ _ _ E4 x y).
have E2 : forall x y : 'I_10,
    connect (runion L2 (runion L3 (runion L4 L5))) x y =
    connect (runion KT2 (runion KT3 (runion KT4 KT5))) x y.
  move=> x y.
  rewrite (connect_runion_congrL 10 _ _ _
           (iclq_tcliq_conn (inord 2) σ2) x y).
  exact: (connect_runion_congrR 10 _ _ _ E3 x y).
have E1 : forall x y : 'I_10,
    connect (runion L1 (runion L2 (runion L3 (runion L4 L5)))) x y =
    connect (runion KT1 (runion KT2 (runion KT3 (runion KT4 KT5)))) x y.
  move=> x y.
  rewrite (connect_runion_congrL 10 _ _ _
           (iclq_tcliq_conn (inord 1) σ1) x y).
  exact: (connect_runion_congrR 10 _ _ _ E2 x y).
have E0 : forall x y : 'I_10,
    connect (runion L0 (runion L1 (runion L2 (runion L3
              (runion L4 L5))))) x y =
    connect (runion KT0 (runion KT1 (runion KT2 (runion KT3
              (runion KT4 KT5))))) x y.
  move=> x y.
  rewrite (connect_runion_congrL 10 _ _ _
           (iclq_tcliq_conn (inord 0) σ0) x y).
  exact: (connect_runion_congrR 10 _ _ _ E1 x y).
rewrite (E0 i j).
rewrite (Part.scls_c_of_rel 10 (Score.SZ10 S b)
         (Score.SZ10_sym S b) i j).
have hbr (jf : 'I_6) (s : nat) (x y : 'I_10) :
    keyTcliq jf s x y = tcliq82 jf s (Score.w10 x) (Score.w10 y).
  rewrite /keyTcliq /Score.tcliq82 /=.
  apply: eq_existsb => ix. apply: eq_existsb => kx.
  by rewrite vtx6_w10 vtx6_w10.
have hpt : forall x y : 'I_10,
    (runion KT0 (runion KT1 (runion KT2 (runion KT3
      (runion KT4 KT5))))) x y = Score.SZ10 S b x y.
  move=> x y. apply/idP/idP.
  - move=> h. rewrite /Score.SZ10 /= /Score.RB82 /=.
    move: h. rewrite /runion /=.
    move/orP => [h0| h]; first by
      (apply/existsP; exists (inord 0);
       rewrite -(hbr (inord 0) σ0 x y); exact: h0).
    move/orP: h => [h1| h]; first by
      (apply/existsP; exists (inord 1);
       rewrite -(hbr (inord 1) σ1 x y); exact: h1).
    move/orP: h => [h2| h]; first by
      (apply/existsP; exists (inord 2);
       rewrite -(hbr (inord 2) σ2 x y); exact: h2).
    move/orP: h => [h3| h]; first by
      (apply/existsP; exists (inord 3);
       rewrite -(hbr (inord 3) σ3 x y); exact: h3).
    move/orP: h => [h4| h5]; first by
      (apply/existsP; exists (inord 4);
       rewrite -(hbr (inord 4) σ4 x y); exact: h4).
    apply/existsP; exists (inord 5).
    rewrite -(hbr (inord 5) σ5 x y); exact: h5.
  - move/existsP => [jf hj]. rewrite /runion /=.
    move: (ord6E jf) hj => [->|[->|[->|[->|[->|->]]]]] hj.
    + rewrite /Score.istate6 -/COP -/σ0 in hj.
      rewrite /KT0. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
    + rewrite /Score.istate6 -/COP -/σ1 in hj.
      rewrite /KT1. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
    + rewrite /Score.istate6 -/COP -/σ2 in hj.
      rewrite /KT2. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
    + rewrite /Score.istate6 -/COP -/σ3 in hj.
      rewrite /KT3. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
    + rewrite /Score.istate6 -/COP -/σ4 in hj.
      rewrite /KT4. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
    + rewrite /Score.istate6 -/COP -/σ5 in hj.
      rewrite /KT5. rewrite -hbr in hj.
      by rewrite hj ?orTb ?orbT.
exact: (connect_congr 10 _ _ hpt i j).
Qed.

(** the DP fold-code equals the copy's clique code *)
Lemma rconsist (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  Aggregate.crep GadgetS.istate6 S b = Score.ccopy S b.
Proof.
apply: (Part.canon_eq 10 _ _
        (Aggregate.canon_ccode GadgetS.istate6 (copyset G82E S b))
        (Score.canon_ccopy S b)).
exact: ClassE.
Qed.
