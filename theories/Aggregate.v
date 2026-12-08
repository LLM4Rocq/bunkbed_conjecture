(** * Aggregate.v — the counting crown of the bunkbed counterexample

    The number of horizontal-edge configurations of the bunkbed of the
    82-vertex GPZ graph connecting [src] to [dst0] (resp. [dst1]) equals
    the DP-computed [Gdata.num_same] (resp. [Gdata.num_cross]):

    [count_bb] (Statement.v)
      -> predicate = score-bit on restricted per-copy codes (Score.v)
      -> pair of per-copy configurations      (Bunkbed.card_pair)
      -> group by restricted codes; masses = DP table values (this file)
      -> score restrict_dp = (num_same, num_cross) (Outer.score_check)

    Numbers handling: all leaf numerals are bignum [N]; nat arithmetic
    is used only symbolically inside proofs, never vm-evaluated beyond
    trivial size (the nat VM wraps mod 2^63). *)

From mathcomp Require Import boot finset fintype path.
Require Import BinNums NArith PArith Lia.
From HB Require Import structures.
From Bunkbed Require Import Statement Part Count Bunkbed Gdata Outer Score.

(* If [path] shadows [fintype.split]: re-import so the ordinal split wins. *)
Import fintype.

(* Gdata/Outer open N_scope globally; keep nat the default here. *)
Local Open Scope nat_scope.

(** additive commutative monoid on [N], for big operators *)
HB.instance Definition addN_comlaw :=
  Monoid.isComLaw.Build N 0%N N.add N.add_assoc N.add_comm N.add_0_l.

Section AssumedData.

(** ** Assumed interfaces (discharged in Main.v)

    [istate]: from Gadget.v/Glue.v (discharged per hyperedge j : I_6,
    FanSummary) — the I-state of one fan gadget G_14 at placement
    (ga, gb, gc, goff): the partition of the attachment vertices
    {a,b,c} induced by connectivity, encoded
    0 = abc, 1 = a|bc, 2 = ab|c, 3 = ac|b, 4 = a|b|c; with its mass
    distribution over the 2^27 edge subsets (paper Lemmas 5.1--5.3;
    same index order as [Gdata.gadgetW5] / [Outer.W14]).
    [rconsist]: bridges our istate-clique fold code [crep] to
    [Score.ccopy] — discharged at integration; [score_dst0]/[score_dst1]
    themselves are proved in Score.v. *)

Variable istate : 'I_6 -> {set 'I_27} -> nat.

Hypothesis istate_lt5 : forall (j : 'I_6) (S : {set 'I_27}),
  istate j S < 5.

Definition gnmass : seq nat := [:: 59652328; 1; 29826157; 29826157; 14913085].

Hypothesis fan_mass : forall (j : 'I_6) (s : nat), s < 5 ->
  #| [set S : {set 'I_27} | istate j S == s] | =
  nth 0 gnmass s.

(** ** Mass conversions and N-sum utilities *)

(** the gadget masses as bignums (values far below 2^63: safe) *)
Definition massN (s : nat) : N :=
  nth 0%N [:: 59652328; 1; 29826157; 29826157; 14913085]%N s.

Lemma gnmassN (s : nat) : N.of_nat (nth 0 gnmass s) = massN s.
Proof.
rewrite /massN /gnmass.
case: s => [|[|[|[|[|s']]]]]; try by vm_compute.
by rewrite !nth_default.
Qed.

(** nat <-> [N] comparison bridges (via [ltP] and [Nat2N.inj_compare]) *)
Lemma of_nat_lt_mono (a b : nat) : (a < b) -> (N.of_nat a < N.of_nat b)%N.
Proof.
move/ltP/(proj2 (PeanoNat.Nat.compare_lt_iff a b)) => hab.
by rewrite /N.lt -Nat2N.inj_compare.
Qed.

Lemma of_nat_le_mono (a b : nat) : (a <= b) -> (N.of_nat a <= N.of_nat b)%N.
Proof.
move=> hab. case: (eqVneq a b) => [->|hne]; first exact: N.le_refl.
have hlt : a < b by rewrite ltn_neqAle hne andTb.
exact: N.lt_le_incl (of_nat_lt_mono _ _ hlt).
Qed.

Lemma N2N_sum (I : Type) (r : seq I) (P : pred I) (F : I -> nat) :
  N.of_nat (\sum_(i <- r | P i) F i) =
  \big[N.add/0%N]_(i <- r | P i) N.of_nat (F i).
Proof.
rewrite big_mkcond [in RHS]big_mkcond.
elim: r => [|x r IH]; first by rewrite !big_nil.
rewrite !big_cons. case: (P x) => /=.
- by rewrite Nat2N.inj_add IH.
- by rewrite add0n IH.
Qed.

Lemma N2N_sumF (I : finType) (P : pred I) (F : I -> nat) :
  N.of_nat (\sum_(i : I | P i) F i) =
  \big[N.add/0%N]_(i : I | P i) N.of_nat (F i).
Proof.
move: (index_enum I) => r.
rewrite big_mkcond [in RHS]big_mkcond.
elim: r => [|x r IH]; first by rewrite !big_nil.
rewrite !big_cons. case: (P x) => /=.
- by rewrite Nat2N.inj_add IH.
- by rewrite add0n IH.
Qed.

Lemma big_distrrN (I : Type) (r : seq I) (P : pred I) (F : I -> N) (w : N) :
  (w * \big[N.add/0%N]_(i <- r | P i) F i)%N =
  \big[N.add/0%N]_(i <- r | P i) (w * F i)%N.
Proof.
elim: r => [|x r IH]; first by rewrite !big_nil N.mul_0_r.
rewrite !big_cons; case: (P x) => /=; last exact: IH.
by rewrite N.mul_add_distr_l IH.
Qed.

Lemma big_distrlN (I : Type) (r : seq I) (P : pred I) (F : I -> N) (w : N) :
  ((\big[N.add/0%N]_(i <- r | P i) F i) * w)%N =
  \big[N.add/0%N]_(i <- r | P i) (F i * w)%N.
Proof.
elim: r => [|x r IH]; first by rewrite !big_nil N.mul_0_l.
rewrite !big_cons; case: (P x) => /=; last exact: IH.
by rewrite N.mul_add_distr_r IH.
Qed.

(** ** Canonical codes as a finite type *)

Definition canonb (k : nat) (c : seq nat) : bool :=
  (size c == k) &&
  [forall i : 'I_k,
    nth 0 c i == find (fun j : 'I_k => scls c i j) (enum 'I_k)].

Lemma canonbP (k : nat) (c : seq nat) : reflect (canon k c) (canonb k c).
Proof.
rewrite /canon /canonb.
apply/(iffP andP) => h; case: h.
- move=> [/eqP hs hf]. split => // i. exact: (eqP (forallP hf i)).
- move=> [hs hf]. split; first exact/eqP.
  apply/forallP => i. exact/eqP/(hf i).
Qed.

Lemma canon_nth_le (k : nat) (c : seq nat) :
  canon k c -> forall i : 'I_k, nth 0 c i <= i.
Proof.
move=> [_ hf] i. rewrite (hf i).
apply: (@Part.find_le_nth _ i (fun j : 'I_k => scls c i j) (enum 'I_k) i).
- by rewrite (nth_ord_enum i i) /scls eqxx.
- by rewrite size_enum_ord; exact: ltn_ord.
Qed.

Lemma canon_nth_lt (k : nat) (c : seq nat) :
  canon k c -> forall i : 'I_k, nth 0 c i < k.
Proof.
move=> hc i. exact: (leq_ltn_trans (canon_nth_le _ _ hc i) (ltn_ord i)).
Qed.

Lemma seq_nth_enum (k : nat) (c : seq nat) :
  size c = k -> [seq nth 0 c i | i : 'I_k] = c.
Proof.
move=> hs.
apply: (@eq_from_nth _ 0); first by rewrite size_map size_enum_ord hs.
move=> j hj. rewrite size_map size_enum_ord in hj.
have hs2 : j < size (enum 'I_k) by rewrite size_enum_ord.
rewrite (nth_map (Ordinal hj) 0 (fun i : 'I_k => nth 0 c i) hs2).
by rewrite (nth_ord_enum (Ordinal hj) (Ordinal hj)).
Qed.

Lemma seq_nth_iota (k : nat) (c : seq nat) :
  size c = k -> [seq nth 0 c i | i <- iota 0 k] = c.
Proof.
move=> hs.
apply: (@eq_from_nth _ 0); first by rewrite size_map size_iota hs.
move=> j hj. rewrite size_map size_iota in hj.
have hi : j < size (iota 0 k) by rewrite size_iota.
rewrite (nth_map 0 0 (fun i : nat => nth 0 c i) hi).
by rewrite (nth_iota 0 0 hj) add0n.
Qed.

Definition Ck (k : nat) :=
  {c : k.-tuple 'I_k | canonb k [seq val i | i <- c]}.

(** finType structure on canonical codes: the HB cascade on the
    underlying sigma type gives it for free; write [enum {: Ck k}] to
    view it as a finite enumeration. *)

Definition cd (k : nat) (x : Ck k) : seq nat := map val (val x).
Arguments cd {k} x.

Lemma cd_canon (k : nat) (x : Ck k) : canon k (cd x).
Proof. by case: x => t hcb; rewrite /cd /=; move/canonbP: hcb. Qed.

Lemma val_inord_lt (n m : nat) : m < n.+1 -> val (@inord n m) = m.
Proof. by move=> hm; rewrite /inord val_insubd hm. Qed.

(** the code entry ordinals, packed as a sequence *)
Definition cpk_list (k : nat) (c : seq nat) : seq 'I_k :=
  match k return seq 'I_k with
  | 0 => [::]
  | k'.+1 => [seq inord (nth 0 c i) | i <- iota 0 k'.+1]
  end.

Lemma cpk_size (k : nat) (c : seq nat) : size (cpk_list k c) = k.
Proof. by case: k => [|k'] /=; rewrite ?size_map ?size_iota. Qed.

Lemma cpk_listS (k : nat) (c : seq nat) :
  cpk_list k.+1 c = [seq inord (nth 0 c i) | i <- iota 0 k.+1].
Proof. by []. Qed.

Lemma cpk_list_val (k : nat) (c : seq nat) (hc : canon k c) :
  [seq val i | i <- cpk_list k c] = c.
Proof.
case: k hc => [|k'] hc.
  case: hc => [hs _]. case: c hs => //= a l hs.
have hs : size c = k'.+1 by case: hc.
suffices e : map val [seq @inord k' (nth 0 c i) | i <- iota 0 k'.+1]
             = [seq nth 0 c i | i <- iota 0 k'.+1].
  by rewrite cpk_listS e (seq_nth_iota _ _ hs).
apply: (@eq_from_nth _ 0); first by rewrite !size_map !size_iota.
move=> j hj. rewrite !size_map !size_iota in hj.
have hi1 : j < size [seq @inord k' (nth 0 c i) | i <- iota 0 k'.+1]
  by rewrite size_map size_iota.
rewrite (nth_map (inord 0) 0 val hi1).
have hi2 : j < size (iota 0 k'.+1) by rewrite size_iota.
rewrite (nth_map 0 (inord 0) (fun i => inord (nth 0 c i)) hi2).
rewrite (nth_iota 0 0 hj) add0n.
have hlt : nth 0 c j < k'.+1
  by exact: (leq_ltn_trans (canon_nth_le _ _ hc (Ordinal hj)) hj).
rewrite (val_inord_lt _ _ hlt).
rewrite (nth_map 0 0 (fun i => nth 0 c i) hi2) (nth_iota 0 0 hj) add0n.
by [].
Qed.

Lemma cpk_canonb (k : nat) (c : seq nat) (hc : canon k c) :
  canonb k [seq val i | i <- cpk_list k c].
Proof. by rewrite (cpk_list_val _ _ hc); exact: (introT (canonbP _ _) hc). Qed.

Definition cpk (k : nat) (c : seq nat) (hc : canon k c) : Ck k :=
  exist _
    (@Tuple k 'I_k (cpk_list k c) (introT eqP (cpk_size k c)))
    (cpk_canonb _ _ hc).

Lemma cd_cpk (k : nat) (c : seq nat) (hc : canon k c) :
  cd (cpk k c hc) = c.
Proof. by rewrite /cd /= cpk_list_val. Qed.

Lemma cd_inj (k : nat) (x y : Ck k) : cd x = cd y -> x = y.
Proof.
move=> h. apply: val_inj; apply: val_inj. exact: (inj_map val_inj) h.
Qed.

Lemma cd_op (k : nat) (x y : Ck k) : (x == y) = (cd x == cd y).
Proof. by apply/eqP/eqP => [-> //|cdh]; exact: (cd_inj k _ _ cdh). Qed.

Arguments cd_op {k} x y.

Lemma cpk_eq (k : nat) (c : seq nat) (hc : canon k c) (x : Ck k) :
  (cpk k c hc == x) = (c == cd x).
Proof. by rewrite (cd_op (cpk k c hc) x) cd_cpk. Qed.

(** ** Key encoding: positivity and injectivity on canonical codes *)

Lemma foldl_cons_rule (A B : Type) (f : B -> A -> B) (z : B) (x : A)
      (s : seq A) :
  foldl f z (x :: s) = foldl f (f z x) s.
Proof. by []. Qed.

Lemma foldl_key_ge (l : seq nat) (v : N) :
  (v <= foldl (fun w d => (16 * w + N.of_nat d.+1)%N) v l)%N.
Proof.
elim: l v => [|d l IH] v; first exact: N.le_refl.
rewrite foldl_cons_rule.
have hrec := IH (16 * v + N.of_nat d.+1)%N.
have hv : (v <= 16 * v + N.of_nat d.+1)%N by nia.
exact: (N.le_trans _ _ _ hv hrec).
Qed.

Lemma key_pos (k : nat) (c : seq nat) :
  canon k c -> 0 < k -> (0 < key_of c)%N.
Proof.
move=> hc hk. rewrite /key_of.
case: c hc hk => [|d l] hc hk.
- move: hk (proj1 hc) => hk0 hs.
  by rewrite -hs ltnn in hk0.
- have h1 : (0 < N.of_nat d.+1)%N by exact: (of_nat_lt_mono _ _ (ltn0Sn d)).
  have h2 := foldl_key_ge l (N.of_nat d.+1)%N.
  exact: (N.lt_le_trans _ _ _ h1 h2).
Qed.

Lemma key_rcons (c : seq nat) (d : nat) :
  key_of (rcons c d) = (16 * key_of c + N.of_nat d.+1)%N.
Proof. by rewrite /key_of foldl_rcons. Qed.

Lemma key_mod16 (c : seq nat) (d : nat) :
  d < 15 -> key_of (rcons c d) mod 16 = N.of_nat d.+1.
Proof.
move=> hd. rewrite key_rcons.
have e : (16 * key_of c + N.of_nat d.+1 = N.of_nat d.+1 + key_of c * 16)%N
  by nia.
rewrite e N.Div0.mod_add N.mod_small //.
have hlt : d.+1 < 16 by exact: hd.
exact: (of_nat_lt_mono _ _ hlt).
Qed.

Lemma canon_all_lt (k : nat) (c : seq nat) :
  canon k c -> (k <= 15) -> all (fun d => d < 15) c.
Proof.
move=> hc hk. apply/allP => d hd.
have hs : size c = k by case: hc.
have hd' : nth 0 c (index d c) = d by exact: nth_index.
have hidx : index d c < k by rewrite -hs index_mem; exact: hd.
have hnl : nth 0 c (index d c) <= index d c.
  exact: (canon_nth_le _ _ hc (Ordinal hidx)).
rewrite -hd'.
exact: (ltn_leq_trans (leq_ltn_trans hnl hidx) hk).
Qed.

(** injectivity of the key encoding on same-length digit-bounded codes *)
Lemma key_inj (c1 c2 : seq nat) :
  size c1 = size c2 ->
  all (fun d => d < 15) c1 -> all (fun d => d < 15) c2 ->
  key_of c1 = key_of c2 -> c1 = c2.
Proof.
move: c2.
elim/last_ind: c1 => [|l1 d1 IH].
- move=> [|d2 l2] hs ha1 ha2 hk //=.
- elim/last_ind => [|l2 d2 _] hs ha1 ha2; first by rewrite size_rcons in hs.
  move=> hk.
  rewrite all_rcons in ha1; case/andP: ha1 => hal1 hd1.
  rewrite all_rcons in ha2; case/andP: ha2 => hal2 hd2.
  have hsz : size l1 = size l2 by rewrite !size_rcons in hs; case: hs.
  have ed : d1 = d2.
    have e : N.of_nat d1.+1 = N.of_nat d2.+1.
      by rewrite -(@key_mod16 l1 d1 hal1) -(@key_mod16 l2 d2 hal2) hk.
    by case: (Nat2N.inj _ _ e).
  move: hk; rewrite !key_rcons ed => hk.
  have h16 : (16 * key_of l1 = 16 * key_of l2)%N.
    exact: (proj1 (N.add_cancel_r _ _ (N.of_nat d2.+1)) hk).
  have nz : (16 <> 0)%N by discriminate.
  have ek : key_of l1 = key_of l2.
    exact (proj1 (N.mul_cancel_l _ _ 16%N nz) h16).
  have -> : l1 = l2 by exact: IH hsz hd1 hd2 ek.
  by [].
Qed.

Lemma key_inj_canon (k : nat) (c1 c2 : seq nat) :
  (k <= 15) -> canon k c1 -> canon k c2 ->
  key_of c1 = key_of c2 -> c1 = c2.
Proof.
move=> hk hc1 hc2.
apply: key_inj => //.
- by case: hc1 => hs1 _; case: hc2 => hs2 _; rewrite hs1 hs2.
- exact: canon_all_lt hk.
exact: canon_all_lt hk.
Qed.

Lemma pos_of_N_inj (n m : N) :
  (0 < n)%N -> (0 < m)%N -> pos_of_N n = pos_of_N m -> n = m.
Proof. by case: n m => [|p][|q] //= _ _ [->]. Qed.

(** ** PTree flatten and fold algebra *)

(** the entries of a table-tree in left-center-right order *)
Fixpoint flatT (A : Type) (t : PTree.tree A) : seq A :=
  match t with
  | PTree.Leaf => [::]
  | PTree.Node l o r =>
      flatT A l ++ (match o with Some v => [:: v] | None => [::] end)
                ++ flatT A r
  end.
Arguments flatT {A} t.

Lemma pt_fold_flatT (A B : Type) (f : B -> A -> B) (t : PTree.tree A) (b : B) :
  PTree.fold f t b = foldl (fun a v => f a v) b (flatT t).
Proof.
elim: t b => [|l IHl o r IHr] b /=; first by [].
rewrite !foldl_cat. case: o => [v|] /=; by rewrite IHl IHr.
Qed.

Lemma foldlN_big (V : Type) (l : seq V) (χ : V -> N) (z : N) :
  foldl (fun a v => (a + χ v)%N) z l =
  (z + \big[N.add/0%N]_(v <- l) χ v)%N.
Proof.
elim: l z => [|x l IH] z /=; first by rewrite big_nil N.add_0_r.
rewrite big_cons (IH _). nia.
Qed.

Lemma flatT_setLeaf (V : Type) (j : positive) (v0 : V) :
  flatT (PTree.set PTree.Leaf j v0) = [:: v0].
Proof. by elim: j => [j IH|j IH|] //=; rewrite IH ?cats0. Qed.

(** get of a set *)
Lemma pt_get_set (V : Type) (t : PTree.tree V) (j1 j2 : positive) (v : V) :
  PTree.get (PTree.set t j1 v) j2 =
  if Pos.eqb j1 j2 then Some v else PTree.get t j2.
Proof.
move: t j2 v; elim: j1 => [j1 IH|j1 IH|].
- move=> t [j2'|j2'|] v; case: t => [|l o r] //=; try exact: IH; by case: j2'.
- move=> t [j2'|j2'|] v; case: t => [|l o r] //=; try exact: IH; by case: j2'.
- move=> t [j2'|j2'|] v; case: t => [|l o r] //=; by case: j2'.
Qed.

(** ** Well-formed tables: canonical codes stored at their key *)

Definition wfT (k : nat) (t : table) : Prop :=
  (forall j v, PTree.get t j = Some v -> canon k v.1) /\
  (forall j v, PTree.get t j = Some v -> pos_of_N (key_of v.1) = j).

Lemma wfT_Leaf (k : nat) : wfT k PTree.Leaf.
Proof. by split=> j [c' w']; case: j. Qed.

Lemma wfT_set (k : nat) (t : table) (c : seq nat) (w : N) :
  canon k c -> wfT k t -> wfT k (PTree.set t (pos_of_N (key_of c)) (c, w)).
Proof.
move=> hc [h1 h2]; split=> j [c' w']; rewrite pt_get_set.
- case heq: (Pos.eqb _ _); last by move=> h; exact: (h1 _ _ h).
  by case=> [[<- <-]].
- case heq: (Pos.eqb _ _); last by move=> h; exact: (h2 _ _ h).
  move/Pos.eqb_eq: heq => <-. by case=> [[<- <-]].
Qed.

Lemma wfT_tadd (k : nat) (t : table) (c : seq nat) (w : N) :
  canon k c -> wfT k t -> wfT k (tadd t c w).
Proof.
move=> hc ht. rewrite /tadd /=.
case: (PTree.get t _) => [[c0 w0]|]; exact: wfT_set hc ht.
Qed.

(** entry codes of a flattened table *)
Lemma flatT_get (t : table) (v : seq nat * N) :
  v \in flatT t -> exists j : positive, PTree.get t j = Some v.
Proof.
elim: t => [|l IHl o r IHr] //=.
rewrite !mem_cat => /orP [hl|hor].
- by move: (IHl hl) => [j hj]; exists (xO j).
- move: hor => /orP [ho|hr].
  + case: o ho => [w|] ho2; last by case: ho2.
    rewrite mem_seq1 in ho2. move/eqP: ho2 => ->. by exists xH.
  + by move: (IHr hr) => [j hj]; exists (xI j).
Qed.

Lemma entry_canon (k : nat) (t : table) (v : seq nat * N) :
  wfT k t -> v \in flatT t -> canon k v.1.
Proof.
move=> [h1 _] hv. move: (flatT_get t v hv) => [j hj]. exact: (h1 _ _ hj).
Qed.

(** ** foldψ: mass-weighted code functions over a table *)

Definition foldψ (ψ : seq nat -> N) (t : table) : N :=
  \big[N.add/0%N]_(v <- flatT t) (ψ v.1 * v.2)%N.

Lemma foldψ_flatT (ψ : seq nat -> N) (t : table) :
  foldψ ψ t = \big[N.add/0%N]_(v <- flatT t) (ψ v.1 * v.2)%N.
Proof. by []. Qed.

Lemma foldψ_ext (t : table) (ψ1 ψ2 : seq nat -> N) :
  (forall v, v \in flatT t -> ψ1 v.1 = ψ2 v.1) ->
  foldψ ψ1 t = foldψ ψ2 t.
Proof.
move=> h. rewrite /foldψ !big_seq. apply: eq_bigr => v hv.
by rewrite (h v hv).
Qed.

(** the foldψ-value of a canonical code *)
Definition vval (t : table) (c : seq nat) : N :=
  foldψ (fun q => if q == c then 1%N else 0%N) t.

Lemma vval_flatT (t : table) (c : seq nat) :
  vval t c = \big[N.add/0%N]_(v <- flatT t)
    (if v.1 == c then v.2 else 0%N).
Proof.
rewrite /vval /foldψ big_seq [in RHS]big_seq.
apply: eq_bigr => v hv. by case: (v.1 == c); rewrite ?N.mul_1_l ?N.mul_0_l.
Qed.

(** off-support codes have zero value *)
Lemma vval0 (t : table) (c : seq nat) :
  (forall v, v \in flatT t -> v.1 != c) -> vval t c = 0%N.
Proof.
move=> h. rewrite vval_flatT big_seq.
apply: big1 => v hv. by rewrite (negbTE (h v hv)).
Qed.

(** accounting for a set-node (subtraction-free) *)
Lemma big_flatT_set (V : Type) (χ : V -> N) (t : PTree.tree V)
      (j : positive) (v0 : V) :
  (\big[N.add/0%N]_(v <- flatT (PTree.set t j v0)) χ v
   + (match PTree.get t j with Some v => χ v | None => 0%N end))%N =
  (\big[N.add/0%N]_(v <- flatT t) χ v + χ v0)%N.
Proof.
elim: t j => [|l IHl o r IHr] [j'|j'|] /=;
  rewrite ?flatT_setLeaf ?big_cat ?big_cons ?big_nil; try by cbn; nia.
- move: (IHr j') => h. case: o => [v|] /=;
  rewrite ?big_cons ?big_nil; cbn; nia.
- move: (IHl j') => h. case: o => [v|] /=;
  rewrite ?big_cons ?big_nil; cbn; nia.
- case: o => [v|] /=; rewrite ?big_cons ?big_nil; cbn; nia.
Qed.

Lemma tadd_foldψ (k : nat) (c : seq nat) (w : N) (t : table)
      (ψ : seq nat -> N) :
  (0 < k) -> (k <= 15) -> canon k c -> wfT k t ->
  foldψ ψ (tadd t c w) = (foldψ ψ t + ψ c * w)%N.
Proof.
move=> hk0 hk15 hc ht. rewrite /tadd /=.
set pk := pos_of_N (key_of c).
case Hg: (PTree.get t pk) => [[c0 w0]|].
- have hc0 : canon k c0 by move: (proj1 ht _ _ Hg).
  have hpk : pos_of_N (key_of c0) = pk by move: (proj2 ht _ _ Hg).
  have ec0 : c0 = c.
    apply: (@key_inj_canon k c0 c hk15 hc0 hc).
    apply: (@pos_of_N_inj (key_of c0) (key_of c)).
    + exact: key_pos hc0 hk0.
    + exact: key_pos hc hk0.
    by rewrite /pk hpk.
  move: (big_flatT_set _ (fun v => (ψ v.1 * v.2)%N) t pk (c, (w0 + w)%N)) => h.
  rewrite Hg ec0 in h. simpl in h.
  rewrite /foldψ. nia.
- move: (big_flatT_set _ (fun v => (ψ v.1 * v.2)%N) t pk (c, w)) => h.
  rewrite Hg in h. simpl in h.
  rewrite /foldψ. nia.
Qed.

(** ** Gadget-state merges and the one-entry successor potential *)

(** state-dependent class merge of the gadget G_14 at placement
    (ga, gb, gc); index order: 0 = abc, 1 = a|bc, 2 = ab|c, 3 = ac|b,
    4 = a|b|c *)
Definition hmerge (p : seq nat) (ga gb gc : nat) (σ : nat) : seq nat :=
  match σ with
  | 1 => pmerge p gb gc
  | 2 => pmerge p ga gb
  | 3 => pmerge p ga gc
  | 0 => pmerge (pmerge p ga gb) ga gc
  | _ => p
  end.

(** the tadd order inside [wz_add] (last insert = state 0) *)
Definition states5 : seq nat := [:: 4; 1; 2; 3; 0].

Lemma canon_hmerge (c : seq nat) (ga gb gc σ : nat) :
  canon 10 c -> canon 10 (hmerge c ga gb gc σ).
Proof.
move=> hc. case: σ => [|[|[|[|σ']]]] /=.
- by apply: canon_pmerge; apply: canon_pmerge; exact: hc.
- by apply: canon_pmerge; exact: hc.
- by apply: canon_pmerge; exact: hc.
- by apply: canon_pmerge; exact: hc.
- exact: hc.
Qed.

(** one entry's successor potential: what one table entry (p ↦ wt)
    contributes to code functions after one gadget step *)
Definition pot (ψ : seq nat -> N) (ga gb gc : nat) (p : seq nat) : N :=
  \big[N.add/0%N]_(σ <- states5) (ψ (hmerge p ga gb gc σ) * massN σ)%N.

Lemma states5_uniq : uniq states5.
Proof. by []. Qed.

Lemma istate_mem_states5 (j : 'I_6) (A : {set 'I_27}) :
  istate j A \in states5.
Proof.
move: (istate_lt5 j A).
case: (istate j A) => [|[|[|[|[|δ']]]]] //=.
Qed.

(** [W14] as state-indexed masses *)
Lemma W14m : W14 = (massN 0, massN 1, massN 2, massN 3, massN 4)%N.
Proof. by []. Qed.

Lemma foldψ_Leaf (ψ : seq nat -> N) : foldψ ψ PTree.Leaf = 0%N.
Proof. by cbn; apply: big_nil. Qed.

(** the five weighted inserts of one entry (order as in [wz_add]) *)
Definition wzentry (ga gb gc : nat) (acc : table) (v : seq nat * N)
  : table :=
  tadd
  (tadd
   (tadd
    (tadd
     (tadd acc v.1 (v.2 * massN 4)%N) (pmerge v.1 gb gc) (v.2 * massN 1)%N)
    (pmerge v.1 ga gb) (v.2 * massN 2)%N)
   (pmerge v.1 ga gc) (v.2 * massN 3)%N)
  (pmerge (pmerge v.1 ga gb) ga gc) (v.2 * massN 0)%N.

Lemma wz_add_foldl (t : table) (ga gb gc : nat) :
  wz_add t ga gb gc W14 = foldl (wzentry ga gb gc) PTree.Leaf (flatT t).
Proof. by rewrite W14m /wz_add /tfold pt_fold_flatT. Qed.

(** foldψ of one entry's five inserts *)
Lemma wzentry_foldψ (ga gb gc : nat) (acc : table) (v : seq nat * N)
      (ψ : seq nat -> N) :
  wfT 10 acc -> canon 10 v.1 ->
  foldψ ψ (wzentry ga gb gc acc v) =
  (foldψ ψ acc + v.2 * pot ψ ga gb gc v.1)%N.
Proof.
move=> hwf hc. rewrite /wzentry /=.
have k1 : 0 < 10 by [].
have k2 : 10 <= 15 by [].
have cpm1 : canon 10 (pmerge v.1 gb gc) by apply: canon_pmerge; exact: hc.
have cpm2 : canon 10 (pmerge v.1 ga gb) by apply: canon_pmerge; exact: hc.
have cpm3 : canon 10 (pmerge v.1 ga gc) by apply: canon_pmerge; exact: hc.
have cpm0 : canon 10 (pmerge (pmerge v.1 ga gb) ga gc).
  by apply: canon_pmerge; apply: canon_pmerge; exact: hc.
have wf4 : wfT 10 (tadd acc v.1 (v.2 * massN 4)%N)
  by exact: (wfT_tadd _ _ _ _ hc hwf).
have wf1 : wfT 10 (tadd (tadd acc v.1 (v.2 * massN 4)%N)
                          (pmerge v.1 gb gc) (v.2 * massN 1)%N)
  by exact: (wfT_tadd _ _ _ _ cpm1 wf4).
have wf2 : wfT 10 (tadd (tadd (tadd acc v.1 (v.2 * massN 4)%N)
     (pmerge v.1 gb gc) (v.2 * massN 1)%N)
     (pmerge v.1 ga gb) (v.2 * massN 2)%N)
  by exact: (wfT_tadd _ _ _ _ cpm2 wf1).
have wf3 : wfT 10 (tadd (tadd (tadd (tadd acc v.1 (v.2 * massN 4)%N)
     (pmerge v.1 gb gc) (v.2 * massN 1)%N)
     (pmerge v.1 ga gb) (v.2 * massN 2)%N)
     (pmerge v.1 ga gc) (v.2 * massN 3)%N)
  by exact: (wfT_tadd _ _ _ _ cpm3 wf2).
rewrite (tadd_foldψ _ _ _ _ _ k1 k2 cpm0 wf3).
rewrite (tadd_foldψ _ _ _ _ _ k1 k2 cpm3 wf2).
rewrite (tadd_foldψ _ _ _ _ _ k1 k2 cpm2 wf1).
rewrite (tadd_foldψ _ _ _ _ _ k1 k2 cpm1 wf4).
rewrite (tadd_foldψ _ _ _ _ _ k1 k2 hc hwf).
rewrite /pot !big_cons big_nil /=. nia.
Qed.

(** wfT is preserved by one entry's inserts *)
Lemma wzentry_wf (ga gb gc : nat) (acc : table) (v : seq nat * N) :
  wfT 10 acc -> canon 10 v.1 -> wfT 10 (wzentry ga gb gc acc v).
Proof.
move=> hwf hc.
have cpm1 : canon 10 (pmerge v.1 gb gc)
  by apply: canon_pmerge; exact: hc.
have cpm2 : canon 10 (pmerge v.1 ga gb)
  by apply: canon_pmerge; exact: hc.
have cpm3 : canon 10 (pmerge v.1 ga gc)
  by apply: canon_pmerge; exact: hc.
have cpm0 : canon 10 (pmerge (pmerge v.1 ga gb) ga gc).
  by apply: canon_pmerge; apply: canon_pmerge; exact: hc.
rewrite /wzentry.
apply: (wfT_tadd _ _ _ _ cpm0).
apply: (wfT_tadd _ _ _ _ cpm3).
apply: (wfT_tadd _ _ _ _ cpm2).
apply: (wfT_tadd _ _ _ _ cpm1).
exact: (wfT_tadd _ _ _ _ hc hwf).
Qed.

(** chains of weighted inserts over a list of entries *)
Lemma wzchain_wf (ga gb gc : nat) (l : seq (seq nat * N)) (acc : table) :
  wfT 10 acc -> (forall v, v \in l -> canon 10 v.1) ->
  wfT 10 (foldl (wzentry ga gb gc) acc l).
Proof.
elim: l acc => [|v l IH] acc hwf //= hc.
apply: IH => [|u hu].
- exact: wzentry_wf hwf (hc _ (mem_head _ _)).
- by apply: hc; rewrite inE hu orbT.
Qed.

Lemma wzchain_foldψ (ga gb gc : nat) (l : seq (seq nat * N))
      (acc : table) (ψ : seq nat -> N) :
  wfT 10 acc -> (forall v, v \in l -> canon 10 v.1) ->
  foldψ ψ (foldl (wzentry ga gb gc) acc l) =
  (foldψ ψ acc + \big[N.add/0%N]_(v <- l) (v.2 * pot ψ ga gb gc v.1)%N)%N.
Proof.
elim: l acc => [|v l IH] acc hwf /=;
  first by move=> _; rewrite big_nil N.add_0_r.
move=> hc.
have hcv : canon 10 v.1 by apply: hc; exact: mem_head.
have hwf' : wfT 10 (wzentry ga gb gc acc v)
  by exact: wzentry_wf hwf hcv.
have hcl : forall u, u \in l -> canon 10 u.1.
  by move=> u hu; apply: hc; rewrite inE hu orbT.
rewrite (IH _ hwf' hcl).
rewrite (wzentry_foldψ _ _ _ _ _ _ hwf hcv).
rewrite big_cons. nia.
Qed.

(** one gadget step on a whole table *)
Lemma wz_add_foldψ (t : table) (ga gb gc : nat) (ψ : seq nat -> N) :
  wfT 10 t ->
  foldψ ψ (wz_add t ga gb gc W14) =
  \big[N.add/0%N]_(v <- flatT t) (v.2 * pot ψ ga gb gc v.1)%N.
Proof.
move=> hwf. rewrite wz_add_foldl.
have hcan : forall v, v \in flatT t -> canon 10 v.1.
  by move=> v hv; exact: entry_canon hwf hv.
by rewrite (wzchain_foldψ _ _ _ _ _ _ (wfT_Leaf 10) hcan)
            foldψ_Leaf N.add_0_l.
Qed.

(** wfT is preserved by one gadget step *)
Lemma wz_add_wf (t : table) (ga gb gc : nat) :
  wfT 10 t -> wfT 10 (wz_add t ga gb gc W14).
Proof.
move=> hwf. rewrite wz_add_foldl.
apply: wzchain_wf; first exact: wfT_Leaf.
by move=> v hv; exact: entry_canon hwf hv.
Qed.

(** ** Fan trees: etrees annotated with gadget placements *)

Inductive ftree : Type :=
| FLeaf (ga gb gc goff : nat) (j : 'I_6)
| FNode (l r : ftree).

Fixpoint etree_of (t : ftree) : etree :=
  match t with
  | FLeaf a b c o _ => Leaf (fan_edges a b c o)
  | FNode l r => Node (etree_of l) (etree_of r)
  end.

Definition ftG82 : ftree :=
  FNode (FLeaf 1 0 2 10 (inord 0))
  (FNode (FLeaf 1 3 4 22 (inord 1))
  (FNode (FLeaf 6 4 5 34 (inord 2))
  (FNode (FLeaf 6 3 7 46 (inord 3))
  (FNode (FLeaf 8 2 5 58 (inord 4))
        (FLeaf 8 7 9 70 (inord 5)))))).

Lemma etree_ftG82 : etree_of ftG82 = tG82.
Proof. by []. Qed.

(** the dynamic program folded over a fan tree *)
Fixpoint wzseq (t : ftree) (t0 : table) : table :=
  match t with
  | FLeaf a b c o _ => wz_add t0 a b c W14
  | FNode l r => wzseq r (wzseq l t0)
  end.

Lemma wzseq_wf (t : ftree) (t0 : table) :
  wfT 10 t0 -> wfT 10 (wzseq t t0).
Proof.
elim: t t0 => [a b c o j|l IHl r IHr] t0 hwf /=.
- exact: wz_add_wf hwf.
- apply: IHr. apply: IHl. exact: hwf.
Qed.

(** the initial discrete code is canonical *)
Lemma find_scls_iota (k : nat) (i : 'I_k) :
  find (fun j : 'I_k => scls (iota 0 k) i j) (enum 'I_k) = i.
Proof.
have hsimpl (j : 'I_k) : scls (iota 0 k) i j = pred1 i j.
  by rewrite /scls (nth_iota 0 0 (ltn_ord i)) (nth_iota 0 0 (ltn_ord j))
             !add0n eq_sym.
rewrite (eq_find hsimpl (enum 'I_k)).
exact: index_enum_ord.
Qed.

Lemma canon_iota (k : nat) : canon k (iota 0 k).
Proof.
split; first by rewrite size_iota.
move=> i. rewrite (nth_iota 0 0 (ltn_ord i)) add0n.
by rewrite find_scls_iota.
Qed.

Lemma canon_disc10 : canon 10 disc10.
Proof. exact: (canon_iota 10). Qed.

Lemma wfT_dp0 : wfT 10 (tadd PTree.Leaf disc10 1%N).
Proof. exact: (wfT_tadd _ _ _ _ canon_disc10 (wfT_Leaf 10)). Qed.

Lemma wfT_outer : wfT 10 outer_dp.
Proof.
rewrite /outer_dp /dp6 /dp5 /dp4 /dp3 /dp2 /dp1 /dp0.
do 6 apply: wz_add_wf.
exact: wfT_dp0.
Qed.

(** ** Counting by partition into code fibers *)

(** generic: partition a set-count by a code with values in a list *)
Lemma card_group_l (I : finType) (T : eqType) (g : I -> T)
      (Q : I -> bool) (classes : seq T) :
  uniq classes -> (forall x, Q x -> g x \in classes) ->
  #|[set x : I | Q x]|
  = \sum_(C <- classes) #|[set x : I | (g x == C) && Q x]|.
Proof.
elim: classes Q => [|C0 r IH] Q //=.
  move=> _ hsup. rewrite big_nil.
  have -> : [set x : I | Q x] = set0.
    apply/setP => x. rewrite !inE.
    case hx: (Q x) => //=. by move: (hsup _ hx); rewrite in_nil.
  by rewrite cards0.
case/andP => hC0 hu hsup.
move: (cardID [set x : I | g x == C0] [set x : I | Q x]) => hID.
have hcards : #|[set x : I | Q x]|
            = #|[set x : I | (g x == C0) && Q x]| +
              #|[set x : I | (g x != C0) && Q x]|.
  by rewrite -hID; congr (_ + _)%nat; apply: eq_card => x; rewrite !inE andbC.
rewrite hcards big_cons. congr (_ + _)%nat.
rewrite (IH (fun x => (g x != C0) && Q x) hu).
- move=> x /andP [hn hq]. move: (hsup _ hq). rewrite inE => /orP [hC|hr].
  + by move/eqP: hC hn => ->; rewrite eqxx.
  + exact: hr.
- rewrite !big_seq. apply: eq_bigr => C hrC.
  apply: eq_card => x. rewrite !inE.
  case hx: (g x == C); last by rewrite !andFb.
  case hq: (Q x); last by rewrite !andbF.
  have hne : g x != C0.
    apply/negP => habs.
    move/eqP: habs => hge. move/eqP: hx => hcc.
    have eqC : C = C0 by rewrite -hcc; exact: hge.
    rewrite eqC in hrC. move: hC0 => /negbTE hF. by rewrite hrC in hF.
  by rewrite hne.
Qed.

(** code into the five gadget states *)
Definition gok (ga gb gc goff : nat) : Prop := True.

Lemma states5_lt5 (δ : nat) : δ \in states5 -> δ < 5.
Proof. by case: δ => [|[|[|[|[|δ']]]]] //=. Qed.

(** fibers of the gadget state have the assumed masses *)
Lemma card_gstate_fib (j : 'I_6) (Q : nat -> bool) :
  #|[set A : {set 'I_27} | Q (istate j A)]|
  = \sum_(δ <- states5 | Q δ) nth 0 gnmass δ.
Proof.
have hsup : forall A : {set 'I_27},
  Q (istate j A) -> istate j A \in states5.
  by move=> A _; exact: istate_mem_states5 j A.
have := card_group_l _ _ (fun A : {set 'I_27} => istate j A)
        (fun A => Q (istate j A)) states5 states5_uniq hsup.
move=> ->. rewrite [RHS]big_mkcond.
rewrite big_seq [RHS]big_seq. apply: eq_bigr => δ hd.
case hq: (Q δ) => /=.
- rewrite -(fan_mass j δ (states5_lt5 _ hd)).
  apply: eq_card => A. rewrite !inE.
  case hA: (istate j A == δ) => //=.
  by rewrite (eqP hA) hq.
- have -> : [set A : {set 'I_27} |
               (istate j A == δ) && Q (istate j A)]
            = set0.
    apply/setP => A. rewrite !inE.
    case hA: (istate j A == δ) => //=.
    by rewrite (eqP hA) hq.
  by rewrite cards0.
Qed.

(** ** Code of a product assignment over a fan tree *)

Fixpoint tcode (t : ftree) (c0 : seq nat) {struct t}
  : tprod (etree_of t) -> seq nat :=
  match t return tprod (etree_of t) -> seq nat with
  | FLeaf a b c o j =>
      fun A =>
        hmerge c0 a b c (istate j (cast_ord_set (size_fan a b c o) A))
  | FNode l r => fun p => tcode r (tcode l c0 p.1) p.2
  end.

Lemma canon_tcode (t : ftree) (c0 : seq nat) (p : tprod (etree_of t)) :
  canon 10 c0 -> canon 10 (tcode t c0 p).
Proof.
elim: t c0 p => [a b c o j|l IHl r IHr] c0 p hc /=.
- exact: canon_hmerge hc.
- apply: IHr. apply: IHl. exact: hc.
Qed.

(** combinatorial count of assignments reaching a final code *)
Definition tcount (t : ftree) (q c : seq nat) : nat :=
  #|[set S : {set 'I_(size (tflatten (etree_of t)))} |
       tcode t q (tsplit (etree_of t) S) == c]|.

(** every canonical seq-nat code appears in the Ck enumeration *)
Lemma cd_mem_enum (k : nat) (c : seq nat) (hc : canon k c) :
  c \in [seq cd x | x <- enum {: Ck k}].
Proof.
have hx : cpk k c hc \in enum {: Ck k} by rewrite mem_enum inE.
have := map_f (fun x : {: Ck k} => cd x) hx. by rewrite cd_cpk.
Qed.

(** card is invariant under ordinal casts *)
Lemma card_cast_pred (n n' : nat) (e : n = n') (P : {set 'I_n'} -> bool) :
  #|[set A : {set 'I_n} | P (cast_ord_set e A)]|
  = #|[set A : {set 'I_n'} | P A]|.
Proof.
rewrite -(card_image (can_inj (cast_ord_setK n n' e))).
apply: eq_card => B. rewrite inE.
apply/imageP/idP => [[A hA ->]|hB].
- by rewrite inE in hA; exact: hA.
- exists (cast_ord_set (esym e) B).
  + by rewrite inE (cast_ord_setKV n n' e); exact: hB.
  + by rewrite (cast_ord_setKV n n' e).
Qed.

(** the intermediate-code decomposition of a node count *)
Lemma tcount_Node (l r : ftree) (q c : seq nat) :
  canon 10 q ->
  tcount (FNode l r) q c =
  \sum_(qc : {: Ck 10}) (tcount l q (cd qc) * tcount r (cd qc) c)%nat.
Proof.
move=> hq. rewrite /tcount.
have tset :
  [set S : {set 'I_(size (tflatten (etree_of (FNode l r))))} |
     tcode (FNode l r) q (tsplit (etree_of (FNode l r)) S) == c] =
  [set S : {set 'I_(size (tflatten (etree_of (FNode l r))))} |
     tcode r (tcode l q (tsplit (etree_of l) (setL (cast_ord_set
       (size_cat (tflatten (etree_of l)) (tflatten (etree_of r))) S))))
       (tsplit (etree_of r) (setR (cast_ord_set
       (size_cat (tflatten (etree_of l)) (tflatten (etree_of r))) S))) == c].
  by apply/setP => S; rewrite !inE /=.
rewrite tset.
rewrite -[size (tflatten (etree_of (FNode l r)))]/
         (size (tflatten (etree_of l) ++ tflatten (etree_of r))).
rewrite (card_cast _ _
        (size_cat (tflatten (etree_of l)) (tflatten (etree_of r)))
        (fun X : {set 'I_(size (tflatten (etree_of l)) +
                          size (tflatten (etree_of r)))} =>
           tcode r (tcode l q (tsplit (etree_of l) (setL X)))
                   (tsplit (etree_of r) (setR X)) == c)).
rewrite (card_split _ _
        (fun (A : {set 'I_(size (tflatten (etree_of l)))})
             (B : {set 'I_(size (tflatten (etree_of r)))}) =>
           tcode r (tcode l q (tsplit (etree_of l) A))
                   (tsplit (etree_of r) B) == c)).
have hcl : uniq [seq cd x | x <- enum {: Ck 10}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
have hsup : forall p : {set 'I_(size (tflatten (etree_of l)))} *
                        {set 'I_(size (tflatten (etree_of r)))},
  (tcode r (tcode l q (tsplit (etree_of l) p.1))
           (tsplit (etree_of r) p.2) == c) ->
  tcode l q (tsplit (etree_of l) p.1) \in [seq cd x | x <- enum {: Ck 10}].
  by move=> p _; exact: cd_mem_enum (canon_tcode _ _ _ hq).
have := card_group_l _ _
        (fun p : {set 'I_(size (tflatten (etree_of l)))} *
                  {set 'I_(size (tflatten (etree_of r)))} =>
           tcode l q (tsplit (etree_of l) p.1))
        (fun p => tcode r (tcode l q (tsplit (etree_of l) p.1))
                          (tsplit (etree_of r) p.2) == c)
        [seq cd x | x <- enum {: Ck 10}] hcl hsup.
move=> ->.
rewrite big_map big_enum. apply: eq_bigr => qc _.
have setXQ :
  [set p : {set 'I_(size (tflatten (etree_of l)))} *
            {set 'I_(size (tflatten (etree_of r)))} |
     (tcode l q (tsplit (etree_of l) p.1) == cd qc) &&
     (tcode r (tcode l q (tsplit (etree_of l) p.1))
              (tsplit (etree_of r) p.2) == c)] =
  setX [set A : {set 'I_(size (tflatten (etree_of l)))} |
         tcode l q (tsplit (etree_of l) A) == cd qc]
       [set B : {set 'I_(size (tflatten (etree_of r)))} |
         tcode r (cd qc) (tsplit (etree_of r) B) == c].
  apply/setP => -[A B]. rewrite !inE /=.
  case hA: (tcode l q (tsplit (etree_of l) A) == cd qc) => //=.
  by rewrite (eqP hA).
rewrite setXQ cardsX.
by rewrite -/(tcount l q (cd qc)) -/(tcount r (cd qc) c).
Qed.

(** mass of a leaf count, state by state *)
Lemma tcount_Leaf (a b c o : nat) (j : 'I_6) (q c0 : seq nat) :
  tcount (FLeaf a b c o j) q c0
  = \sum_(σ <- states5 | hmerge q a b c σ == c0) nth 0 gnmass σ.
Proof.
rewrite /tcount /=.
rewrite (card_cast_pred _ _ (size_fan a b c o)
          (fun S => (hmerge q a b c (istate j S) == c0))).
exact: (card_gstate_fib j (fun σ => hmerge q a b c σ == c0)).
Qed.

(** the transfer potential of a tree: total weighted count of
    assignments sending code [q] to each canonical code, weighted by
    [G] on the target *)
Definition tpot (t : ftree) (G : seq nat -> N) (q : seq nat) : N :=
  \big[N.add/0%N]_(qc : {: Ck 10})
    (N.of_nat (tcount t q (cd qc)) * G (cd qc))%N.

(** the leaf potential agrees with the five-state [pot] *)
Lemma tpot_Leaf (a b c o : nat) (j : 'I_6) (G : seq nat -> N)
    (q : seq nat) :
  canon 10 q ->
  tpot (FLeaf a b c o j) G q = pot G a b c q.
Proof.
move=> hq. rewrite /tpot.
have step : (\big[N.add/0%N]_(qc : {: Ck 10})
    (N.of_nat (tcount (FLeaf a b c o j) q (cd qc)) * G (cd qc)))%N
  = (\big[N.add/0%N]_(qc : {: Ck 10})
     \big[N.add/0%N]_(σ <- states5 | hmerge q a b c σ == cd qc)
       (massN σ * G (cd qc)))%N.
  apply: eq_bigr => qc _.
  rewrite (tcount_Leaf a b c o j q (cd qc)) N2N_sum big_distrlN.
  apply: eq_bigr => σ _.
  by rewrite gnmassN.
rewrite step (exchange_big_dep xpredT (fun _ _ _ _ => isT)) /pot.
apply: eq_bigr => σ _.
have hcσ : canon 10 (hmerge q a b c σ) by exact: canon_hmerge hq.
have hclean : (fun qc : {: Ck 10} =>
                 xpredT qc && (hmerge q a b c σ == cd qc))
              =1 (fun qc : {: Ck 10} => hmerge q a b c σ == cd qc).
  by move=> qc.
have hpc : (fun qc => hmerge q a b c σ == cd qc)
           =1 pred1 (cpk 10 (hmerge q a b c σ) hcσ).
  move=> qc.
  case hb1: (hmerge q a b c σ == cd qc);
    case hb2: (qc == cpk 10 (hmerge q a b c σ) hcσ) => //=.
  - move: hb2. rewrite (cd_op qc (cpk 10 (hmerge q a b c σ) hcσ))
                       cd_cpk (eqP hb1) eqxx. by [].
  - move: hb2. rewrite (cd_op qc (cpk 10 (hmerge q a b c σ) hcσ)) cd_cpk.
    move/eqP => e. move: hb1. rewrite e eqxx. by [].
rewrite (eq_bigl _ _ hclean) (big_pred1 _ hpc) cd_cpk.
exact: N.mul_comm.
Qed.

(** the node potential is the composition of the two branch
    potentials *)
Lemma tpot_Node (l r : ftree) (G : seq nat -> N) (q : seq nat) :
  canon 10 q ->
  tpot (FNode l r) G q = tpot l (fun m => tpot r G m) q.
Proof.
move=> hq. rewrite /tpot.
have step : (\big[N.add/0%N]_(qc : {: Ck 10})
    (N.of_nat (tcount (FNode l r) q (cd qc)) * G (cd qc)))%N
  = (\big[N.add/0%N]_(qc : {: Ck 10})
     \big[N.add/0%N]_(qm : {: Ck 10})
       ((N.of_nat (tcount l q (cd qm)) *
         N.of_nat (tcount r (cd qm) (cd qc)))%N * G (cd qc)))%N.
  apply: eq_bigr => qc _.
  rewrite (tcount_Node l r q (cd qc) hq) N2N_sumF big_distrlN.
  apply: eq_bigr => qm _. by rewrite Nat2N.inj_mul.
rewrite step (exchange_big_dep xpredT (fun _ _ _ _ => isT)).
apply: eq_bigr => qm _.
rewrite [RHS]big_distrrN.
apply: eq_big => [|i _].
- by [].
- by rewrite N.mul_assoc.
Qed.

(** transfer of the indicator weight: the potential of the
    c-indicator at [q] is the count reaching [c] *)
Lemma tpot_val (t : ftree) (q c : seq nat) :
  canon 10 c ->
  tpot t (fun q0 => if q0 == c then 1%N else 0%N) q
  = N.of_nat (tcount t q c).
Proof.
move=> hc. rewrite /tpot.
have htmp : (\big[N.add/0%N]_(qc : {: Ck 10})
    (N.of_nat (tcount t q (cd qc)) *
     (if cd qc == c then 1%N else 0%N)))%N
  = (\big[N.add/0%N]_(qc : {: Ck 10} | cd qc == c)
     N.of_nat (tcount t q (cd qc)))%N.
  rewrite [RHS]big_mkcond. apply: eq_bigr => qc _.
  by case: (cd qc == c) => /=; rewrite ?N.mul_1_r ?N.mul_0_r.
have hpc : (fun qc => cd qc == c) =1 pred1 (cpk 10 c hc).
  move=> qc.
  case hb1: (cd qc == c); case hb2: (qc == cpk 10 c hc) => //=.
  - move: hb2. rewrite (cd_op qc (cpk 10 c hc)) cd_cpk (eqP hb1) eqxx.
    by [].
  - move: hb2. rewrite (cd_op qc (cpk 10 c hc)) cd_cpk.
    move/eqP => e. move: hb1. rewrite e eqxx. by [].
rewrite htmp (big_pred1 (cpk 10 c hc) hpc).
by rewrite cd_cpk.
Qed.

(** the foldψ semantics of the DP over a fan tree *)
Lemma tcode_foldψ (t : ftree) (T0 : table) (ψ : seq nat -> N) :
  wfT 10 T0 ->
  foldψ ψ (wzseq t T0) =
  \big[N.add/0%N]_(v <- flatT T0) (v.2 * tpot t ψ v.1)%N.
Proof.
elim: t T0 ψ => [a b c o j|l IHl r IHr] T0 ψ hwf /=.
- rewrite (wz_add_foldψ _ _ _ _ _ hwf).
  rewrite big_seq [in RHS]big_seq. apply: eq_bigr => v hv.
  by rewrite -(tpot_Leaf a b c o j ψ v.1 (entry_canon 10 T0 v hwf hv)).
- rewrite (IHr (wzseq l T0) ψ (wzseq_wf _ _ hwf)).
  have hf : (\big[N.add/0%N]_(w <- flatT (wzseq l T0))
              (w.2 * tpot r ψ w.1))%N
          = foldψ (fun m => tpot r ψ m) (wzseq l T0).
    rewrite /foldψ. apply: eq_bigr => w _. exact: N.mul_comm.
  rewrite hf (IHl T0 (fun m => tpot r ψ m) hwf).
  rewrite big_seq [in RHS]big_seq. apply: eq_bigr => v hv.
  by rewrite (tpot_Node l r ψ v.1 (entry_canon 10 T0 v hwf hv)).
Qed.

(** the master identity: the DP value at [c] equals the weighted
    count of product assignments reaching [c] *)
Lemma tcode_mass (t : ftree) (T0 : table) (c : seq nat) :
  wfT 10 T0 -> canon 10 c ->
  vval (wzseq t T0) c =
  \big[N.add/0%N]_(v <- flatT T0) (v.2 * N.of_nat (tcount t v.1 c))%N.
Proof.
move=> hwf hc. rewrite /vval (tcode_foldψ t T0 _ hwf).
apply: eq_bigr => v _.
have -> : tpot t (fun q => if q == c then 1%N else 0%N) v.1
          = N.of_nat (tcount t v.1 c) by exact: tpot_val.
by [].
Qed.

(** filtered mass of one code in a table *)
Lemma vval_filter (t : table) (c : seq nat) :
  (\big[N.add/0%N]_(v <- flatT t | v.1 == c) v.2)%N = vval t c.
Proof. by rewrite vval_flatT -[RHS]big_mkcond. Qed.

(** sum over a list, partitioned by a key into a class list *)
Lemma big_class_seq (I : eqType) (T : eqType) (r : seq I)
      (key : I -> T) (classes : seq T) (F : I -> N) (Q : pred I) :
  uniq classes ->
  (forall v, Q v -> key v \in classes) ->
  (\big[N.add/0%N]_(v <- r | Q v) F v)%N =
  (\big[N.add/0%N]_(C <- classes)
    \big[N.add/0%N]_(v <- r | Q v && (key v == C)) F v)%N.
Proof.
elim: classes Q => [|C0 cs IH] Q //=.
  move=> _ hsup.
  have hq0 : Q =1 xpred0.
    move=> v. case hQ: (Q v) => //=.
    by move: (hsup _ hQ); rewrite in_nil.
  by rewrite (eq_bigl _ _ hq0) big_pred0_eq big_nil.
case/andP => hC0 hu hsup.
rewrite (bigID (fun v => key v == C0) _ _) big_cons.
congr (_ + _)%N.
rewrite (IH (fun v => Q v && (key v != C0)) hu).
- move=> v /andP [hQ hne]. move: (hsup _ hQ). rewrite inE => /orP [hC|hCs].
  + by move/eqP: hC hne => ->; rewrite eqxx.
  + exact: hCs.
- rewrite big_seq [in RHS]big_seq. apply: eq_bigr => C hC.
apply: eq_bigl => v.
case hkC: (key v == C) => /=; last by rewrite !andbF.
have -> : (key v != C0) = true.
  apply/negP => habs. move/eqP: habs => h0.
  move/eqP: hkC => hkC'.
  have eC : C = C0 by rewrite -hkC' h0.
  move/negbTE: hC0 => hF. rewrite eC in hC. by rewrite hC in hF.
by rewrite !andbT.
Qed.

(** one class's weighted sum factors through its [vval] *)
Lemma sum_class_factor (t : table) (C : seq nat) (H : seq nat -> N) :
  (\big[N.add/0%N]_(v <- flatT t | v.1 == C) (v.2 * H v.1))%N
  = (vval t C * H C)%N.
Proof.
rewrite big_mkcond.
have h1 : (\big[N.add/0%N]_(v <- flatT t)
    (if v.1 == C then v.2 * H v.1 else 0%N))%N
  = (\big[N.add/0%N]_(v <- flatT t)
     (if v.1 == C then v.2 * H C else 0%N))%N.
  apply: eq_big_seq => v hv.
  case hx: (v.1 == C) => //=.
  by rewrite (eqP hx).
rewrite h1 -big_mkcond.
rewrite (eq_bigr (fun v => (H C * v.2)%N) (fun v _ => N.mul_comm _ _)).
rewrite -big_distrrN vval_filter.
exact: N.mul_comm.
Qed.

(** foldψ of a table through its canonical-key classes *)
Lemma foldψ_by_vval (k : nat) (t : table) (ψ : seq nat -> N) :
  wfT k t ->
  foldψ ψ t =
  \big[N.add/0%N]_(qc : {: Ck k}) (vval t (cd qc) * ψ (cd qc))%N.
Proof.
move=> hwf. rewrite /foldψ.
have hcl : uniq [seq cd x | x <- enum {: Ck k}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
rewrite big_seq.
rewrite (big_class_seq _ _ _ (fun v : seq nat * N => v.1) _ _ _ hcl).
- by move=> v hv; exact: cd_mem_enum (entry_canon k t v hwf hv).
- rewrite big_map big_enum. apply: eq_bigr => qc _.
rewrite -big_seq_cond.
rewrite (eq_bigr (fun v => (v.2 * ψ v.1)%N) (fun v _ => N.mul_comm _ _)).
by rewrite sum_class_factor.
Qed.

(** the DP table value at a canonical code is the combinatorial count *)
Lemma vval_outer (c : seq nat) : canon 10 c ->
  vval outer_dp c = N.of_nat (tcount ftG82 disc10 c).
Proof.
move=> hc.
have eO : outer_dp = wzseq ftG82 (tadd PTree.Leaf disc10 1%N) by [].
rewrite eO (tcode_mass ftG82 _ c wfT_dp0 hc).
rewrite /tadd /=.
by rewrite big_cons big_nil N.mul_1_l N.add_0_r.
Qed.

(** ** Restricted tables: foldψ through the prestn channel *)

Lemma rchain_foldψ (l : seq (seq nat * N)) (acc : table)
      (ψ : seq nat -> N) :
  wfT 5 acc ->
  foldψ ψ (foldl (fun a v => tadd a (prestn v.1 keys5n) v.2) acc l)
  = (foldψ ψ acc + \big[N.add/0%N]_(v <- l) (ψ (prestn v.1 keys5n) * v.2))%N.
Proof.
have k1 : (0 < 5) by []. have k2 : (5 <= 15) by [].
elim: l acc => [|v l IH] acc hwf /=.
  by rewrite big_nil N.add_0_r.
have hca : canon 5 (prestn v.1 keys5n) by exact: canon_prestn.
have hwf' : wfT 5 (tadd acc (prestn v.1 keys5n) v.2)
  by exact: (wfT_tadd _ _ _ _ hca hwf).
rewrite (IH _ hwf') (tadd_foldψ 5 _ v.2 _ _ k1 k2 hca hwf) big_cons.
by rewrite N.add_assoc.
Qed.

Lemma rchain_wf (l : seq (seq nat * N)) (acc : table) :
  wfT 5 acc ->
  wfT 5 (foldl (fun a v => tadd a (prestn v.1 keys5n) v.2) acc l).
Proof.
elim: l acc => [|v l IH] acc hwf //=.
apply: IH. apply: (wfT_tadd _ _ _ _ _ hwf). exact: canon_prestn.
Qed.

Lemma restrict_dp_foldl :
  restrict_dp =
  foldl (fun a v => tadd a (prestn v.1 keys5n) v.2)
        PTree.Leaf (flatT outer_dp).
Proof. by rewrite /restrict_dp /tfold pt_fold_flatT. Qed.

Lemma wfT_restrict : wfT 5 restrict_dp.
Proof. by rewrite restrict_dp_foldl; exact: (rchain_wf _ _ (wfT_Leaf 5)). Qed.

(** ** The ccode channel over the tG82 product space *)

Definition esz : size G82E = size (tflatten tG82) :=
  f_equal size (esym tflatten_tG82).

Definition ccode (A : {set 'I_(size G82E)}) : seq nat :=
  tcode ftG82 disc10 (tsplit tG82 (cast_ord_set esz A)).

Lemma canon_ccode (A : {set 'I_(size G82E)}) : canon 10 (ccode A).
Proof. exact: (canon_tcode _ _ _ canon_disc10). Qed.

Lemma canon_size10 (c : seq nat) : canon 10 c -> size c = 10.
Proof. by case. Qed.

(** the restrict table's vval as a sum of outer values *)
Lemma vval_restrict (c5 : seq nat) :
  vval restrict_dp c5 =
  \big[N.add/0%N]_(qc : {: Ck 10})
    (if prestn (cd qc) keys5n == c5 then vval outer_dp (cd qc)
     else 0%N).
Proof.
rewrite /vval restrict_dp_foldl.
rewrite (rchain_foldψ _ _ _ (wfT_Leaf 5)) foldψ_Leaf N.add_0_l.
rewrite -[LHS]/(foldψ (fun q : seq nat =>
                       if prestn q keys5n == c5 then 1%N else 0%N) outer_dp).
rewrite (foldψ_by_vval 10 outer_dp _ wfT_outer).
apply: eq_bigr => qc _.
by case: (prestn (cd qc) keys5n == c5); rewrite ?N.mul_1_r ?N.mul_0_r.
Qed.

(** restricted-code fibers have the DP mass *)
Lemma fib_val (c5 : seq nat) :
  canon 5 c5 ->
  (N.of_nat #|[set A : {set 'I_(size G82E)} | restrict5 (ccode A) == c5]|)%N
  = vval restrict_dp c5.
Proof.
move=> hc5.
have hpr : forall A : {set 'I_(size G82E)},
  prestn (ccode A) keys5n = restrict5 (ccode A).
  by move=> A;
     exact: (prestn_eq _ (canon_ccode A) (canon_size10 _ (canon_ccode A))).
have -> : [set A : {set 'I_(size G82E)} | restrict5 (ccode A) == c5]
        = [set A : {set 'I_(size G82E)} | prestn (ccode A) keys5n == c5].
  apply/setP => A. rewrite !inE. by rewrite hpr.
rewrite /ccode.
rewrite (card_cast_pred _ _ esz
      (fun S => (prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5))).
have hcl : uniq [seq cd x | x <- enum {: Ck 10}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
have hsup : forall S : {set 'I_(size (tflatten tG82))},
  (prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5) ->
  tcode ftG82 disc10 (tsplit tG82 S) \in [seq cd x | x <- enum {: Ck 10}].
  by move=> S _; exact: cd_mem_enum (canon_tcode _ _ _ canon_disc10).
rewrite (card_group_l _ _
          (fun S : {set 'I_(size (tflatten tG82))} =>
             tcode ftG82 disc10 (tsplit tG82 S))
          (fun S => prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5)
          [seq cd x | x <- enum {: Ck 10}] hcl hsup).
rewrite big_map big_enum N2N_sumF.
have hper : forall qc : {: Ck 10},
  N.of_nat #|[set S : {set 'I_(size (tflatten tG82))} |
              (tcode ftG82 disc10 (tsplit tG82 S) == cd qc) &&
              (prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5)]|
  = (if prestn (cd qc) keys5n == c5
     then N.of_nat (tcount ftG82 disc10 (cd qc)) else 0%N)%N.
  move=> qc. case hC: (prestn (cd qc) keys5n == c5) => /=.
  - have -> : [set S : {set 'I_(size (tflatten tG82))} |
                 (tcode ftG82 disc10 (tsplit tG82 S) == cd qc) &&
                 (prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5)]
              = [set S : {set 'I_(size (tflatten tG82))} |
                   tcode ftG82 disc10 (tsplit tG82 S) == cd qc].
      apply/setP => S. rewrite !inE.
      case hT: (tcode ftG82 disc10 (tsplit tG82 S) == cd qc) => /=.
      + by rewrite (eqP hT) hC.
      + by [].
    by rewrite -/(tcount ftG82 disc10 (cd qc)).
  - have -> : [set S : {set 'I_(size (tflatten tG82))} |
                 (tcode ftG82 disc10 (tsplit tG82 S) == cd qc) &&
                 (prestn (tcode ftG82 disc10 (tsplit tG82 S)) keys5n == c5)]
              = set0.
      apply/setP => S. rewrite !inE.
      case hT: (tcode ftG82 disc10 (tsplit tG82 S) == cd qc) => /=.
      + by rewrite (eqP hT) hC.
      + by [].
    by rewrite cards0.
rewrite (eq_bigr _ (fun (qc : {: Ck 10}) (_ : qc \in {: Ck 10}) => hper qc)).
have hO : forall qc : {: Ck 10},
  (if prestn (cd qc) keys5n == c5
   then N.of_nat (tcount ftG82 disc10 (cd qc)) else 0%N)%N
  = (if prestn (cd qc) keys5n == c5 then vval outer_dp (cd qc)
     else 0%N)%N.
  move=> qc. case: (prestn (cd qc) keys5n == c5) => //=.
  by rewrite -(vval_outer (cd qc) (cd_canon 10 qc)).
rewrite (eq_bigr _ (fun (qc : {: Ck 10}) (_ : qc \in {: Ck 10}) => hO qc)).
exact: (esym (vval_restrict c5)).
Qed.

(** ** Score semantics *)

Lemma big0N (I : Type) (r : seq I) (P : pred I) :
  (\big[N.add/0%N]_(i <- r | P i) 0%N)%N = 0%N.
Proof.
elim: r => [|a r IH]; first by rewrite big_nil.
by rewrite big_cons; case: (P a) => /=; rewrite ?IH ?N.add_0_l.
Qed.

(** the score update, first-order *)
Definition scoreStep (acc : N * N) (q1 : seq nat) (w1 : N)
    (q2 : seq nat) (w2 : N) : (N * N) :=
  ((if ithd (merge3 (combine q1 q2)) 0 == ithd (merge3 (combine q1 q2)) 8
    then (acc.1 + (w1 * w2))%N else acc.1),
   (if ithd (merge3 (combine q1 q2)) 0 == ithd (merge3 (combine q1 q2)) 9
    then (acc.2 + (w1 * w2))%N else acc.2)).

(** one-step unrolling of foldl *)
Lemma foldNL (A B : Type) (step : B -> A -> B) (z : B) (a : A) (l : seq A) :
  foldl step (step z a) l = foldl step z (a :: l).
Proof. by []. Qed.

(** foldl step extensionality *)
Lemma foldl_extN (l : seq (seq nat * N)) (z : N * N)
      (f g : (N * N) -> (seq nat * N) -> (N * N)) :
  (forall a v, f a v = g a v) ->
  foldl f z l = foldl g z l.
Proof.
move=> hfg. elim: l z => [|v l IH] z; first by [].
by rewrite -!foldNL hfg IH.
Qed.

Lemma scoreStep1 (acc : N * N) (q1 : seq nat) (w1 : N)
      (q2 : seq nat) (w2 : N) :
  (scoreStep acc q1 w1 q2 w2).1
  = (if ithd (merge3 (combine q1 q2)) 0 == ithd (merge3 (combine q1 q2)) 8
     then (acc.1 + (w1 * w2))%N else acc.1).
Proof. by []. Qed.

Lemma scoreStep2 (acc : N * N) (q1 : seq nat) (w1 : N)
      (q2 : seq nat) (w2 : N) :
  (scoreStep acc q1 w1 q2 w2).2
  = (if ithd (merge3 (combine q1 q2)) 0 == ithd (merge3 (combine q1 q2)) 9
     then (acc.2 + (w1 * w2))%N else acc.2).
Proof. by []. Qed.

(** nested PTree folds commute to nested foldl over [flatT] *)
Lemma ptnfold2_flatT (t : table)
      (f : (N * N) -> seq nat -> N -> seq nat -> N -> (N * N))
      (z : N * N) :
  PTree.fold (fun acc1 v1 => PTree.fold (fun acc2 v2 =>
    f acc2 v1.1 v1.2 v2.1 v2.2) t acc1) t z
  = foldl (fun acc1 v1 => foldl (fun acc2 v2 =>
    f acc2 v1.1 v1.2 v2.1 v2.2) acc1 (flatT t)) z (flatT t).
Proof.
have hinner : forall (acc : N * N) (q1 : seq nat) (w1 : N),
  PTree.fold (fun (acc2 : N * N) (v2 : seq nat * N) =>
                f acc2 q1 w1 v2.1 v2.2) t acc
  = foldl (fun (acc2 : N * N) (v2 : seq nat * N) =>
             f acc2 q1 w1 v2.1 v2.2) acc (flatT t).
  by move=> acc q1 w1; exact: pt_fold_flatT.
rewrite pt_fold_flatT.
rewrite (foldl_extN _ _ _ _ (fun a v => hinner a v.1 v.2)).
by [].
Qed.

(** the inner score fold accumulates component sums *)
Lemma score_inner (l : seq (seq nat * N)) (v1 : seq nat * N) (acc : N * N) :
  foldl (fun acc2 v2 => scoreStep acc2 v1.1 v1.2 v2.1 v2.2) acc l
  = ((acc.1 + \big[N.add/0%N]_(v2 <- l)
       (if ithd (merge3 (combine v1.1 v2.1)) 0
          == ithd (merge3 (combine v1.1 v2.1)) 8
        then (v1.2 * v2.2) else 0%N))%N,
     (acc.2 + \big[N.add/0%N]_(v2 <- l)
       (if ithd (merge3 (combine v1.1 v2.1)) 0
          == ithd (merge3 (combine v1.1 v2.1)) 9
        then (v1.2 * v2.2) else 0%N))%N).
Proof.
elim: l acc => [|v2 l IH] [a1 a2]; first by rewrite !big_nil !N.add_0_r.
rewrite -foldNL (IH _) !big_cons !scoreStep1 !scoreStep2.
apply/eqP. rewrite xpair_eqE. apply/andP. split.
- by case: (ithd (merge3 (combine v1.1 v2.1)) 0
            == ithd (merge3 (combine v1.1 v2.1)) 8);
   rewrite ?N.add_assoc ?N.add_0_l.
- by case: (ithd (merge3 (combine v1.1 v2.1)) 0
            == ithd (merge3 (combine v1.1 v2.1)) 9);
   rewrite ?N.add_assoc ?N.add_0_l.
Qed.

(** the double score fold accumulates component sums *)
Lemma fold_pair_score (lp lq : seq (seq nat * N)) (init : N * N) :
  foldl (fun acc1 v1 => foldl (fun acc2 v2 =>
    scoreStep acc2 v1.1 v1.2 v2.1 v2.2) acc1 lq) init lp
  = ((init.1 + \big[N.add/0%N]_(v1 <- lp) \big[N.add/0%N]_(v2 <- lq)
       (if ithd (merge3 (combine v1.1 v2.1)) 0
          == ithd (merge3 (combine v1.1 v2.1)) 8
        then (v1.2 * v2.2) else 0%N))%N,
     (init.2 + \big[N.add/0%N]_(v1 <- lp) \big[N.add/0%N]_(v2 <- lq)
       (if ithd (merge3 (combine v1.1 v2.1)) 0
          == ithd (merge3 (combine v1.1 v2.1)) 9
        then (v1.2 * v2.2) else 0%N))%N).
Proof.
elim: lp init lq => [|v1 lp IH] [a1 a2] lq;
  first by rewrite !big_nil !N.add_0_r.
rewrite -foldNL. cbv beta.
rewrite (score_inner lq v1 (a1, a2)).
rewrite (IH _ lq) !big_cons.
by rewrite !N.add_assoc.
Qed.

(** the score on a table is the double weighted sum *)
Lemma score_flatT (t : table) :
  score t =
  ((\big[N.add/0%N]_(v1 <- flatT t) \big[N.add/0%N]_(v2 <- flatT t)
      (if ithd (merge3 (combine v1.1 v2.1)) 0
         == ithd (merge3 (combine v1.1 v2.1)) 8
       then (v1.2 * v2.2) else 0%N))%N,
   (\big[N.add/0%N]_(v1 <- flatT t) \big[N.add/0%N]_(v2 <- flatT t)
      (if ithd (merge3 (combine v1.1 v2.1)) 0
         == ithd (merge3 (combine v1.1 v2.1)) 9
       then (v1.2 * v2.2) else 0%N))%N).
Proof.
have -> : score t
  = PTree.fold (fun acc1 v1 => PTree.fold (fun acc2 v2 =>
      scoreStep acc2 v1.1 v1.2 v2.1 v2.2) t acc1) t (0%N, 0%N).
  by rewrite /score /tfold.
rewrite (ptnfold2_flatT t scoreStep (0%N, 0%N)).
by rewrite (fold_pair_score _ _ _).
Qed.

(** the inner conditional sum as a function of the outer code *)
Definition sco_inner (t : table) (ib : nat) (C : seq nat) : N :=
  (\big[N.add/0%N]_(v2 <- flatT t)
    (if ithd (merge3 (combine C v2.1)) 0 == ithd (merge3 (combine C v2.1)) ib
     then v2.2 else 0%N))%N.

(** v1's weighted sum splits as weight times inner value *)
Lemma sco_factor_v1 (t : table) (ib : nat) (v1 : seq nat * N) :
  (\big[N.add/0%N]_(v2 <- flatT t)
     (if ithd (merge3 (combine v1.1 v2.1)) 0
        == ithd (merge3 (combine v1.1 v2.1)) ib
      then (v1.2 * v2.2) else 0%N))%N
  = (v1.2 * sco_inner t ib v1.1)%N.
Proof.
rewrite [RHS]big_distrrN /sco_inner.
apply: eq_bigr => v2 _.
by case: (ithd (merge3 (combine v1.1 v2.1)) 0
          == ithd (merge3 (combine v1.1 v2.1)) ib); rewrite ?N.mul_0_r.
Qed.

(** the inner value decomposes by target class *)
Lemma sco_inner_classes (t : table) (ib : nat) (C1 : seq nat) :
  wfT 5 t ->
  sco_inner t ib C1 =
  \big[N.add/0%N]_(q2 : {: Ck 5})
    (if ithd (merge3 (combine C1 (cd q2))) 0
       == ithd (merge3 (combine C1 (cd q2))) ib
     then vval t (cd q2) else 0%N).
Proof.
move=> hwf. rewrite /sco_inner.
have hcl : uniq [seq cd x | x <- enum {: Ck 5}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
rewrite big_seq.
rewrite (big_class_seq _ _ _ (fun v : seq nat * N => v.1) _ _ _ hcl).
- by move=> v hv; exact: cd_mem_enum (entry_canon 5 t v hwf hv).
- rewrite big_map big_enum. apply: eq_bigr => q2 _.
rewrite -big_seq_cond.
have hbr : (\big[N.add/0%N]_(v2 <- flatT t | v2.1 == cd q2)
    (if ithd (merge3 (combine C1 v2.1)) 0
       == ithd (merge3 (combine C1 v2.1)) ib
     then v2.2 else 0%N))%N
  = (if ithd (merge3 (combine C1 (cd q2))) 0
       == ithd (merge3 (combine C1 (cd q2))) ib
     then vval t (cd q2) else 0%N)%N.
  have -> : (\big[N.add/0%N]_(v2 <- flatT t | v2.1 == cd q2)
      (if ithd (merge3 (combine C1 v2.1)) 0
         == ithd (merge3 (combine C1 v2.1)) ib
       then v2.2 else 0%N))%N
    = (\big[N.add/0%N]_(v2 <- flatT t | v2.1 == cd q2)
       (if ithd (merge3 (combine C1 (cd q2))) 0
          == ithd (merge3 (combine C1 (cd q2))) ib
        then v2.2 else 0%N))%N.
    apply: eq_bigr => v2 hP2. by rewrite (eqP hP2).
  case hC1C2 : (ithd (merge3 (combine C1 (cd q2))) 0
                == ithd (merge3 (combine C1 (cd q2))) ib) => /=.
  - rewrite (eq_bigr (fun v : seq nat * N => v.2) (fun v _ => erefl _)).
    by rewrite vval_filter.
  - rewrite (eq_bigr _ (fun v _ => erefl 0%N)).
    by rewrite big0N.
exact: hbr.
Qed.

(** the double sum decomposes by code classes *)
Lemma sco_classes (t : table) (ib : nat) :
  wfT 5 t ->
  (\big[N.add/0%N]_(v1 <- flatT t) \big[N.add/0%N]_(v2 <- flatT t)
     (if ithd (merge3 (combine v1.1 v2.1)) 0
        == ithd (merge3 (combine v1.1 v2.1)) ib
      then (v1.2 * v2.2) else 0%N))%N
  = \big[N.add/0%N]_(q1 : {: Ck 5}) \big[N.add/0%N]_(q2 : {: Ck 5})
     (if ithd (merge3 (combine (cd q1) (cd q2))) 0
        == ithd (merge3 (combine (cd q1) (cd q2))) ib
      then (vval t (cd q1) * vval t (cd q2)) else 0%N)%N.
Proof.
move=> hwf.
have hcl : uniq [seq cd x | x <- enum {: Ck 5}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
rewrite big_seq.
rewrite (big_class_seq _ _ _ (fun v : seq nat * N => v.1) _ _ _ hcl).
- by move=> v hv; exact: cd_mem_enum (entry_canon 5 t v hwf hv).
- rewrite big_map big_enum. apply: eq_bigr => q1 _.
rewrite -big_seq_cond.
rewrite (eq_bigr (fun v : seq nat * N =>
           (v.2 * sco_inner t ib v.1)%N)
         (fun v _ => sco_factor_v1 t ib v)).
rewrite (sum_class_factor t (cd q1)
           (fun C => sco_inner t ib C)).
rewrite (sco_inner_classes t ib (cd q1) hwf) big_distrrN.
apply: eq_bigr => q2 _.
by case: (ithd (merge3 (combine (cd q1) (cd q2))) 0
          == ithd (merge3 (combine (cd q1) (cd q2))) ib);
  rewrite ?N.mul_1_r ?N.mul_0_r ?N.mul_0_l.
Qed.

(** the score sum per target bit *)
Definition sco_sum (ib : nat) : N :=
  \big[N.add/0%N]_(q1 : {: Ck 5}) \big[N.add/0%N]_(q2 : {: Ck 5})
    (if scls (merge3 (combine (cd q1) (cd q2))) 0 ib
     then (vval restrict_dp (cd q1) * vval restrict_dp (cd q2))%N
     else 0%N).

(** the score equals the two class sums *)
Lemma scoreE_sem : score restrict_dp = (sco_sum 8, sco_sum 9).
Proof.
rewrite (score_flatT restrict_dp)
        (sco_classes restrict_dp 8 wfT_restrict)
        (sco_classes restrict_dp 9 wfT_restrict).
by [].
Qed.

(** score components are the paper's numbers *)
Lemma scoE8 : sco_sum 8 = num_same.
Proof. have := score_check. rewrite scoreE_sem. by move/(f_equal fst). Qed.

Lemma scoE9 : sco_sum 9 = num_cross.
Proof. have := score_check. rewrite scoreE_sem. by move/(f_equal snd). Qed.

(** the fold-code of a copyset, matching [Score.v]'s [ccopy] *)
Definition crep (S : {set 'I_(size (horiz_of G82E))}) (b : bool) : seq nat :=
  ccode (copyset G82E S b).

Hypothesis rconsist :
  forall (S : {set 'I_(size (horiz_of G82E))}) (b : bool),
  crep S b = ccopy S b.

Lemma rcode_crep (S : {set 'I_(size (horiz_of G82E))}) (b : bool) :
  rcode S b = restrict5 (crep S b).
Proof. by rewrite /rcode -rconsist. Qed.

(** the aggregation identity per score bit *)
Lemma agg_canon5 (A : {set 'I_(size G82E)}) :
  canon 5 (restrict5 (ccode A)).
Proof.
rewrite -(prestn_eq _ (canon_ccode A) (canon_size10 _ (canon_ccode A))).
exact: canon_prestn.
Qed.

(** the pair predicate behind the score condition *)
Definition aggP (ib : nat)
      (A B : {set 'I_(size G82E)}) : bool :=
  scls (merge3 (combine (restrict5 (ccode A)) (restrict5 (ccode B)))) 0 ib.

(** card of a fixed pair of code classes *)
Lemma agg_cell (ib : nat) (C1 C2 : seq nat) :
  #|[set p : {set 'I_(size G82E)} * {set 'I_(size G82E)} |
      (restrict5 (ccode p.2) == C2)
      && ((restrict5 (ccode p.1) == C1) && aggP ib p.1 p.2)]|
  = (if scls (merge3 (combine C1 C2)) 0 ib
     then #|[set A | restrict5 (ccode A) == C1]| *
          #|[set A | restrict5 (ccode A) == C2]| else 0).
Proof.
case hsc: (scls (merge3 (combine C1 C2)) 0 ib).
- rewrite -cardsX. apply: eq_card => [[A B]] /=.
  rewrite !inE.
  case h1: (restrict5 (ccode A) == C1);
    case h2: (restrict5 (ccode B) == C2) => //=.
  by rewrite /aggP (eqP h1) (eqP h2) hsc.
- apply/eqP. rewrite cards_eq0. apply/eqP. apply/setP => [[A B]] /=.
  rewrite !inE.
  case h1: (restrict5 (ccode A) == C1);
    case h2: (restrict5 (ccode B) == C2) => //=.
  by rewrite /aggP (eqP h1) (eqP h2) hsc.
Qed.

(** card of one fibered outer class, summed over inner classes *)
Lemma agg_class (ib : nat) (q1 : {: Ck 5}) :
  #|[set p : {set 'I_(size G82E)} * {set 'I_(size G82E)} |
      (restrict5 (ccode p.1) == cd q1) && aggP ib p.1 p.2]|
  = \sum_(q2 : {: Ck 5})
      (if scls (merge3 (combine (cd q1) (cd q2))) 0 ib
       then #|[set A | restrict5 (ccode A) == cd q1]| *
            #|[set A | restrict5 (ccode A) == cd q2]| else 0).
Proof.
have hu5 : uniq [seq cd x | x <- enum {: Ck 5}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
have hsup2 : forall p : {set 'I_(size G82E)} * {set 'I_(size G82E)},
    (restrict5 (ccode p.1) == cd q1) && aggP ib p.1 p.2 ->
    restrict5 (ccode p.2) \in [seq cd x | x <- enum {: Ck 5}].
  move=> p /andP [_ hP]. exact: cd_mem_enum (agg_canon5 p.2).
rewrite (card_group_l _ _
           (fun p : {set 'I_(size G82E)} * {set 'I_(size G82E)} =>
              restrict5 (ccode p.2))
           (fun p =>
              (restrict5 (ccode p.1) == cd q1) && aggP ib p.1 p.2)
           _ hu5 hsup2).
rewrite big_map big_enum.
rewrite (eq_bigr _ (fun q2 (_ : q2 \in {: Ck 5}) =>
           agg_cell ib (cd q1) (cd q2))).
by [].
Qed.

(** the aggregation identity per score bit *)
Lemma agg_bit (ib : nat) (dst : 'I_(2 * n82))
      (hscore : forall S : {set 'I_(size (horiz_of G82E))},
        connect (adj_bb n82 G82E T82 S) src dst
        = scls (merge3 (combine (rcode S false) (rcode S true))) 0 ib) :
  N.of_nat (count_bb n82 G82E T82 src dst) = sco_sum ib.
Proof.
have hu5 : uniq [seq cd x | x <- enum {: Ck 5}].
  rewrite map_inj_uniq ?enum_uniq //.
  by move=> x y hxy; exact: cd_inj hxy.
have hs : forall S : {set 'I_(size (horiz_of G82E))},
          connect (adj_bb n82 G82E T82 S) src dst =
          aggP ib (copyset G82E S false) (copyset G82E S true).
  move=> S. rewrite hscore /aggP !rcode_crep. by [].
rewrite /count_bb.
have -> : [set S : {set 'I_(size (horiz_of G82E))} |
            connect (adj_bb n82 G82E T82 S) src dst]
        = [set S : {set 'I_(size (horiz_of G82E))} |
             aggP ib (copyset G82E S false) (copyset G82E S true)].
  apply/setP => S. rewrite !inE. exact: hs.
have hsup1 : forall p : {set 'I_(size G82E)} * {set 'I_(size G82E)},
    aggP ib p.1 p.2 ->
    restrict5 (ccode p.1) \in [seq cd x | x <- enum {: Ck 5}].
  by move=> p _; exact: cd_mem_enum (agg_canon5 p.1).
rewrite (card_pair G82E (aggP ib))
        (card_group_l _ _
           (fun p : {set 'I_(size G82E)} * {set 'I_(size G82E)} =>
              restrict5 (ccode p.1))
           (fun p => aggP ib p.1 p.2)
           _ hu5 hsup1)
        big_map big_enum.
rewrite (eq_bigr _ (fun q1 (_ : q1 \in {: Ck 5}) => agg_class ib q1)).
rewrite N2N_sumF. apply: eq_bigr => q1 _.
rewrite N2N_sumF. apply: eq_bigr => q2 _.
case hsc: (scls (merge3 (combine (cd q1) (cd q2))) 0 ib) => /=.
- rewrite Nat2N.inj_mul
          (fib_val (cd q1) (cd_canon 5 q1))
          (fib_val (cd q2) (cd_canon 5 q2)).
  by [].
- by [].
Qed.

Lemma agg_dst0 :
  N.of_nat (count_bb n82 G82E T82 src dst0) = num_same.
Proof. by rewrite (agg_bit 8 dst0 score_dst0) scoE8. Qed.

Lemma agg_dst1 :
  N.of_nat (count_bb n82 G82E T82 src dst1) = num_cross.
Proof. by rewrite (agg_bit 9 dst1 score_dst1) scoE9. Qed.

End AssumedData.
