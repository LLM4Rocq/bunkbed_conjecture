(** * Main.v — assembly of the counterexample

    Final theorem: P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v'] for the
    82-vertex graph of Remark 4.2 (Gladkov–Pak–Zimin).

    Chain (each arrow a previous file):
    count_bb (Statement.v)
      = count of S ⊆ 324 horizontals with connect (adj_bb .. S) ..
      = count with score-condition on restricted codes (Score.v)
      = Σ over 12 fan selections of Π gadget masses (Count.v + Gadget.v
        + AdjG82.v product counting)
      = DP table values (Outer.v == Gdata.v tables, vm-checked)
      = num_same / num_cross (Gdata.v).

    The strict inequality is `num_same < num_cross`
    (Gdata.check_diff, diff_pos). *)

From mathcomp Require Import boot ssralg ssrnum rat.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Sanity.
From Bunkbed Require Import Gdata.

Require Import NArith.

Import Num.Theory.

Local Open Scope nat_scope.

(** to_nat is strictly monotone (used to avoid computing ~10^77-digit
    nats; all numerics stay in bignum N at the leaves) *)
Lemma N2Nat_lt (a b : N) : (a < b)%N -> (N.to_nat a < N.to_nat b).
Proof.
move=> hab.
have hba : ((b - a) + a = b)%N.
  exact: N.sub_add (N.lt_le_incl _ _ hab).
have hpos : (0 < b - a)%N.
  case e0 : ((b - a)%N) => [|p] //.
  exfalso.
  have eb : (b = a)%N by rewrite -hba e0 N.add_0_l.
  by rewrite eb in hab; exact: N.lt_irrefl hab.
have hnpos : 0 < N.to_nat (b - a).
  case et0 : (N.to_nat (b - a)) => [|k] //.
  exfalso.
  have en0 : ((b - a)%N = 0)%N.
    apply: N2Nat.inj. by rewrite N2Nat.inj_0 et0.
  by rewrite en0 in hpos.
have hbn : N.to_nat b = N.to_nat a + N.to_nat (b - a).
  have h2 := N2Nat.inj_add a (b - a)%N.
  have hab' : ((a + (b - a))%N = b)%N.
    rewrite N.add_comm. exact: hba.
  rewrite hab' in h2.
  exact: h2.
by rewrite hbn -{1}[N.to_nat a]addn0 ltn_add2l.
Qed.

(** ** From nat counts to rat probabilities *)

(** nat inequality lifts to ratios of rationals *)
Lemma prob_lt_of_counts (c0 c1 n : nat) :
  c0 < c1 -> 0 < n ->
  (((c0%:R : rat) / n%:R) < (c1%:R / n%:R))%R.
Proof.
move=> hlt hn.
have hn0 : (0 < (n%:R : rat)^-1)%R by rewrite invr_gt0 ltr0n.
by rewrite (ltr_pM2r hn0) ltr_nat.
Qed.

(** ** Aggregation hypothesis (delivered downstream: Score.v bridge +
    product counting (Count.v/Gadget.v/AdjG82.v) + Outer.v tables) *)

Section Aggregate.

Hypothesis agg_dst0 :
  N.of_nat (count_bb n82 G82E T82 src dst0) = num_same.
Hypothesis agg_dst1 :
  N.of_nat (count_bb n82 G82E T82 src dst1) = num_cross.

(** the strict inequality of counts, without evaluating the huge nats *)
Lemma counts_lt :
  count_bb n82 G82E T82 src dst0 < count_bb n82 G82E T82 src dst1.
Proof.
have hN : N.lt num_same num_cross.
  by apply/N.ltb_lt/vm_compute.
have e0 : count_bb n82 G82E T82 src dst0 = N.to_nat num_same.
  rewrite -(Nat2N.id (count_bb n82 G82E T82 src dst0)) agg_dst0.
  exact: erefl.
have e1 : count_bb n82 G82E T82 src dst1 = N.to_nat num_cross.
  rewrite -(Nat2N.id (count_bb n82 G82E T82 src dst1)) agg_dst1.
  exact: erefl.
rewrite e0 e1.
exact: N2Nat_lt _ _ hN.
Qed.

(** Remark 4.2 main claim (substituted into Statement.v at the end) *)
Theorem bunkbed_main :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof.
rewrite /prob_bb /=.
apply: prob_lt_of_counts.
- exact: counts_lt.
by rewrite expn_gt0.
Qed.

End Aggregate.

(** ** Closing the counterexample

    Once Aggregate.v lands, the final assembly is:

    From Bunkbed Require Import Aggregate.

    Theorem bunkbed_final :
      (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
    Proof.
    exact: (bunkbed_main Aggregate.agg_dst0 Aggregate.agg_dst1).
    Qed.

    then Statement.v's [bunkbed_counterexample] is closed by
    `exact: bunkbed_final.` and the whole project re-audited with
    Print Assumptions (target: "Closed under the global context"). *)
