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
From Bunkbed Require Import Gdata.

Import Num.Theory.

Local Open Scope nat_scope.

(** ** From nat counts to rat probabilities *)

(** nat inequality lifts to ratios of rationals *)
Lemma prob_lt_of_counts (c0 c1 n : nat) :
  (c0 < c1)%N -> (0 < n)%N ->
  (((c0%:R : rat) / n%:R) < (c1%:R / n%:R))%R.
Proof.
move=> hlt hn.
have hn0 : (0 < (n%:R : rat)^-1)%R by rewrite invr_gt0 ltr0n.
by rewrite (ltr_pM2r hn0) ltr_nat.
Qed.

(** ** The counterexample counts

    The two bunkbed connection counts equal the restricted totals
    computed by the DP (proved once the aggregation lands). *)

Lemma count_bb_dst0 (n : nat) (E : ngraph) (T : seq nat)
      (s d : 'I_(2 * n)) :
  count_bb n E T s d =
  #| [set S : {set 'I_(size (horiz_of E))} |
      connect (adj_bb n E T S) s d] |.
Proof. by []. Qed.
