(** * Main.v — assembly of the counterexample

    Final theorem: P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v'] for the
    82-vertex graph of Remark 4.2 (Gladkov–Pak–Zimin).

    Chain (each arrow a previous file):
    count_bb (Statement.v)
      = count of S ⊆ 324 horizontals with connect (adj_bb .. S) ..
      = count with score-condition on restricted codes (Score.v)
      = Σ over 12 fan selections of Π gadget masses (Count.v + Gadget.v
        + AdjG82.v product counting)
      = DP table values (Outer.v, kernel-evaluated)
      = num_same / num_cross (Outer.v, defined as computed output).

    The strict inequality is `num_same < num_cross`, closed by
    [vm_compute] over the in-kernel DP (certificate-free). *)

From mathcomp Require Import boot finset fintype path ssralg ssrnum rat.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Sanity.
From Bunkbed Require Import Outer.
From Bunkbed Require Import GadgetS.
From Bunkbed Require Import Glue.
From Bunkbed Require Import Glue2.
From Bunkbed Require Import Aggregate.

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

    Aggregate.v's four hypotheses are instantiated by the gadget
    placement data (Glue.v's [pistate] masses, via
    [Glue.istate_align]) and Glue2.v's [rconsist]. *)

(** the gadget istate is 5-valued *)
Lemma inst_istate_lt5 (j : 'I_6) (S : {set 'I_27}) :
  GadgetS.istate6 j S < 5.
Proof.
exact: (GadgetS.istate_range n82 (GadgetS.fa j) (GadgetS.fb j)
          (GadgetS.fc j) (GadgetS.foff j)
          (GadgetS.fa_lt j) (GadgetS.fb_lt j) (GadgetS.fc_lt j) S).
Qed.

(** the five masses match the G14 dynamic program *)
Lemma inst_fan_mass (j : 'I_6) (s : nat) : s < 5 ->
  #| [set S : {set 'I_27} | GadgetS.istate6 j S == s] | =
  nth 0 Aggregate.gnmass s.
Proof.
move=> hs; move: hs.
case: s => [|[|[|[|[|s']]]]] hs //=.
- have hA : #| [set S : {set 'I_27} | GadgetS.istate6 j S == 0] |
          = #| [set S : {set 'I_27} | Glue.pistate j S == 0] |.
    apply: eq_card => S. rewrite !inE. by rewrite Glue.istate_align.
  rewrite hA -(Gadget.card_pred_set _) -(card_sig _).
  exact: (Glue.gl_mass0 j).
- have hA : #| [set S : {set 'I_27} | GadgetS.istate6 j S == 1] |
          = #| [set S : {set 'I_27} | Glue.pistate j S == 1] |.
    apply: eq_card => S. rewrite !inE. by rewrite Glue.istate_align.
  rewrite hA -(Gadget.card_pred_set _) -(card_sig _).
  exact: (Glue.gl_mass1 j).
- have hA : #| [set S : {set 'I_27} | GadgetS.istate6 j S == 2] |
          = #| [set S : {set 'I_27} | Glue.pistate j S == 2] |.
    apply: eq_card => S. rewrite !inE. by rewrite Glue.istate_align.
  rewrite hA -(Gadget.card_pred_set _) -(card_sig _).
  exact: (Glue.gl_mass2 j).
- have hA : #| [set S : {set 'I_27} | GadgetS.istate6 j S == 3] |
          = #| [set S : {set 'I_27} | Glue.pistate j S == 3] |.
    apply: eq_card => S. rewrite !inE. by rewrite Glue.istate_align.
  rewrite hA -(Gadget.card_pred_set _) -(card_sig _).
  exact: (Glue.gl_mass3 j).
- have hA : #| [set S : {set 'I_27} | GadgetS.istate6 j S == 4] |
          = #| [set S : {set 'I_27} | Glue.pistate j S == 4] |.
    apply: eq_card => S. rewrite !inE. by rewrite Glue.istate_align.
  rewrite hA -(Gadget.card_pred_set _) -(card_sig _).
  exact: (Glue.gl_mass4 j).
Qed.

(** The counterexample to the bunkbed conjecture (Remark 4.2 of
    Gladkov--Pak--Zimin, arXiv:2410.02545): the 82-vertex graph G82E
    with terminals T82 = [1; 6; 8] violates the bunkbed inequality at
    p = 1/2.  Verbatim statement of Statement.v's
    [bunkbed_counterexample]. *)
Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof.
exact: (Main.bunkbed_main
        (Aggregate.agg_dst0 GadgetS.istate6 inst_istate_lt5
           inst_fan_mass Glue2.rconsist)
        (Aggregate.agg_dst1 GadgetS.istate6 inst_istate_lt5
           inst_fan_mass Glue2.rconsist)).
Qed.
