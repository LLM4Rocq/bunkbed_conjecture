(** * Solution.v — the proved theorem (rocq-comparator solution file)

    Same target text as [Challenge.v], proved by the development in
    [Main.v]; the judge checks that this theorem matches the
    challenge's statement and carries no axioms. *)

From mathcomp Require Import boot ssralg ssrnum rat.
From Bunkbed Require Import Statement.
From Bunkbed Require Import Main.

Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof.
exact: Main.bunkbed_counterexample.
Qed.
