(** * Solution.v — bunkbed counterexample, rocq-comparator solution

    Untrusted solution to the challenge in [Challenge.v].  It
    re-declares the target theorem verbatim and proves it via the
    development's main theorem [Main.bunkbed_counterexample], whose
    entire dependency tree is recompiled (and [rocqchk]-replayed) by
    the judge on the untrusted side. *)

From mathcomp Require Import boot ssralg ssrnum rat.
From Bunkbed Require Import Statement Main.

Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof. exact: Main.bunkbed_counterexample. Qed.
