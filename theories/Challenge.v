(** * Challenge.v — bunkbed counterexample, trusted statement
    (rocq-comparator challenge file)

    N. Gladkov, I. Pak, A. Zimin, "The bunkbed conjecture is false"
    (arXiv:2410.02545): the counterexample of Remark 4.2 — the
    82-vertex graph [G82E] with posts [T82] = {u_2, u_7, u_9} violates
    the bunkbed inequality at p = 1/2.

    Everything the auditor must read lives in [theories/Statement.v]
    (this file's only project import): the graph model,
    the bunkbed construction, the gadget G_14, the literal 82-vertex
    graph [G82E] with its kernel-checked sanity examples, and the
    endpoints.  Everything a challenge [Require]s from its own project
    is trusted input to the judge ([comparator-config.json]); the
    theorem below is the target, stated here and admitted — proving it
    is the contestant's task. *)

From mathcomp Require Import boot ssralg ssrnum rat.
From Bunkbed Require Import Statement.

Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof. Admitted.
