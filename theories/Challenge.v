(** * Challenge.v — bunkbed counterexample, rocq-comparator challenge

    Trusted statement file for the LLM4Rocq rocq-comparator judge
    (<https://github.com/LLM4Rocq/rocq-comparator>).  It contains the
    verbatim statement of the main theorem over the project's shared
    specification (Statement.v, trusted) — and nothing else.  The
    statement admits NOT being proved here: the challenge file may hold
    the target [Admitted] (comparator option
    [permit_challenge_axioms]); the solution must *prove* the target
    with an empty axiom list ([comparator-config.json] chooses
    [axiom_policy: "listed"], [permitted_axioms: []]). *)

From mathcomp Require Import boot ssralg ssrnum rat.
From Bunkbed Require Import Statement.

(** The counterexample to the bunkbed conjecture, verbatim: for the
    82-vertex graph of Remark 4.2 (Gladkov--Pak--Zimin,
    arXiv:2410.02545) with posts T82 = {u_2, u_7, u_9}, source u_1
    (bottom copy) and target u_10 (bottom vs top copy),

    P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v']. *)

Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof. Admitted.
