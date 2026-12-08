#!/usr/bin/env python3
"""Assemble the self-contained comparator files.

Challenge.v and Solution.v both embed, VERBATIM (byte-identical), the
definition region of theories/Statement.v: from its `From mathcomp` import
line through the `Definition dst1` line inclusive.  This script is the
constructor; build/check_sync.py asserts the invariant on demand.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
stmt = (root / "theories" / "Statement.v").read_text()

lines = stmt.splitlines(keepends=True)
start = next(i for i, l in enumerate(lines) if l.startswith("From mathcomp"))
end = next(i for i, l in enumerate(lines) if l.startswith("Definition dst1"))
region = "".join(lines[start:end + 1])
assert "Definition dst1" in region, "bad splice"
assert not re.search(r"^\s*(Theorem|Admitted)\b", region, re.M), "region holds only definitions"

# Drop the `Local Open Scope nat_scope.` line?  NO — it is part of the
# region and must stay so elaboration is identical.  Just sanity-check it.
assert "Local Open Scope nat_scope." in region

challenge_header = r'''(** * Challenge.v — bunkbed counterexample, self-contained rocq-comparator challenge

    Mirrors theories/Statement.v verbatim; keep in sync.
    Self-contained for the rocq-comparator.

    Trusted specification + statement file for the LLM4Rocq
    rocq-comparator judge
    (<https://github.com/LLM4Rocq/rocq-comparator>).  Everything a
    human auditor must read is in THIS ONE FILE: below, the complete
    trusted specification of the development — ngraph edge lists,
    bunkbed adjacency [adj_bb], the p = 1/2 connection probabilities
    [count_bb]/[prob_bb], and the 82-vertex counterexample graph
    [G82E] with posts [T82] and endpoints [src]/[dst0]/[dst1] — is
    inlined VERBATIM from [theories/Statement.v] (code and comments;
    the definition regions of the two files are textually identical,
    checked by [build/check_sync.py]), followed by the target theorem.
    No development import is needed: nothing is hidden behind a
    [Require], the only dependencies are mathcomp.  [Statement.v]
    remains the development's own copy of the specification — the two
    copies are kept in sync by hand (the pointer above is the
    reminder); only this copy exists so the judge's trusted side is a
    single readable file (~200 lines).

    The statement admits NOT being proved here: the challenge file may
    hold the target [Admitted] (comparator option
    [permit_challenge_axioms]); the solution must *prove* the target
    with an empty axiom list ([comparator-config.json] chooses
    [axiom_policy: "listed"], [permitted_axioms: []]).  Solution.v
    re-declares the same definitions (which, under the comparator's
    shared top name, gives the solution the challenge's very kernel
    constants) and proves the identical target text via
    [Main.bunkbed_counterexample], the bridge being plain kernel
    delta-conversion through the identical transparent bodies. *)

'''

challenge_footer = r'''
(** ** The target theorem (Theorem 1.2 of [GPZ24], Remark 4.2 form)

    The counterexample to the bunkbed conjecture, verbatim: for the
    82-vertex graph of Remark 4.2 (Gladkov--Pak--Zimin,
    arXiv:2410.02545) with posts T82 = {u_2, u_7, u_9}, source u_1
    (bottom copy) and target u_10 (bottom vs top copy),

    P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v'].

    Left [Admitted] on purpose: this file is the trusted challenge of
    the rocq-comparator pair; the judge re-checks
    [theories/Solution.v]'s axiom-free proof of the identical text. *)

Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof. Admitted.
'''

solution_header = r'''(** * Solution.v — bunkbed counterexample, rocq-comparator solution

    Untrusted solution to the self-contained challenge in
    [Challenge.v].  The challenge states [bunkbed_counterexample] over
    its own inlined copy of the specification, and under the
    comparator the solution compiles under the same [-top] — so this
    file first RE-DECLARES the full specification VERBATIM below
    (every transparent definition of [Statement.v], textually
    identical to the challenge's inline copy: the challenge's kernel
    constants then exist in the solution's environment with identical
    types and bodies, which is exactly what the judge's statement and
    dependency-closure checks compare), then proves the identical
    target text via the development's main theorem
    [Main.bunkbed_counterexample].  The bridge is plain kernel
    delta-conversion: the local transparent definitions and
    Statement.v's unfold to the same terms, so [exact:] unifies the
    two statements.  The whole dependency tree of [Main] is recompiled
    (and [rocqchk]-replayed) by the judge on the untrusted side, where
    the axiom budget is empty ([axiom_policy: "listed"],
    [permitted_axioms: []] — and [Main.bunkbed_counterexample] is
    closed under the global context). *)

'''

solution_imports = (
    region.split("\n", 1)[0]  # the mathcomp import line, identical
    + "\nFrom Bunkbed Require Import Statement Main.\n"
)

solution_region = region.split("\n", 1)[1]  # region minus its mathcomp line

solution_footer = r'''
Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
Proof. exact: Main.bunkbed_counterexample. Qed.
'''

def forbidden_check(name, text):
    bad = "From Bunkbed Require Import Statement"
    if name == "Challenge.v" and bad in text:
        sys.exit(f"ERROR: {name} contains the forbidden import line")

challenge = challenge_header + region + challenge_footer
solution = solution_header + solution_imports + "\n" + solution_region.lstrip("\n") + solution_footer

for name, text in [("Challenge.v", challenge), ("Solution.v", solution)]:
    forbidden_check(name, text)
    (root / "theories" / name).write_text(text)
    print(f"wrote theories/{name}: {text.count(chr(10))} lines")
