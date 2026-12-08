# bunkbed-counterexample — a machine-checked refutation of the bunkbed conjecture

> NOTE: This project was realized with Kimi K3 equipped with [Rocq-MCP](https://github.com/LLM4Rocq/rocq-mcp) during a two days IlaaS AI Jam. The goal was to fully formalize the "small" 82-vertices bunkbed conjecture counterexample of **Gladkov–Pak–Zimin**, keeping all the computations inside the Rocq kernel (with no external certificate). 

A [Rocq](https://rocq-prover.org) (mathcomp)
formalization of the counterexample of **Gladkov–Pak–Zimin** to the
bunkbed conjecture (arXiv [2410.02545](https://arxiv.org/abs/2410.02545),
**Remark 4.2**): the conjecture "introduced by Kasteleyn in 1985"
(the bunkbed inequality of percolation on doubled graphs) is **false**,
already at p = 1/2.

```coq
Theorem bunkbed_counterexample :
  (prob_bb n82 G82E T82 src dst0 < prob_bb n82 G82E T82 src dst1)%R.
```

For the 82-vertex graph `G82E` (the Hollom hypergraph with each of its
six hyperedges replaced by the 27-edge fan gadget G₁₄), bunkbed posts
`T82 = {u₂, u₇, u₉}`, source u = u₁ (bottom copy `src`) and target
v = u₁₀, v′ = top copy of u₁₀ (`dst0`/`dst1`):

P^bb_{1/2}[u ↔ v]  <  P^bb_{1/2}[u ↔ v′] ,

disproving the conjectured inequality `P[u ↔ v] ≥ P[u ↔ v′]`.

The proof is fully checked by the Rocq kernel and has **no axioms at
all** (no classical logic, no extensionality):

```
Print Assumptions Bunkbed.Main.bunkbed_counterexample.
→  Closed under the global context
```

## The numbers

All probabilities at p = 1/2 are rational with denominator 2³²⁴ (the
bunkbed has 324 independent edge variables); the events were counted by
a formally verified dynamic program over the canonical partitions of
the ten attachment vertices (algorithm mirrored from
[Kroneckera/bunkbed-counterexample](https://github.com/Kroneckera/bunkbed-counterexample)
/ arXiv:2410.02545 §8.1(0)):

| quantity                          | value (as an exact count) |
| --------------------------------- | ------------------------ |
| `num_same` (N[u₁↔u₁₀, bottom])    | 14338618931856577717562832090209288500494566471890660882024612544451828239420648759937345337554592 |
| `num_cross` (N[u₁↔u₁₀′, top])     | 14338618931856577717562832090209288500494566473487998509172155267799513291159301135419470063068025 |
| `num_cross − num_same` (52-digit gap) | 1597337627147542723347685051738652375482124725513433 |
| DP states (counts kernel-evaluated) | 2³²⁴ total; 7417 outer canonical partitions, 47 restricted |
| fan-mass vector (g₀…g₄)           | 59652328, 1, 29826157, 29826157, 14913085 (sums to 2²⁷) |

The counts were cross-validated at development time against an
independent Python reimplementation mirroring the published reference
implementation (see `NOTES.md` § Reference values) — a one-time
agreement the in-tree proof does not rely on, since everything is
proved from `Statement.v`'s definitions.  Separately, `Sanity.v`'s
independent bitmask connectivity engine re-checks reachability on the
real graph data itself.

## Requirements & build

Tested with:

- **Rocq 9.3.0** (`rocq-core`) and its standard library (`rocq-stdlib`,
  for `NArith`/`Lia`)
- **MathComp 2.6.0**: `rocq-mathcomp-boot` (ssreflect, `fintype`,
  `finset`, `path`) and `rocq-mathcomp-algebra` (`ssralg`, `ssrnum`,
  `rat`), which brings in Hierarchy Builder (1.10.4) and Elpi

```sh
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-core.9.3.0 rocq-stdlib rocq-mathcomp-algebra.2.6.0
```

```sh
make          # build everything (about 80 s)
make audit    # Print Assumptions (Main, Solution) + Admitted/Axiom grep
make clean    # remove build artifacts
```

## Certificate-free: all computation in the kernel

This tree ships no generated data tables: the gadget masses are
computed by the kernel from the gadget's edge list, the outer DP
(`dp0..dp6 → restrict_dp → score`) runs in the kernel VM, and the final
counts `num_same`/`num_cross` are the 98-digit numerals **printed by
the kernel itself** and embedded as definitions, tied to the
computation by the single `Outer.score_check` equation
(`by vm_compute`).  Reproduce the digits with
`Eval vm_compute in (score restrict_dp).`  Measured costs on this
machine:

- full outer DP chain: ≈ 0.1–0.35 s per kernel-VM run;
- `Gadget.v`: a few seconds (the gadget DP runs over binary `N`, and
  the five masses are never built as unary `nat` numerals);
- whole tree from scratch: **≈ 90 s** serial, ≈ 77 s with `-j8`.

## Repository layout

```
theories/
  Statement.v   the specification (frozen before any proof work):
                graphs, bunkbed encoding, count_bb/prob_bb at p = 1/2,
                G82E / T82 / src / dst0 / dst1 + the (documented) theorem
  Part.v        canonical partition codes, merges, restrictions
  Perc.v        summary compression (Lemma C', boolean form)
  Sanity.v      independent bitmask connectivity checker (2nd engine)
  Count.v       edge-tree product counting (setL/setR/casts)
  Bunkbed.v     324↔162² bijection, copy-lift (blift), card_pair
  AdjG82.v      the 12-piece decomposition of adjacency
  GadgetS.v     fan istate/tcliq summary layer + placement data
  Gadget.v      the G₁₄ gadget: 5 istate codes + masses over the
                gadget's 2²⁷ edge subsets, computed by a proved chain
                DP in the kernel (certificate-free; dominates build)
  Outer.v       the bullet DP over the 10 keys + prestn_eq bridge;
                num_same/num_cross := score restrict_dp (kernel-evaluated)
                + the pure-kernel sanity battery
  Score.v       connectivity ↔ DP-code bridge (score_dst0/dst1)
  Aggregate.v   the counting crown:  agg_dst0 / agg_dst1
  Glue.v        6 gadget placements: masses + istate alignment
  Glue2.v       rconsist: the DP fold-code = per-copy clique code
  Main.v        assembly: bunkbed_counterexample (verbatim, proved)
  Challenge.v   the target theorem alone (Admitted), over Statement.v
  Solution.v    same theorem proved: exact: Main.bunkbed_counterexample
NOTES.md        design log, conventions, cross-checks, decision record
```

## Verify it yourself

```sh
make          # build everything
make audit    # Print Assumptions (Main, Solution) + Admitted/Axiom grep
```

Then read `theories/Statement.v`, the only trusted file, against the
paper, and optionally replay the compiled library with `rocqchk` or
judge the solution with [rocq-comparator](https://github.com/LLM4Rocq/rocq-comparator)
(below).

## rocq-comparator challenge

`theories/Challenge.v` / `theories/Solution.v` + `comparator-config.json`
are a ready-made **challenge** for
[LLM4Rocq/rocq-comparator](https://github.com/LLM4Rocq/rocq-comparator),
the in-process trusted judge (Rocq-kernel acceptance, statement
identity, and a **strict empty permitted-axiom list**):

```sh
rocq-comparator check comparator-config.json --pretty
# expected: "ok": true
```

**One trusted file, nothing to sync.**  Everything a challenge
Requires from its own project is trusted input for the judge, so the
auditor reads exactly one file: `Statement.v` (170 lines, comment
annotations to the paper throughout) — the edge-list graph model, the
bunkbed construction (`horiz_of`/`posts_of`/`adj_bb`/`count_bb`/
`prob_bb`), the G_14 gadget `fan_edges`, the 82-vertex `G82E` written
as six literal `fan_edges` calls checkable line-by-line against Figure
3.1, two kernel-checked sanity examples (edge endpoints in range, size
162 — each proved `by []`), and the endpoints given as explicit
`Ordinal` proofs (a wrong index is a type error, not a clamp to 0).
`Challenge.v` is just the imports, the target theorem and its
`Admitted` (22 lines); `Solution.v` the same statement closed with
`exact: Main.bunkbed_counterexample`.  `Statement.v` is the
development's own frozen copy of the specification — there is only one
copy, nothing is kept in sync by scripts.

Note the comparator links the Rocq runtime in-process: upstream
targets **rocq-core 9.2** while this development's switch runs **9.3**,
so build it against the same 9.3 switch before judging `.vo`s
(`.vo` format is version-pinned).

## References

- N. Gladkov, I. Pak, A. Zimin, *The bunkbed conjecture is false*,
  arXiv:2410.02545 (2024), Remark 4.2.
- [Kroneckera/bunkbed-counterexample](https://github.com/Kroneckera/bunkbed-counterexample)
  — the authors' computation (linked from §8.2 of the paper), whose DP
  is formally verified here (not vendored).
- [LLM4Rocq/rocq-comparator](https://github.com/LLM4Rocq/rocq-comparator),
  [LLM4Rocq/rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp).

## License

Apache License 2.0, see [LICENSE](LICENSE).
