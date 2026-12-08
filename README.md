# bunkbed-counterexample — a machine-checked refutation of the bunkbed conjecture

A complete, axiom-free [Rocq](https://rocq-prover.org) (mathcomp)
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
/ [docs/gpz.txt](docs/gpz.txt) §8.1(0)):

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
real graph data itself (`REVIEWER.md` §5).

## Requirements & build

- **Rocq 9.3.0** (OCaml 5.5.x)
- **mathcomp boot/ssreflect 2.6.0, algebra 2.6.0, finmap 2.2.4, zify 1.7.0+2.4+9.0, Hierarchy Builder 1.10.4, rocq-bignums 9.0.0+rocq9.2**

Everything is compiled by plain `rocq c` in dependency order (the tree
builds from scratch in ≈ 5 min — measured 296 s; see the
certificate-free section below):

```sh
for f in Statement Part Perc Sanity Count Bunkbed AdjG82 \
         GadgetS Gadget Outer Score Aggregate Glue Glue2 Main; do
  rocq c -Q theories Bunkbed theories/$f.v
done
```

or use the harness: `make -f Makefile.bunkbed all audit` (regenerates a
`rocq makefile` build and runs the assumption audit).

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
- `Gadget.v` rebuild: ≈ 113 s (each `vm_compute`-style proof is re-paid
  at `Qed`);
- whole tree from scratch: **296 s**.

A note for readers comparing verified-enumeration approaches across
provers: there is no certificate, no oracle, and no native-code trust
here — the entire computation (2³²⁴ subgraphs reduced mathematically to
the five gadget masses — counts over each gadget's 2²⁷ edge subsets,
computed by a proved chain DP — plus a 7,417-state partition DP) is
executed and checked inside the Rocq kernel, so the trusted base is
exactly the same as for any other proof: the kernel (including its
bytecode VM) plus mathcomp.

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
  Challenge.v   self-contained trusted spec + statement (Statement.v
                inlined verbatim, theorem Admitted), for the judge
  Solution.v    same spec re-declared + same theorem proved via Main
                (kernel conversion bridge), for the judge
build/gen_gdata.py  historical provenance only (the retired table
                generator; no longer part of the build)
docs/gpz.txt    source paper / notes being mirrored (arXiv:2410.02545)
NOTES.md        design log, conventions, cross-checks, decision record
REVIEWER.md     how to audit this development yourself (start here)
```

## Verify it yourself

See **[REVIEWER.md](REVIEWER.md)** for the complete audit checklist:
clean rebuild, axiom audit, spec-identity checks, independent
re-derivation of the 98-digit counts, and kernel-level adjudication of
the solution with [rocq-comparator](https://github.com/LLM4Rocq/rocq-comparator).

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

**The challenge is self-contained.** `Challenge.v` (≈ 200 lines,
human-auditable in one sitting) inlines, verbatim, the *entire* trusted
specification — every definition of `Statement.v` (`nedge`/`ngraph`,
adjacency, `enc`, `adj_bb`/`count_bb`/`prob_bb`, `fan_edges`,
`hyperedges`, `G82E`, `n82`, `T82`, `src`/`dst0`/`dst1`) — followed by
the target theorem `bunkbed_counterexample` (kept `Admitted`, the
challenge's role).  There is nothing behind an import to chase: one
file *is* the full trusted spec (`python3 build/check_sync.py` checks
`Challenge.v`'s definition region byte-identical to `Statement.v`'s).
`Statement.v` stays the development's own copy of the specification
(frozen, as ever); `Solution.v` re-declares the same definitions and
bridges to the development's proved `Main.bunkbed_counterexample` by
plain **kernel conversion** — the two copies of each transparent
definition unfold to the same term, so `exact:` unifies the identically
texted statements (see `REVIEWER.md` §7).

Note the comparator links the Rocq runtime in-process; build it against
**rocq-core 9.3** (this development tests `.vo` compatibility of 9.3).

## References

- N. Gladkov, I. Pak, A. Zimin, *The bunkbed conjecture is false*,
  arXiv:2410.02545 (2024), Remark 4.2  (`docs/gpz.txt` is a text copy).
- [Kroneckera/bunkbed-counterexample](https://github.com/Kroneckera/bunkbed-counterexample)
  — the reference implementation whose DP is formally verified here
  (external notebook, not vendored).
- [LLM4Rocq/rocq-comparator](https://github.com/LLM4Rocq/rocq-comparator),
  [LLM4Rocq/rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp).
