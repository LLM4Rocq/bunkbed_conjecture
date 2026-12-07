# NOTES — Formal verification of the GPZ bunkbed counterexample (arXiv:2410.02545)

Goal: verify Remark 4.2 of Gladkov–Pak–Zimin: the 82-vertex graph
(Hollom's hypergraph H, Fig 3.1, with each 3-edge replaced by the fan
gadget G_14 of Lemma 4.1) violates the bunkbed inequality at p = 1/2.

## Design decisions

* **Statement (theories/Statement.v)**: graphs as edge lists over nat
  (`ngraph`); adjacency on 'I_n; connection = mathcomp `connect`.
  Counting at p=1/2 (paper sec 8.1(0) "Counting BBC"): probabilities =
  counts of connecting edge subsets / 2^|E| (in rat). Bunkbed: vertex
  (v,i) encoded as `enc v i = 2*v+i`; horizontal edges percolated,
  posts at T always retained (paper sec 1). Committed first; the final
  theorem `bunkbed_counterexample` is currently `Admitted` and will be
  replaced by the real proof (same statement, proved in Main.v and
  re-exported) at project end; statement text will not change.

* **Algorithm (mirrors the authors' notebook, Kroneckera/bunkbed-counterexample)**:
  1. gadget G_14: its partition of {a,b,c} follows the WZ 5-type
     distribution; exact counts over 2^27 (computed by chain DP).
  2. one layer of the bunkbed: distribution of partitions of the 10
     outer vertices under 6 WZ hyperedges (join/mixture steps).
  3. restrict to keys {u1,u2,u7,u9,u10} (47 nonzero partitions).
  4. bunkbed objective: sum over pairs of restricted partitions,
     merging the 3 transversals (posts always open).
  In Rocq this is computed with canonical min-representative partition
  codes, PTree tables over positive keys, and N (bignum) weights.

## Reference values (cross-checked 2 ways: Rocq DP + independent Python)

* Gadget W counts (n=14, over 2^27): abc = 59652328, a|bc = 1,
  ab|c = ac|b = 29826157, a|b|c = 14913085. Sum = 2^27. (Matches the
  closed forms of Lemmas 5.1-5.3.)
* Single-layer totals: 2^162 (162 edges of G82).
* N_same  = #configs with u1_0 <-> u10_0 =
  14338618931856577717562832090209288500494566471890660882024612544451828239420648759937345337554592
* N_cross = #configs with u1_0 <-> u10_1 =
  14338618931856577717562832090209288500494566473487998509172155267799513291159301135419470063068025
* diff = 1597337627147542723347685051738652375482124725513433 > 0
  (gap prob ~ 4.67e-47, consistent with paper's ~1e-47 claim).

## Proof plan (files)

* Part.v  — partition codes (min-rep), class relations, canonicality,
  merge/restrict/join correctness vs `connect`.
* Perc.v  — edge-subset counting: induced partition weights W,
  boolean gluing lemma (reachability factors through frontier
  partitions), weighted glue convolution, aggregation/restriction.
* Gadget.v— fan G_14 chain DP and its correctness: W distribution.
* Outer.v — 6-hyperedge join DP; single-layer distribution; restriction.
* Bunkbed.v— two layers + posts; score; equality to Statement counts.
* Main.v  — sanity facts (82 vertices / 162 edges / simple / connected /
  T size 3), final theorem, transfer into Statement.

## Status

- Statement.v: done, committed, data sanity-checked by vm_compute
  (162 edges, 324 horizontal, 3 posts, well-formed, simple).
- Algorithm validated end-to-end in Rocq (plain vm_compute, unverified
  prototype) against an independent Python reimplementation: identical
  N_same / N_cross.
- Next: Part.v / Perc.v infrastructure.

## Deviations / decisions log

- Lemmas 5.1-5.3 of the paper (closed forms of gadget probabilities) are
  replaced by a proved chain-DP recursion; equivalent, and simpler to
  formalize than the paper's inclusion-exclusion recurrences.
