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

## Endgame assembly (decision)

The final theorem cannot be proved inside Statement.v itself: its proof
needs Part/Perc/Bunkbed/.../Aggregate, all of which `Require` Statement.v —
importing them back into Statement.v would create a require cycle (DAG).
So at the end:

1. Main.v contains `Theorem bunkbed_counterexample : <verbatim statement
   of Statement.v, checked byte-identical>` proved from
   `bunkbed_main Aggregate.agg_dst0 Aggregate.agg_dst1` (both delivered by
   Aggregate.v), closing Section Aggregate.
2. Statement.v's trailing `Proof. Admitted.` block is replaced by a short
   comment pointing to Main.v (statement text lives verbatim in Main.v;
   Statement.v keeps every definition byte-identical).  Rationale recorded
   here per INITIAL_PROMPT's transparency rule.
3. Audit: every file compiles; no Admitted/admit/Axiom/Parameter;
   `Print Assumptions bunker`= "Closed under the global context" on
   Main.bunkbed_counterexample.

## Proof plan (files)

* Part.v  — partition codes (min-rep), class relations, canonicality,
  merge/restrict/join correctness vs `connect`. **DONE** (incl. scls_pmerge,
  canon_pmerge, pmerge_c_of_rel; prest/restrict in flight).
* Perc.v  — boolean clique-replacement (Lemma C' form): summary compression
  for graphs glued at a shared outer set, plus sconn/reindex toolkit. **DONE**
  (sunion toolkit, splitR0/peelI1, summ_compress, sub_pathT/connect_*T,
  Olift/connect_Olift, Summ).
* Count.v — edge-list splitting and counting: {set 'I_(m1+m2)} ≅ product,
  adjacency split adj_sel_cat, edge trees + product counts, cast, count_group.
  **IN FLIGHT** (binary part + cast landed).
* Sanity.v— fast N-bitmask connectivity checker + all-open src/dst
  connectivity sanity. **IN FLIGHT.**
* Gadget.v— fan G_14 I-state (5 types) summary lemma + mass distribution
  (W14 counts over 2^27) + rel_of_istate. **IN FLIGHT.**
* Gdata.v — reference tables (xpx0..xpx5, ex_list, rw_list, masses,
  num_same/num_cross/num_diff) generated from the replicated Python
  computation, with vm-checked invariants. **DONE.**
* Outer.v — DP tables (key_of/tadd/wz_add/outer_dp, 6 WZ mixture steps) +
  vm mirror checks vs Gdata. **IN FLIGHT (port done first).**
* Bunkbed.v— two layers + posts: 324↔162² bijection, adjacency split,
  card_pair. **INFRA DONE**; objective chain next.
* Main.v  — sanity facts, final theorem, transfer into Statement.

## Current status (Dec 7, late day 3)

- Statement.v: frozen; only `bunkbed_counterexample` Admitted (substituted at end).
- **DONE**: Part.v (codes, pmerge, prest/restriction), Perc.v (sunion, summ_compress, twin compression), Gdata.v (tables+N), Bunkbed.v (pair bijection, card_pair, copy-lift), Sanity.v (bitmask sanity), Outer.v (DP port + xpx mirrors + key14 adjudication), Count.v (etree/tG82 products).
- **Main.v plumbing done**: prob_lt_of_counts, N2Nat_lt, counts_lt, bunkbed_main modulo the two aggregation hypotheses `agg_dst0/agg_dst1`.
- **DONE (also)**: AdjG82.v, GadgetS.v (istate/tcliq/fan_summ6), Outer.v restrict/score + prestn_eq, Score.v (score_dst0/dst1 axiom-clean).
- **IN FLIGHT**: Gadget.v (fan masses, C2), Aggregate.v (counting crown → agg_dst0/agg_dst1, D3).
- **Remaining solo**: rconsist glue (Score.ccopy vs Aggregate.crep classes, canon_eq route), integration + endgame assembly + audit.
- Remaining solo work: hypothesis discharge in Main.v (instantiate Section Aggregate), Statement.v theorem substitution, NOTES.md finalization, axiom audit.
- Interfaces pinned: score slots (key i, layer l) ↦ 2i+l on restricted keys [0;1;6;8;9]; merge3 = post pmerges (2,3),(4,5),(6,7); score reads slots 0 vs 8 (dst2-same) / 0 vs 9 (cross); N-side arithmetic for all leaves > 1e8 (nat VM wraps 2^63).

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
