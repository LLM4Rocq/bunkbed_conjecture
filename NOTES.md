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
* N_same  (98 digits) = #configs with u1_0 <-> u10_0 =
  14338618931856577717562832090209288500494566471890660882024612544451828239420648759937345337554592
* N_cross (98 digits) = #configs with u1_0 <-> u10_1 =
  14338618931856577717562832090209288500494566473487998509172155267799513291159301135419470063068025
* diff = 1597337627147542723347685051738652375482124725513433 > 0
  (52 digits; gap prob ~ 4.67e-47, consistent with paper's ~1e-47 claim).

## Endgame assembly (decision)

The final theorem cannot be proved inside Statement.v itself: its proof
needs Part/Perc/Bunkbed/.../Aggregate, all of which `Require` Statement.v —
importing them back into Statement.v would create a require cycle (DAG).
So at the end:

1. Main.v contains `Theorem bunkbed_counterexample : <verbatim statement
   of Statement.v, checked byte-identical>` proved from
   `bunkbed_main Aggregate.agg_dst0 Aggregate.agg_dst1` (both delivered by
   Aggregate.v), closing Aggregate.v's data section (`AssumedData`).
2. Statement.v's trailing `Proof. Admitted.` block is replaced by a short
   comment pointing to Main.v (statement text lives verbatim in Main.v;
   Statement.v keeps every definition byte-identical).  Rationale recorded
   here per INITIAL_PROMPT's transparency rule.
3. Audit: every file compiles; no Admitted/admit/Axiom/Parameter;
   `Print Assumptions Bunkbed.Main.bunkbed_counterexample` =
   "Closed under the global context".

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
  (**Superseded and deleted by the certificate-free refactor —
  see the final section of this file.**)
* Outer.v — DP tables (key_of/tadd/wz_add/outer_dp, 6 WZ mixture steps) +
  vm mirror checks vs Gdata. **IN FLIGHT (port done first).**
* Bunkbed.v— two layers + posts: 324↔162² bijection, adjacency split,
  card_pair. **INFRA DONE**; objective chain next.
* Main.v  — sanity facts, final theorem, transfer into Statement.

## Final status (Dec 8) — COMPLETE

Every planned library is finished, compiled (`rocq c -Q theories Bunkbed`,
Rocq 9.3.0), and committed; the from-scratch DAG build is clean:

- **Statement.v** (spec, frozen; definitions byte-identical from day 1),
  Part.v, Perc.v, Gdata.v (since removed — see final section), Sanity.v,
  Count.v, Bunkbed.v, AdjG82.v,
  GadgetS.v, Gadget.v (fan G14 masses 59652328/1/29826157/29826157/
  14913085 + total 2^27), Outer.v (DP + score + prestn_eq), Score.v
  (connect-to-code bridge), Aggregate.v (counting crown:
  `agg_dst0/agg_dst1`, 111 lemmas), Glue.v (placement masses +
  istate alignment), Glue2.v (rconsist: DP fold-code = copy clique
  code), Main.v (assembly).

- **`Main.bunkbed_counterexample`** — the verbatim Statement.v
  statement, proved: `prob_bb n82 G82E T82 src dst0 <
  prob_bb n82 G82E T82 src dst1` via
  `bunkbed_main (agg_dst0 istate6 ..) (agg_dst1 istate6 ..)` with the
  Aggregate hypotheses instantiated by `inst_istate_lt5` (GadgetS.
  istate_range), `inst_fan_mass` (Glue.gl_mass0..4 normalized through
  `card_pred_set` + `card_sig` and `Glue.istate_align`), and
  `Glue2.rconsist`.

- Statement.v endgame applied per the decision above: the trailing
  `Proof. Admitted.` was replaced by a documentation pointer; the
  single source of truth for the statement is Main.v.  No Admitted /
  admit / Axiom / Parameter / Abort anywhere in the tree (grep-clean).

## Glue2.rconsist — the last bridge (design note)

`crep istate6 S b` (Aggregate's DP fold over the 6-leaf fan tree, one
`hmerge` per fan) = `ccopy S b` (Score's `c_of_rel` of the 10-key
clique-union).  Proof route: both codes are canonical partitions of
the ten keys with the same class relation, so `Part.canon_eq` applies
(`ClassE`):

* `hmerge_one`/`hmerge_scls`: one pmerge adds exactly a pair-edge to
  the class connectivity (via `Score.scls_pmerge_conn`); σ-case bash,
  with the b-c pair in state abc recovered by transitivity.
* `tcode_scls`: the classes of the folded code are the connectivity
  of the runion of the per-leaf pair relations (induction over the
  fan tree with connect/runion toolkit:
  `connect_runion_idemL/congrL/congrR/assoc/disc`).
* `iclq_tcliq_conn σ`: the pair-relation and GadgetS's `tcliq`
  (transported to the ten keys) have the same connectivity (ord3E
  9-point case bashes).
* `piece_eq0..5`: the j-th `tsplit` leaf of the tG82 product equals
  `fan_sel` (setL/setR/cast membership chains + ord_inj value work).
* the discrete base code is absorbed (`connect_runion_disc`), the
  six keyTcliq leaves are folded against `exists6`/`RB82`/`SZ10`.

## Deviations / decisions log

- Lemmas 5.1-5.3 of the paper (closed forms of gadget probabilities) are
  replaced by a proved chain-DP recursion; equivalent, and simpler to
  formalize than the paper's inclusion-exclusion recurrences.

## Certificate-free refactor (Gdata removed)

This entry postdates the log above: earlier sections that mention
`Gdata.v` describe the pre-refactor tree.

**Deleted.** `theories/Gdata.v` (10,155 lines of generated N-literal
tables: `xpx0..xpx5`, `rw_list`, `ex_list`, the `num_same`/`num_cross`
literals, `gadgetW5`, `pkey`, `key14`) is gone entirely, and with it the
mirror lemmas that pinned the DP output against those tables
(`xpx*_match`, `restrict_masses`, `diff_check`, and the old
`score_check`).  The generator script `build/gen_gdata.py` is kept in
the repo as historical provenance only; nothing in the build invokes it.

**Added.** `Outer.v` runs the whole outer DP in the kernel VM
(`dp0..dp6 → outer_dp → restrict_dp → score`), and the final counts are
the two 98-digit numerals **printed by the kernel itself**
(`Eval vm_compute in score restrict_dp`) and embedded as literal
definitions `num_same`/`num_cross`, tied to the computation by exactly
one kernel-replayed equation `score_check : score restrict_dp =
(num_same, num_cross)` (`by vm_compute`).  No external data, no
generated tables, no Python in the loop: the only large constants in
the source are the kernel's own output.  (Design note: an earlier
variant bound `num_same := (score restrict_dp).1` directly — it made
non-`vm_compute` conversion sites in `Aggregate.v`/`Main.v` re-run the
DP with the kernel's *standard* evaluator, which is effectively
non-terminating at this size: ~99% CPU for 75+ min vs ~0.3 s in the VM.
The normalization lemma is the standard idiom for exactly this.)
`Aggregate.scoE8/scoE9`, Main's `hN`/`counts_lt` and the counting
crown `agg_dst0`/`agg_dst1` keep their exact statements and proofs.
The 2^27 gadget-mass computations in `Gadget.v` were always
certificate-free (kernel `vm_compute`).  A pure-kernel sanity battery
(literal RHS) lives in `Outer.v`: `table_sizes` =
(5,25,125,445,1849,7417), `mass1..6` = 2^(27k) totals,
`size_restrict_dp` = 47, `restrict_total` = 2^162.

**Costs (measured, this machine).**  Full from-scratch rebuild of the
17-file tree: **296 s ≈ 5 min** (Gadget.v ≈ 113 s and Aggregate.v
≈ 110 s dominate — each `vm_compute`-style proof is re-paid at `Qed`;
the full outer DP chain runs ≈ 0.1–0.35 s per kernel-VM run, the single
outer-DP VM run in `Outer.score_check` is sub-second, and Main.v's
`hN` DP evaluation ≈ 1 s).  Number of large literals in source: 2
(both kernel-produced).

**Audit surface: identical.**  The trusted base is unchanged: the Rocq
kernel (including its bytecode VM) + mathcomp + the reader's own reading
of `Statement.v`.  The only untrusted-but-verified artifacts (Gdata.v
plus its Python generator) have disappeared rather than being added.
The single link to the paper remains `Statement.v`'s definitions plus
the one-time development-time agreement of the computed numbers with
the published reference implementation — recorded in § Reference values
above: the 98-digit literals there are exactly what
`Eval vm_compute in score restrict_dp.` prints, so the numbers are
kernel evaluation results, inspectable by any auditor.

**No statement text changed.**  `Main.bunkbed_counterexample` is
byte-identical to its pre-refactor form; `Statement.v` was not touched.

## Post-cleanup performance work (dseq13E bundling)

Two ways to cut Gadget.v's ~113 s were tried; the outcome is a general
lesson about fast-representation computation in the kernel VM.

**Try 1 (rejected): an N-typed sibling DP.**  `dstepN`/`dseqN`
mirroring the nat chain DP over bignum `N`, with the pointwise bridge
`N.to_nat (nth 0%N (dseqN m) s) = nth 0 (dseq m) s`.  The DP itself
runs sub-second in the VM and the bridge proof works (slot induction,
`dseqN_S`/`dseq_S` congruences, `N2Nat.inj_add` transport with the
addition tree written in exactly the unrolled literal-multiplication
shape).  **Why it cannot pay off here:** `N.to_nat 59652328` has to
*construct the 60-million-constructor unary numeral* — plain
conversion during rewrite/exact type-checking blew the 4 GB heap.
The N-detour only pays when the *output lives in N* (as in Outer.v's
DP); when the trusted statement must print a nat cardinal, the bridge
itself rebuilds exactly the unary cost it was meant to avoid.
(Reviewer remark partially credited: fast representation + linking
lemma is the right *method*; its applicability boundary is the output
type.)

**Try 2 (applied): bundled evaluation.**  A single
`dseq13E : dseq 13 = [:: 59652328; 1; 29826157; 29826157; 14913085]`
proved by one kernel-VM run, written in boolean-equality form
(`apply/eqP. by vm_compute.`) so the multi-megaconstructor unary term
never leaves the VM for proof readback; the five `fan_mass*` lemmas
then just `rewrite dseq13E`.  Gadget.v: **113 s → 32 s**, whole tree:
**296 s → ~215 s**.

Also from the round: 16 grep-verified dead lemmas removed
(Aggregate.v ×8, Score.v ×8 — cf. `audit/AUD8-Crown.md`), the unused
Sanity import in Main.v dropped, Score.v `proto_dp.v` ghost
references fixed, Main.v "~10^77-digit" comment corrected (98-digit
counts), Outer.v prestn_eq note de-mirrored.

### Self-contained comparator challenge  — SUPERSEDED, see below

*(This design — an inlined verbatim copy of the spec in both
Challenge.v and Solution.v, kept in sync by build/check_sync.py — was
in force for one day.  An external reviewer then read the
rocq-comparator README: everything a challenge Requires from its own
project is trusted, so one shared spec file is the canonical layout.
The development reverted to that layout (next section); the inline
experiment and its kernel-conversion bridge remain documented in the
git history (commit 3a496dd) and in ROCQ_MCP_REPORT.md.)*

## Mass migration to N-of-nat (Compute-nothing bridges)

Following a reviewer's architectural remark (the linking lemma must
push `N.of_nat` inward — never evaluate `N.to_nat` back into
unary):

1. **Gadget.v**: `dstepN`/`dseqN` are a bignum-N sibling of the nat
   chain DP; `dseqN_ofnat_spec : N.of_nat (nth 0 (dseq m) s) =
   nth 0%N (dseqN m) s` is proved by slot induction with
   `dseqN_S`/`dseq_S`, pure-addition dstepN mirroring the nat-side
   literal-multiplication reduction, and `Nat2N.inj_add` transport —
   the proof computes nothing.  Gadget.fan_massN states the five
   masses as `N.of_nat #|…| = %N-literals`, closed by spec-rewrite +
   one `vm_compute` on `dseqN 13` (binary, sub-second).  Gadget.v:
   **113 s → 2.6 s** (the five unary evaluations and their Qed re-pays
   are all gone).
2. **Aggregate.v**: `Hypothesis fan_mass : N.of_nat #|…| = massN s`;
   `gnmass`/`gnmassN` deleted; `card_gstate_fib`/`tcount_Leaf`
   restated as N-valued facts via the in-tree `N2N_sum` morphism
   (Aggregate.v:78) — only binary numbers are ever computed.
3. **Glue.v/Main.v**: `gl_massN` (one parametrized lemma, replaces
   the five `gl_mass0..4`) and `inst_fan_mass` forward the N-shaped
   masses into the AssumedData section; `agg_dst0/agg_dst1` Statements
   and the final theorem are unchanged.
4. Also from the round: Score↔Outer shadow duplication eliminated
   (AUD6/AUD8 HIGH item; Score now imports Outer's keys10/ithd/
   merge3/combine/size_keys10 verbatim-shared).

Result: full clean rebuild **296 s → 219 s → 129 s**.  No statement
text changed anywhere in the trusted chain.

## Challenge re-layout + trusted-spec rework (reviewer round 3)

The full challenge pair was rebuilt to the reviewer's remarks:

1. **One copy of the spec.**  Everything a challenge Requires from its
   own project is trusted input for the rocq-comparator (per its
   README's own helper-file layout), so: Challenge.v = mathcomp
   imports + `From Bunkbed Require Import Statement.` + the target
   theorem (Admitted; permit_challenge_axioms remains the default);
   Solution.v = Statement + Main + one `exact:` line.  The auditor
   reads exactly one file: **Statement.v**.  No sync scripts
   (build/check_sync.py, build/make_selfcontained.py deleted), no
   δ-conversion bridge between duplicate constants.
2. **Unused definitions out of the trusted file.**  The theorem uses
   adj_bb directly, so adj_all (its only consumer is Sanity.v's
   checker) moved to Sanity.v, adj_sel (consumers: Bunkbed/AdjG82/
   Gadget/GadgetS/Glue) moved to Bunkbed.v, and the entirely
   consumer-free conn_sub/count_conn/prob_conn were deleted.
   Statement.v ~40 lines lighter for the auditor.
3. **Defensive trusted definitions.**
   - src/dst0/dst1 = explicit `@Ordinal (2*n82) 0/18/19 isT`: an
     out-of-range index is a type error, not a silent clamp to 0
     (was `insubd ord0 …`; the proof-carrying form also made the
     three Sanity val lemmas plain `by []`).
   - Kernel-checked Examples in Statement.v:
     `G82E_in_range : all (fun e => (e.1 < n82) && (e.2 < n82)) G82E`
     and `G82E_size : size G82E = 162`, both `by []`, so the auditor
     reads the kernel's verdict instead of doing set arithmetic.
4. **G82E literal.**  The six `fan_edges` calls now appear inline,
   annotated vertex-class by vertex-class against Figure 3.1 (no
   nth/iota simulation for the reader).  The previous flatten form
   survives as AdjG82's `G82E_flatten` bridge (`by []` — the two
   forms evaluate to the same list); `hyperedges` itself moved to
   AdjG82.v beside `fanN`.

Result: trusted spec = one 170-line file + 22-line challenge.
Challenge.v's header got the paper citations back; the comparator
mechanics live in README.md.  (rocq-comparator targets rocq-core 9.2
while the switch runs 9.3 — not yet executed against the judge.)

(Also in this round: the audit-ledger "fix everything" pass —
agg_cell restructured via `agg_cell_abs` per the reviewer's
abstraction remark (its 37 s proof hotspot is gone; Aggregate.v
105 s → 16 s), prestn_eq's dead premise dropped (canon_size10
deleted), W14_eq collapsed to one literal, Count.v imset_comp renamed
imset_comp_rev (stdlib-shadow fix), Glue2 closer/`val_eqE` swaps,
the Part/Perc/GadgetS/Bunkbed/AdjG82/Gadget dedups — every deferred
item in audit/TRIAGE.md closed.  Full clean rebuild: 296 s → 219 s →
129 s → **91 s**, still axiom-free, verbatim theorem.)
