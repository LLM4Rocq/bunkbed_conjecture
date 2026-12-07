#!/usr/bin/env python3
"""Generator for theories/Gdata.v -- data tables for the GPZ bunkbed
counterexample formalization (82-vertex graph, gadget n = 14, p = 1/2).

Extends the reference computation
  /private/var/folders/.../T/opencode/bunkbed_ref.py
(a counts mirror of https://github.com/Kroneckera/bunkbed-counterexample)
with the data views the Rocq development needs.

CONVENTIONS (mirroring theories/Part.v)
----------------------------------------
* Partition codes are canonical in Part.v's sense: code c of length k
  has c_i = least element of the class of i (min-representative
  labeling).  NOTE: the reference script canonicalizes in
  first-appearance order (numeric labels 0,1,2,... by first occurrence)
  instead; e.g. the partition {0,1,2}|{3}|{4}|... is (0,0,0,1,2,3,...)
  in the script but (0,0,0,3,4,...) as a Part.v canonical code.  We
  CONVERT every code to min-representative form before keying; both
  labelings agree that class equality is code equality, and the
  conversion is a bijection on canonical partitions.
* Key encoding into N: hexadecimal positional, position 0 = most
  significant digit, digit value = code label + 1.
      pkey c = foldl (fun v d => 16 * v + (d + 1)) 0 c
  (fits: labels <= 9 for the 10-vertex tables; <= 5 elsewhere).

TABLES
------
* xpx{i}_list (i = 0..5): the single-layer mixture after applying the
  i+1 first hyperedges of HE = [(1,0,2),(1,3,4),(6,4,5),(6,3,7),(8,2,5),
  (8,7,9)] (order of the red path, gadgets substituted at p = 1/2).
  For each reachable canonical partition p of the 10 vertices, the mass
  is decomposed as (m_abc, m_a|bc, m_ab|c, m_ac|b, m_sep) where component
  t = mass produced at THIS step by a gadget in WZ state t (the states in
  the order abc, a|bc, ab|c, ac|b, a|b|c; ab|c and ac|b are kept apart even
  though their weights coincide).
    Invariants (checked below, also re-checked by vm_compute in Gdata.v):
      sum_{p,t} m_t(p) == 2^(27*(i+1))            (mass preserved x2^27)
      sum_t m_t(p) == probs_i(p)                   (collapses to the
                                                    reference computation)
      sizes = [5, 25, 125, 445, 1849, 7417], supports nested, so 7417 is
      the size of the final table = number of reachable partitions.
      (NOTE: the assignment said "sum of list sizes == 7417"; that figure
      is the size of the last table / total reachable partitions.  The
      lists here are per-step snapshots; their sizes sum to 9866.)
* ex_list: the 47 nonzero-weight restrictions of the final single-layer
  distribution to the 5 key vertices {u1,u2,u7,u9,u10} = {0,1,6,8,9}
  (source = index 0, posts = indices 1,2,3 = T82, target = index 4).
  Entry (k, (N0, N1)): N0 (resp. N1) is the w(k)-weighted mass of
  two-layer configurations (this key in layer 0, summed over all 47 keys
  in layer 1, posts merged) where u1_0 ~ u10_0 (resp. u1_0 ~ u10_1).
    Invariants: sum N0 == num_same, sum N1 == num_cross.
  (NOTE: the reference script only computes the global double sums
  N_same / N_cross; the per-key pairs are the natural row decomposition
  of that double sum.)
* kcref: encodings of the 7 "cross-reference" partitions of 6 elements:
  cref_j = two blocks {0,...,j-1} | {3,4,5} (with cref_0 = all separate,
  as stipulated; cref_4..6 degenerate to the single block).  These do not
  occur in the provided reference script; the convention is frozen here.
* key14, num_same, num_cross, num_diff: the reference values.
  key14 = 187649984473769 = 0xAAAAAAAAAAA9.

Assert battery (runs before writing): gadget weights closed form == chain
DP == literals; per-step invariants above against the reference
computation run in parallel; len(ex_list) == 47; N_same / N_cross / diff
recomputed two ways; keys injective per list.
"""

import io
import os

# ---------------------------------------------------------------- gadget

def gen_rgs(n):
    """All restricted growth strings of length n (canonical partitions)."""
    out = []
    def rec(i, cur, m):
        if i == n:
            out.append(tuple(cur))
            return
        for v in range(m + 2):
            cur.append(v)
            rec(i + 1, cur, max(m, v))
            cur.pop()
    rec(1, [0], 0)
    return out

def merge(rgs, x, y):
    """Merge the classes of x and y; canonical (min-rep) relabeling."""
    a = list(rgs)
    lx, ly = a[x], a[y]
    if lx != ly:
        lo, hi = min(lx, ly), max(lx, ly)
        a = [lo if v == hi else v for v in a]
    rename = {}
    nxt = 0
    out = []
    for v in a:
        if v not in rename:
            rename[v] = nxt
            nxt += 1
        out.append(rename[v])
    return tuple(out)

def restrict_rgs(rgs, keep_idx):
    sub = [rgs[i] for i in keep_idx]
    rename = {}
    nxt = 0
    out = []
    for v in sub:
        if v not in rename:
            rename[v] = nxt
            nxt += 1
        out.append(rename[v])
    return tuple(out)

def gadget_W_chain(n):
    """Reference chain DP (verbatim from bunkbed_ref.py)."""
    if n == 1:
        return {(0,0,0): 1, (0,1,1): 1}
    table = {}
    for mask in range(8):
        p = (0,1,2)
        if mask & 1: p = merge(p, 0, 1)
        if mask & 2: p = merge(p, 0, 2)
        if mask & 4: p = merge(p, 1, 2)
        table[p] = table.get(p, 0) + 1
    for k in range(2, n):
        new = {}
        for p, w in table.items():
            ext = p + (max(p) + 1,)
            for mask in range(4):
                q = ext
                if mask & 1: q = merge(q, 0, 3)
                if mask & 2: q = merge(q, 2, 3)
                r = restrict_rgs(q, [0,1,3])
                new[r] = new.get(r, 0) + w
        table = new
    return table

def gadget_W_closed(n):
    den = 1 << (2*n - 1)
    a_bc = 1
    A = ((1 << (2*n)) - 1) // 3
    B1, B2 = 1, 4
    if n == 1: B = 1
    elif n == 2: B = 4
    else:
        for k in range(3, n+1):
            B1, B2 = B2, (1 << (2*k - 3)) + 2*B2 - B1
        B = B2
    ab_c = A - B
    ac_b = A - B
    sep = den - B - a_bc - ab_c - ac_b
    return {(0,0,0): B, (0,1,1): a_bc, (0,0,1): ab_c, (0,1,0): ac_b,
            (0,1,2): sep}

n = 14
Wc = gadget_W_chain(n)
Wf = gadget_W_closed(n)
assert Wc == Wf
W_ABC = Wc[(0,0,0)];  W_A_BC = Wc[(0,1,1)]; W_AB_C = Wc[(0,0,1)]
W_AC_B = Wc[(0,1,0)]; W_SEP  = Wc[(0,1,2)]
assert (W_ABC, W_A_BC, W_AB_C, W_AC_B, W_SEP) == \
       (59652328, 1, 29826157, 29826157, 14913085)
assert W_ABC + W_A_BC + W_AB_C + W_AC_B + W_SEP == 1 << 27

# --------------------------------------------- outer mixture, two views

parts10 = gen_rgs(10)
assert len(parts10) == 115975
HE = [(1,0,2), (1,3,4), (6,4,5), (6,3,7), (8,2,5), (8,7,9)]

W5 = [W_ABC, W_A_BC, W_AB_C, W_AC_B, W_SEP]  # component order = emitted order

def merge_ops(p, a, b, c):
    """Target partitions for the 5 WZ states, in the emitted component
    order: (abc, a|bc, ab|c, ac|b, a|b|c)."""
    return [merge(merge(p, a, b), a, c),  # abc
            merge(p, b, c),               # a|bc
            merge(p, a, b),               # ab|c
            merge(p, a, c),               # ac|b
            p]                            # a|b|c (no merge)

# view 1: reference totals (single weight per partition), verbatim ref
probs = {p: 0 for p in parts10}
disc = tuple(range(10))
probs[disc] = 1
totals_by_step = []
for (a,b,c) in HE:
    new = {p: 0 for p in probs}
    for p, wt in probs.items():
        if wt == 0: continue
        new[p] += wt * W_SEP
        new[merge(p, b, c)] += wt * W_A_BC
        new[merge(p, a, b)] += wt * W_AB_C
        new[merge(p, a, c)] += wt * W_AC_B
        new[merge(merge(p, a, b), a, c)] += wt * W_ABC
    probs = new
    totals_by_step.append(probs)

# view 2: 5-component masses per partition (decomposition by the WZ
# state of the last applied hyperedge)
masses = {p: [0,0,0,0,0] for p in parts10}
cur_totals = {p: 0 for p in parts10}
cur_totals[disc] = 1
masses_by_step = []
for (a,b,c) in HE:
    new = {p: [0,0,0,0,0] for p in masses}
    tgts = None
    for p in parts10:
        wt = cur_totals[p]
        if wt == 0: continue
        tgts = merge_ops(p, a, b, c)
        new[tgts[0]][0] += wt * W_ABC
        new[tgts[1]][1] += wt * W_A_BC
        new[tgts[2]][2] += wt * W_AB_C
        new[tgts[3]][3] += wt * W_AC_B
        new[tgts[4]][4] += wt * W_SEP
    masses = new
    masses_by_step.append(masses)
    cur_totals = {p: sum(mv) for p, mv in masses.items()}
    totals_by_step_check = cur_totals
    assert totals_by_step_check == totals_by_step[len(masses_by_step)-1], \
        ("5-component collapse != reference totals at step",
         len(masses_by_step)-1)

# invariants: sizes, nesting, mass
expected_sizes = [5, 25, 125, 445, 1849, 7417]
supports = []
for i, masses_i in enumerate(masses_by_step):
    supp = [p for p in parts10 if sum(masses_i[p]) != 0]
    supports.append(set(supp))
    assert len(supp) == expected_sizes[i], (i, len(supp))
    tot = sum(sum(mv) for mv in masses_i.values())
    assert tot == 1 << (27 * (i+1)), (i, tot.bit_length())
    if i: assert supports[i-1] <= supports[i], ("nesting fails at", i)
assert sum(len(s) for s in supports) == 9866
assert len(supports[-1]) == 7417  # all reachable partitions (nested)

# ------------------------------------------- restriction to the 5 keys

keys = [0, 1, 6, 8, 9]           # (u1, u2, u7, u9, u10): src, posts, dst
rprobs = {}
for p in parts10:
    wt = totals_by_step[-1][p]
    if wt == 0: continue
    r = restrict_rgs(p, keys)
    rprobs[r] = rprobs.get(r, 0) + wt
assert len(rprobs) == 47
assert sum(rprobs.values()) == 1 << 162

# ------------------------------------------------- two-layer objective

def combine(q1, q2):
    """Layer 0 in state q1, layer 1 in state q2; merge the 3 posts;
    return (same, cross) = (u1_0 ~ u10_0, u1_0 ~ u10_1)."""
    m1 = max(q1)
    comb = [0]*10
    for i in range(5):
        comb[2*i] = q1[i]
        comb[2*i+1] = q2[i] + m1 + 1
    comb = tuple(comb)
    for t in (1, 2, 3):                      # posts: keys indices 1,2,3
        comb = merge(comb, 2*t, 2*t+1)
    return comb[0] == comb[8], comb[0] == comb[9]

rw = list(rprobs.items())                    # stable first-appearance order

def rows_from_rw(rw):
    """The bunkbed row totals: for each key (layer-0 state q1, mass w1),
    sum over all keys (layer-1 states q2, mass w2) the w2-weighted
    connectivity of src=0 to dst=4 in the two layers with posts
    {1,2,3} merged; returns (weighted same-mass, weighted cross-mass)
    per key.  (The .v ex_list pairs are w1 * these row sums.)"""
    rows = []
    for q1, w1 in rw:
        n0 = 0
        n1 = 0
        for q2, w2 in rw:
            same, cross = combine(q1, q2)
            if same: n0 += w2
            if cross: n1 += w2
        rows.append((q1, w1 * n0, w1 * n1))
    return rows

ex_pairs = rows_from_rw(rw)                  # ex row totals from the rw list
items = rw
N_same = sum(n0 for _q, n0, _n1 in ex_pairs)
N_cross = sum(n1 for _q, _n0, n1 in ex_pairs)

# cross-check against the reference double loop
Ns_ref = 0
Nc_ref = 0
for q1, w1 in items:
    for q2, w2 in items:
        same, cross = combine(q1, q2)
        if same: Ns_ref += w1 * w2
        if cross: Nc_ref += w1 * w2
assert (N_same, N_cross) == (Ns_ref, Nc_ref)
DIFF = 1597337627147542723347685051738652375482124725513433
assert N_cross - N_same == DIFF
assert N_same == 14338618931856577717562832090209288500494566471890660882024612544451828239420648759937345337554592
assert N_cross == 14338618931856577717562832090209288500494566473487998509172155267799513291159301135419470063068025

# ------------------------------------------------------------ key encoding

def minrep(c):
    """Convert a first-appearance-order canonical code (as produced by the
    reference script's merge/restrict) to the Part.v min-representative
    canonical code: label of a class = its least element."""
    return tuple(min(j for j in range(len(c)) if c[j] == c[i])
                 for i in range(len(c)))

# sanity: minrep is a fixpoint of itself and matches on gap-free RGS iff
# class minima are consecutive; spot checks
assert minrep((0,0,0,1,2,3,4,5,6,7)) == (0,0,0,3,4,5,6,7,8,9)
assert minrep((0,1,2,3,4,5,6,7,8,9)) == (0,1,2,3,4,5,6,7,8,9)
assert minrep((0,0,1,1,2,2)) == (0,0,2,2,4,4)
assert minrep((0,1,1,1,2)) == (0,1,1,1,4)

def pkey(code):
    """Hex positional, position 0 = most significant digit, digit = label+1."""
    v = 0
    for d in code:
        assert d + 1 <= 15, d                 # must fit one nibble
        v = 16 * v + (d + 1)
    return v

# cross-reference partitions of 6 elements (frozen convention, see header):
# cref_j = two blocks {0..j-1} | {3,4,5}, cref_0 = all separate.
CREF = [
    (0,1,2,3,4,5),   # j=0: all separate (as stipulated)
    (0,1,2,3,3,3),   # j=1: block {3,4,5}
    (0,0,2,3,3,3),   # j=2: blocks {0,1} | {3,4,5}
    (0,0,0,3,3,3),   # j=3: blocks {0,1,2} | {3,4,5}
    (0,0,0,0,0,0),   # j=4: {0,1,2,3} and {3,4,5} overlap -> single block
    (0,0,0,0,0,0),   # j=5: single block
    (0,0,0,0,0,0),   # j=6: single block
]
# sanity: canonical min-rep codes (Part.v canon: each position's label
# is the least element of its class; labels may skip, e.g. (0,0,2,3,3,3))
for c in CREF:
    assert all(d <= i for i, d in enumerate(c))
    for i, d in enumerate(c):
        assert d == min(j for j in range(6) if c[j] == c[i])
assert pkey((0,1,2,3,4,5)) == 0x123456 == 1193046
assert pkey((0,0,0,3,4,5,6,7,8,9)) == 0x111456789A == 73355655322

KEY14 = 187649984473769

# ----------------------------------------------- injectivity of table keys
# All keys are computed from the Part.v min-representative codes.
xpx_keys = []
for masses_i in masses_by_step:
    ks = [(pkey(minrep(p)), tuple(masses_i[p])) for p in parts10
          if sum(masses_i[p]) != 0]
    assert len({k for k, _ in ks}) == len(ks)
    xpx_keys.append(ks)
ex_keys = [(pkey(minrep(q)), (n0, n1)) for q, n0, n1 in ex_pairs]
assert len({k for k, _ in ex_keys}) == len(ex_keys) == 47

# rw_list data: the raw 47 masses; rows_from_rw reproduced ex_list
# elementwise by construction (ex_pairs = rows_from_rw(rw)).
rw_keys = [(pkey(minrep(q)), w) for q, w in rw]
assert [k for k, _ in rw_keys] == [k for k, _ in ex_keys]
assert len(rw_keys) == 47 and len({k for k, _ in rw_keys}) == 47
assert sum(w for _, w in rw_keys) == 1 << 162
kcref = [pkey(c) for c in CREF]   # CREF codes are already min-rep

# ------------------------------------------------------------ emit Gdata.v

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "theories", "Gdata.v")

def w5(buf, ks):
    first = True
    for k, m in ks:
        if first:
            buf.write(f"  ({k}, ({m[0]}, {m[1]}, {m[2]}, {m[3]}, {m[4]}))\n")
            first = False
        else:
            buf.write(f"; ({k}, ({m[0]}, {m[1]}, {m[2]}, {m[3]}, {m[4]}))\n")

buf = io.StringIO()
buf.write("""(* Generated by build/gen_gdata.py -- do not edit by hand. *)

(* Data tables for the bunkbed counterexample at gadget size n = 14,
   p = 1/2 (GPZ, arXiv:2410.02545, Remark 4.2).  Conventions, table
   semantics, invariants and deviations from the raw reference script
   are documented in build/gen_gdata.py; in brief:

   - partition codes are canonical min-representative codes (c_i = least
     element of the class of i, cf. theories/Part.v canon); the raw
     reference script labels classes in first-appearance order instead,
     we convert (see build/gen_gdata.py);
   - keys: [pkey c = foldl (fun v d => 16 * v + (d+1)) 0 c], hexadecimal
     positional, position 0 = most significant digit, digit = label + 1;
   - xpx[i]_list: single-layer mixture after hyperedges 0..i of
     [:: (1,0,2); (1,3,4); (6,4,5); (6,3,7); (8,2,5); (8,7,9)] (the red
     path order of Fig. 3.1), masses split by the WZ state of the last
     applied gadget in the order (abc, a|bc, ab|c, ac|b, a|b|c);
     per-table total mass = 2^(27*(i+1)); table sizes
     5, 25, 125, 445, 1849, 7417 with nested supports (so 7417 = number
     of partitions reachable in 6 steps);
   - ex_list: the 47 nonzero restrictions of the final table to the keys
     {u1,u2,u7,u9,u10} = {0,1,6,8,9} (index 0 = source, 1/2/3 = posts,
     4 = target); pair (N0, N1) = key-weighted two-layer masses with
     u1_0 ~ u10_0 (N0) / u1_0 ~ u10_1 (N1); sums give num_same/num_cross;
   - rw_list: the raw 47 key masses ex_list aggregates (total mass of
     outer partitions restricting to each key; sum = 2^162); each
     ex_list pair = the key's rw mass times its row sums over all keys
     with posts {1,2,3} merged and src/dst = indices 0/4;
   - kcref: cross-reference partitions of 6 elements, cref_j = two
     blocks {0..j-1} | {3,4,5}, cref_0 = all separate (cref_4..6
     degenerate to the single block). *)

From mathcomp Require Import boot.
Require Import BinNums NArith.

Open Scope N_scope.

(** ** Key encoding (specification of the emitted numerals) *)

Definition pkey (c : seq nat) : N :=
  foldl (fun v d => 16 * v + N.of_nat d.+1) 0 c.

(** ** Reference constants *)

(* = 0xAAAAAAAAAAA9 *)
Definition key14 : N := 187649984473769.

(* gadget G_14 connection counts over 2^27 edge subsets, in the order
   (abc, a|bc, ab|c = ac|b, a|b|c); cf. gadgetW5 for the full vector *)
Definition gadgetW : N * N * N * N := (59652328, 1, 29826157, 14913085).

(* full 5-component form, order (abc, a|bc, ab|c, ac|b, a|b|c) *)
Definition gadgetW5 : N * N * N * N * N :=
  (59652328, 1, 29826157, 29826157, 14913085).

(* total single-layer mass: 27 edges per gadget, 6 gadgets *)
Definition tot162 : N := 2 ^ 162.

(* two-layer bunkbed objective counts (scripts: N_same, N_cross);
   probabilities are these / 2^324 *)
Definition num_same : N := %d.
Definition num_cross : N := %d.
Definition num_diff : N := %d.

""" % (N_same, N_cross, DIFF))

for i, ks in enumerate(xpx_keys):
    buf.write(f"(** ** xpx{i}_list : mixture after {i+1} hyperedge(s)"
              f"  ({len(ks)} partitions, total mass 2^{27*(i+1)}) *)\n\n")
    buf.write(f"Definition xpx{i}_list : seq (N * (N*N*N*N*N)) :=\n")
    buf.write("[::\n")
    w5(buf, ks)
    buf.write("].\n\n")

buf.write("(** ** ex_list : 47 restricted partitions of the 5 keys,"
          " with weighted (same, cross) masses *)\n\n")
buf.write("Definition ex_list : seq (N * (N*N)) :=\n[::\n")
first = True
for k, (n0, n1) in ex_keys:
    buf.write(f"{'  ' if first else '; '}({k}, ({n0}, {n1}))\n")
    first = False
buf.write("].\n\n")

buf.write("""(** ** rw_list : the raw masses of the same 47 restricted partitions
     (row weights of the bunkbed double sum ex_list aggregates: each
     ex_list pair = the key mass times the row sums over all keys with
     posts {1,2,3} merged; sum of the 47 masses = 2^162) *)

""")
buf.write("Definition rw_list : seq (N * N) :=\n[::\n")
first = True
for k, w in rw_keys:
    buf.write(f"{'  ' if first else '; '}({k}, {w})\n")
    first = False
buf.write("].\n\n")

buf.write("""(** ** kcref : cross-reference partitions of 6 elements (j = 0..6) *)

""")
for j, k in enumerate(kcref):
    buf.write(f"Definition k{j} : N := {k}."
              f"  (* cref_{j} = {list(CREF[j])} *)\n")
buf.write("\nDefinition kcref : seq N := [:: k0; k1; k2; k3; k4; k5; k6].\n")

buf.write("""
(** ** Sanity checks (closed under vm_compute) *)

(* NB: Rocq's [ * ] type notation and tuple notation are left-associative:
   (w1, w2, w3, w4, w5) : N*N*N*N*N means ((((w1,w2),w3),w4),w5), so the
   components are accessed as below (w1 by four [fst]s, w5 = [snd]). *)
Definition xwsum5 (t : N*N*N*N*N) : N :=
  t.1.1.1.1 + t.1.1.1.2 + t.1.1.2 + t.1.2 + t.2.

Definition xwsum (l : seq (N * (N*N*N*N*N))) : N :=
  foldl (fun a p => a + xwsum5 p.2) 0 l.


Definition exsum (pick : (N*N) -> N) (l : seq (N * (N*N))) : N :=
  foldl (fun a p => a + pick p.2) 0 l.

Fact size_xpx0 : N.of_nat (size xpx0_list) = 5.
Proof. by vm_compute. Qed.
Fact size_xpx1 : N.of_nat (size xpx1_list) = 25.
Proof. by vm_compute. Qed.
Fact size_xpx2 : N.of_nat (size xpx2_list) = 125.
Proof. by vm_compute. Qed.
Fact size_xpx3 : N.of_nat (size xpx3_list) = 445.
Proof. by vm_compute. Qed.
Fact size_xpx4 : N.of_nat (size xpx4_list) = 1849.
Proof. by vm_compute. Qed.
Fact size_xpx5 : N.of_nat (size xpx5_list) = 7417.
Proof. by vm_compute. Qed.

Fact mass_xpx0 : xwsum xpx0_list = 2 ^ 27.
Proof. by vm_compute. Qed.
Fact mass_xpx1 : xwsum xpx1_list = 2 ^ 54.
Proof. by vm_compute. Qed.
Fact mass_xpx2 : xwsum xpx2_list = 2 ^ 81.
Proof. by vm_compute. Qed.
Fact mass_xpx3 : xwsum xpx3_list = 2 ^ 108.
Proof. by vm_compute. Qed.
Fact mass_xpx4 : xwsum xpx4_list = 2 ^ 135.
Proof. by vm_compute. Qed.
Fact mass_xpx5 : xwsum xpx5_list = 2 ^ 162.
Proof. by vm_compute. Qed.

Fact size_ex : N.of_nat (size ex_list) = 47.
Proof. by vm_compute. Qed.
Fact ex_sum0 : exsum fst ex_list = num_same.
Proof. by vm_compute. Qed.
Fact ex_sum1 : exsum snd ex_list = num_cross.
Proof. by vm_compute. Qed.

(* rw_list: 47 masses, same keys as ex_list, total mass 2^162 *)
Fact size_rw : N.of_nat (size rw_list) = 47.
Proof. by vm_compute. Qed.
Fact rw_keys : map fst rw_list = map fst ex_list.
Proof. by vm_compute. Qed.
Fact sum_rw : foldl (fun a p => a + p.2) 0 rw_list = 2 ^ 162.
Proof. by vm_compute. Qed.
Fact check_diff : num_cross - num_same = num_diff.
Proof. by vm_compute. Qed.
Fact diff_pos : (0 < num_diff)%N.
Proof. by vm_compute. Qed.

Fact gadgetW5_sum :
  gadgetW5.1.1.1.1 + gadgetW5.1.1.1.2 + gadgetW5.1.1.2 + gadgetW5.1.2
  + gadgetW5.2 = 2 ^ 27.
Proof. by vm_compute. Qed.

Fact check_k0 : pkey ([:: 0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat]) = k0.
Proof. by vm_compute. Qed.
""")

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f:
    f.write(buf.getvalue())

size_bytes = os.path.getsize(OUT)
nlines = buf.getvalue().count("\n")
print(f"wrote {OUT}: {nlines} lines, {size_bytes} bytes "
      f"({size_bytes/1e6:.2f} MB)")
print("ALL ASSERTS PASSED")
