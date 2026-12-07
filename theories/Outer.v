(** * Outer.v — the outer-layer dynamic program for the bunkbed graph.

    Single-layer partition distribution over the 10 outer vertices of
    Hollom's hypergraph (Fig. 3.1 of arXiv:2410.02545): start from the
    discrete partition [disc10], then apply the six 3-uniform WZ
    hyperedges  [:: (1,0,2); (1,3,4); (6,4,5); (6,3,7); (8,2,5); (8,7,9)]
    (the red-path order of Fig. 3.1), each substituted by the fan gadget
    G_14 at p = 1/2 whose WZ 5-type counts over 2^27 edge subsets are
    [W14] = [Gdata.gadgetW5].

    Data model (ported from the verified prototype):
    - partitions = canonical min-representative codes [c : seq nat]
      (c_i = least element of the class of i, see theories/Part.v);
    - keys = [key_of c : N], 4-bit nibbles, position 0 = most
      significant digit, digit = label + 1 — the same encoding as
      [Gdata.pkey] ([pkey_check] below);
    - tables = Patricia trees over [positive] keys storing
      (code, total mass) pairs; [tadd] upserts (adds masses), [tfold]
      iterates over entries;
    - [wz_add t a b c w] is one WZ mixture step: every partition in [t]
      branches into the five gadget states.
      Convention: [w = (w_abc, w_a|bc, w_ab|c, w_ac|b, w_a|b|c)].

    vm_compute mirrors against the reference tables of Gdata.v
    (comparison mode 2 — total masses): [Gdata.xpx{i}_list] decompose
    each partition's mass by the WZ state of the *last* applied gadget;
    collapsing the 5 components with [Gdata.xwsum5] (i.e. [xsum])
    recomputes the total masses, which are compared against the sorted
    (key, mass) list of [dp(i+1)] by [xpx{i}_match] below.

    The pipeline continues with the restriction of the single-layer
    distribution to the 5 key vertices {u1,u2,u7,u9,u10} = {0,1,6,8,9}
    ([restrict_dp], 47 nonzero partitions) and the two-layer bunkbed
    objective ([score]); also cross-checked against the reference
    constants of Gdata.v ([restrict_masses], [score_check], [diff_check]). *)

From mathcomp Require Import boot fintype.
Require Import BinNums NArith PArith.
From Bunkbed Require Import Part Gdata.

Open Scope N_scope.

(** ** Patricia trees with positive keys (fold over values,
       minimal subset used by the DP; codes are stored in the values) *)

Module PTree.
  Inductive tree (A : Type) :=
  | Leaf : tree A
  | Node : tree A -> option A -> tree A -> tree A.
  Arguments Leaf {A}.
  Arguments Node {A} _ _ _.

  Fixpoint set {A} (t : tree A) (k : positive) (v : A) : tree A :=
    match k, t with
    | xH, Leaf => Node Leaf (Some v) Leaf
    | xH, Node l o r => Node l (Some v) r
    | xO k', Leaf => Node (set Leaf k' v) None Leaf
    | xO k', Node l o r => Node (set l k' v) o r
    | xI k', Leaf => Node Leaf None (set Leaf k' v)
    | xI k', Node l o r => Node l o (set r k' v)
    end.

  Fixpoint get {A} (t : tree A) (k : positive) : option A :=
    match k, t with
    | xH, Leaf => None
    | xH, Node _ o _ => o
    | xO k', Leaf => None
    | xO k', Node l _ _ => get l k'
    | xI k', Leaf => None
    | xI k', Node _ _ r => get r k'
    end.

  (** fold over values (the codes stored in the values determine the keys) *)
  Fixpoint fold {A B} (f : B -> A -> B) (t : tree A) (base : B) : B :=
    match t with
    | Leaf => base
    | Node l o r =>
      let base1 := fold f l base in
      let base2 := match o with
                   | Some v => f base1 v
                   | None => base1 end in
      fold f r base2
    end.
End PTree.

(** ** Key encoding (same as [Gdata.pkey]) *)

Definition key_of (c : seq nat) : N :=
  foldl (fun v d => 16 * v + N.of_nat d.+1) 0 c.

(** ** Tables: upsert on (code, total mass) values *)

Definition table : Type := PTree.tree (seq nat * N)%type.

(** low-level add-by-positive-key (as in the prototype) *)
Definition key_add (t : PTree.tree N) (k : positive) (w : N) : PTree.tree N :=
  match PTree.get t k with
  | Some w' => PTree.set t k (w' + w)
  | None => PTree.set t k w
  end.

(** every key we store is >= 1 (leading digit >= 1), so this is faithful *)
Definition pos_of_N (n : N) : positive :=
  match n with N0 => xH | N.pos p => p end.

Definition tadd (t : table) (c : seq nat) (w : N) : table :=
  let k := pos_of_N (key_of c) in
  match PTree.get t k with
  | Some (_, w') => PTree.set t k (c, w' + w)
  | None => PTree.set t k (c, w)
  end.

Definition tfold {B} (f : B -> seq nat -> N -> B) (t : table) (b : B) : B :=
  PTree.fold (fun b v => f b v.1 v.2) t b.

(** ** Gadget W counts (n = 14, p = 1/2), order (abc, a|bc, ab|c, ac|b, a|b|c) *)

Definition W14 : N * N * N * N * N :=
  (59652328, 1, 29826157, 29826157, 14913085)%N.

Lemma W14_eq : W14 = gadgetW5.
Proof. by vm_compute. Qed.

(** ** WZ mixture step for hyperedge (a b c), merging the classes named
       in the 5-type state; [pmerge] is Part.v's canonical-code merge *)
Definition wz_add (t : table) (a b c : nat) (w : N * N * N * N * N) : table :=
  let '(w0, w1, w2, w3, w4) := w in
  tfold (fun acc p wt =>
    let acc := tadd acc p (wt * w4)%N in                        (* a|b|c *)
    let acc := tadd acc (pmerge p b c) (wt * w1)%N in           (* a|bc  *)
    let acc := tadd acc (pmerge p a b) (wt * w2)%N in           (* ab|c  *)
    let acc := tadd acc (pmerge p a c) (wt * w3)%N in           (* ac|b  *)
    let acc := tadd acc (pmerge (pmerge p a b) a c) (wt * w0)%N (* abc   *)
    in acc) t PTree.Leaf.

(** ** The outer dynamic program: discrete start, 6 hyperedge steps *)

Definition disc10 : seq nat := iota 0 10.

Definition dp0 : table := tadd PTree.Leaf disc10 1.
Definition dp1 : table := wz_add dp0 1 0 2 W14.
Definition dp2 : table := wz_add dp1 1 3 4 W14.
Definition dp3 : table := wz_add dp2 6 4 5 W14.
Definition dp4 : table := wz_add dp3 6 3 7 W14.
Definition dp5 : table := wz_add dp4 8 2 5 W14.
Definition dp6 : table := wz_add dp5 8 7 9 W14.
Definition outer_dp : table := dp6.

(** ** Table extraction, sorting, comparison infrastructure *)

(** (key, mass) list of a table; keys are recomputed from the stored codes
    ([key_of] is injective on canonical codes: digits >= 1 and <= 15) *)
Definition list_of (t : table) : seq (N * N) :=
  PTree.fold (fun a v => (key_of v.1, v.2) :: a) t [::].

Definition key_leq (p q : N * N) : bool := N.leb p.1 q.1.

Definition sort_key : seq (N * N) -> seq (N * N) := sort key_leq.

(** collapse of the per-last-state masses of a [Gdata.xpx{i}_list] to
    total masses (NB: written with pointwise accessors — this mathcomp
    version does not parse tuple binders in map comprehensions;
    = [seq (k, Gdata.xwsum5 v) | (k, v) <- l]) *)
Definition xsum (l : seq (N * (N*N*N*N*N))) : seq (N * N) :=
  [seq (p.1, xwsum5 p.2) | p <- l].

(** componentwise boolean comparison of (key, mass) lists
    (N is not a mathcomp eqType, so equality is by [N.eqb]) *)
Definition lists_eqb (l1 l2 : seq (N*N)) : bool :=
  (size l1 == size l2) &&
  all (fun p => N.eqb p.1.1 p.2.1 && N.eqb p.1.2 p.2.2) (zip l1 l2).

Definition sum_weights (t : table) : N :=
  PTree.fold (fun a v => a + v.2) t 0.

(** ** vm_compute mirrors against the Gdata.v reference tables *)

Lemma table_sizes :
  (N.of_nat (size (list_of dp1)), N.of_nat (size (list_of dp2)),
   N.of_nat (size (list_of dp3)), N.of_nat (size (list_of dp4)),
   N.of_nat (size (list_of dp5)), N.of_nat (size (list_of dp6)))
  = (5, 25, 125, 445, 1849, 7417)%N.
Proof. by vm_compute. Qed.

Lemma xpx0_match :
  lists_eqb (sort_key (list_of dp1)) (sort_key (xsum xpx0_list)) = true.
Proof. by vm_compute. Qed.

Lemma xpx1_match :
  lists_eqb (sort_key (list_of dp2)) (sort_key (xsum xpx1_list)) = true.
Proof. by vm_compute. Qed.

Lemma xpx2_match :
  lists_eqb (sort_key (list_of dp3)) (sort_key (xsum xpx2_list)) = true.
Proof. by vm_compute. Qed.

Lemma xpx3_match :
  lists_eqb (sort_key (list_of dp4)) (sort_key (xsum xpx3_list)) = true.
Proof. by vm_compute. Qed.

Lemma xpx4_match :
  lists_eqb (sort_key (list_of dp5)) (sort_key (xsum xpx4_list)) = true.
Proof. by vm_compute. Qed.

Lemma xpx5_match :
  lists_eqb (sort_key (list_of dp6)) (sort_key (xsum xpx5_list)) = true.
Proof. by vm_compute. Qed.

(** total mass invariant: per-table mass = 2^(27*(i+1)) *)
Lemma mass1 : sum_weights dp1 = 2 ^ 27.
Proof. by vm_compute. Qed.

Lemma mass2 : sum_weights dp2 = 2 ^ 54.
Proof. by vm_compute. Qed.

Lemma mass3 : sum_weights dp3 = 2 ^ 81.
Proof. by vm_compute. Qed.

Lemma mass4 : sum_weights dp4 = 2 ^ 108.
Proof. by vm_compute. Qed.

Lemma mass5 : sum_weights dp5 = 2 ^ 135.
Proof. by vm_compute. Qed.

Lemma mass6 : sum_weights outer_dp = 2 ^ 162.
Proof. by vm_compute. Qed.

(** ** Key-encoding cross-checks *)

Lemma pkey_check : key_of (iota 0 10) = pkey (iota 0 10).
Proof. by vm_compute. Qed.

(** NB on [Gdata.key14] = 187649984473769 = 0xAAAAAAAAAAA9: this is NOT
    the pkey of any canonical partition code — the unique list [l] with
    [pkey l = key14] is the 12-slot list [:: 9;9;9;9;9;9;9;9;9;9;9;8],
    which is not a min-representative code (a min-rep code [c] has
    [c_0 = 0] and [c_i <= i]); in particular it is NOT the key of the
    14-vertex identity partition: [key_of (iota 0 14)] =
    0x123456789ABCDE = 5124095576030430 != key14.  The lemma below pins
    down the true value (the reference constant [Gdata.key14] is left
    untouched and unused); flagged as a reference-data anomaly. *)
Lemma key14_check : key_of (iota 0 14) = 5124095576030430%N.
Proof. by vm_compute. Qed.

(** ** Restriction to the key vertices and the two-layer score *)

(** key vertices {u1,u2,u7,u9,u10} = {0,1,6,8,9} (index 0 = source,
    1/2/3 = posts, 4 = target): as nats (computation) and ordinals
    (relational restriction spec) *)
Definition keys5n : seq nat := [:: 0; 1; 6; 8; 9]%nat.

Definition keys10 : seq 'I_10 := [seq inord k | k <- keys5n].

Lemma size_keys10 : size keys10 = 5.
Proof. by vm_compute. Qed.

(** specification-level restriction (Part.v).  NOTE: [prest] does not
    evaluate under [vm_compute] — the finType machinery ([enum 'I_k],
    [insub]'s [idP] matches) is opaque to the VM, even [map val
    (enum 'I_10)] fails to reduce — so the table pipeline below uses
    the nat-level equivalent [prestn keys5n].  Both produce the
    least-index (min-rep) canonical code of the key-restricted classes:
    for [restrict5] by [scls_prest]/[connect_rcls], for [prestn] by
    construction; the checks against [rw_list]/[num_same]/[num_cross]
    below validate the pipeline end-to-end. *)
Definition restrict5 (c : seq nat) : seq nat := prest 10 5 keys10 c.

(* TODO(bridge): prestn c keys5n = restrict5 c for canonical c —
   via Part.canon_eq + canon_prest + scls_prest plus a find-minimality
   lemma [scls (prestn c ks) i j = scls labs i j]; not needed for the
   vm mirrors. *)

(** nat lookup (default 0), head-typed for use under N_scope *)
Definition ithd (c : seq nat) (i : nat) : nat := nth 0%nat c i.

(** least restricted index of i's class in [labs] *)
Definition pc_min (labs : seq nat) (i : nat) : nat :=
  find (fun j : nat => ithd labs j == ithd labs i) (iota 0 (size labs)).

(** restriction of a code to nat keys, re-canonicalized (min-rep) *)
Definition prestn (c keys : seq nat) : seq nat :=
  let labs := [seq ithd c k | k <- keys] in
  [seq pc_min labs i | i <- iota 0 (size keys)].

(** restricted table: mass of outer partitions per restricted code *)
Definition restrict_dp : table :=
  tfold (fun acc p w => tadd acc (prestn p keys5n) w) outer_dp PTree.Leaf.

(** two-layer combination: slot (2i+layer), q2's labels shifted by 10 *)
Definition combine (q1 q2 : seq nat) : seq nat :=
  flatten [seq [:: ithd q1 i; (ithd q2 i + 10)%nat] | i <- iota 0 5].

(** merge the three post pairs (u2,u7,u9) = combined slots (2,3),(4,5),(6,7) *)
Definition merge3 (c : seq nat) : seq nat :=
  pmerge (pmerge (pmerge c 2 3) 4 5) 6 7.

(** bunkbed objective: (u1_0 ~ u10_0, u1_0 ~ u10_1) masses *)
Definition score (rt : table) : (N * N)%type :=
  tfold (fun acc1 q1 w1 =>
    tfold (fun acc2 q2 w2 =>
      let c := merge3 (combine q1 q2) in
      let w := w1 * w2 in
      ((if ithd c 0 == ithd c 8 then acc2.1 + w else acc2.1),
       (if ithd c 0 == ithd c 9 then acc2.2 + w else acc2.2))) rt acc1)
    rt (0, 0).

(** ** vm_compute mirrors for the restricted table and the score *)

Lemma size_restrict_dp : PTree.fold (fun (n : nat) _ => S n) restrict_dp O = 47.
Proof. by vm_compute. Qed.

Lemma restrict_masses :
  lists_eqb (sort_key (list_of restrict_dp)) (sort_key rw_list) = true.
Proof. by vm_compute. Qed.

Lemma restrict_total : sum_weights restrict_dp = 2 ^ 162.
Proof. by vm_compute. Qed.

Lemma score_check : score restrict_dp = (num_same, num_cross).
Proof. by vm_compute. Qed.

Lemma diff_check : num_cross - num_same = num_diff.
Proof. by vm_compute. Qed.
