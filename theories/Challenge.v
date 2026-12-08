(** * Challenge.v — bunkbed counterexample, self-contained rocq-comparator challenge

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

From mathcomp Require Import boot ssralg ssrnum rat.

Local Open Scope nat_scope.

(** ** Finite graphs on {0,..,n-1} (§1: G = (V,E))

    A graph is given by an edge list over nat vertices; adjacency is a
    decidable relation on the finite type 'I_n.  Multiple edges are
    allowed (the paper's G is "possibly [...] with multiple edges", §1). *)

Definition nedge : Type := (nat * nat)%type.
Definition ngraph : Type := seq nedge.

Section Graphs.

Variable m : nat.  (* number of vertices: the vertex type is 'I_m *)

(** Does edge e connect vertices x and y (in either direction)? *)
Definition edge_has (e : nedge) (x y : 'I_m) : bool :=
  ((e.1 == x :> nat) && (e.2 == y :> nat)) ||
  ((e.1 == y :> nat) && (e.2 == x :> nat)).

(** Adjacency using every edge of E (§1: retained subgraph). *)
Definition adj_all (E : ngraph) : rel 'I_m :=
  [rel x y | has (fun e => edge_has e x y) E].

(** Adjacency using only the edges selected by S : {set 'I_(size E)},
    viewed as a subset of the edges of E (§1: "each edge is deleted
    independently [...] and otherwise retained"). *)
Definition adj_sel (E : ngraph) (S : {set 'I_(size E)}) : rel 'I_m :=
  [rel x y | has (fun i : 'I_(size E) =>
               (i \in S) && edge_has (nth (0,0) E i) x y) (enum 'I_(size E))].

(** u ↔ v : connection in the subgraph (§1, §2); also §2 "We say that
    two vertices [...] are connected if there is a path". *)
Definition conn_sub (E : ngraph) (S : {set 'I_(size E)}) x y : bool :=
  connect (adj_sel E S) x y.

(** ** Edge-subset counting (§8.1, item (0) "Counting BBC")

    At p = 1/2, Bernoulli bond percolation is the uniform distribution
    over the 2^(size E) subsets of edges (here all edge weights are
    equal), so connection probabilities at p = 1/2 are counts of
    connecting subsets divided by 2^(size E) — the "Counting BBC" of
    §8.1 (0) is "a restatement of the BBC in the case p = 1/2". *)

Definition count_conn (E : ngraph) (x y : 'I_m) : nat :=
  #| [set S : {set 'I_(size E)} | conn_sub E S x y] |.

(** Connection probability at p = 1/2 (§1: P_{1/2}[u ↔ v]). *)
Definition prob_conn (E : ngraph) (x y : 'I_m) : rat :=
  ((count_conn E x y)%:R / (2 ^ size E)%:R)%R.

End Graphs.

(** ** The bunkbed graph (§1, Conjecture 1.1)

    "Take two copies of G [...] and add all edges of the form (w, w'),
    where w ∈ T [...].  In the bunkbed percolation, the usual bond
    percolation is performed only on edges in G and G', while all edges
    in T are retained (i.e., not deleted)."

    The vertex (v, i) (v in copy i) is encoded as the nat 2*v + i. *)

(* Vertex (v, i) of the bunkbed; i = false: bottom, i = true: top. *)
Definition enc (v : nat) (i : bool) : nat := 2 * v + i.

Section Bunkbed.

Variable n : nat.  (* number of vertices of the base graph G *)

(** Horizontal edges: both copies of every edge of G (the percolated
    edges, §1: "performed only on edges in G and G'"). *)
Definition horiz_of (E : ngraph) : ngraph :=
  flatten [seq [:: (enc e.1 false, enc e.2 false);
                   (enc e.1 true,  enc e.2 true)] | e <- E].

(** Posts: the transversal edges (w, w'), w ∈ T; always retained
    (§1: "all edges in T are retained", "called posts"). *)
Definition posts_of (T : seq nat) : ngraph :=
  [seq (enc t false, enc t true) | t <- T].

(** Adjacency in a bunkbed percolation configuration: the horizontal
    edges selected by S together with all posts. *)
Definition adj_bb (E : ngraph) (T : seq nat)
                  (S : {set 'I_(size (horiz_of E))}) : rel 'I_(2 * n) :=
  [rel x y | has (fun i : 'I_(size (horiz_of E)) =>
               (i \in S) && @edge_has (2*n) (nth (0,0) (horiz_of E) i) x y)
               (enum 'I_(size (horiz_of E)))
  || has (fun p => @edge_has (2*n) p x y) (posts_of T)].

(** ** Bunkbed connection probability at p = 1/2 (§1: P^bb_{1/2})

    Uniform over subsets of horizontal edges; posts always present.
    This is P^bb_{1/2}[· ↔ ·] of Conjecture 1.1. *)

Definition count_bb (E : ngraph) (T : seq nat) (x y : 'I_(2 * n)) : nat :=
  #| [set S : {set 'I_(size (horiz_of E))} |
      connect (adj_bb E T S) x y] |.

Definition prob_bb (E : ngraph) (T : seq nat) (x y : 'I_(2 * n)) : rat :=
  ((count_bb E T x y)%:R / (2 ^ size (horiz_of E))%:R)%R.

End Bunkbed.

(** ** The gadget graph G_n (§4.1, Figure 4.1, §5)

    "Consider a weighted graph G_n on (n+1) vertices given in
    Figure 4.1.  Denote b := v_1 and c := v_n."  The edges are
    (a, v_k) — open with probability 1-p (Lemma 5.1, case (1)) — and
    (v_k, v_{k+1}) — open with probability p.  At p = 1/2 all weights
    agree, so we may and do use the unweighted simple graph with
    vertices a, v_1..v_n and edges {(a, v_k)} ∪ {(v_k, v_{k+1})}.

    We build G_14 with a, b = v_1, c = v_14 placed on given nat
    vertices and the interior vertices v_2..v_13 numbered off..off+11
    (12 interior vertices, so 27 = 14 + 13 edges). *)

Definition fan_edges (a b c off : nat) : ngraph :=
  [:: (a, b); (a, c)]                            (* spokes (a,v_1), (a,v_14) *)
  ++ [seq (a, off + k) | k <- iota 0 12]         (* spokes (a,v_2..v_13) *)
  ++ [:: (b, off)]                               (* path edge (v_1, v_2) *)
  ++ [seq (off + k, (off + k).+1) | k <- iota 0 11] (* path (v_2..v_13) *)
  ++ [:: (off + 11, c)].                         (* path edge (v_13, v_14) *)

(** ** The counterexample graph on 82 vertices (§4.2, Remark 4.2)

    Hollom's hypergraph H (Figure 3.1): vertices u_1..u_10 (we use
    0-based u_1 = 0, ..., u_10 = 9) and six 3-edges, listed here in the
    order (⊳) of the red path ρ (§3.3); each triple is (a, b, c) with a
    the transversal vertex.  "Take Hollom's hypergraph H from Figure 3.1
    and substitute for each 3-hyperedge with a graph G_n from Lemma 4.1,
    placing it so a is a transversal vertex while b = v_1 and c = v_n"
    (§4.2), with n = 14 (Remark 4.2): 10 + 6·12 = 82 vertices. *)

Definition hyperedges : seq (nat * nat * nat) :=
  [:: (1,0,2)   (* (u_1,u_2,u_3) : transversal u_2 *)
  ;   (1,3,4)   (* (u_2,u_4,u_5) : transversal u_2 *)
  ;   (6,4,5)   (* (u_5,u_6,u_7) : transversal u_7 *)
  ;   (6,3,7)   (* (u_4,u_7,u_8) : transversal u_7 *)
  ;   (8,2,5)   (* (u_3,u_6,u_9) : transversal u_9 *)
  ;   (8,7,9)   (* (u_8,u_9,u_10): transversal u_9 *)
  ].

Definition G82E : ngraph :=
  flatten [seq let '(a,b,c) := nth (0,0,0) hyperedges j in
               fan_edges a b c (10 + 12 * j) | j <- iota 0 6].

Definition n82 : nat := 82.       (* |V| = 82 (Remark 4.2) *)

Definition T82 : seq nat := [:: 1; 6; 8]. (* T = {u_2,u_7,u_9} (Fig. 3.1) *)

(** ** The main theorem (Theorem 1.2, optimized as in Remark 4.2)

    For the source u = u_1 and target v = u_10 of Hollom's
    hypergraph, in the bunkbed of the 82-vertex graph with posts at
    u_2, u_7, u_9:  P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v']. *)

(* The source u_1 and target u_10 in the two copies. *)
Definition src : 'I_(2 * n82) := insubd ord0 (enc 0 false).   (* (u_1, bottom) *)
Definition dst0 : 'I_(2 * n82) := insubd ord0 (enc 9 false). (* (u_10, bottom) *)
Definition dst1 : 'I_(2 * n82) := insubd ord0 (enc 9 true).  (* (u_10, top) *)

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
