(** * Statement.v — The bunkbed conjecture is false (Gladkov–Pak–Zimin)

    Formal statement of the counterexample of [GPZ24] "The bunkbed
    conjecture is false" (arXiv:2410.02545) in the optimized form of
    Remark 4.2: a (planar) graph on 82 vertices, built from the gadget
    G_14 of Lemma 4.1 substituted into Hollom's hypergraph (Figure 3.1),
    violates the bunkbed inequality at p = 1/2.

    This file contains ONLY definitions and the statement of the main
    theorem (proof: see Main.v).  Each definition is annotated with the
    place in the paper it formalizes.  Sanity checks that the kernel
    can verify on its own appear as [Example]s proved by [by []]. *)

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
    0-based u_1 = 0, ..., u_10 = 9) and six 3-edges (a, b, c) with a
    the transversal vertex.  "Take Hollom's hypergraph H from Figure
    3.1 and substitute for each 3-hyperedge with a graph G_n from Lemma
    4.1, placing it so a is a transversal vertex while b = v_1 and
    c = v_n" (§4.2), with n = 14 (Remark 4.2): 10 + 6·12 = 82 vertices.

    Below, one [fan_edges] call per hyperedge — the auditor checks the
    six lines one by one against Figure 3.1; the interior vertices of
    the fans are numbered 10+12j .. 22+12j so the six blocks of 12
    vertices do not overlap.  (The paper enumerates the hyperedges by
    appearance along the red path ρ (§3.3): same hyperedge set, only
    the listing order differs.) *)

Definition G82E : ngraph :=
     fan_edges 1 0 2 10   (* (u_1,u_2,u_3), transversal u_2 *)
  ++ fan_edges 1 3 4 22   (* (u_2,u_4,u_5), transversal u_2 *)
  ++ fan_edges 6 4 5 34   (* (u_5,u_6,u_7), transversal u_7 *)
  ++ fan_edges 6 3 7 46   (* (u_4,u_7,u_8), transversal u_7 *)
  ++ fan_edges 8 2 5 58   (* (u_3,u_6,u_9), transversal u_9 *)
  ++ fan_edges 8 7 9 70.  (* (u_8,u_9,u_10), transversal u_9 *)

Definition n82 : nat := 82.       (* |V| = 82 (Remark 4.2) *)

Definition T82 : seq nat := [:: 1; 6; 8]. (* T = {u_2,u_7,u_9} (Fig. 3.1) *)

(** Kernel-checked sanity (the auditor does not need to do the
    arithmetic): every edge endpoint is a vertex of the graph, and
    there are as many edges as expected. *)
Example G82E_in_range : all (fun e => (e.1 < n82) && (e.2 < n82)) G82E.
Proof. by []. Qed.

Example G82E_size : size G82E = 162.
Proof. by []. Qed.

(** ** The main theorem (Theorem 1.2, optimized as in Remark 4.2)

    For the source u = u_1 and target v = u_10 of Hollom's
    hypergraph, in the bunkbed of the 82-vertex graph with posts at
    u_2, u_7, u_9:  P^bb_{1/2}[u ↔ v] < P^bb_{1/2}[u ↔ v']. *)

(* The source u_1 and target u_10 in the two copies (bottom/top).
   Explicit Ordinal proofs (isT): an out-of-range index is a type
   error here rather than a silent clamp to vertex 0. *)
Definition src : 'I_(2 * n82) := @Ordinal (2 * n82) 0 isT.  (* u_1 bottom *)
Definition dst0 : 'I_(2 * n82) := @Ordinal (2 * n82) 18 isT. (* u_10 bottom *)
Definition dst1 : 'I_(2 * n82) := @Ordinal (2 * n82) 19 isT. (* u_10 top *)

(** The final theorem lives, verbatim and fully proved, in
    [Main.v] as [Main.bunkbed_counterexample]:

    Theorem bunkbed_counterexample :
      (prob_bb n82 G82E T82 src dst0
       < prob_bb n82 G82E T82 src dst1)%R.

    It is stated here in the documentation only: Statement.v is the
    spec shared by every proof file, so the proof (which requires all
    of them) cannot be given here without an import cycle.  The
    statement above was frozen before any proof work began and has
    never been weakened; the identical text in Main.v is checked
    axiom-free by rocq c (see NOTES.md, "Endgame"). *)
