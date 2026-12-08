(** * Glue.v — the six gadget placements

    Instantiation of Gadget.v's [Section FanGadget] (the G_14 mass
    distribution) at the six hyperedge placements of G82E, plus the
    alignment between Gadget.v's [istate] and GadgetS.v's [istate6]
    (the two istate conventions agree on every realizable pattern;
    the only divergent boolean pattern, a~b = false with a~c and
    b~c true, never occurs by transitivity of [connect]). *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement.
From Bunkbed Require Import AdjG82.
From Bunkbed Require Import Part.
From Bunkbed Require Import Gadget.
From Bunkbed Require Import GadgetS.

(** ** Per-placement facts (proved for all j, case-bashed at top level:
    inside a Section, case-analysis on a section Variable does not
    substitute the variable, so vm_compute cannot evaluate it) *)

Lemma gl_hga (j : 'I_6) : fa j < n82.
Proof. exact: fa_lt j. Qed.

Lemma gl_hgb (j : 'I_6) : fb j < n82.
Proof. exact: fb_lt j. Qed.

Lemma gl_hgc (j : 'I_6) : fc j < n82.
Proof. exact: fc_lt j. Qed.

Lemma gl_hoff (j : 'I_6) : foff j + 12 <= n82.
Proof. case: j => [[|[|[|[|[|[|jj]]]]]]] hb; by vm_compute. Qed.

Lemma gl_uniq (j : 'I_6) : uniq (fan_edges (fa j) (fb j) (fc j) (foff j)).
Proof. case: j => [[|[|[|[|[|[|jj]]]]]]] hb; by vm_compute. Qed.

(** every u-vertex is below 10 *)
Lemma hyperedge_lt10_a (j : 'I_6) : fa j < 10.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [/andP [h _] _].
exact: h.
Qed.

Lemma hyperedge_lt10_b (j : 'I_6) : fb j < 10.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [/andP [_ h] _].
exact: h.
Qed.

Lemma hyperedge_lt10_c (j : 'I_6) : fc j < 10.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [_ h].
exact: h.
Qed.

(** every interior vertex is at least 10 *)
Lemma foff_ge10 (j : 'I_6) (t : nat) : 10 <= foff j + t.
Proof. rewrite /foff addnA. exact: leq_addr. Qed.

Lemma gl_gai (j : 'I_6) :
  fa j \notin [seq foff j + t | t <- iota 0 12].
Proof.
apply/negP => /mapP [t ht hpl].
have hle : 10 <= fa j by rewrite hpl; exact: foff_ge10 j t.
move: (hyperedge_lt10_a j). by rewrite ltnNge => /negP; apply.
Qed.

Lemma gl_gbi (j : 'I_6) :
  fb j \notin [seq foff j + t | t <- iota 0 12].
Proof.
apply/negP => /mapP [t ht hpl].
have hle : 10 <= fb j by rewrite hpl; exact: foff_ge10 j t.
move: (hyperedge_lt10_b j). by rewrite ltnNge => /negP; apply.
Qed.

Lemma gl_gcint (j : 'I_6) :
  fc j \notin [seq foff j + t | t <- iota 0 12].
Proof.
apply/negP => /mapP [t ht hpl].
have hle : 10 <= fc j by rewrite hpl; exact: foff_ge10 j t.
move: (hyperedge_lt10_c j). by rewrite ltnNge => /negP; apply.
Qed.

Lemma gl_gac (j : 'I_6) : fa j != fc j.
Proof.
have hdiag : all [pred t | t.1.1 != t.2] hyperedges by [].
move/allP : hdiag => /(_ _ (tH_mem j)).
rewrite /fa /fc /tH. exact.
Qed.

(** ** The jth placement: mass instantiation *)

Section Placement6.

Variable j : 'I_6.

(** the placement istate (Gadget.v's one) *)
Definition pistate (S : {set 'I_27}) : nat :=
  Gadget.istate n82 (fa j) (fb j) (fc j) (foff j)
                (gl_hga j) (gl_hgb j) (gl_hgc j) S.

(** the five masses at placement j *)
Lemma gl_mass0 : #|{: {S : {set 'I_27} | pistate S == 0}}| = 59652328.
Proof.
exact: (Gadget.fan_mass0 n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)
          (gl_uniq j) (gl_gai j) (gl_gbi j) (gl_gcint j) (gl_gac j)).
Qed.

Lemma gl_mass1 : #|{: {S : {set 'I_27} | pistate S == 1}}| = 1.
Proof.
exact: (Gadget.fan_mass1 n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)
          (gl_uniq j) (gl_gai j) (gl_gbi j) (gl_gcint j) (gl_gac j)).
Qed.

Lemma gl_mass2 : #|{: {S : {set 'I_27} | pistate S == 2}}| = 29826157.
Proof.
exact: (Gadget.fan_mass2 n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)
          (gl_uniq j) (gl_gai j) (gl_gbi j) (gl_gcint j) (gl_gac j)).
Qed.

Lemma gl_mass3 : #|{: {S : {set 'I_27} | pistate S == 3}}| = 29826157.
Proof.
exact: (Gadget.fan_mass3 n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)
          (gl_uniq j) (gl_gai j) (gl_gbi j) (gl_gcint j) (gl_gac j)).
Qed.

Lemma gl_mass4 : #|{: {S : {set 'I_27} | pistate S == 4}}| = 14913085.
Proof.
exact: (Gadget.fan_mass4 n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)
          (gl_uniq j) (gl_gai j) (gl_gbi j) (gl_gcint j) (gl_gac j)).
Qed.

(** the full 2^27 account *)
Lemma gl_total :
  \sum_(sigma < 5) #|{: {S : {set 'I_27} | pistate S == sigma}}| =
  2 ^ 27.
Proof.
exact: (Gadget.fan_total n82 (fa j) (fb j) (fc j) (foff j)
          (gl_hga j) (gl_hgb j) (gl_hgc j) (gl_hoff j)).
Qed.

(** ** Alignment of the two istate conventions

    GadgetS.istate6 reads the three attachment-connection booleans in
    the [c01, c12, c02] decision-tree order with the convention
    0=abc, 1=a|bc, 2=ab|c, 3=ac|b, 4=none; Gadget.istate computes the
    same code via [pcode].  The istates disagree only at the pattern
    (c01=false, c02=true, c12=true), which never occurs: c~a and c~b
    give a~b by symmetry and transitivity of [connect]. *)

Lemma istate_align (S : {set 'I_27}) :
  istate6 j S = pistate S.
Proof.
rewrite /istate6 /pistate /GadgetS.istate /Gadget.istate
  /Gadget.pcode /fan_conn /fanR.
have vapeq : va n82 (fa j) (fa_lt j) = AO n82 (fa j) (gl_hga j).
  by apply: ord_inj.
have vbpeq : vb n82 (fb j) (fb_lt j) = BO n82 (fb j) (gl_hgb j).
  by apply: ord_inj.
have vcpeq : vc n82 (fc j) (fc_lt j) = CO n82 (fc j) (gl_hgc j).
  by apply: ord_inj.
rewrite vapeq vbpeq vcpeq.
set EO := AO n82 (fa j) (gl_hga j).
set EB := BO n82 (fb j) (gl_hgb j).
set EC := CO n82 (fc j) (gl_hgc j).
set E1 := fanE (fa j) (fb j) (fc j ) (foff j).
have e1 : connect (adj_sel n82 E1 S) EO EB =
          connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
                  EO EB by [].
have e2 : connect (adj_sel n82 E1 S) EO EC =
          connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
                  EO EC by [].
have e3 : connect (adj_sel n82 E1 S) EB EC =
          connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
                  EB EC by [].
rewrite e1 e2 e3.
case h01 : (connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
            EO EB);
case h02 : (connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
            EO EC);
case h12 : (connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
            EB EC) => //=.
exfalso.
have hRsym : symmetric
  (connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)).
  apply: connect_symmetric.
  exact: (fanR_sym n82 (fa j) (fb j) (fc j) (foff j) S).
have hbo : connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
  EB EO.
  apply: (connect_trans (y:=EC) h12).
  by rewrite -(hRsym EO EC); exact: h02.
have hba : connect (adj_sel n82 (fan_edges (fa j) (fb j) (fc j) (foff j)) S)
  EO EB.
  by rewrite -(hRsym EB EO); exact: hbo.
by rewrite hba in h01.
Qed.

End Placement6.
