(** * GadgetS.v — the summary/clique layer of the fan gadget (§4-5)

    Restricted to its three attachment vertices [a], [b = v_1],
    [c = v_14], the connectivity of the fan gadget
    [fan_edges a b c off] is one of the five I-state cliques.
    Key point: the I-state code [istate S] is computed directly from
    the three connection booleans, so the summary/clique
    correspondence [fan_conn_tcliq] is a finite case analysis on the
    booleans, closed by reflexivity, symmetry and transitivity of
    [connect].  The heavy enumeration (which istates occur, and with
    what masses) is Gadget.v's chain-DP business, not this file's.

    Approach for [fan_conn_tcliq]: split [i j : 'I_3] into the 9
    concrete label pairs, expose the connect booleans and case on all
    three; the five realizable patterns check by computation, the
    three impossible ones are discharged by transitivity. *)

From mathcomp Require Import boot fintype finset path.
From Bunkbed Require Import Statement Part Perc.

Local Open Scope nat_scope.

(** ** Part A — the abstract fan *)

Section FanSummary.

Variable (n : nat) (ga gb gc goff : nat).

(** Only the attachment ordinals are needed: the clique form never
    looks inside the fan's interior.  (Interface note: [fanE] is a
    plain section definition rather than a notation, which cannot
    outlive a section whose variables it mentions; it exports to
    [fanE ga gb gc goff].) *)
Hypothesis (hga : ga < n) (hgb : gb < n) (hgc : gc < n).

Definition fanE : ngraph := fan_edges ga gb gc goff.

Lemma size_fanE : size fanE = 27. Proof. by []. Qed.

Definition va : 'I_n := Ordinal hga.
Definition vb : 'I_n := Ordinal hgb.
Definition vc : 'I_n := Ordinal hgc.

(** adjacency of the fan with edge subset S *)
Definition fanR (S : {set 'I_(size fanE)}) : rel 'I_n := adj_sel n fanE S.

(** the three attachment labels *)
Definition o30 : 'I_3 := Ordinal (isT : 0 < 3).
Definition o31 : 'I_3 := Ordinal (isT : 1 < 3).
Definition o32 : 'I_3 := Ordinal (isT : 2 < 3).

(** attachment vertex of a label: 0 ↦ a, 1 ↦ b, 2 ↦ c *)
Definition vtx (i : 'I_3) : 'I_n := nth va [:: va; vb; vc] i.

(** connectivity restricted to the attachments *)
Definition fan_conn (S : {set 'I_(size fanE)}) : rel 'I_3 :=
  [rel i j | connect (fanR S) (vtx i) (vtx j)].

(** I-state: the partition code of the three attachments, read off
    the connection booleans [c01 = a~b], [c12 = b~c], [c02 = a~c]:
    0 = abc, 1 = a|bc, 2 = ab|c, 3 = ac|b, 4 = a|b|c.
    (Transitively impossible boolean patterns — which never occur —
    are mapped arbitrarily: the tree uses [c01, c12, c02] order.) *)
Definition istate (S : {set 'I_(size fanE)}) : nat :=
  if connect (fanR S) va vb then (if connect (fanR S) va vc then 0 else 2)
  else (if connect (fanR S) vb vc then 1
        else (if connect (fanR S) va vc then 3 else 4)).

(** the non-diagonal class of the σ-clique *)
Definition gp (σ : nat) : pred 'I_3 :=
  match σ with
  | 0 => xpredT              (* abc : everything *)
  | 1 => [pred i | i != o30] (* a|bc : class {b, c} *)
  | 2 => [pred i | i != o32] (* ab|c : class {a, b} *)
  | 3 => [pred i | i != o31] (* ac|b : class {a, c} *)
  | _ => xpred0              (* a|b|c : nothing *)
  end.

(** clique of istate-partition σ: 0 = total; 1 = {b,c} (+ diagonal);
    2 = {a,b} (+ diagonal); 3 = {a,c} (+ diagonal); else diagonal *)
Definition tcliq (σ : nat) : rel 'I_3 :=
  [rel i j | (i == j) || (gp σ i && gp σ j)].

(** the attachment set of the fan *)
Definition Wfan : pred 'I_n :=
  [pred w | (w == va) || (w == vb) || (w == vc)].

(** *** Small structural facts *)

Lemma ord3E (i : 'I_3) : i = o30 \/ i = o31 \/ i = o32.
Proof.
have bi := ltn_ord i.
case: i bi => [[|[|[|k]]] bk] _ /=.
- left. by apply: val_inj.
- right; left. by apply: val_inj.
- right; right. by apply: val_inj.
by exfalso; move: bk; rewrite !ltnS ltn0 => hk; discriminate hk.
Qed.

Lemma vtx0 : vtx o30 = va. Proof. by []. Qed.
Lemma vtx1 : vtx o31 = vb. Proof. by []. Qed.
Lemma vtx2 : vtx o32 = vc. Proof. by []. Qed.

Lemma fan_connE (S : {set 'I_(size fanE)}) (i j : 'I_3) :
  fan_conn S i j = connect (fanR S) (vtx i) (vtx j).
Proof. by []. Qed.

Lemma fanR_sym (S : {set 'I_(size fanE)}) : symmetric (fanR S).
Proof.
by move=> x y; rewrite /fanR /=; apply: eq_has => i;
  rewrite /edge_has orbC.
Qed.

Lemma fan_conn_sym (S : {set 'I_(size fanE)}) : symmetric (fan_conn S).
Proof.
exact: (fun i j => @connect_symmetric _ _ (fanR_sym S) (vtx i) (vtx j)).
Qed.

Lemma tcliq_sym (σ : nat) : symmetric (tcliq σ).
Proof.
by move=> i j; rewrite /tcliq /= (eq_sym i j) (andbC (gp σ i) (gp σ j)).
Qed.

Lemma istate_range (S : {set 'I_(size fanE)}) : istate S < 5.
Proof.
rewrite /istate.
by case h01: (connect (fanR S) va vb); case h02: (connect (fanR S) va vc);
  case h12: (connect (fanR S) vb vc); rewrite ?h01 ?h02 ?h12.
Qed.

(** the restricted summary is the istate clique: finite case analysis
    on the connection booleans; transitivity kills the impossible
    (t,t,f), (t,f,t) and (f,t,t) shapes *)
Lemma fan_conn_tcliq (S : {set 'I_(size fanE)}) :
  fan_conn S =2 tcliq (istate S).
Proof.
have hS := fanR_sym S.
have hT1 : connect (fanR S) va vb -> connect (fanR S) va vc ->
           connect (fanR S) vb vc.
  move=> hab hac.
  have hba : connect (fanR S) vb va
    by rewrite (@connect_symmetric _ _ hS); exact: hab.
  exact: connect_trans hba hac.
have hT2 : connect (fanR S) va vb -> connect (fanR S) vb vc ->
           connect (fanR S) va vc.
  move=> hab hbc. exact: connect_trans hab hbc.
have hT3 : connect (fanR S) va vc -> connect (fanR S) vb vc ->
           connect (fanR S) va vb.
  move=> hac hbc.
  have hcb : connect (fanR S) vc vb
    by rewrite (@connect_symmetric _ _ hS); exact: hbc.
  exact: connect_trans hac hcb.
move=> i j.
have [->|[->|->]] := ord3E i; have [->|[->|->]] := ord3E j;
  rewrite fan_connE ?vtx0 ?vtx1 ?vtx2; rewrite /istate;
  case h01: (connect (fanR S) va vb);
  case h12: (connect (fanR S) vb vc);
  case h02: (connect (fanR S) va vc);
  rewrite ?h01 ?h12 ?h02;
  first [ done
        | exact: h01 | exact: h02 | exact: h12
        | exact: connect0
        | rewrite (@connect_symmetric _ _ hS vb va); exact: h01
        | rewrite (@connect_symmetric _ _ hS vc va); exact: h02
        | rewrite (@connect_symmetric _ _ hS vc vb); exact: h12
        | have hh := hT1 h01 h02; rewrite h12 in hh; discriminate hh
        | have hh := hT2 h01 h12; rewrite h02 in hh; discriminate hh
        | have hh := hT3 h02 h12; rewrite h01 in hh; discriminate hh ].
Qed.

(** *** The summary form: restricted to W, the fan's summary is the
        istate clique on the attachment labels *)
Lemma fan_summ (S : {set 'I_(size fanE)}) (u v : 'I_n) :
  Summ n Wfan (fanR S) u v =
  Wfan u && Wfan v &&
  [exists i : 'I_3, [exists j : 'I_3,
      (vtx i == u) && (vtx j == v) && tcliq (istate S) i j]].
Proof.
apply/idP/idP; last first.
  move=> /andP [/andP [hu hv]].
  move=> /existsP [i /existsP [j /andP [/andP [hi hj] ht]]].
  move/eqP: hi => hi; move/eqP: hj => hj.
  rewrite /Summ /= hu hv /=.
  rewrite -(fan_conn_tcliq S i j) in ht.
  rewrite -hi -hj.
  exact: ht.
rewrite /Summ /= => /andP [/andP [hu hv] hconn].
move: hconn; rewrite hu hv /=.
move: hu hv; rewrite /Wfan /=.
move=> /orP [/orP [/eqP -> | /eqP ->] | /eqP -> ];
  move=> /orP [/orP [/eqP -> | /eqP ->] | /eqP -> ].
- move=> hconn.
  apply/existsP; exists o30; apply/existsP; exists o30.
  have -> : vtx o30 == va by exact: eqxx va.
  by rewrite -(fan_conn_tcliq S o30 o30); exact: hconn.
- move=> hconn.
  apply/existsP; exists o30; apply/existsP; exists o31.
  have -> : vtx o30 == va by exact: eqxx va.
  have -> : vtx o31 == vb by exact: eqxx vb.
  by rewrite -(fan_conn_tcliq S o30 o31); exact: hconn.
- move=> hconn.
  apply/existsP; exists o30; apply/existsP; exists o32.
  have -> : vtx o30 == va by exact: eqxx va.
  have -> : vtx o32 == vc by exact: eqxx vc.
  by rewrite -(fan_conn_tcliq S o30 o32); exact: hconn.
- move=> hconn.
  apply/existsP; exists o31; apply/existsP; exists o30.
  have -> : vtx o31 == vb by exact: eqxx vb.
  have -> : vtx o30 == va by exact: eqxx va.
  by rewrite -(fan_conn_tcliq S o31 o30); exact: hconn.
- move=> hconn.
  apply/existsP; exists o31; apply/existsP; exists o31.
  have -> : vtx o31 == vb by exact: eqxx vb.
  by rewrite -(fan_conn_tcliq S o31 o31); exact: hconn.
- move=> hconn.
  apply/existsP; exists o31; apply/existsP; exists o32.
  have -> : vtx o31 == vb by exact: eqxx vb.
  have -> : vtx o32 == vc by exact: eqxx vc.
  by rewrite -(fan_conn_tcliq S o31 o32); exact: hconn.
- move=> hconn.
  apply/existsP; exists o32; apply/existsP; exists o30.
  have -> : vtx o32 == vc by exact: eqxx vc.
  have -> : vtx o30 == va by exact: eqxx va.
  by rewrite -(fan_conn_tcliq S o32 o30); exact: hconn.
- move=> hconn.
  apply/existsP; exists o32; apply/existsP; exists o31.
  have -> : vtx o32 == vc by exact: eqxx vc.
  have -> : vtx o31 == vb by exact: eqxx vb.
  by rewrite -(fan_conn_tcliq S o32 o31); exact: hconn.
- move=> hconn.
  apply/existsP; exists o32; apply/existsP; exists o32.
  have -> : vtx o32 == vc by exact: eqxx vc.
  by rewrite -(fan_conn_tcliq S o32 o32); exact: hconn.
Qed.

End FanSummary.

(** ** Part B — the six placements for G82E *)

Definition tH (j : 'I_6) : nat * nat * nat := nth (0,0,0) hyperedges j.
Definition fa (j : 'I_6) : nat := (tH j).1.1.
Definition fb (j : 'I_6) : nat := (tH j).1.2.
Definition fc (j : 'I_6) : nat := (tH j).2.
Definition foff (j : 'I_6) : nat := 10 + 12 * j.

(** hyperedge vertices are u_1..u_10, i.e. nats below 10 *)
Lemma hyperedges_lt10 :
  all [pred t | (t.1.1 < 10) && (t.1.2 < 10) && (t.2 < 10)] hyperedges.
Proof. by []. Qed.

Lemma tH_mem (j : 'I_6) : tH j \in hyperedges.
Proof. by have hj : j < size hyperedges := ltn_ord j;
  have := mem_nth (0,0,0) hj. Qed.

Lemma fa_lt (j : 'I_6) : fa j < n82.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [/andP [h _] _].
exact: ltn_trans h (isT : 10 < n82).
Qed.

Lemma fb_lt (j : 'I_6) : fb j < n82.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [/andP [_ h] _].
exact: ltn_trans h (isT : 10 < n82).
Qed.

Lemma fc_lt (j : 'I_6) : fc j < n82.
Proof.
move/allP : hyperedges_lt10 => /(_ _ (tH_mem j)) /andP [_ h].
exact: ltn_trans h (isT : 10 < n82).
Qed.

Section Inst6.

Variable (j : 'I_6).

(** the j-th substituted gadget (hyperedge j placed at 10 + 12j) *)
Definition fanE6 : ngraph := fan_edges (fa j) (fb j) (fc j) (foff j).
Definition fanR6 (S : {set 'I_27}) : rel 'I_n82 := adj_sel n82 fanE6 S.

Definition va6 : 'I_n82 := Ordinal (fa_lt j).
Definition vb6 : 'I_n82 := Ordinal (fb_lt j).
Definition vc6 : 'I_n82 := Ordinal (fc_lt j).
Definition vtx6 (i : 'I_3) : 'I_n82 := nth va6 [:: va6; vb6; vc6] i.

Definition W6 : pred 'I_n82 :=
  [pred w | (w == va6) || (w == vb6) || (w == vc6)].

(** the I-state of the j-th gadget *)
Definition istate6 (S : {set 'I_27}) : nat :=
  @istate n82 (fa j) (fb j) (fc j) (foff j) (fa_lt j) (fb_lt j)
          (fc_lt j) S.

(** Part-A summary at placement j *)
Lemma fan_summ6 (S : {set 'I_27}) (u v : 'I_n82) :
  Summ n82 W6 (fanR6 S) u v =
  W6 u && W6 v &&
  [exists i : 'I_3, [exists k : 'I_3,
      (vtx6 i == u) && (vtx6 k == v) && tcliq (istate6 S) i k]].
Proof.
exact: @fan_summ n82 (fa j) (fb j) (fc j) (foff j) (fa_lt j) (fb_lt j)
  (fc_lt j) S u v.
Qed.

End Inst6.
