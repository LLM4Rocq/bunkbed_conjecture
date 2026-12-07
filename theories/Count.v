(** * Count.v — splitting edge subsets and cardinal arithmetic
    for the bunkbed counterexample. *)

From mathcomp Require Import boot finset fintype path.
From Bunkbed Require Import Statement.

(* [path] shadows [fintype.split]: re-import so the ordinal split wins. *)
Import fintype.

Local Open Scope nat_scope.

(** ** Binary split of edge subsets *)

Definition setL (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m1} :=
  [set i | lshift m2 i \in S].

Definition setR (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) : {set 'I_m2} :=
  [set j | rshift m1 j \in S].

Definition setU (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2})
  : {set 'I_(m1 + m2)} :=
  [set x | match split x with inl i => i \in A | inr j => j \in B end].

Arguments setL {m1 m2} _.
Arguments setR {m1 m2} _.
Arguments setU {m1 m2} _ _.

Lemma split_lshift (m n : nat) (i : 'I_m) : split (lshift n i) = inl i.
Proof. by rewrite -[lshift n i]/(unsplit (inl _ i)) unsplitK. Qed.

Lemma split_rshift (m n : nat) (j : 'I_n) : split (rshift m j) = inr j.
Proof. by rewrite -[rshift m j]/(unsplit (inr _ j)) unsplitK. Qed.

Lemma setUL (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  setL (setU A B) = A.
Proof. by apply/setP => i; rewrite !inE split_lshift. Qed.

Lemma setUR (m1 m2 : nat) (A : {set 'I_m1}) (B : {set 'I_m2}) :
  setR (setU A B) = B.
Proof. by apply/setP => j; rewrite !inE split_rshift. Qed.

Lemma setLRK (m1 m2 : nat) (S : {set 'I_(m1 + m2)}) :
  setU (setL S) (setR S) = S.
Proof.
apply/setP => x; rewrite inE.
by case: (split_ordP x) => [i|j] ->; rewrite !inE.
Qed.

Lemma card_split (m1 m2 : nat)
      (P : {set 'I_m1} -> {set 'I_m2} -> bool) :
  #| [set S : {set 'I_(m1 + m2)} | P (setL S) (setR S)] | =
  #| [set p : {set 'I_m1} * {set 'I_m2} | P p.1 p.2] |.
Proof.
have injf : injective (fun p : {set 'I_m1} * {set 'I_m2} => setU p.1 p.2).
  move=> [A1 B1] [A2 B2] eqAB.
  have{eqAB} eqAB : setU A1 B1 = setU A2 B2 := eqAB.
  have eL : A1 = A2.
    by rewrite -[A1](setUL _ _ A1 B1) -[A2](setUL _ _ A2 B2) eqAB.
  have eR : B1 = B2.
    by rewrite -[B1](setUR _ _ A1 B1) -[B2](setUR _ _ A2 B2) eqAB.
  by rewrite eL eR.
rewrite -(card_imset _ injf). apply: eq_card => S.
apply/idP/imsetP => [PS | [[A B] HAB eqS]].
  rewrite inE in PS.
  exists (setL S, setR S); first by rewrite inE /=.
  by rewrite /= setLRK.
rewrite eqS /=.
rewrite inE !setUL !setUR; by rewrite inE in HAB.
Qed.

(** ** Reindexing finite ordinal enumerations along a bound equality *)

Lemma map_val_cast_ord (n n' : nat) (e : n = n') (s : seq 'I_n) :
  map val (map (@cast_ord _ _ e) s) = map val s.
Proof.
have vc : (val \o @cast_ord _ _ e) =1 val by move=> i.
by rewrite -map_comp (eq_map vc).
Qed.

Lemma map_val_lshift (m n : nat) (s : seq 'I_m) :
  map val (map (@lshift _ n) s) = map val s.
Proof.
have vl : (val \o @lshift m n) =1 val by move=> i.
by rewrite -map_comp (eq_map vl).
Qed.

Lemma map_val_rshift (m n : nat) (s : seq 'I_n) :
  map val (map (@rshift m _) s) = map (addn m \o val) s.
Proof. by rewrite -!map_comp; apply: eq_map => j; by []. Qed.

Lemma enum_cast_ord (n n' : nat) (e : n = n') :
  enum 'I_n' = map (@cast_ord _ _ e) (enum 'I_n).
Proof.
apply: (inj_map val_inj).
by rewrite map_val_cast_ord !val_enum_ord; case: _ / e.
Qed.

Lemma has_cast_ord (n n' : nat) (e : n = n') (P : pred 'I_n') :
  has P (enum 'I_n') =
  has (fun i : 'I_n => P (@cast_ord _ _ e i)) (enum 'I_n).
Proof. by rewrite (enum_cast_ord _ _ e) has_map. Qed.

Lemma cat_enum_ord (m n : nat) :
  enum 'I_(m + n) =
  map (lshift n) (enum 'I_m) ++ map (@rshift m n) (enum 'I_n).
Proof.
apply: (inj_map val_inj).
by rewrite val_enum_ord map_cat map_val_lshift map_val_rshift
           map_comp !val_enum_ord iotaD add0n -iotaDl addn0.
Qed.

(** ** Transport of edge sets along an equality of the size bound *)

Definition cast_ord_set (n n' : nat) (e : n = n') (S : {set 'I_n})
  : {set 'I_n'} := (@cast_ord _ _ e) @: S.

Arguments cast_ord_set {n n'} _ _.

Lemma imset_comp (aT rT sT : finType) (f : aT -> rT) (g : rT -> sT)
      (A : {set aT}) :
  g @: (f @: A) = (g \o f) @: A.
Proof.
apply/setP => y; apply/imsetP/imsetP => [[x /imsetP[z Hz ->] ->] | [x Hx ->]].
  by exists z.
exists (f x); last done.
by apply/imsetP; exists x.
Qed.

Lemma cast_ord_setE (n n' : nat) (e : n = n') (S : {set 'I_n})
      (t : 'I_n') :
  (t \in cast_ord_set e S) = (@cast_ord _ _ (esym e) t \in S).
Proof.
apply/imsetP/idP => [[i Hi ixt] | Ht].
  by rewrite ixt (@cast_ordK _ _ e).
by exists (@cast_ord _ _ (esym e) t) => //; rewrite (@cast_ordKV _ _ e).
Qed.

Lemma cast_ord_setK (n n' : nat) (e : n = n') :
  cancel (cast_ord_set e) (cast_ord_set (esym e)).
Proof.
have cK : (@cast_ord _ _ (esym e)) \o (@cast_ord _ _ e) =1 fun i => i
  by move=> i; apply: (@cast_ordK _ _ e).
by move=> S; rewrite /cast_ord_set imset_comp (eq_imset _ cK) imset_id.
Qed.

Lemma cast_ord_setKV (n n' : nat) (e : n = n') :
  cancel (cast_ord_set (esym e)) (cast_ord_set e).
Proof.
have cKV : (@cast_ord _ _ e) \o (@cast_ord _ _ (esym e)) =1 fun i => i
  by move=> i; apply: (@cast_ordKV _ _ e).
by move=> S; rewrite /cast_ord_set imset_comp (eq_imset _ cKV) imset_id.
Qed.

Lemma card_cast (n n' : nat) (e : n = n') (P : {set 'I_n'} -> bool) :
  #| [set S : {set 'I_n} | P (cast_ord_set e S)] | =
  #| [set S' : {set 'I_n'} | P S'] |.
Proof.
have inj : injective (cast_ord_set e) := can_inj (@cast_ord_setK _ _ e).
rewrite -(card_imset _ inj). apply: eq_card => S'.
apply/imsetP/idP => [[S HS eqS] | PS].
  by rewrite eqS inE; rewrite inE in HS.
rewrite inE in PS.
exists (cast_ord_set (esym e) S'); last by rewrite cast_ord_setKV.
by rewrite inE cast_ord_setKV.
Qed.

(** ** Adjacency of appended edge lists splits into the two blocks *)

Lemma adj_sel_cat (m : nat) (E1 E2 : ngraph)
      (S : {set 'I_(size E1 + size E2)}) (x y : 'I_m) :
  adj_sel m (E1 ++ E2) (cast_ord_set (esym (size_cat E1 E2)) S) x y =
  adj_sel m E1 (setL S) x y || adj_sel m E2 (setR S) x y.
Proof.
have vsL (i : 'I_(size E1)) :
  (@cast_ord _ _ (esym (size_cat E1 E2)) (lshift (size E2) i))
  = i :> nat := erefl.
have vsR (j : 'I_(size E2)) :
  (@cast_ord _ _ (esym (size_cat E1 E2)) (rshift (size E1) j))
  = size E1 + j :> nat := erefl.
have nthL (i : 'I_(size E1)) :
  nth (0,0) (E1 ++ E2)
        (@cast_ord _ _ (esym (size_cat E1 E2)) (lshift (size E2) i))
  = nth (0,0) E1 i.
  by rewrite (vsL i) nth_cat ltn_ord.
have nthR (j : 'I_(size E2)) :
  nth (0,0) (E1 ++ E2)
        (@cast_ord _ _ (esym (size_cat E1 E2)) (rshift (size E1) j))
  = nth (0,0) E2 j.
  by rewrite (vsR j) nth_cat ltnNge leq_addr /= addKn.
rewrite /adj_sel /=.
rewrite (has_cast_ord _ _ (esym (size_cat E1 E2)) _) cat_enum_ord
        has_cat !has_map.
apply: f_equal2; [apply: eq_has => i /= | apply: eq_has => j /=].
  by rewrite cast_ord_setE cast_ordK inE nthL.
by rewrite cast_ord_setE cast_ordK inE nthR.
Qed.

(** ** Edge trees: iterated binary splitting *)

Inductive etree : Type :=
| Leaf (E : ngraph)
| Node (l r : etree).

Fixpoint tflatten (t : etree) : ngraph :=
  match t with
  | Leaf E => E
  | Node l r => tflatten l ++ tflatten r
  end.

Fixpoint tprod (t : etree) : Type :=
  match t with
  | Leaf E => {set 'I_(size E)}
  | Node l r => (tprod l * tprod r)%type
  end.

Fixpoint tsplit (t : etree) : {set 'I_(size (tflatten t))} -> tprod t :=
  match t with
  | Leaf E => fun S => S
  | Node l r =>
      fun S : {set 'I_(size (tflatten (Node l r)))} =>
      let X := cast_ord_set (size_cat (tflatten l) (tflatten r)) S in
      (tsplit l (setL X), tsplit r (setR X))
  end.

Fixpoint tjoin (t : etree) : tprod t -> {set 'I_(size (tflatten t))} :=
  match t with
  | Leaf E => fun p => p
  | Node l r =>
      fun p : tprod (Node l r) =>
      match p with
      | (a, b) =>
        cast_ord_set (esym (size_cat (tflatten l) (tflatten r)))
                     (setU (tjoin l a) (tjoin r b))
      end
  end.

Lemma tsplit_Leaf (E : ngraph) (S : {set 'I_(size E)}) :
  tsplit (Leaf E) S = S.
Proof. by []. Qed.

Lemma tsplit_Node (l r : etree)
      (S : {set 'I_(size (tflatten (Node l r)))}) :
  tsplit (Node l r) S =
  (tsplit l (setL (cast_ord_set (size_cat (tflatten l) (tflatten r)) S)),
   tsplit r (setR (cast_ord_set (size_cat (tflatten l) (tflatten r)) S))).
Proof. by []. Qed.

Lemma tjoin_Leaf (E : ngraph) (p : tprod (Leaf E)) :
  tjoin (Leaf E) p = p.
Proof. by []. Qed.

Lemma tjoin_Node (l r : etree) (a : tprod l) (b : tprod r) :
  tjoin (Node l r) (a, b) =
  cast_ord_set (esym (size_cat (tflatten l) (tflatten r)))
               (setU (tjoin l a) (tjoin r b)).
Proof. by []. Qed.

Lemma tsplitK (t : etree) : cancel (tsplit t) (tjoin t).
Proof.
elim: t => [E|l IHl r IHr]; first by move=> S.
by move=> S; rewrite tsplit_Node tjoin_Node !IHl !IHr setLRK
                    cast_ord_setK.
Qed.

Lemma tjoinK (t : etree) : cancel (tjoin t) (tsplit t).
Proof.
elim: t => [E|l IHl r IHr]; first by move=> p.
by move=> [a b]; rewrite tjoin_Node tsplit_Node cast_ord_setKV
                    !setUL !setUR !IHl !IHr.
Qed.

(** ** Tree-shaped cardinals *)

Fixpoint tall (t : etree) (f : forall E : ngraph, pred {set 'I_(size E)})
  : pred (tprod t) :=
  match t with
  | Leaf E => [pred s | f E s]
  | Node l r => [pred p | tall l f p.1 && tall r f p.2]
  end.

Fixpoint tnum (t : etree) (f : forall E : ngraph, pred {set 'I_(size E)})
  : nat :=
  match t with
  | Leaf E => #| [set s : {set 'I_(size E)} | f E s] |
  | Node l r => tnum l f * tnum r f
  end.

Lemma tall_Node (l r : etree)
      (f : forall E : ngraph, pred {set 'I_(size E)})
      (a : tprod l) (b : tprod r) :
  tall (Node l r) f (a, b) = (tall l f a && tall r f b).
Proof. by []. Qed.

Lemma tnum_Node (l r : etree)
      (f : forall E : ngraph, pred {set 'I_(size E)}) :
  tnum (Node l r) f = tnum l f * tnum r f.
Proof. by []. Qed.

Lemma tcard (t : etree) (f : forall E : ngraph, pred {set 'I_(size E)}) :
  #| [set S : {set 'I_(size (tflatten t))} | tall t f (tsplit t S)] | =
  tnum t f.
Proof.
induction t as [E | l IHl r IHr].
  by rewrite [tnum _ _]/=
    -[LHS]/( #| [set S : {set 'I_(size E)} | f E S] | ).
rewrite tnum_Node -IHl -IHr.
have tset :
  [set S : {set 'I_(size (tflatten (Node l r)))} |
     tall (Node l r) f (tsplit (Node l r) S)] =
  [set S : {set 'I_(size (tflatten (Node l r)))} |
     tall l f (tsplit l (setL (cast_ord_set
       (size_cat (tflatten l) (tflatten r)) S)))
  && tall r f (tsplit r (setR (cast_ord_set
       (size_cat (tflatten l) (tflatten r)) S)))].
  by apply/setP => S; rewrite !inE tsplit_Node tall_Node.
rewrite tset.
rewrite -[size (tflatten (Node l r))]/(size (tflatten l ++ tflatten r)).
rewrite (card_cast _ _ (size_cat (tflatten l) (tflatten r))
        (fun X : {set 'I_(size (tflatten l) + size (tflatten r))} =>
           tall l f (tsplit l (setL X)) &&
           tall r f (tsplit r (setR X)))).
rewrite (card_split _ _
        (fun (A : {set 'I_(size (tflatten l))})
             (B : {set 'I_(size (tflatten r))}) =>
           tall l f (tsplit l A) && tall r f (tsplit r B))).
have setXQ :
  [set p : {set 'I_(size (tflatten l))} * {set 'I_(size (tflatten r))} |
     tall l f (tsplit l p.1) && tall r f (tsplit r p.2)] =
  setX [set A | tall l f (tsplit l A)] [set B | tall r f (tsplit r B)].
  by apply/setP => -[A B]; rewrite !inE.
by rewrite setXQ cardsX.
Qed.

(** ** Grouping subsets by a code *)

Lemma count_group (m K : nat) (code : {set 'I_m} -> 'I_K)
      (p : 'I_K -> bool) :
  #| [set S | p (code S)] | =
  \sum_(C : 'I_K | p C) #| [set S | code S == C] |.
Proof.
rewrite -sum1dep_card.
rewrite (partition_big code p (fun _ => id)).
apply: eq_bigr => C pC.
rewrite -sum1dep_card.
apply: eq_bigl => S.
case: eqP => [-> | _]; first by rewrite pC.
by rewrite andbF.
Qed.

(** ** Instance: the G82 edge tree *)

(** Six gadget blocks in hyperedge order; offsets 10 + 12 * j, j = 0..5. *)
Definition tG82 : etree :=
  Node (Leaf (fan_edges 1 0 2 10))
  (Node (Leaf (fan_edges 1 3 4 22))
  (Node (Leaf (fan_edges 6 4 5 34))
  (Node (Leaf (fan_edges 6 3 7 46))
  (Node (Leaf (fan_edges 8 2 5 58))
        (Leaf (fan_edges 8 7 9 70)))))).

Lemma tflatten_tG82 : tflatten tG82 = G82E.
Proof. by vm_compute. Qed.

Lemma size_fan (a b c off : nat) : size (fan_edges a b c off) = 27.
Proof. by rewrite !size_cat !size_map !size_iota. Qed.
