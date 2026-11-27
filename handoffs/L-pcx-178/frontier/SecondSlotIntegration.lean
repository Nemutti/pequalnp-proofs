import UniversalSpectrum
-- f3997cb7d7405f70f793e9293a98c55764b3982566ee6ec802b3ba82e47a57ab

namespace PEqualNP.Outside.Astra178.MarkedCover.TwoExit
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
theorem res_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D Q : LinClause V}
    (res : IsLinResolvent C D Q) (satC : LinClauseSat a C) (satD : LinClauseSat a D) :
    LinClauseSat a Q := by
  obtain ⟨f,_,_,rfl⟩ := res
  obtain ⟨c,cm,good⟩ := satC
  obtain ⟨d,dm,valid⟩ := satD
  by_cases eq : c = (f,false)
  · subst c
    have keep : d ≠ (f,true) := by
      intro e
      subst d
      exact Bool.false_ne_true (good.mp (valid.mpr rfl))
    exact ⟨d,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep,dm⟩),valid⟩
  · exact ⟨c,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,cm⟩),good⟩

private theorem slot_pair_iff (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) :
    (i,s)∈D.slotSet ↔ i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simp [TraceDAG.slotSet]

theorem slot_used_of_input (D : TraceDAG ht) (i : Fin t.length) (active : D.active i)
    (s : InputSlot) (C : LinClause V) (hs : t[i.val].slotInput s=some C) :
    validSlotUse D (chosenParent ht i s) i := by
  classical
  have ok : s∈t[i.val].validSlots := by
    cases e : t[i.val] <;> cases s <;> simp_all [Action.slotInput,Action.validSlots]
  exact ⟨s,(slot_pair_iff D i s).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,ok⟩,
    trace_dag_slotTarget_eq_parent D i s hs⟩

theorem rawRule (ht : Traced F t) : ∀ e∈t, e.sound F := by
  induction ht with
  | nil => simp
  | @cons e t _ rule _ ih =>
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ rule) (ih v)

theorem actual_private_walk_to (D : TraceDAG ht) (source : Fin t.length) (C : LinClause V)
    (unique : ∀ j, D.active j → t[j.val]=.ax C → j=source)
    (a : V → Bool) (priv : privateAt F C a) (dest : Fin t.length)
    (badDest : D.active dest ∧ ¬LinClauseSat a t[dest.val].output) :
    FalsePath.Walk (validSlotUse D) (fun i => D.active i ∧ ¬LinClauseSat a t[i.val].output) source dest := by
  classical
  let bad (j : Fin t.length) := D.active j ∧ ¬LinClauseSat a t[j.val].output
  have walk (i : Fin t.length) (bi : bad i) (different : i≠source) : ∃ j,
      t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
    have route (s : InputSlot) (P : LinClause V) (hs : t[i.val].slotInput s=some P)
        (bp : ¬LinClauseSat a P) : ∃ j, t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
      let j := chosenParent ht i s
      obtain ⟨lt,out⟩ := chosenParent_later ht i s hs
      have bounded := j.isLt
      have smaller : t.length-j.val<t.length-i.val := by change i.val<j.val at lt; omega
      exact ⟨j,smaller,slot_used_of_input D i bi.1 s P hs,
        D.parentActive i bi.1 s P hs,by simpa only [j,out] using bp⟩
    have rule := rawRule ht t[i.val] (List.getElem_mem _)
    obtain ⟨active,fail⟩ := bi
    cases e : t[i.val] with
    | ax B =>
      rw [e] at rule fail
      have ne : B≠C := by rintro rfl; exact different (unique i active e)
      exact (fail (priv B rule ne)).elim
    | weak B Q =>
      rw [e] at rule fail
      exact route .weak B (by simp [e,Action.slotInput]) (fun yes => fail (rule a yes))
    | res B Q f =>
      rw [e] at rule fail
      by_cases sb : LinClauseSat a B
      · apply route .right Q (by simp [e,Action.slotInput])
        intro sq
        exact fail (res_sound a ⟨f,rule.1,rule.2,rfl⟩ sb sq)
      · exact route .left B (by simp [e,Action.slotInput]) sb
  exact FalsePath.path_from_unique_source _ source walk dest badDest


end PEqualNP.Outside.Astra178.MarkedCover.TwoExit

namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}

/-- The first cut reached from this source. Internal occurrences each have a single user slot. -/
theorem edge_lt {D : TraceDAG ht} {i j} (e : validSlotUse D i j) : j.val < i.val := by
  classical
  obtain ⟨s,slot,eq⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
  exact eq ▸ (chosenParent_later ht j s hs).1

theorem walk_le {D : TraceDAG ht} {i j} {bad : Fin t.length → Prop}
    (w : FalsePath.Walk (validSlotUse D) bad i j) : j.val ≤ i.val := by
  induction w with
  | nil => exact le_refl _
  | cons h e tail ih => exact ih.trans (edge_lt e).le


end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut GadgetTree
def tenRows (n : Fin 10) (i : Fin 3) : Fin 5 :=
  ([0,1,2,0,1,3,0,1,4,0,2,3,0,2,4,0,3,4,1,2,3,1,2,4,1,3,4,2,3,4] : List (Fin 5)).getD (3*n.val+i.val) 0
private def firstSpare (n : Fin 10) : Fin 5 := ([3,2,2,1,1,1,0,0,0,0] : List (Fin 5)).getD n.val 0
private def secondSpare (n : Fin 10) : Fin 5 := ([4,4,3,4,3,2,4,3,2,1] : List (Fin 5)).getD n.val 0

def tenGrids (n : Fin 10) : GridRows where
  row := tenRows n
  spare₁ := firstSpare n
  spare₂ := secondSpare n
  inj := fun {a b} => (show ∀ n : Fin 10, ∀ a b : Fin 3, tenRows n a=tenRows n b → a=b by decide) n a b
  cover := (show ∀ (n : Fin 10) (x : Fin 5), (∃ k, x=tenRows n k) ∨
    x=firstSpare n ∨ x=secondSpare n by decide) n


end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.MarkedCover.Grants
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
theorem source_legal {F : Finset (LinClause V)} {K : Finset (Finset V)}
    (t : T V) (h : legal F K t) :
    (∀ E∈edges t, E∈K) ∧ ∀ C∈otherLeaves t, C∈F ∧ C∉K.image edgeClause := by
  induction t with
  | edge b E => cases b <;> simp_all [edges,otherLeaves,legal]
  | other b C => cases b <;> simp_all [edges,otherLeaves,legal]
  | weak C t ih => exact ih h
  | res f l r il ir =>
    obtain ⟨ea,oa⟩ := il h.1
    obtain ⟨eb,ob⟩ := ir h.2.1
    exact ⟨fun E he => (Finset.mem_union.mp he).elim (ea E) (eb E),
      fun C hc => (Finset.mem_union.mp hc).elim (oa C) (ob C)⟩


end PEqualNP.Outside.Astra178.MarkedCover.Grants

namespace PEqualNP.Outside.Astra178.MarkedCover.Grants
open PEqualNP.ProofComplexity

theorem at_least_sixteen (X : Finset Var)
    (all : ∀ w : Crit,∃ z∈X,z∈critEdge w) : 16≤X.card := by
  classical
  have no : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) X)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w m
    obtain ⟨z,zx,ze⟩ := all w
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp m).2 ze zx
  have low := crit_inventory_sharp X
  simpa [no] using low


end PEqualNP.Outside.Astra178.MarkedCover.Grants

namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover MultiCutTree.OwnerInventory
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem twenty_forest_cost (unique : (t.map Action.output).Nodup) :
    20≤forestCost D+(∑ i∈D.nodes,(D.outdegree i-2)) := by
  classical
  have occ := every_raw_axiom_active D essential
  have eocc (E : Finset Var) (he : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))
  let ts := (cuts D).toList.map (markedAt D Astra178.edges)
  have both : ∀ u∈ts,legal raw Astra178.edges u ∧ forced raw u := by
    intro u hu
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hu
    exact full_good D Astra178.edges unique i (starCuts_active D (Finset.mem_toList.mp m))
  have cover := php_forest_spare_budget ts (fun u m => (both u m).1) (fun u m => (both u m).2) (by
    intro E he
    obtain ⟨i,m,em⟩ := all_edges_somewhere D Astra178.edges unique eocc E he
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr m,rfl⟩,em⟩)
  have wasteEq := sum_list_nodes (cuts D) (fun i => unmarkedPortals (markedAt D Astra178.edges i))
  have costEq := sum_list_nodes (cuts D) (fun i =>
    cost isCollision (markedAt D Astra178.edges i)+bare (markedAt D Astra178.edges i))
  change 16+_≤_ at cover
  simp only [ts,List.map_map] at cover
  have c : 16+(∑ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i))≤
      ∑ i∈cuts D,(cost isCollision (markedAt D Astra178.edges i)+bare (markedAt D Astra178.edges i)) := by
    rw [←wasteEq,←costEq]
    exact cover
  change 16+_≤forestCost D at c
  by_contra! small
  have low := three_star_tokens D unique occ
  have bound : slack D≤3 := by unfold slack; omega
  have tight : forestCost D≤16+∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i) := by
    unfold slack at low
    omega
  obtain ⟨X,G,plan⟩ := GrantFlow.certified_paid_assignment D unique occ tight
  exact tight_three_impossible D plan unique occ bound

noncomputable def rawReuse : Nat := ∑ j∈D.nodes,if t[j.val].output ∈ RawEdges then D.outdegree j-1 else 0

theorem raw_reuse_budget (nd : (t.map Action.output).Nodup) :
    20+rawReuse D≤(∑ i∈D.nodes,rawWeak RawEdges t[i.val])+2*dagReuseExcess D := by
  classical
  let fee (j : Fin t.length) := if t[j.val].output∈RawEdges then 1 else D.outdegree j
  let r (j : Fin t.length) := if t[j.val].output∈RawEdges then D.outdegree j-1 else 0
  have low := twenty_forest_cost D nd
  have cost := actual_cost_funded D nd
  change forestCost D≤_+∑ j∈sharedNodes D,fee j at cost
  have rootIn : D.root∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have skip : (∑ j∈sharedNodes D, fee j) =
      ∑ j∈D.nodes, if j∈sharedNodes D then fee j else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,h⟩
    · exact And.right
  have erase := Finset.sum_erase_add D.nodes (fun j => D.outdegree j-1) rootIn
  rw [trace_dag_root_outdegree_zero] at erase
  have excess : (∑ j∈D.nodes,(D.outdegree j-1)) = dagReuseExcess D := by
    simpa [dagReuseExcess] using erase.symm
  have point (j : Fin t.length) (m : j∈D.nodes) :
      (if j∈sharedNodes D then fee j else 0)+(D.outdegree j-2)+r j=2*(D.outdegree j-1) := by
    by_cases sh : j∈sharedNodes D
    · have deg := (Finset.mem_filter.mp sh).2
      by_cases rawJ : t[j.val].output∈RawEdges
      · simp only [if_pos sh,fee,r,if_pos rawJ]; omega
      · simp only [if_pos sh,fee,r,if_neg rawJ]; omega
    · have degree : D.outdegree j≤1 := by
        by_cases root : j=D.root
        · subst j
          simp [trace_dag_root_outdegree_zero]
        · exact (nonshared_degree_one D m root sh).le
      by_cases rawJ : t[j.val].output∈RawEdges
      · simp only [if_neg sh,r,if_pos rawJ]; omega
      · simp only [if_neg sh,r,if_neg rawJ]; omega
  have sum := Finset.sum_congr (s₁:=D.nodes) rfl point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,excess,←skip] at sum
  change 20+(∑ i∈D.nodes,r i)≤_
  omega

#print axioms raw_reuse_budget

theorem seven_no_raw_share (nd : (t.map Action.output).Nodup) (short : t.length≤106)
    (seven : total t Action.weakCost=7) (outer : total t outsideWeak=7) :
    dagReuseExcess D=10 ∧ rawReuse D=0 ∧
      ∀ j∈sharedNodes D,t[j.val].output∉RawEdges := by
  classical
  have bound := raw_reuse_budget D nd
  have all := weak_partition t
  have cap := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at cap
  have part := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : Fin t.length => rawWeak RawEdges t[i.val])
    (Finset.subset_univ D.nodes) (fun _ _ _ => Nat.zero_le _)
  have full := full_cost_sum t (rawWeak RawEdges)
  change total t (rawWeak RawEdges)=_ at full
  have no : rawReuse D=0 := by omega
  refine ⟨by omega,no,?_⟩
  intro j h rawJ
  have deg := (Finset.mem_filter.mp h).2
  have m := (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
  have cnt := Finset.single_le_sum
    (f:=fun i : Fin t.length => if t[i.val].output∈RawEdges then D.outdegree i-1 else 0)
    (fun _ _ => Nat.zero_le _) m
  rw [if_pos rawJ] at cnt
  unfold rawReuse at no
  omega

#print axioms seven_no_raw_share
end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MarkedCover.HolePivots
open PEqualNP.ProofComplexity

private def hitsOutside (w : Crit) : Prop := ∀ b : Fin 5,(b,w.1)∉critEdge w →
  ∀ h : Fin 4,h≠w.1 → ∃ i : Fin 6,variant w i (b,h)=true
private instance (w : Crit) : Decidable (hitsOutside w) := by unfold hitsOutside; infer_instance
private theorem outside₀ : ∀ q : Fin 10,hitsOutside (0,q) := by decide +kernel
private theorem outside₁ : ∀ q : Fin 10,hitsOutside (1,q) := by decide +kernel
private theorem outside₂ : ∀ q : Fin 10,hitsOutside (2,q) := by decide +kernel
private theorem outside₃ : ∀ q : Fin 10,hitsOutside (3,q) := by decide +kernel
private theorem outside_all (w : Crit) : hitsOutside w := by
  obtain ⟨h,q⟩ := w
  fin_cases h
  · exact outside₀ q
  · exact outside₁ q
  · exact outside₂ q
  · exact outside₃ q

theorem variant_changes_outside (w : Crit) (b : Fin 5) (h : Fin 4)
    (out : h≠w.1) (off : (b,w.1)∉critEdge w) :
    ∃ i j : Fin 6,variant w i (b,h)=true ∧ variant w j (b,h)=false := by
  obtain ⟨i,on⟩ := outside_all w b off h out
  have notmem : (b,h)∉critEdge w := by
    intro m
    change (b,h)∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at m
    rcases Finset.mem_insert.mp m with a|s
    · exact out (congrArg Prod.snd a)
    · exact out (congrArg Prod.snd (Finset.mem_singleton.mp s))
  have cap := variant_outside w (b,h) notmem
  by_contra neg
  have all (j : Fin 6) : variant w j (b,h)=true := by
    cases e : variant w j (b,h) with
    | false => exact (neg ⟨i,j,on,e⟩).elim
    | true => rfl
  simp [all] at cap

def edgeOwner (C : LinClause Var) (w : Crit) : Prop :=
  ∀ a : Var→Bool,privateAt raw (edgeRaw (critEdge w)) a → ¬LinClauseSat a C

theorem owned_edge_negative {C : LinClause Var} (w : Crit) (own : edgeOwner C w)
    (v : Var) (negative : (({v} : Finset Var),false)∈C) : v∈critEdge w := by
  by_contra outside
  have on (i : Fin 6) : variant w i v=true := by
    cases e : variant w i v with
    | true => rfl
    | false =>
      have fail := own (variant w i) (fun D m ne => not_not.mp (fun no => ne (variant_sole w i D m no)))
      exact (fail ⟨_,negative,by simp [LinEqSat,Finset.filter_singleton,e]⟩).elim
  have bound := variant_outside w v outside
  simp [on] at bound

theorem owned_edge_positive {C : LinClause Var} (w : Crit) (own : edgeOwner C w)
    (b : Fin 5) (h : Fin 4) (positive : (({(b,h)} : Finset Var),true)∈C) :
    (h=w.1 → (b,w.1)∉critEdge w) ∧ (h≠w.1 → (b,w.1)∈critEdge w) := by
  have off (i : Fin 6) : variant w i (b,h)≠true := by
    intro on
    have bad := own (variant w i) (fun D mem ne => not_not.mp (fun fail => ne (variant_sole w i D mem fail)))
    exact bad ⟨_,positive,by simp [LinEqSat,Finset.filter_singleton,on]⟩
  constructor
  · rintro rfl mem
    exact off 0 (variant_on w 0 _ mem)
  · intro diff
    by_contra absent
    obtain ⟨i,on⟩ := outside_all w b absent h diff
    exact off i on

private theorem endpoint_bound (w : Crit) : (Finset.univ.filter (fun b : Fin 5 => (b,w.1)∈critEdge w)).card≤2 := by
  let S := Finset.univ.filter (fun b : Fin 5 => (b,w.1)∈critEdge w)
  have inside : S.image (fun b => (b,w.1))⊆critEdge w := by
    rintro _ mem
    obtain ⟨b,bm,rfl⟩ := Finset.mem_image.mp mem
    exact (Finset.mem_filter.mp bm).2
  have n := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),crit_edge_card] at n
  exact n

theorem three_positive_owned_in_hole {C : LinClause Var} (w : Crit) (own : edgeOwner C w)
    (S : Finset (Fin 5)) (h : Fin 4) (positive : ∀ b∈S,(({(b,h)} : Finset Var),true)∈C)
    (rich : 3≤S.card) : w.1=h ∧ ∀ b∈S,(b,h)∉critEdge w := by
  classical
  have pos (b) (m : b∈S) := owned_edge_positive w own b h (positive b m)
  have eq : w.1=h := by
    by_contra diff
    have subset : S⊆Finset.univ.filter (fun b : Fin 5 => (b,w.1)∈critEdge w) :=
      fun b m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pos b m).2 (Ne.symm diff)⟩
    have upper := (Finset.card_le_card subset).trans (endpoint_bound w)
    omega
  exact ⟨eq,by intro b m; simpa only [eq] using (pos b m).1 eq.symm⟩

#print axioms three_positive_owned_in_hole

private def allowedCount (S : Finset (Fin 5)) (h : Fin 4) : Nat :=
  (Finset.univ.filter (fun w : Crit => w.1=h ∧ ∀ b∈S,(b,h)∉critEdge w)).card

set_option maxHeartbeats 4800000 in
private theorem highCap : ∀ S : Finset (Fin 5),∀ h : Fin 4,
    (3≤S.card → allowedCount S h≤1) ∧ (4≤S.card → allowedCount S h=0) := by decide +kernel

theorem rich_producer_fresh_capacity (C : LinClause Var) (W : Finset Crit)
    (own : ∀ w∈W,edgeOwner C w) (S : Finset (Fin 5)) (h : Fin 4)
    (positive : ∀ b∈S,(({(b,h)} : Finset Var),true)∈C) (rich : 3≤S.card) :
    W.card≤1 ∧ (4≤S.card → W=∅) := by
  classical
  have subset : W⊆Finset.univ.filter (fun w : Crit => w.1=h ∧ ∀ b∈S,(b,h)∉critEdge w) := by
    intro w m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,three_positive_owned_in_hole w (own w m) S h positive rich⟩
  have max := Finset.card_le_card subset
  change W.card≤allowedCount S h at max
  exact ⟨max.trans ((highCap S h).1 rich),fun four => Finset.card_eq_zero.mp
    (Nat.eq_zero_of_le_zero (max.trans_eq ((highCap S h).2 four)))⟩

#print axioms rich_producer_fresh_capacity
end PEqualNP.Outside.Astra178.MarkedCover.HolePivots
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem fresh_edge_owner (nd : (t.map Action.output).Nodup) (i : Fin t.length) (act : i∈D.nodes)
    (w : Crit) (fresh : critEdge w∈MarkedCover.edges (markedAt D Astra178.edges i)) :
    edgeOwner (line (t:=t) i) w := by
  classical
  have mem : edgeRaw (critEdge w)∈sources (markedAt D Astra178.edges i) :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,fresh,rfl⟩)
  have eq := markTree_sources Astra178.edges (line (t:=t)) (pieceAt D i).tree (pieceAt D i).tags (pieceAt D i).split
  obtain ⟨j,jm,je⟩ := (mem_rawLines _ _ _).mp (eq ▸ mem)
  obtain ⟨C,ax,_⟩ := (pieceAt D i).rawTags j jm
  have out : line (t:=t) j=C := by simp [line,ax,Action.output]
  have same : C=edgeRaw (critEdge w) := out.symm.trans je
  have atEdge : t[j.val]=.ax (edgeRaw (critEdge w)) := ax.trans (congrArg Action.ax same)
  have path := componentTree_rawPaths D (cuts D) (starCuts_active D) (Finset.mem_insert_self ..)
    (fun _ s => Finset.mem_insert_of_mem s) i act j jm
  have forced {u v} (p : IndexForced D u v) : FalsePath.Forced (validSlotUse D) u v := by
    induction p with
    | done i => exact .done _
    | step e only m ih => exact .step e only ih
  intro a privateA
  exact actual_mark_false D j i (edgeRaw (critEdge w)) (fun k _ => unique_axiom_occurrence nd j _ atEdge k)
    (forced path) a privateA

theorem trace_rich_capacity (nd : (t.map Action.output).Nodup) (i : Fin t.length) (act : i∈D.nodes)
    (S : Finset (Fin 5)) (h : Fin 4) (rich : 3≤S.card)
    (positive : ∀ b∈S,(({(b,h)} : Finset Var),true)∈line (t:=t) i) :
    let W := Finset.univ.filter (fun w : Crit => critEdge w∈MarkedCover.edges (markedAt D Astra178.edges i))
    W.card≤1 ∧ (4≤S.card → W=∅) := by
  apply rich_producer_fresh_capacity (line (t:=t) i) _ _ S h positive rich
  intro w m
  exact fresh_edge_owner D nd i act w (Finset.mem_filter.mp m).2

#print axioms trace_rich_capacity
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit GadgetTree
private theorem row_member (b : Fin 5) (h : Fin 4) :
    (({(b,h)} : Finset Var),true)∈rowClause b :=
  Finset.mem_image.mpr ⟨((b,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,rfl⟩

private theorem row_eq_bird {b i : Fin 5} (e : rowClause b=rowClause i) : b=i := by
  have m := row_member b 0
  rw [e] at m
  obtain ⟨l,lm,le⟩ := Finset.mem_image.mp m
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp lm
  have single : ({(i,h)} : Finset Var)={(b,0)} := congrArg Prod.fst le
  exact (congrArg Prod.fst (Finset.singleton_inj.mp single)).symm

theorem private_hits_cell (i : Fin 5) (v : Var) (diff : v.1≠i) :
    ∃ a,privateAt raw (rowClause i) a ∧ a v=true := by
  classical
  let S := ((Finset.univ : Finset (Fin 4)).erase v.2).image (fun h => (v.1,h))
  have small : S.card≤3 := (Finset.card_image_le).trans (by simp)
  obtain ⟨a,priv,off⟩ := row_avoids_set i S small
  have pos := priv (rowClause v.1) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,rfl⟩))
    (fun same => diff (row_eq_bird same))
  obtain ⟨f,fm,on⟩ := pos
  obtain ⟨l,lm,rfl⟩ := Finset.mem_image.mp fm
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp lm
  have yes : a (v.1,h)=true := by
    cases hv : a (v.1,h) <;> simpa [LinEqSat,Finset.filter_singleton,hv] using on
  have hole : h=v.2 := by
    by_contra other
    have not := off (v.1,h) (Finset.mem_image.mpr ⟨h,Finset.mem_erase.mpr ⟨other,Finset.mem_univ _⟩,rfl⟩)
    exact Bool.false_ne_true (not.symm.trans yes)
  exact ⟨a,priv,by simpa [hole] using yes⟩

theorem owner_units {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (nd : (t.map Action.output).Nodup) (k : Fin 5) {s h : Fin t.length}
    (ax : t[s.val]=.ax (rowClause k)) (path : ToCut D s h) (v : Var) :
    (({v} : Finset Var),false)∉line (t:=t) h ∧
    ((({v} : Finset Var),true)∈line (t:=t) h → v.1=k) := by
  have fail (a : Var→Bool) (priv : privateAt raw (rowClause k) a) := actual_mark_false D s h (rowClause k)
    (fun j _ => unique_axiom_occurrence nd s _ ax j) path.forced a priv
  constructor
  · intro m
    obtain ⟨a,priv,off⟩ := row_avoids_set k {v} (by simp)
    exact fail a priv ⟨_,m,by simp [LinEqSat,Finset.filter_singleton,off v (by simp)]⟩
  · intro m
    by_contra diff
    obtain ⟨a,priv,on⟩ := private_hits_cell k v diff
    exact fail a priv ⟨_,m,by simp [LinEqSat,Finset.filter_singleton,on]⟩

#print axioms owner_units
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
theorem source_kind (C : LinClause Var) (m : C∈raw) :
    (∃ k : Fin 5,C=rowClause k) ∨ ∃ w : Crit,C=edgeRaw (critEdge w) := by
  rcases Finset.mem_union.mp m with row|col
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp row
    exact Or.inl ⟨k,rfl⟩
  · obtain ⟨⟨⟨i,j⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp col
    have pair : ∀ i j : Fin 5,i.val<j.val → ∃ q : Fin 10,pairAt q=(i,j) := by decide
    obtain ⟨q,eq⟩ := pair i j (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2
    exact Or.inr ⟨(h,q),by simp [critEdge,edgeOf,eq,linOfClause,collision,edgeRaw]⟩

theorem four_no_fresh_source (nd : (t.map Action.output).Nodup) (i : Fin t.length) (act : i∈D.nodes)
    (S : Finset (Fin 5)) (h : Fin 4) (four : 4≤S.card)
    (positive : ∀ b∈S,(({(b,h)} : Finset Var),true)∈line (t:=t) i) :
    ∀ j,Origin.raw j∉(pieceAt D i).tags := by
  classical
  intro j tag
  obtain ⟨C,ax,mem⟩ := (pieceAt D i).rawTags j tag
  have chain := componentTree_rawPaths D (cuts D) (starCuts_active D) (Finset.mem_insert_self ..)
    (fun _ m => Finset.mem_insert_of_mem m) i act j tag
  have forced {u v} (p : IndexForced D u v) : FalsePath.Forced (validSlotUse D) u v := by
    induction p with
    | done i => exact .done _
    | step e only _ ih => exact .step e only ih
  have bad (a : Var→Bool) (priv : privateAt raw C a) := actual_mark_false D j i C
    (fun k _ => unique_axiom_occurrence nd j _ ax k) (forced chain) a priv
  rcases source_kind C mem with ⟨k,rfl⟩|⟨w,rfl⟩
  · obtain ⟨u,us,v,vs,uv⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
    have picked : ∃ b∈S,b≠k := by
      by_cases e : u=k
      · exact ⟨v,vs,fun q => uv (e.trans q.symm)⟩
      · exact ⟨u,us,e⟩
    obtain ⟨b,bm,n⟩ := picked
    obtain ⟨a,priv,on⟩ := RowOwners.private_hits_cell k (b,h) n
    exact bad a priv ⟨_,positive b bm,by simp [LinEqSat,Finset.filter_singleton,on]⟩
  · have impossible := rich_producer_fresh_capacity (line (t:=t) i) {w}
      (fun x m => (Finset.mem_singleton.mp m).symm ▸ bad) S h positive (by omega)
    simpa using impossible.2 four

#print axioms four_no_fresh_source
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem only_portals (K : Finset (Finset Var)) (f : Fin t.length→LinClause Var)
    (tr : DerivTree Var) (ls : List (Origin t.length)) (aligned : leaves tr=ls.map (originLine f))
    (only : ∀ o∈ls,∃ j,o=.portal j ∧ f j∉K.image edgeClause) :
    pending (markTree K tr ls)=none ∧ unmarkedPortals (markTree K tr ls)=(leaves tr).length := by
  induction tr generalizing ls with
  | ax C =>
    have len := congrArg List.length aligned
    simp only [leaves,List.length_singleton,List.length_map] at len
    obtain ⟨o,rfl⟩ := List.length_eq_one_iff.mp len.symm
    obtain ⟨j,rfl,no⟩ := only o (by simp)
    have eq : C=f j := by simpa only [leaves,List.map_singleton,List.singleton_inj,originLine] using aligned
    subst C
    rcases classifyLeaf_spec K false (f j) with ⟨E,m,e,_⟩|⟨_,e⟩
    · exact (no (Finset.mem_image.mpr ⟨E,m,e⟩)).elim
    · simpa [markTree,isRawOrigin,e,leaves,pending,unmarkedPortals]
  | weak C u ih =>
    obtain ⟨_,budget⟩ := ih ls aligned only
    exact ⟨rfl,budget⟩
  | res p a b ai bi =>
    let k := (leaves a).length
    have la : leaves a=(ls.take k).map (originLine f) := by
      change leaves a=(ls.take (leaves a).length).map (originLine f)
      simpa [leaves] using congrArg (List.take (leaves a).length) aligned
    have lb : leaves b=(ls.drop k).map (originLine f) := by
      change leaves b=(ls.drop (leaves a).length).map (originLine f)
      simpa [leaves] using congrArg (List.drop (leaves a).length) aligned
    obtain ⟨aNone,aCount⟩ := ai _ la (fun o m => only o (by
      rw [←List.take_append_drop k ls]
      exact List.mem_append_left _ m))
    obtain ⟨_,bCount⟩ := bi _ lb (fun o m => only o (by
      rw [←List.take_append_drop k ls]
      exact List.mem_append_right _ m))
    refine ⟨rfl,?_⟩
    change (if (pending (markTree K a (ls.take k))).isSome then 0 else
      unmarkedPortals (markTree K a (ls.take k))+unmarkedPortals (markTree K b (ls.drop k)))=_
    simp [aNone,aCount,bCount,leaves]

private theorem leaf_pos (tr : DerivTree Var) : 0<(leaves tr).length := by
  induction tr with
  | ax => simp [leaves]
  | weak _ _ ih => exact ih
  | res _ l r il ir => simp only [leaves,List.length_append]; omega

private theorem assemble_lower (i : Fin t.length) (e : Action Var) (eq : e=t[i.val])
    (rule : e.sound raw) (child : ∀ s C,e.slotInput s=some C → Piece raw t C)
    (noRaw : Origin.raw i∉(assemble i e eq rule child).tags) :
    2≤(leaves (assemble i e eq rule child).tree).length+e.weakCost := by
  cases e with
  | ax C => exact (noRaw (by simp [assemble,fromAxiom])).elim
  | weak C B =>
    have p := leaf_pos (child .weak C rfl).tree
    change 2≤(leaves (child .weak C rfl).tree).length+1
    omega
  | res C B f =>
    have a := leaf_pos (child .left C rfl).tree
    have b := leaf_pos (child .right B rfl).tree
    simp only [assemble,fromRes,leaves,List.length_append,Action.weakCost,Nat.add_zero]
    omega

private theorem sound_member (hh : Traced raw t) : ∀ e∈t,e.sound raw := by
  induction hh with
  | nil => simp
  | @cons e s trace ok live ih =>
    intro q m
    exact (List.mem_cons.mp m).elim (fun eq => eq ▸ ok) (ih q)

theorem no_source_payment (i : Fin t.length) (act : i∈D.nodes)
    (noRaw : ∀ j,Origin.raw j∉(pieceAt D i).tags)
    (unshared : ∀ j∈sharedNodes D,line (t:=t) j∉Astra178.edges.image edgeClause) :
    2≤unmarkedPortals (markedAt D Astra178.edges i)+t[i.val].weakCost := by
  classical
  have users (o) (m : o∈(pieceAt D i).tags) :
      ∃ j,o=.portal j ∧ line (t:=t) j∉Astra178.edges.image edgeClause := by
    cases o with
    | raw j => exact (noRaw j m).elim
    | portal j =>
      obtain ⟨jc,lt⟩ := PortalOrigins.componentTree_portalTags D (cuts D) i act j m
      have le := D.activeIndicesAfterRoot i (Finset.mem_filter.mp act).2
      have ne : j≠D.root := by rintro rfl; omega
      exact ⟨j,rfl,unshared j ((Finset.mem_insert.mp jc).resolve_left ne)⟩
  have cnt := (only_portals Astra178.edges (line (t:=t)) (pieceAt D i).tree _ (pieceAt D i).split users).2
  change unmarkedPortals (markedAt D Astra178.edges i)=(leaves (pieceAt D i).tree).length at cnt
  rw [cnt]
  let children := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i children s C hs
  have cur : pieceAt D i=assemble i t[i.val] rfl (sound_member ht _ (List.getElem_mem _)) child :=
    componentTree_eq ht _ _
  have absent := noRaw i
  rw [cur] at absent ⊢
  exact assemble_lower i t[i.val] rfl _ child absent

#print axioms no_source_payment
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCutTree MultiCut MarkedCover
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem four_cell_fee (nd : (t.map Action.output).Nodup) (short : t.length≤106)
    (seven : total t Action.weakCost=7) (outer : total t outsideWeak=7)
    (A : Finset (Fin t.length)) (cut : A⊆cuts D)
    (high : ∀ i∈A,∃ h : Fin 4,∃ S : Finset (Fin 5),4≤S.card ∧
      ∀ b∈S,(({(b,h)} : Finset Var),true)∈line (t:=t) i) :
    2*A.card≤(∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i))+
      ∑ i∈A,t[i.val].weakCost := by
  classical
  have clean := (seven_no_raw_share D nd short seven outer).2.2
  have fee (j : Fin t.length) (m : j∈A) :
      2≤unmarkedPortals (markedAt D Astra178.edges j)+t[j.val].weakCost := by
    obtain ⟨h,S,four,positive⟩ := high j m
    have act := starCuts_active D (cut m)
    exact no_source_payment D j act (four_no_fresh_source D nd j act S h four positive) clean
  have all := Finset.sum_le_sum (s:=A) (fun i m => fee i m)
  have more := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => unmarkedPortals (markedAt D Astra178.edges i))
    cut (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_const,Finset.sum_add_distrib,smul_eq_mul] at all
  omega

#print axioms four_cell_fee
end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MarkedCover.HolePivots
open PEqualNP.ProofComplexity

private def bit (x : Var) (C : LinClause Var) : Nat := if (({x} : Finset Var),true)∈C then 1 else 0

def weakFree : T Var → Prop
  | .weak _ _ => False
  | .res _ l r => weakFree l ∧ weakFree r
  | _ => True

def paidPivots (x : Var) : T Var → Nat
  | .edge _ _ | .other _ _ => 0
  | .weak _ t => paidPivots x t
  | .res f l r => paidPivots x l+paidPivots x r+(if f={x} then 1 else 0)

def entrance (x : Var) : T Var → Nat
  | .other _ C => bit x C
  | .edge _ _ => 0
  | .weak _ t => entrance x t
  | .res _ l r => entrance x l+entrance x r

theorem component_positive (x : Var) {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (t : T Var) (legalT : legal F K t) (free : weakFree t) :
    paidPivots x t+bit x (output t)≤entrance x t := by
  induction t with
  | edge b E =>
    have no : (({x} : Finset Var),true)∉edgeClause E := by
      rintro m
      obtain ⟨v,_,eq⟩ := Finset.mem_image.mp m
      exact Bool.false_ne_true (congrArg Prod.snd eq)
    simp [paidPivots,bit,output,entrance,no]
  | other b C => simp [paidPivots,output,entrance]
  | weak _ _ _ => exact free.elim
  | res f l r il ir =>
    have left := il legalT.1 free.1
    have right := ir legalT.2.1 free.2
    have positive := legalT.2.2
    have delta : (if f={x} then 1 else 0) + bit x (output (.res f l r)) ≤
        bit x (output l)+bit x (output r) := by
      by_cases a : (({x} : Finset Var),true)∈output l <;>
        by_cases b : (({x} : Finset Var),true)∈output r <;> by_cases e : f={x} <;>
        simp_all [bit,output,eq_comm]
    simp only [paidPivots,entrance]
    omega

#print axioms component_positive
end PEqualNP.Outside.Astra178.MarkedCover.HolePivots
namespace PEqualNP.Outside.Astra178.MarkedCover.HolePivots
open PEqualNP.ProofComplexity

def negLegal : T Var → Prop
  | .edge _ _ | .other _ _ => True
  | .weak _ t => negLegal t
  | .res f l r => negLegal l ∧ negLegal r ∧ (f,false)∈output l

private def belongs (j : Fin 4) (E : Finset Var) : Bool := decide (∀ x∈E,x.2=j)

def freshAt (j : Fin 4) : T Var → Nat
  | .edge true E => if belongs j E then 1 else 0
  | .edge false _ | .other _ _ => 0
  | .weak _ t => freshAt j t
  | .res _ l r => freshAt j l+freshAt j r

def bareAt (j : Fin 4) : T Var → Nat
  | .edge true E => if belongs j E then 1 else 0
  | _ => 0

private theorem left_charge (j : Fin 4) (l : T Var) (f : Finset Var) (neg : (f,false)∈output l) :
    bareAt j l≤∑ b : Fin 5,if f={(b,j)} then 1 else 0 := by
  classical
  cases l with
  | edge fresh E =>
    cases fresh
    · exact Nat.zero_le _
    by_cases same : belongs j E=true
    · obtain ⟨v,vm,eq⟩ := Finset.mem_image.mp neg
      have form : ({v} : Finset Var)=f := congrArg Prod.fst eq
      have hole : v.2=j := of_decide_eq_true same v vm
      have matchPivot : f={(v.1,j)} := by simpa only [←hole] using form.symm
      have single := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun b : Fin 5 => if f={(b,j)} then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.1)
      simpa [bareAt,same,matchPivot] using single
    · simp [bareAt,same]
  | other _ _ => exact Nat.zero_le _
  | weak _ _ => exact Nat.zero_le _
  | res _ _ _ => exact Nat.zero_le _

theorem fresh_within_queries (j : Fin 4) {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (t : T Var) (legalT : legal F K t) (neg : negLegal t) (free : weakFree t) :
    freshAt j t≤bareAt j t+∑ b : Fin 5,paidPivots (b,j) t := by
  classical
  induction t with
  | edge b E => cases b <;> simp [freshAt,bareAt,paidPivots]
  | other b C => simp [freshAt,bareAt,paidPivots]
  | weak C t ih => exact free.elim
  | res f l r il ir =>
    have a := il legalT.1 neg.1 free.1
    have b := ir legalT.2.1 neg.2.1 free.2
    have pos := legalT.2.2
    have right : bareAt j r=0 := by
      cases r with
      | edge c E =>
        obtain ⟨v,_,eq⟩ := Finset.mem_image.mp pos
        exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
      | other _ _ => rfl
      | weak _ _ => rfl
      | res _ _ _ => rfl
    have fee := left_charge j l f neg.2.2
    simp only [freshAt,bareAt,paidPivots,Finset.sum_add_distrib,Nat.zero_add]
    omega

theorem fresh_within_entries (j : Fin 4) {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (t : T Var) (legalT : legal F K t) (neg : negLegal t) (free : weakFree t) :
    freshAt j t≤bareAt j t+∑ b : Fin 5,entrance (b,j) t := by
  have cost := fresh_within_queries j t legalT neg free
  have pay : (∑ b : Fin 5,paidPivots (b,j) t)≤∑ b : Fin 5,entrance (b,j) t := by
    apply Finset.sum_le_sum
    intro b _
    have payOne := component_positive (b,j) t legalT free
    omega
  omega

#print axioms fresh_within_entries
end PEqualNP.Outside.Astra178.MarkedCover.HolePivots
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MultiCut
variable {F : Finset (LinClause Var)} {t : List (Action Var)} {ht : Traced F t}
  (D : TraceDAG ht) (K : Finset (Finset Var))

private theorem negLeaf (b : Bool) (C : LinClause Var) : negLegal (classifyLeaf K b C) := by
  rcases classifyLeaf_spec K b C with ⟨_,_,_,e⟩|⟨_,e⟩ <;> rw [e] <;> trivial

private theorem assemble_negative (i : Fin t.length) (e : Action Var) (eq : e=t[i.val])
    (rule : e.sound F) (child : ∀ s C,e.slotInput s=some C → Piece F t C)
    (children : ∀ s C (h : e.slotInput s=some C),negLegal (marked K (child s C h))) :
    negLegal (marked K (assemble i e eq rule child)) := by
  cases e with
  | ax C => exact negLeaf K true C
  | weak C B => exact children .weak C rfl
  | res C B f =>
    change negLegal (marked K (fromRes f (child .left C rfl) (child .right B rfl)))
    rw [marked_fromRes]
    refine ⟨children .left C rfl,children .right B rfl,?_⟩
    rw [marked_out]
    exact rule.1

theorem trace_negative_members (i : Fin t.length) (hi : i∈D.nodes) : negLegal (markedAt D K i) := by
  classical
  induction i using (measure (measureAt (t:=t))).wf.induction with
  | h i ih =>
    unfold markedAt pieceAt
    rw [componentTree_eq]
    apply assemble_negative K i (t[i.val]) rfl _ (fun s C h =>
      cutChild (cuts D) ht i (fun j _ => componentTree ht (cuts D) j) s C h)
    intro s C hs
    let j := chosenParent ht i s
    have act : j∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.parentActive i (Finset.mem_filter.mp hi).2 s C hs⟩
    by_cases hc : chosenParent ht i s∈cuts D
    · simp only [cutChild,dif_pos hc]
      exact negLeaf K false (line j)
    · simp only [cutChild,dif_neg hc]
      have later := (chosenParent_later ht i s hs).1
      have small : measureAt j < measureAt i := by
        have bound := j.isLt
        change i.val < j.val at later
        unfold measureAt
        omega
      exact ih j small act

#print axioms trace_negative_members
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MarkedCover.HolePivots
open PEqualNP.ProofComplexity Grants

def posAt (h : Fin 4) (C : LinClause Var) : Finset (Fin 5) :=
  Finset.univ.filter (fun b : Fin 5 => (({(b,h)} : Finset Var),true)∈C)

private theorem width_eq (h : Fin 4) (C : LinClause Var) :
    (posAt h C).card=∑ b : Fin 5,if (({(b,h)} : Finset Var),true)∈C then 1 else 0 := by
  classical
  rw [←Finset.sum_filter]
  simp [posAt]

theorem entrances_are_portals (t : T Var) (x : Var) (noRows : rows t=0) :
    entrance x t=((users t).map (fun C => if (({x} : Finset Var),true)∈C then 1 else 0)).sum := by
  induction t with
  | edge b E => simp [users,entrance]
  | other b C =>
    cases b with
    | true => simp [rows] at noRows
    | false => rfl
  | weak C t ih => exact ih noRows
  | res f l r il ir =>
    change rows l+rows r=0 at noRows
    simp [users,entrance,il (by omega),ir (by omega)]

theorem width_in_single_portal {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (t : T Var) (h : Fin 4) (good : legal F K t) (neg : negLegal t) (free : weakFree t)
    (noRows : rows t=0) (P : LinClause Var) (one : users t=[P]) :
    freshAt h t+(posAt h (output t)).card≤bareAt h t+(posAt h P).card := by
  classical
  have work := fresh_within_queries h t good neg free
  have cell (b : Fin 5) : paidPivots (b,h) t+
      (if (({(b,h)} : Finset Var),true)∈output t then 1 else 0)≤
      (if (({(b,h)} : Finset Var),true)∈P then 1 else 0) := by
    have cap := component_positive (b,h) t good free
    rw [entrances_are_portals t (b,h) noRows,one,List.map_singleton,List.sum_singleton] at cap
    exact cap
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => cell b)
  rw [Finset.sum_add_distrib,←width_eq,←width_eq] at sum
  omega

theorem owned_edge_spends (w : Crit) (t : T Var) (m : critEdge w∈MarkedCover.edges t) :
    1≤freshAt w.1 t := by
  induction t with
  | edge b E =>
    cases b with
    | false => simp [MarkedCover.edges] at m
    | true =>
      obtain rfl := Finset.mem_singleton.mp m
      have same : ∀ z∈critEdge w,z.2=w.1 := by
        intro z zm
        change z∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at zm
        rcases Finset.mem_insert.mp zm with rfl|zm
        · rfl
        · exact congrArg Prod.snd (Finset.mem_singleton.mp zm)
      change 1≤ if decide (∀ z∈critEdge w,z.2=w.1) then 1 else 0
      rw [decide_eq_true same]
      decide
  | other b C => simp [MarkedCover.edges] at m
  | weak C t ih => exact ih m
  | res f l r il ir =>
    change 1≤freshAt w.1 l+freshAt w.1 r
    rcases Finset.mem_union.mp m with lm|rm
    · have n := il lm; omega
    · have n := ir rm; omega

#print axioms width_in_single_portal
end PEqualNP.Outside.Astra178.MarkedCover.HolePivots
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem all_other_rows (C : LinClause Var) (m : C∈raw) (out : C∉Astra178.edges.image edgeClause) :
    ∃ k : Fin 5,C=rowClause k := by
  rcases Finset.mem_union.mp m with row|edge
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp row
    exact ⟨k,rfl⟩
  · obtain ⟨⟨⟨b,c⟩,h⟩,bm,rfl⟩ := Finset.mem_image.mp edge
    have pair : ∀ b c : Fin 5,b.val<c.val → ∃ q : Fin 10,pairAt q=(b,c) := by decide
    obtain ⟨q,e⟩ := pair b c (Finset.mem_filter.mp (Finset.mem_product.mp bm).1).2
    exact (out (Finset.mem_image.mpr ⟨critEdge (h,q),crit_edge_mem_edges _,by
      simp [critEdge,edgeOf,e,linOfClause,collision,edgeClause]⟩)).elim

private theorem legal_other {F : Finset (LinClause Var)} {K : Finset (Finset Var)} (T₁ : T Var)
    (ok : legal F K T₁) : ∀ C∈otherLeaves T₁,C∈F ∧ C∉K.image edgeClause := by
  induction T₁ with
  | edge b E => simp [otherLeaves]
  | other b C => cases b <;> simp_all [otherLeaves,legal]
  | weak C t ih => exact ih ok
  | res _ l r il ir =>
    intro C m
    exact (Finset.mem_union.mp m).elim (il ok.1 C) (ir ok.2.1 C)

private theorem rows_zero (T₁ : T Var) (off : ∀ C,C∉otherLeaves T₁) : rows T₁=0 := by
  induction T₁ with
  | edge b E => rfl
  | other b C => cases b <;> simp_all [otherLeaves,rows]
  | weak C t ih => exact ih off
  | res _ l r il ir =>
    have a := il (fun C m => off _ (Finset.mem_union_left _ m))
    have b := ir (fun C m => off _ (Finset.mem_union_right _ m))
    simp [rows,a,b]

theorem rich_has_no_rows (nd : (t.map Action.output).Nodup) (i : Fin t.length) (act : i∈D.nodes)
    (S : Finset (Fin 5)) (h : Fin 4) (sz : 2≤S.card)
    (pos : ∀ b∈S,(({(b,h)} : Finset Var),true)∈line (t:=t) i) :
    rows (markedAt D Astra178.edges i)=0 := by
  classical
  apply rows_zero
  intro C member
  obtain ⟨m,out⟩ := legal_other _ (full_good D Astra178.edges nd i act).1 C member
  obtain ⟨k,rfl⟩ := all_other_rows C m out
  have source : rowClause k∈sources (markedAt D Astra178.edges i) := Finset.mem_union_right _ member
  have align := markTree_sources Astra178.edges (line (t:=t)) (pieceAt D i).tree _ (pieceAt D i).split
  obtain ⟨j,jm,je⟩ := (mem_rawLines _ _ _).mp (align ▸ source)
  obtain ⟨A,ax,am⟩ := (pieceAt D i).rawTags j jm
  have lid : line (t:=t) j=A := by simp [line,ax,Action.output]
  have atRow : t[j.val]=.ax (rowClause k) := ax.trans (congrArg Action.ax (lid.symm.trans je))
  have path := componentTree_rawPaths D (cuts D) (starCuts_active D) (Finset.mem_insert_self ..)
    (fun _ z => Finset.mem_insert_of_mem z) i act j jm
  have lift {p q} (w : IndexForced D p q) : FalsePath.Forced (validSlotUse D) p q := by
    induction w with
    | done => exact .done _
    | step e only _ ih => exact .step e only ih
  obtain ⟨u,us,v,vs,diff⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  have existsB : ∃ b∈S,b≠k := by
    by_cases e : k=u
    · exact ⟨v,vs,fun eq => diff (eq.trans e).symm⟩
    · exact ⟨u,us,Ne.symm e⟩
  obtain ⟨b,bm,bk⟩ := existsB
  obtain ⟨a,priv,on⟩ := RowOwners.private_hits_cell k (b,h) bk
  have bad := actual_mark_false D j i (rowClause k)
    (fun u _ => unique_axiom_occurrence nd j _ atRow u) (lift path) a priv
  exact bad ⟨_,pos b bm,by simp [LinEqSat,Finset.filter_singleton,on]⟩

#print axioms rich_has_no_rows
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots MarkedCover.Grants MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem bare_zero_of_unit (u : T Var) (h : Fin 4) (x : Var)
    (pos : (({x} : Finset Var),true)∈MarkedCover.output u) : bareAt h u=0 := by
  cases u with
  | edge flag E =>
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp pos
    exact (Bool.false_ne_true (congrArg Prod.snd e)).elim
  | other _ _ => rfl
  | weak _ _ => rfl
  | res _ _ _ => rfl

theorem rich_predecessor (nd : (t.map Action.output).Nodup) (i : Fin t.length) (act : i∈D.nodes)
    (h : Fin 4) (w : Crit) (P : LinClause Var)
    (size : 3≤(posAt h (line (t:=t) i)).card)
    (fresh : critEdge w∈MarkedCover.edges (markedAt D Astra178.edges i))
    (free : weakFree (markedAt D Astra178.edges i))
    (one : users (markedAt D Astra178.edges i)=[P]) :
    1+(posAt h (line (t:=t) i)).card≤(posAt h P).card := by
  classical
  let S := posAt h (line (t:=t) i)
  have pos : ∀ b∈S,(({(b,h)} : Finset Var),true)∈line (t:=t) i :=
    fun _ bm => (Finset.mem_filter.mp bm).2
  have same := (three_positive_owned_in_hole w (fresh_edge_owner D nd i act w fresh) S h pos size).1
  have demand := owned_edge_spends w _ fresh
  rw [same] at demand
  have zero := rich_has_no_rows D nd i act S h (by change 2≤(posAt h (line (t:=t) i)).card; omega) pos
  have bound := width_in_single_portal _ h (full_good D Astra178.edges nd i act).1
    (trace_negative_members D Astra178.edges i act) free zero P one
  have out : MarkedCover.output (markedAt D Astra178.edges i)=line (t:=t) i := marked_out _ _
  obtain ⟨b,bm⟩ := Finset.card_pos.mp (show 0<S.card by change 0<(posAt h (line (t:=t) i)).card; omega)
  have unit := pos b bm
  rw [←out] at unit
  rw [bare_zero_of_unit _ h _ unit,out,zero_add] at bound
  change freshAt h (markedAt D Astra178.edges i)+(posAt h (line (t:=t) i)).card≤(posAt h P).card at bound
  omega

#print axioms rich_predecessor
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MarkedCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def componentShortfall (raw : LinClause V→Bool) (p : T V) : Nat :=
  max (unmarkedPortals p) ((cost raw p+bare p)-(edges p).card)

theorem forest_small_fee (raw : LinClause V→Bool) (ts : List (T V)) (ok : ∀ p∈ts,marks raw p) :
    ∃ X : Finset V,X.card+(ts.map (componentShortfall raw)).sum≤
      (ts.map fun p => cost raw p+bare p).sum ∧ ∀ p∈ts,covers X (edges p) := by
  classical
  induction ts with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨B,bc,bCov⟩ := ih (fun q m => ok q (List.mem_cons_of_mem _ m))
    obtain ⟨Y,yCharge,yCov⟩ := forest_cover_spare raw [p] (by simpa using ok p (by simp))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at yCharge
    have covered (e : {e // e∈edges p}) : ∃ x∈Y,x∈e.val := yCov p (by simp) e.val e.property
    choose choosePoint chosen enters using covered
    let Z := (edges p).attach.image choosePoint
    have sub : Z⊆Y := by
      intro v m
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp m
      exact chosen e
    have ze : Z.card≤(edges p).card := by simpa [Z] using
      (Finset.card_image_le (s:=(edges p).attach) (f:=choosePoint))
    have yz := Finset.card_le_card sub
    refine ⟨Z∪B,?_,?_⟩
    · have add := Finset.card_union_le Z B
      simp only [List.map_cons,List.sum_cons,componentShortfall]
      change (Z∪B).card+(max (unmarkedPortals p) ((cost raw p+bare p)-(edges p).card)+
        (ps.map (componentShortfall raw)).sum)≤_
      omega
    · intro q m e on
      rcases List.mem_cons.mp m with eq|rest
      · subst q
        let z : {a // a∈edges p} := ⟨e,on⟩
        exact ⟨choosePoint z,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_attach ..,rfl⟩),enters z⟩
      · obtain ⟨v,vm,ve⟩ := bCov q rest e on
        exact ⟨v,Finset.mem_union_right _ vm,ve⟩

#print axioms forest_small_fee
end PEqualNP.Outside.Astra178.MarkedCover
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover MultiCutTree.OwnerInventory
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem actual_shortfall (unique : (t.map Action.output).Nodup) :
    16+(∑ j∈cuts D,componentShortfall isCollision (markedAt D Astra178.edges j))≤forestCost D := by
  classical
  have occ := every_raw_axiom_active D essential
  have eocc (E : Finset Var) (he : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))
  let ts := (cuts D).toList.map (markedAt D Astra178.edges)
  have both : ∀ u∈ts,legal raw Astra178.edges u ∧ forced raw u := by
    intro u hu
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hu
    exact full_good D Astra178.edges unique i (starCuts_active D (Finset.mem_toList.mp m))
  have two (E : Finset Var) (m : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    exact crit_edge_card w
  have marked (u) (m : u∈ts) := marks_of_forced raw Astra178.edges two edge_private_off row_private_off u (both u m).1 (both u m).2
  obtain ⟨X,cap,cover⟩ := forest_small_fee isCollision ts marked
  have hits (w : Crit) : ∃ x∈X,x∈critEdge w := by
    obtain ⟨j,m,em⟩ := all_edges_somewhere D Astra178.edges unique eocc _ (crit_edge_mem_edges w)
    exact cover _ (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr m,rfl⟩) _ em
  have empty : (Finset.univ.filter (fun w : Crit => Disjoint (critEdge w) X))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w m
    obtain ⟨x,xm,xe⟩ := hits w
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp m).2 xe xm
  have coverCap := crit_inventory_sharp X
  rw [empty] at coverCap
  have low : 16≤X.card := by simpa using coverCap
  simp only [ts,List.map_map,Function.comp_def,sum_list_nodes] at cap
  unfold forestCost
  omega

theorem seven_shortfall (nd : (t.map Action.output).Nodup) (short : t.length≤106)
    (seven : total t Action.weakCost=7) (none : noDirect t=0) :
    (∑ j∈cuts D,componentShortfall isCollision (markedAt D Astra178.edges j)) +
      (∑ i∈D.nodes,(D.outdegree i-2))≤4 := by
  have need := actual_shortfall D nd
  have cap := length_with_cost D nd
  omega

#print axioms seven_shortfall
end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def weakValid : T V → Prop
  | .edge _ _ | .other _ _ => True
  | .weak C t => weakValid t ∧ ∀ a,LinClauseSat a (output t) → LinClauseSat a C
  | .res _ l r => weakValid l ∧ weakValid r

def leafInputs (P : LinClause V → Prop) : T V → Prop
  | .edge _ E => P (edgeClause E)
  | .other _ C => P C
  | .weak _ t => leafInputs P t
  | .res _ l r => leafInputs P l ∧ leafInputs P r

theorem tree_true (a : V → Bool) (t : T V) (ok : weakValid t)
    (leaves : leafInputs (LinClauseSat a) t) : LinClauseSat a (output t) := by
  induction t with
  | edge _ _ => exact leaves
  | other _ _ => exact leaves
  | weak C u ih => exact ok.2 a (ih ok.1 leaves)
  | res f l r il ir =>
    obtain ⟨c,cm,good⟩ := il ok.1 leaves.1
    obtain ⟨d,dm,sat⟩ := ir ok.2 leaves.2
    by_cases eq : c=(f,false)
    · subst c
      have ne : d≠(f,true) := by
        rintro rfl
        exact Bool.false_ne_true (good.mp (sat.mpr rfl))
      exact ⟨_,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,dm⟩),sat⟩
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,cm⟩),good⟩

theorem leaves_mono {P Q : LinClause V→Prop} (imp : ∀ C,P C→Q C) (t : T V)
    (holds : leafInputs P t) : leafInputs Q t := by
  induction t with
  | edge _ _ => exact imp _ holds
  | other _ _ => exact imp _ holds
  | weak _ u ih => exact ih holds
  | res _ l r il ir => exact ⟨il holds.1,ir holds.2⟩

def allOn (A : (V→Bool)→Prop) (C : LinClause V) := ∀ a,A a → LinClauseSat a C

theorem clashing_portals_universal (A : (V→Bool)→Prop) (t : T V) (valid : weakValid t)
    (x : V) (mark : (({x} : Finset V),false)∈output t)
    (inputs : leafInputs (fun C => allOn A C ∨ (({x} : Finset V),true)∈C) t) :
    allOn A (output t) := by
  intro a adm
  cases atX : a x with
  | false => exact ⟨_,mark,by simp [LinEqSat,Finset.filter_singleton,atX]⟩
  | true =>
    apply tree_true a t valid
    apply leaves_mono (P:=fun C => allOn A C ∨ (({x} : Finset V),true)∈C) _ t inputs
    intro C h
    rcases h with general|positive
    · exact general a adm
    · exact ⟨_,positive,by simp [LinEqSat,Finset.filter_singleton,atX]⟩

def birthCount (Z : LinClause V→Prop) [DecidablePred Z] : T V → Nat
  | .edge _ _ | .other _ _ => 0
  | .weak C t => birthCount Z t + if Z C ∧ ¬Z (output t) then 1 else 0
  | .res f l r => birthCount Z l + birthCount Z r +
      if Z (output (.res f l r)) ∧ ¬(Z (output l) ∧ Z (output r)) then 1 else 0

theorem zero_births_all_leaves (Z : LinClause V→Prop) [DecidablePred Z] (t : T V)
    (no : birthCount Z t=0) (out : Z (output t)) : leafInputs Z t := by
  induction t with
  | edge _ _ => exact out
  | other _ _ => exact out
  | weak C u ih =>
    change birthCount Z u + (if Z C ∧ ¬Z (output u) then 1 else 0)=0 at no
    by_cases m : Z (output u)
    · exact ih (by omega) m
    · have both : Z C ∧ ¬Z (output u) := ⟨out,m⟩
      simp [both] at no
  | res f l r il ir =>
    change birthCount Z l+birthCount Z r+
      (if Z (output (.res f l r)) ∧ ¬(Z (output l) ∧ Z (output r)) then 1 else 0)=0 at no
    by_cases pair : Z (output l) ∧ Z (output r)
    · exact ⟨il (by omega) pair.1,ir (by omega) pair.2⟩
    · have both := And.intro out pair
      simp [both] at no

theorem clashing_portals_pay (A : (V→Bool)→Prop) [DecidablePred (allOn A)] (t : T V)
    (ok : weakValid t) (x : V) (mark : (({x} : Finset V),false)∈output t)
    (inputs : leafInputs (fun C => allOn A C ∨ (({x} : Finset V),true)∈C) t)
    (ordinaryLeaf : ¬leafInputs (allOn A) t) : 1≤birthCount (allOn A) t := by
  by_contra! none
  exact ordinaryLeaf (zero_births_all_leaves _ t (by omega) (clashing_portals_universal A t ok x mark inputs))

#print axioms clashing_portals_pay
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity Grants

theorem leaves_from_users {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (P : LinClause Var → Prop) (rawTrue : ∀ E∈K,P (edgeClause E)) (t : T Var) (ok : legal F K t)
    (noRows : rows t=0) (yes : ∀ C∈users t,P C) : leafInputs P t := by
  induction t with
  | edge _ E => exact rawTrue E ok
  | other b C =>
    cases b with
    | false => exact yes C (by simp [users])
    | true => simp [rows] at noRows
  | weak _ u ih => exact ih ok noRows yes
  | res _ l r il ir =>
    change rows l + rows r=0 at noRows
    exact ⟨il ok.1 (by omega) (fun C m => yes C (List.mem_append_left _ m)),
      ir ok.2.1 (by omega) (fun C m => yes C (List.mem_append_right _ m))⟩

theorem users_if_leaves (P : LinClause Var → Prop) (t : T Var) (ok : leafInputs P t) :
    ∀ C∈users t,P C := by
  induction t with
  | edge _ _ => simp [users]
  | other b D =>
    cases b with
    | true => simp [users]
    | false =>
      intro C m
      obtain rfl := List.mem_singleton.mp m
      exact ok
  | weak _ t ih => exact ih ok
  | res _ l r il ir =>
    intro C m
    exact (List.mem_append.mp m).elim (il ok.1 C) (ir ok.2 C)

theorem star_conflict_fee {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (A : (Var→Bool)→Prop) [DecidablePred (allOn A)] (rawTrue : ∀ E∈K,allOn A (edgeClause E))
    (t : T Var) (ok : legal F K t) (valid : weakValid t) (noRows : rows t=0)
    (x : Var) (mark : (({x} : Finset Var),false)∈output t)
    (pos : ∀ C∈users t,allOn A C ∨ (({x} : Finset Var),true)∈C)
    (witness : ∃ C∈users t,¬allOn A C) : 1≤birthCount (allOn A) t := by
  apply clashing_portals_pay A t valid x mark (leaves_from_users _ (fun E m => Or.inl (rawTrue E m)) t ok noRows pos)
  obtain ⟨C,m,nonZ⟩ := witness
  exact fun all => nonZ (users_if_leaves _ t all C m)

end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups

namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups
variable {V : Type} [DecidableEq V]

theorem markTree_weakValid (K : Finset (Finset V)) (tr : DerivTree V) (ls : List (Origin n))
    (sound : valid tr) : weakValid (markTree K tr ls) := by
  induction tr generalizing ls with
  | ax C =>
    change weakValid (classifyLeaf K _ C)
    rcases classifyLeaf_spec K _ C with ⟨_,_,_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;> trivial
  | weak D u ih =>
    exact ⟨ih ls sound.1,fun a ha => sound.2 a ((markTree_output K u ls) ▸ ha)⟩
  | res f l r il ir => exact ⟨il _ sound.1,ir _ sound.2⟩

#print axioms markTree_weakValid
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178.MultiCutTree.BirthFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (K : Finset (Finset V)) (Z : LinClause V→Prop) [DecidablePred Z]

def actionFee : Action V → Nat
  | .ax _ => 0
  | .weak C B => if Z B ∧ ¬Z C then 1 else 0
  | .res C B f => if Z (Action.res C B f).output ∧ ¬(Z C ∧ Z B) then 1 else 0

private noncomputable def mass {C : LinClause V} (p : Piece F t C) := birthCount Z (marked K p)

private noncomputable def entrance (e : Action V) (child : ∀ s C,e.slotInput s=some C → Piece F t C)
    (s : InputSlot) : Nat := match h : e.slotInput s with
  | some C => mass K Z (child s C h)
  | none => 0

private theorem leaf_zero (b : Bool) (C : LinClause V) :
    birthCount Z (classifyLeaf K b C)=0 := by
  rcases classifyLeaf_spec K b C with ⟨_,_,_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;> rfl

private theorem atWeak {C B : LinClause V} (p : Piece F t C)
    (h : ∀ a,LinClauseSat a C → LinClauseSat a B) :
    mass K Z (fromWeak p h)=actionFee Z (.weak C B)+mass K Z p := by
  change birthCount Z (.weak B (marked K p))=_
  simp only [birthCount,marked_out,actionFee,mass,Nat.add_comm]

private theorem atRes {C B : LinClause V} (f : Finset V) (p : Piece F t C) (q : Piece F t B) :
    mass K Z (fromRes f p q)=actionFee Z (.res C B f)+(mass K Z p+mass K Z q) := by
  unfold mass
  rw [marked_fromRes]
  by_cases h : Z (C.erase (f,false) ∪ B.erase (f,true)) ∧ ¬(Z C ∧ Z B) <;>
    simp [birthCount,MarkedCover.output,marked_out,actionFee,Action.output,h,Nat.add_comm]

private theorem assemble_mass (i : Fin t.length) (e : Action V) (eq : e=t[i.val])
    (rule : e.sound F) (child : ∀ s C,e.slotInput s=some C → Piece F t C) :
    mass K Z (assemble i e eq rule child)=actionFee Z e+∑ s∈e.validSlots,entrance K Z e child s := by
  cases e with
  | ax C =>
    change birthCount Z (classifyLeaf K true C)=_
    simp [leaf_zero,actionFee,Action.validSlots]
  | weak C B =>
    exact (atWeak K Z (B:=B) (child .weak C rfl) rule).trans (by
      simp [entrance,Action.validSlots,Action.slotInput])
  | res C B f =>
    change mass K Z (fromRes f (child .left C rfl) (child .right B rfl))=_
    rw [atRes]
    simp [entrance,Action.validSlots,Action.slotInput]

private theorem balance (D : TraceDAG ht) (i : Fin t.length) :
    mass K Z (pieceAt D i)=actionFee Z t[i.val]+∑ s∈t[i.val].validSlots,
      if D.slotTarget (i,s)∈cuts D then 0 else mass K Z (pieceAt D (D.slotTarget (i,s))) := by
  unfold pieceAt
  rw [componentTree_eq]
  change mass K Z (assemble i (t[i.val]) rfl _ (fun s C h =>
    cutChild (cuts D) ht i (fun j _ => componentTree ht (cuts D) j) s C h))=_
  rw [assemble_mass]
  congr 1
  apply Finset.sum_congr rfl
  intro s sm
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ sm
  rw [trace_dag_slotTarget_eq_parent D i s hC]
  unfold entrance
  split
  · rename_i B hb
    by_cases m : chosenParent ht i s∈cuts D
    · simp only [cutChild,dif_pos m,if_pos m]
      exact leaf_zero K Z false _
    · simp only [cutChild,dif_neg m,if_neg m]
      rfl
  · rename_i hn
    rw [hC] at hn
    contradiction

theorem forest_birth_identity (D : TraceDAG ht) :
    (∑ i∈cuts D,birthCount Z (markedAt D K i)) = ∑ i∈D.nodes,actionFee Z t[i.val] :=
  allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) (fun i => mass K Z (pieceAt D i))
    (fun i => actionFee Z t[i.val]) (fun i _ => balance K Z D i)

#print axioms forest_birth_identity
end PEqualNP.Outside.Astra178.MultiCutTree.BirthFlow
namespace PEqualNP.Outside.Astra178.PortalAffine
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
theorem false_ternary (C : LinClause V) (a b c : V → Bool) (ha : ¬LinClauseSat a C)
    (hb : ¬LinClauseSat b C) (hc : ¬LinClauseSat c C) :
    ¬LinClauseSat (fun x => xor (xor (a x) (b x)) (c x)) C := by
  rintro ⟨⟨f,k⟩,m,h⟩
  have notA : ans f a≠k := fun t => ha ⟨_,m,(literal_iff a f k).mpr t⟩
  have notB : ans f b≠k := fun t => hb ⟨_,m,(literal_iff b f k).mpr t⟩
  have notC : ans f c≠k := fun t => hc ⟨_,m,(literal_iff c f k).mpr t⟩
  have eq := (literal_iff _ f k).mp h
  rw [ans_xor,ans_xor] at eq
  cases k <;> cases ans f a <;> cases ans f b <;> cases ans f c <;> simp_all

#print axioms false_ternary
end PEqualNP.Outside.Astra178.PortalAffine
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity HolePivots

def sameColumn (h : Fin 4) (a b : Var→Bool) := ∀ p : Fin 5,a (p,h)=b (p,h)

def anchorLeaves (h : Fin 4) (d : Var→Bool) (H : LinClause Var) (t : T Var) :=
  leafInputs (fun C => C=H ∨ ∀ a,sameColumn h a d → LinClauseSat a C) t

theorem portal_false (h : Fin 4) (d a : Var→Bool) (H : LinClause Var) (t : T Var)
    (valid : weakValid t) (support : anchorLeaves h d H t)
    (same : sameColumn h a d) (bad : ¬LinClauseSat a (output t)) : ¬LinClauseSat a H := by
  intro sat
  refine bad (tree_true a t valid ?_)
  apply leaves_mono (P:=fun C => C=H ∨ ∀ a,sameColumn h a d → LinClauseSat a C) _ t support
  intro C m
  rcases m with rfl|rest
  · exact sat
  · exact rest a same

theorem anchor_translate (h : Fin 4) (d a b : Var→Bool) (H : LinClause Var) (t : T Var)
    (valid : weakValid t) (support : anchorLeaves h d H t)
    (hd : ¬LinClauseSat d (output t)) (ha : ¬LinClauseSat a (output t))
    (hb : ¬LinClauseSat b (output t)) (same : sameColumn h a b) :
    ¬LinClauseSat (fun x => xor (xor (d x) (a x)) (b x)) H := by
  apply portal_false h d _ H t valid support _ (PortalAffine.false_ternary _ _ _ _ hd ha hb)
  intro p
  change xor (xor (d (p,h)) (a (p,h))) (b (p,h))=d (p,h)
  rw [same p]
  cases d (p,h) <;> cases b (p,h) <;> rfl

theorem anchor_coordinate (h : Fin 4) (d a b : Var→Bool) (H : LinClause Var) (t : T Var)
    (valid : weakValid t) (support : anchorLeaves h d H t)
    (hd : ¬LinClauseSat d (output t)) (ha : ¬LinClauseSat a (output t))
    (hb : ¬LinClauseSat b (output t)) (same : sameColumn h a b)
    (x : Var) (bit : Bool) (unit : (({x} : Finset Var),bit)∈H) : a x=b x := by
  have anchor := portal_false h d d H t valid support (fun _ => rfl) hd
  have translated := anchor_translate h d a b H t valid support hd ha hb same
  have fixed (u : Var→Bool) (bad : ¬LinClauseSat u H) : u x≠bit := by
    intro eq
    apply bad ⟨_,unit,?_⟩
    cases bit <;> simp_all [LinEqSat,Finset.filter_singleton]
  have ad := fixed _ anchor
  have shifted := fixed _ translated
  change xor (xor (d x) (a x)) (b x)≠bit at shifted
  exact (show ∀ u v w s : Bool,u≠s → xor (xor u v) w≠s → v=w by decide) _ _ _ _ ad shifted

private def homePattern (w : Crit) : Prop :=
  ∀ i : Fin 6,∀ b : Fin 5,variant w i (b,w.1)=decide ((b,w.1)∈critEdge w)
private instance (w : Crit) : Decidable (homePattern w) := by unfold homePattern; infer_instance
private theorem home₀ : ∀ p : Fin 10,homePattern (0,p) := by decide +kernel
private theorem home₁ : ∀ p : Fin 10,homePattern (1,p) := by decide +kernel
private theorem home₂ : ∀ p : Fin 10,homePattern (2,p) := by decide +kernel
private theorem home₃ : ∀ p : Fin 10,homePattern (3,p) := by decide +kernel
private theorem home_all (w : Crit) : homePattern w := by
  obtain ⟨h,p⟩ := w
  fin_cases h
  · exact home₀ p
  · exact home₁ p
  · exact home₂ p
  · exact home₃ p

theorem dirty_portal_endpoint (w : Crit) (d : Var→Bool) (H : LinClause Var) (t : T Var)
    (valid : weakValid t) (support : anchorLeaves w.1 d H t)
    (hd : ¬LinClauseSat d (output t)) (owned : ∀ i,¬LinClauseSat (variant w i) (output t))
    (b : Fin 5) (h : Fin 4) (other : h≠w.1) (bit : Bool) (unit : (({(b,h)} : Finset Var),bit)∈H) :
    (b,w.1)∈critEdge w := by
  by_contra off
  obtain ⟨i,j,on,missing⟩ := variant_changes_outside w b h other off
  have col : sameColumn w.1 (variant w i) (variant w j) :=
    fun p => (home_all w i p).trans (home_all w j p).symm
  have eq := anchor_coordinate w.1 d _ _ H t valid support hd (owned i) (owned j) col (b,h) bit unit
  rw [on,missing] at eq
  contradiction

#print axioms dirty_portal_endpoint
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity HolePivots Grants

def domainAt (d : Fin 4→Fin 5) (x : Var) := decide (d x.2=x.1)

theorem same_column_edge (w : Crit) (d : Fin 4→Fin 5) (a : Var→Bool)
    (same : sameColumn w.1 a (domainAt d)) : LinClauseSat a (edgeRaw (critEdge w)) := by
  let b := (pairAt w.2).1
  let c := (pairAt w.2).2
  have sep : b≠c := (show ∀ p : Fin 10,(pairAt p).1≠(pairAt p).2 by decide) w.2
  have single (k : Fin 5) (inE : (k,w.1)∈critEdge w) (off : d w.1≠k) :
      LinClauseSat a (edgeRaw (critEdge w)) := by
    have no : a (k,w.1)=false := by rw [same k]; simp [domainAt,off]
    refine ⟨_,Finset.mem_image.mpr ⟨(k,w.1),inE,rfl⟩,?_⟩
    simp [LinEqSat,Finset.filter_singleton,no]
  by_cases eq : d w.1=b
  · exact single c (by simp [critEdge,edgeOf,c]) (fun e => sep (eq.symm.trans e))
  · exact single b (by simp [critEdge,edgeOf,b]) eq

theorem support_column (h : Fin 4) (d : Fin 4→Fin 5) (H : LinClause Var) (t : T Var)
    (leaves : leafInputs (fun C => C=H ∨ ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t) :
    anchorLeaves h (domainAt d) H t := by
  apply leaves_mono _ t leaves
  rintro C (rfl|⟨w,rfl,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (same_column_edge w d)

theorem actual_anchor_cross (t : T Var) (H : LinClause Var) (d : Fin 4→Fin 5) (h : Fin 4)
    (v : Fin 5) (p q : Crit)
    (homeP : p.1=h) (homeQ : q.1=h) (dist : critEdge p≠critEdge q)
    (inP : (v,h)∈critEdge p) (inQ : (v,h)∈critEdge q)
    (valid : weakValid t) (allLeaves : leafInputs (fun C => C=H ∨ ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t)
    (anchor : ¬LinClauseSat (domainAt d) (output t))
    (badP : ∀ i,¬LinClauseSat (variant p i) (output t))
    (badQ : ∀ i,¬LinClauseSat (variant q i) (output t)) :
    ∀ b j bit,(({(b,j)} : Finset Var),bit)∈H → b=v ∨ j=h := by
  intro b j bit m
  by_contra! outside
  have support := support_column h d H t allLeaves
  have ep : (b,h)∈critEdge p := by
    rw [←homeP] at support outside ⊢
    exact dirty_portal_endpoint p _ H t valid support anchor badP b j outside.2 bit m
  have eq : (b,h)∈critEdge q := by
    rw [←homeQ] at support outside ⊢
    exact dirty_portal_endpoint q _ H t valid support anchor badQ b j outside.2 bit m
  let S : Finset Var := {(v,h),(b,h)}
  have sz : S.card=2 := by simp [S,Prod.mk.injEq,Ne.symm outside.1]
  have sub (w : Crit) (a : (v,h)∈critEdge w) (a' : (b,h)∈critEdge w) : S⊆critEdge w := by
    intro x xm
    rcases Finset.mem_insert.mp xm with rfl|xm
    · exact a
    · obtain rfl := Finset.mem_singleton.mp xm
      exact a'
  have same (w : Crit) (a : S⊆critEdge w) := Finset.eq_of_subset_of_card_le a
    (show (critEdge w).card≤S.card by rw [crit_edge_card,sz])
  exact dist ((same p (sub p inP ep)).symm.trans (same q (sub q inQ eq)))

#print axioms actual_anchor_cross

theorem row_cross_impossible (b v : Fin 5) (h : Fin 4) (t : T Var) (d : Fin 4→Fin 5)
    (valid : weakValid t)
    (allLeaves : leafInputs (fun C => C=GadgetTree.rowClause b ∨ ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t)
    (cross : ∀ i j bit,(({(i,j)} : Finset Var),bit)∈GadgetTree.rowClause b → i=v ∨ j=h)
    (mark : (({(v,h)} : Finset Var),false)∈output t) :
    LinClauseSat (domainAt d) (output t) := by
  have units (j : Fin 4) : (({(b,j)} : Finset Var),true)∈GadgetTree.rowClause b :=
    Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨j,ne⟩ := (show ∀ k : Fin 4,∃ n : Fin 4,n≠k by decide) h
  have beq := (cross b j true (units j)).resolve_right ne
  subst v
  by_contra bad
  have source := portal_false h (domainAt d) _ _ t valid (support_column h d _ t allLeaves) (fun _ => rfl) bad
  cases on : domainAt d (b,h) with
  | false => exact bad ⟨_,mark,by simp [LinEqSat,Finset.filter_singleton,on]⟩
  | true => exact source ⟨_,units h,by simp [LinEqSat,Finset.filter_singleton,on]⟩

#print axioms row_cross_impossible
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit MarkedCover.TwoExit MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem small_positive_after_rows (nd : (t.map Action.output).Nodup)
    (i : Fin t.length) (cut : i∈cuts D) (S : Finset Var) (small : S.card≤3)
    (covered : ∀ a : Var→Bool,(∀ v∈S,a v=false) → ¬LinClauseSat a (line (t:=t) i))
    (k : Fin 5) (s c : Fin t.length) (atRow : t[s.val]=.ax (rowClause k)) (owner : ToCut D s c) :
    i.val≤c.val := by
  classical
  obtain ⟨a,priv,off⟩ := row_avoids_set k S small
  have w := actual_private_walk_to D s (rowClause k)
    (fun j _ => unique_axiom_occurrence nd s _ atRow j) a priv i
    ⟨(Finset.mem_filter.mp (starCuts_active D cut)).2,covered a off⟩
  exact owner.before_other_cut w cut

theorem proper_row_last (nd : (t.map Action.output).Nodup)
    (i : Fin t.length) (cut : i∈cuts D) (k : Fin 5) (h : Fin 4)
    (forms : ∀ q∈line (t:=t) i,∃ j : Fin 4,j≠h ∧ q=(({(k,j)} : Finset Var),true))
    (b : Fin 5) (s c : Fin t.length) (atRow : t[s.val]=.ax (rowClause b)) (owner : ToCut D s c) :
    i.val≤c.val := by
  let S := (Finset.univ.erase h).image (fun j : Fin 4 => (k,j))
  have cap : S.card≤3 := by
    have n := Finset.card_image_le (s:=Finset.univ.erase h) (f:=fun j : Fin 4 => (k,j))
    simpa [S,Finset.card_erase_of_mem] using n
  apply small_positive_after_rows D nd i cut S cap _ b s c atRow owner
  intro a off sat
  obtain ⟨q,mem,on⟩ := sat
  obtain ⟨j,jh,rfl⟩ := forms q mem
  have zero := off (k,j) (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨jh,Finset.mem_univ _⟩,rfl⟩)
  simpa [LinEqSat,Finset.filter_singleton,zero] using on

#print axioms small_positive_after_rows
#print axioms proper_row_last
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity HolePivots

def switchCells (b c : Fin 5) (r s : Fin 4) (a : Var → Bool) : Var → Bool :=
  fun v => if (v.1=b ∨ v.1=c) ∧ (v.2=r ∨ v.2=s) then !(a v) else a v

private def swapHole (w : Crit) (i : Fin 6) (b : Fin 5) : Fin 4 :=
  if variant w i (b,0) then 0 else if variant w i (b,1) then 1 else if variant w i (b,2) then 2 else 3
private def locFact (w : Crit) : Prop := ∀ i : Fin 6,∀ b : Fin 5,∀ k : Fin 4,
  variant w i (b,k)=decide (swapHole w i b=k)
private instance (w : Crit) : Decidable (locFact w) := by unfold locFact; infer_instance
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
private theorem loc0 : ∀ j : Fin 10,locFact (0,j) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
private theorem loc1 : ∀ j : Fin 10,locFact (1,j) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
private theorem loc2 : ∀ j : Fin 10,locFact (2,j) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
private theorem loc3 : ∀ j : Fin 10,locFact (3,j) := by decide +kernel
private theorem variant_loc (w : Crit) (i : Fin 6) (b : Fin 5) (k : Fin 4) :
    variant w i (b,k)=decide (swapHole w i b=k) := by
  obtain ⟨h,q⟩ := w
  fin_cases h
  · exact loc0 q i b k
  · exact loc1 q i b k
  · exact loc2 q i b k
  · exact loc3 q i b k

private def swapWitness (w : Crit) : Prop :=
  ∀ b c : Fin 5,b≠c → (b,w.1)∉critEdge w → (c,w.1)∉critEdge w  → 
  ∀ r s : Fin 4,r≠s → r≠w.1 → s≠w.1 → ∃ i j : Fin 6,
    swapHole w i b=r ∧ swapHole w j b=s ∧ swapHole w i c=s ∧ swapHole w j c=r ∧
    ∀ z : Fin 5,z≠b → z≠c → swapHole w i z=swapHole w j z
private instance (w : Crit) : Decidable (swapWitness w) := by unfold swapWitness; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_0 : swapWitness (0,0) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_1 : swapWitness (0,1) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_2 : swapWitness (0,2) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_3 : swapWitness (0,3) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_4 : swapWitness (0,4) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_5 : swapWitness (0,5) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_6 : swapWitness (0,6) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_7 : swapWitness (0,7) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_8 : swapWitness (0,8) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness0_9 : swapWitness (0,9) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_0 : swapWitness (1,0) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_1 : swapWitness (1,1) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_2 : swapWitness (1,2) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_3 : swapWitness (1,3) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_4 : swapWitness (1,4) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_5 : swapWitness (1,5) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_6 : swapWitness (1,6) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_7 : swapWitness (1,7) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_8 : swapWitness (1,8) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness1_9 : swapWitness (1,9) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_0 : swapWitness (2,0) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_1 : swapWitness (2,1) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_2 : swapWitness (2,2) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_3 : swapWitness (2,3) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_4 : swapWitness (2,4) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_5 : swapWitness (2,5) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_6 : swapWitness (2,6) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_7 : swapWitness (2,7) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_8 : swapWitness (2,8) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness2_9 : swapWitness (2,9) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_0 : swapWitness (3,0) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_1 : swapWitness (3,1) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_2 : swapWitness (3,2) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_3 : swapWitness (3,3) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_4 : swapWitness (3,4) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_5 : swapWitness (3,5) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_6 : swapWitness (3,6) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_7 : swapWitness (3,7) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_8 : swapWitness (3,8) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem witness3_9 : swapWitness (3,9) := by decide +kernel

private theorem all_witness (w : Crit) : swapWitness w := by
  obtain ⟨h,q⟩ := w
  fin_cases h <;> fin_cases q
  · exact witness0_0
  · exact witness0_1
  · exact witness0_2
  · exact witness0_3
  · exact witness0_4
  · exact witness0_5
  · exact witness0_6
  · exact witness0_7
  · exact witness0_8
  · exact witness0_9
  · exact witness1_0
  · exact witness1_1
  · exact witness1_2
  · exact witness1_3
  · exact witness1_4
  · exact witness1_5
  · exact witness1_6
  · exact witness1_7
  · exact witness1_8
  · exact witness1_9
  · exact witness2_0
  · exact witness2_1
  · exact witness2_2
  · exact witness2_3
  · exact witness2_4
  · exact witness2_5
  · exact witness2_6
  · exact witness2_7
  · exact witness2_8
  · exact witness2_9
  · exact witness3_0
  · exact witness3_1
  · exact witness3_2
  · exact witness3_3
  · exact witness3_4
  · exact witness3_5
  · exact witness3_6
  · exact witness3_7
  · exact witness3_8
  · exact witness3_9

theorem switch_variants (w : Crit)
    (b c : Fin 5) (bc : b≠c) (offB : (b,w.1)∉critEdge w) (offC : (c,w.1)∉critEdge w)
    (r s : Fin 4) (rs : r≠s) (offR : r≠w.1) (offS : s≠w.1) :
    ∃ i j : Fin 6,∀ a : Var→Bool,switchCells b c r s a=(fun v => xor (xor (a v) (variant w i v)) (variant w j v)) := by
  obtain ⟨i,j,ib,jb,ic,jc,rest⟩ := all_witness w b c bc offB offC r s rs offR offS
  refine ⟨i,j,?_⟩
  intro a
  show switchCells b c r s a=_
  exact by
    funext v
    obtain ⟨z,k⟩ := v
    by_cases eb : z=b
    · subst z
      rw [variant_loc,variant_loc,ib,jb]
      by_cases er : k=r
      · subst k; simp [switchCells,rs,Ne.symm rs]
      · by_cases es : k=s
        · subst k; simp [switchCells,rs,Ne.symm rs]
        · simp [switchCells,er,es,Ne.symm er,Ne.symm es]
    · by_cases ec : z=c
      · subst z
        rw [variant_loc,variant_loc,ic,jc]
        by_cases er : k=r
        · subst k; simp [switchCells,rs,Ne.symm rs]
        · by_cases es : k=s
          · subst k; simp [switchCells,rs,Ne.symm rs]
          · simp [switchCells,er,es,Ne.symm er,Ne.symm es]
      · have same := rest z eb ec
        simp [switchCells,eb,ec,variant_loc,same]
theorem private_switch (w : Crit) (C : LinClause Var)
    (owned : ∀ i,¬LinClauseSat (variant w i) C)
    (b c : Fin 5) (bc : b≠c) (offB : (b,w.1)∉critEdge w) (offC : (c,w.1)∉critEdge w)
    (r s : Fin 4) (rs : r≠s) (offR : r≠w.1) (offS : s≠w.1)
    (a : Var → Bool) (bad : ¬LinClauseSat a C) : ¬LinClauseSat (switchCells b c r s a) C := by
  obtain ⟨i,j,e⟩ := switch_variants w b c bc offB offC r s rs offR offS
  rw [e a]
  exact PortalAffine.false_ternary C a _ _ bad (owned i) (owned j)

#print axioms private_switch
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity

private theorem switches_join (a : Var→Bool) (b c k : Fin 5) (r s : Fin 4)
    (bc : b≠c) (bk : b≠k) (ck : c≠k) :
    switchCells k c r s (switchCells b k r s a)=switchCells b c r s a := by
  funext v
  by_cases vb : v.1=b <;> by_cases vc : v.1=c <;> by_cases vk : v.1=k <;>
    by_cases col : v.2=r ∨ v.2=s <;> simp_all [switchCells]

private def separate (q k : Fin 10) (p b c : Fin 5) : Prop :=
  let out (j : Fin 10) (x : Fin 5) := x≠(pairAt j).1 ∧ x≠(pairAt j).2
  q≠k → ¬out q p → ¬out k p → b≠p → c≠p → b≠c →
  (out q b ∧ out q c) ∨ (out k b ∧ out k c) ∨
  ∃ z : Fin 5,z≠b ∧ z≠c ∧
    ((out q b ∧ out q z) ∨ (out k b ∧ out k z)) ∧
    ((out q z ∧ out q c) ∨ (out k z ∧ out k c))
private instance (q k : Fin 10) (p b c : Fin 5) : Decidable (separate q k p b c) := by
  unfold separate; infer_instance
set_option maxHeartbeats 2500000 in
private theorem separated : ∀ q k p b c,separate q k p b c := by decide +kernel

theorem rich_switch (C : LinClause Var) (h : Fin 4) (q k : Fin 10) (p : Fin 5) (diff : q≠k)
    (pq : (p,h)∈critEdge (h,q)) (pk : (p,h)∈critEdge (h,k))
    (oq : ∀ i,¬LinClauseSat (variant (h,q) i) C) (ok : ∀ i,¬LinClauseSat (variant (h,k) i) C)
    (b c : Fin 5) (bc : b≠c) (bp : b≠p) (cp : c≠p)
    (r s : Fin 4) (rs : r≠s) (rh : r≠h) (sh : s≠h)
    (a : Var→Bool) (bad : ¬LinClauseSat a C) : ¬LinClauseSat (switchCells b c r s a) C := by
  have mem (x : Fin 5) (j : Fin 10) : (x,h)∉critEdge (h,j) ↔ x≠(pairAt j).1 ∧ x≠(pairAt j).2 := by
    simp [critEdge,edgeOf]
  have perform (i j : Fin 5) (ij : i≠j)
      (out : ((i,h)∉critEdge (h,q) ∧ (j,h)∉critEdge (h,q)) ∨
        ((i,h)∉critEdge (h,k) ∧ (j,h)∉critEdge (h,k)))
      (z : Var→Bool) (fail : ¬LinClauseSat z C) : ¬LinClauseSat (switchCells i j r s z) C := by
    rcases out with two|two
    · exact private_switch (h,q) C oq i j ij two.1 two.2 r s rs rh sh z fail
    · exact private_switch (h,k) C ok i j ij two.1 two.2 r s rs rh sh z fail
  obtain sides|sides|⟨z,zb,zc,first,last⟩ := separated q k p b c diff
    (fun n => (mem p q).mpr n pq) (fun n => (mem p k).mpr n pk) bp cp bc
  · exact perform b c bc (Or.inl ⟨(mem b q).mpr sides.1,(mem c q).mpr sides.2⟩) a bad
  · exact perform b c bc (Or.inr ⟨(mem b k).mpr sides.1,(mem c k).mpr sides.2⟩) a bad
  · rw [←switches_join a b c z r s bc (Ne.symm zb) (Ne.symm zc)]
    apply perform z c zc (by simpa only [mem] using last)
    exact perform b z (Ne.symm zb) (by simpa only [mem] using first) a bad

#print axioms rich_switch
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity GadgetTree

def supplied (a : Var → Bool) (b : Fin 5) : Prop := ∃ j : Fin 4,a (b,j)=true

theorem spare (h : Fin 4) (u : Fin 4 → Bool) :
    ∃ r s : Fin 4,r≠s ∧ r≠h ∧ s≠h ∧ ∃ v : Fin 4,v≠h ∧
      (if v=r ∨ v=s then !(u v) else u v)=true := by
  exact (show ∀ h : Fin 4,∀ u : Fin 4 → Bool,∃ r s : Fin 4,r≠s ∧ r≠h ∧ s≠h ∧ ∃ v : Fin 4,v≠h ∧
    (if v=r ∨ v=s then !(u v) else u v)=true by decide) h u

theorem row_complete_anchor (P : (Var → Bool) → Prop) (p : Fin 5) (h : Fin 4) (d : Var → Bool)
    (start : P d) (center : d (p,h)=true)
    (closed : ∀ b c : Fin 5,(b≠c) →  (b≠p) →  (c≠p) →  ∀ r s : Fin 4,(r≠s) →  (r≠h) →  (s≠h) →  ∀ a,P a → P (switchCells b c r s a)) :
    ∃ a,P a ∧ sameColumn h a d ∧ ∀ b,supplied a b := by
  classical
  have fill (S : Finset (Fin 5)) : ∃ a,P a ∧ sameColumn h a d ∧ ∀ b∈S,supplied a b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨d,start,fun _ => rfl,by simp⟩
    | insert b S _ ih =>
      obtain ⟨a,good,same,on⟩ := ih
      by_cases rich : supplied a b
      · exact ⟨a,good,same,fun i m => (Finset.mem_insert.mp m).elim (fun e => e ▸ rich) (on i)⟩
      have bp : b≠p := by
        rintro rfl
        exact rich ⟨h,(same _).trans center⟩
      obtain ⟨c,cp,bc⟩ := (show ∀ b p : Fin 5,∃ c,c≠p ∧ b≠c by decide) b p
      obtain ⟨r,s,rs,rh,sh,v,_,vc⟩ := spare h (fun k => a (c,k))
      refine ⟨switchCells b c r s a,closed b c bc bp cp r s rs rh sh a good,?_,?_⟩
      · intro k
        simpa [switchCells,Ne.symm rh,Ne.symm sh] using same k
      · intro i m
        by_cases ib : i=b
        · subst i
          have off : a (b,r)=false := by
            cases e : a (b,r) with
            | true => exact (rich ⟨r,e⟩).elim
            | false => rfl
          exact ⟨r,by simp [switchCells,off]⟩
        · by_cases ic : i=c
          · subst i
            exact ⟨v,by simpa [switchCells] using vc⟩
          · obtain ⟨j,aj⟩ := on i ((Finset.mem_insert.mp m).resolve_left ib)
            exact ⟨j,by simp [switchCells,ib,ic,aj]⟩
  simpa using fill Finset.univ

theorem raw_only_rich_universal (t : T Var) (h : Fin 4) (p : Fin 5) (q k : Fin 10) (diff : q≠k)
    (pq : (p,h)∈critEdge (h,q)) (pk : (p,h)∈critEdge (h,k))
    (oq : ∀ i,¬LinClauseSat (variant (h,q) i) (output t))
    (ok : ∀ i,¬LinClauseSat (variant (h,k) i) (output t))
    (center : (({(p,h)} : Finset Var),false)∈output t)
    (valid : weakValid t) (onlyRaw : leafInputs (fun C => (∃ b,C=rowClause b) ∨
      ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t) :
    ∀ d : Fin 4 → Fin 5,LinClauseSat (domainAt d) (output t) := by
  intro d
  by_contra fail
  have pOn : domainAt d (p,h)=true := by
    cases bit : domainAt d (p,h) with
    | false => exact (fail ⟨_,center,by simp [LinEqSat,Finset.filter_singleton,bit]⟩).elim
    | true => rfl
  obtain ⟨a,bad,same,all⟩ := row_complete_anchor (fun a => ¬LinClauseSat a (output t)) p h (domainAt d)
    fail pOn (rich_switch _ h q k p diff pq pk oq ok)
  apply bad (tree_true a t valid ?_)
  apply leaves_mono _ t onlyRaw
  rintro C (⟨b,rfl⟩|⟨w,rfl,rfl⟩)
  · obtain ⟨j,aj⟩ := all b
    exact ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩,
      by simp [LinEqSat,Finset.filter_singleton,aj]⟩
  · exact same_column_edge w d a same

#print axioms raw_only_rich_universal
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity GadgetTree

private theorem available_rows (A : Finset (Fin 5)) (size : 2≤A.card) (b : Fin 5) :
    ∃ c∈A,b≠c := by
  obtain ⟨i,im,j,jm,ne⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  by_cases same : b=i
  · exact ⟨j,jm,same ▸ ne⟩
  · exact ⟨i,im,same⟩

theorem repair_among (A : Finset (Fin 5)) (size : 2≤A.card) (h : Fin 4) (d : Var → Bool)
    (P : (Var → Bool) → Prop) (start : P d)
    (closed : ∀ b∈A,∀ c∈A,(b≠c) →  ∀ r s : Fin 4,(r≠s) →  (r≠h) →  (s≠h) →  ∀ a,P a → P (switchCells b c r s a)) :
    ∃ a,P a ∧ sameColumn h a d ∧ (∀ b∉A,∀ j,a (b,j)=d (b,j)) ∧ ∀ b∈A,supplied a b := by
  classical
  have fill (S : Finset (Fin 5)) : ∃ a,P a ∧ sameColumn h a d ∧
      (∀ b∉A,∀ j,a (b,j)=d (b,j)) ∧ ∀ b∈S,b∈A → supplied a b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨d,start,fun _ => rfl,fun _ _ _ => rfl,by simp⟩
    | insert b S _ ih =>
      obtain ⟨a,good,home,out,on⟩ := ih
      by_cases add : b∈A ∧ ¬supplied a b
      · obtain ⟨c,cm,bc⟩ := available_rows A size b
        obtain ⟨r,s,rs,rh,sh,v,_,vc⟩ := spare h (fun k => a (c,k))
        refine ⟨switchCells b c r s a,closed b add.1 c cm bc r s rs rh sh a good,?_,?_,?_⟩
        · intro k; simpa [switchCells,Ne.symm rh,Ne.symm sh] using home k
        · intro k km j
          have kb : k≠b := fun e => km (e ▸ add.1)
          have kc : k≠c := fun e => km (e ▸ cm)
          simpa [switchCells,kb,kc] using out k km j
        · intro i im iA
          by_cases ib : i=b
          · subst i
            have off : a (b,r)=false := by
              cases e : a (b,r) with
              | true => exact (add.2 ⟨r,e⟩).elim
              | false => rfl
            exact ⟨r,by simp [switchCells,off]⟩
          · by_cases ic : i=c
            · subst i; exact ⟨v,by simpa [switchCells] using vc⟩
            · obtain ⟨j,aj⟩ := on i ((Finset.mem_insert.mp im).resolve_left ib) iA
              exact ⟨j,by simp [switchCells,ib,ic,aj]⟩
      · refine ⟨a,good,home,out,?_⟩
        intro i im iA
        rcases Finset.mem_insert.mp im with rfl|m
        · by_contra bad; exact add ⟨iA,bad⟩
        · exact on _ m iA
  simpa using fill Finset.univ

theorem single_raw_edge_terminal (t : T Var) (w : Crit) (p y : Fin 5)
    (diff : p≠y) (edge : critEdge w={(p,w.1),(y,w.1)})
    (owned : ∀ i,¬LinClauseSat (variant w i) (output t))
    (center : (({(p,w.1)} : Finset Var),false)∈output t) (valid : weakValid t)
    (onlyRaw : leafInputs (fun C => (∃ b,C=rowClause b) ∨
      ∃ u : Crit,u.1=w.1 ∧ C=edgeRaw (critEdge u)) t)
    (d : Fin 4 → Fin 5) (fail : ¬LinClauseSat (domainAt d) (output t)) :
    ∀ j,d j≠y := by
  classical
  intro j occupied
  have xOn : domainAt d (p,w.1)=true := by
    cases e : domainAt d (p,w.1) with
    | false => exact (fail ⟨_,center,by simp [LinEqSat,Finset.filter_singleton,e]⟩).elim
    | true => rfl
  let A : Finset (Fin 5) := Finset.univ.filter fun b => b≠p ∧ b≠y
  have size : 2≤A.card := (show ∀ p y : Fin 5,2≤(Finset.univ.filter fun b => b≠p ∧ b≠y).card by decide) p y
  have outside (b : Fin 5) (m : b∈A) : (b,w.1)∉critEdge w := by
    obtain ⟨bp,byy⟩ := (Finset.mem_filter.mp m).2
    simp [edge,bp,byy]
  obtain ⟨a,bad,home,fixedRows,all⟩ := repair_among A size w.1 (domainAt d)
    (fun a => ¬LinClauseSat a (output t)) fail
    (fun b bm c cm bc r s rs rh sh a bad => private_switch w _ owned b c bc (outside b bm)
      (outside c cm) r s rs rh sh a bad)
  apply bad (tree_true a t valid ?_)
  apply leaves_mono _ t onlyRaw
  rintro C (⟨b,rfl⟩|⟨u,uh,rfl⟩)
  · have existsHole : supplied a b := by
      by_cases mem : b∈A
      · exact all b mem
      · have ids : b=p ∨ b=y := by
          by_contra! both
          exact mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,both⟩)
        rcases ids with rfl|rfl
        · exact ⟨w.1,(home _).trans xOn⟩
        · exact ⟨j,(fixedRows _ mem j).trans (by simp [domainAt,occupied])⟩
    obtain ⟨s,on⟩ := existsHole
    exact ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,rfl⟩,
      by simp [LinEqSat,Finset.filter_singleton,on]⟩
  · exact same_column_edge u d a (by simpa [uh] using home)

#print axioms single_raw_edge_terminal
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity GadgetTree

private theorem all_raw_except (t : T Var) (H : LinClause Var) (h : Fin 4) (d : Fin 4 → Fin 5)
    (ok : weakValid t) (leaves : leafInputs (fun C => C=H ∨ (∃ b,C=rowClause b) ∨
      ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t)
    (a : Var → Bool) (home : sameColumn h a (domainAt d)) (rows : ∀ b,supplied a b)
    (bad : ¬LinClauseSat a (output t)) : ¬LinClauseSat a H := by
  intro sat
  refine bad (tree_true a t ok ?_)
  apply leaves_mono _ t leaves
  rintro C (rfl|⟨b,rfl⟩|⟨w,rfl,rfl⟩)
  · exact sat
  · obtain ⟨j,on⟩ := rows b
    exact ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩,
      by simp [LinEqSat,Finset.filter_singleton,on]⟩
  · exact same_column_edge w d a home

private def setReserved (b u : Fin 5) (j r : Fin 4) (a : Var → Bool) : Var → Bool :=
  if a (b,j) then a else switchCells b u j r a

private theorem reserved_true (b u : Fin 5) (j r : Fin 4) (a : Var → Bool) :
    setReserved b u j r a (b,j)=true := by
  cases e : a (b,j) <;> simp [setReserved,e,switchCells]

private theorem reserved_elsewhere (b u i : Fin 5) (j r v : Fin 4) (a : Var → Bool)
    (untouched : (i≠b ∧ i≠u) ∨ (v≠j ∧ v≠r)) :
    setReserved b u j r a (i,v)=a (i,v) := by
  rcases untouched with ⟨ib,iu⟩|⟨vj,vr⟩ <;>
    cases e : a (b,j) <;> simp_all [setReserved,switchCells]

theorem complete_cross (t : T Var) (H : LinClause Var) (h : Fin 4) (p : Fin 5) (d : Fin 4 → Fin 5)
    (ok : weakValid t) (leaves : leafInputs (fun C => C=H ∨ (∃ b,C=rowClause b) ∨
      ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) t)
    (start : ¬LinClauseSat (domainAt d) (output t)) (pc : domainAt d (p,h)=true)
    (closed : ∀ b c : Fin 5,(b≠c) →  (b≠p) →  (c≠p) →  ∀ r s : Fin 4,(r≠s) →  (r≠h) →  (s≠h) →  ∀ a,
      ¬LinClauseSat a (output t) → ¬LinClauseSat (switchCells b c r s a) (output t))
    (b : Fin 5) (r : Fin 4) (bit : Bool) (unit : (({(b,r)} : Finset Var),bit)∈H) :
    b=p ∨ r=h := by
  classical
  by_contra! outside
  obtain ⟨c,bcu,cp⟩ := (show ∀ b p : Fin 5,∃ c,b≠c ∧ c≠p by decide) b p
  obtain ⟨u,bu,cu,up⟩ := (show ∀ b c p : Fin 5,∃ u,b≠u ∧ c≠u ∧ u≠p by decide) b c p
  obtain ⟨s,rs,sh⟩ := (show ∀ r h : Fin 4,∃ s,r≠s ∧ s≠h by decide) r h
  obtain ⟨j,jr,js,jh⟩ := (show ∀ r s h : Fin 4,∃ j,j≠r ∧ j≠s ∧ j≠h by decide) r s h
  let d₁ := setReserved b u j r (domainAt d)
  let d₂ := setReserved c u j r d₁
  have move (z : Fin 5) (zu : z≠u) (zp : z≠p) (a : Var → Bool) (bad : ¬LinClauseSat a (output t)) :
      ¬LinClauseSat (setReserved z u j r a) (output t) := by
    cases e : a (z,j) with
    | true => simpa [setReserved,e] using bad
    | false => simpa [setReserved,e] using closed z u zu zp up j r jr jh outside.2 a bad
  have bd : ¬LinClauseSat d₂ (output t) := move c cu cp d₁ (move b bu outside.1 _ start)
  have h₂ : sameColumn h d₂ (domainAt d) := fun k =>
    (reserved_elsewhere c u k j r h d₁ (Or.inr ⟨Ne.symm jh,Ne.symm outside.2⟩)).trans
    (reserved_elsewhere b u k j r h _ (Or.inr ⟨Ne.symm jh,Ne.symm outside.2⟩))
  let A := Finset.univ.filter (fun z : Fin 5 => z≠b ∧ z≠c ∧ z≠p)
  have size : 2≤A.card := (show ∀ b c p : Fin 5,2≤(Finset.univ.filter
    (fun z : Fin 5 => z≠b ∧ z≠c ∧ z≠p)).card by decide) b c p
  obtain ⟨a,bad,home₂,fixed,filled⟩ := repair_among A size h d₂ (fun a => ¬LinClauseSat a (output t)) bd
    (fun i im k km ik => closed i k ik (Finset.mem_filter.mp im).2.2.2 (Finset.mem_filter.mp km).2.2.2)
  have home : sameColumn h a (domainAt d) := fun k => (home₂ k).trans (h₂ k)
  have bj : a (b,j)=true := (fixed b (by simp [A]) j).trans
    ((reserved_elsewhere c u b j r j d₁ (Or.inl ⟨bcu,bu⟩)).trans (reserved_true b u j r _))
  have cj : a (c,j)=true := (fixed c (by simp [A]) j).trans (reserved_true c u j r d₁)
  have rows (v : Fin 5) : supplied a v := by
    by_cases vb : v=b
    · subst v; exact ⟨j,bj⟩
    by_cases vc : v=c
    · subst v; exact ⟨j,cj⟩
    by_cases vp : v=p
    · subst v; exact ⟨h,(home _).trans pc⟩
    exact filled v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vb,vc,vp⟩)
  let a' := switchCells b c r s a
  have home' : sameColumn h a' (domainAt d) := fun k => by
    simpa [a',switchCells,Ne.symm outside.2,Ne.symm sh] using home k
  have rows' (v : Fin 5) : supplied a' v := by
    by_cases vb : v=b
    · subst v; exact ⟨j,by simp [a',switchCells,jr,js,bj]⟩
    by_cases vc : v=c
    · subst v; exact ⟨j,by simp [a',switchCells,jr,js,cj]⟩
    obtain ⟨k,kOn⟩ := rows v
    exact ⟨k,by simp [a',switchCells,vb,vc,kOn]⟩
  have ha := all_raw_except t H h d ok leaves a home rows bad
  have hb := all_raw_except t H h d ok leaves a' home' rows'
    (closed b c bcu outside.1 cp r s rs outside.2 sh a bad)
  have opposite : a' (b,r)=!(a (b,r)) := by simp [a',switchCells]
  have off (u : Var→Bool) (badH : ¬LinClauseSat u H) : u (b,r)≠bit := by
    intro eq
    apply badH ⟨_,unit,?_⟩
    cases bit <;> simp_all [LinEqSat,Finset.filter_singleton]
  have aOff := off a ha
  have bOff := off a' hb
  rw [opposite] at bOff
  cases v : a (b,r) <;> cases bit <;> simp_all

#print axioms complete_cross
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
open PEqualNP.ProofComplexity Grants GadgetTree

theorem ownership_of_mark {f : Finset Var} {l r : T Var} {E : Finset Var} (pendingE : pending l=some E)
    (actual : forced raw (.res f l r)) (w : Crit) (m : critEdge w∈edges (.res f l r)) :
    ∀ i,¬LinClauseSat (variant w i) (output (.res f l r)) := by
  intro i
  have source : edgeClause (critEdge w)∈sources (.res f l r) :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,m,rfl⟩)
  apply actual.2.2 E pendingE _ source (variant w i)
  exact fun C mem ne => not_not.mp (fun fail => ne (variant_sole w i C mem fail))

theorem mark_rich_fee {f : Finset Var} {l r : T Var} {E : Finset Var} (pendingE : pending l=some E)
    (live : legal raw Astra178.edges (.res f l r)) (paths : forced raw (.res f l r))
    (valid : weakValid (.res f l r)) (h : Fin 4) (q k : Fin 10) (diff : q≠k)
    (a : critEdge (h,q)∈edges (.res f l r)) (b : critEdge (h,k)∈edges (.res f l r))
    (allRaw : leafInputs (fun C => (∃ b,C=rowClause b) ∨
      ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) (.res f l r)) :
    ∀ d : Fin 4→Fin 5,LinClauseSat (domainAt d) (output (.res f l r)) := by
  obtain ⟨z,neg,incident⟩ := joint_center pendingE live paths
  obtain ⟨p,j⟩ := z
  have pq := incident _ a
  have atHome : j=h := by
    change (p,j)∈{((pairAt q).1,h),((pairAt q).2,h)} at pq
    rcases Finset.mem_insert.mp pq with e|m
    · exact congrArg Prod.snd e
    · exact congrArg Prod.snd (Finset.mem_singleton.mp m)
  subst j
  exact raw_only_rich_universal _ h p q k diff pq (incident _ b) (ownership_of_mark pendingE paths _ a)
    (ownership_of_mark pendingE paths _ b) neg valid allRaw

#print axioms mark_rich_fee

def boardZ (C : LinClause Var) := ∀ d : Fin 4→Fin 5,LinClauseSat (domainAt d) C

theorem raw_row_not_Z (b : Fin 5) : ¬boardZ (rowClause b) := by
  obtain ⟨c,ne⟩ := (show ∀ b : Fin 5,∃ c : Fin 5,c≠b by decide) b
  intro ub
  obtain ⟨lit,m,on⟩ := ub (fun _ => c)
  obtain ⟨_,member,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
  simpa [domainAt,LinEqSat,Finset.filter_singleton,ne] using on

theorem raw_mark_birth [DecidablePred boardZ] {f : Finset Var} {l r : T Var} {E : Finset Var}
    (pendingE : pending l=some E) (live : legal raw Astra178.edges (.res f l r))
    (paths : forced raw (.res f l r)) (valid : weakValid (.res f l r)) (h : Fin 4)
    (q k : Fin 10) (diff : q≠k)
    (a : critEdge (h,q)∈edges (.res f l r)) (b : critEdge (h,k)∈edges (.res f l r))
    (allRaw : leafInputs (fun C => (∃ v,C=rowClause v) ∨
      ∃ w : Crit,w.1=h ∧ C=edgeRaw (critEdge w)) (.res f l r))
    (row : ∃ v,rowClause v∈users (.res f l r)) : 1≤birthCount boardZ (.res f l r) := by
  by_contra! none
  have z : boardZ (output (.res f l r)) := mark_rich_fee pendingE live paths valid h q k diff a b allRaw
  have all := zero_births_all_leaves boardZ (.res f l r) (by omega) z
  obtain ⟨v,m⟩ := row
  exact raw_row_not_Z v (users_if_leaves boardZ _ all _ m)

#print axioms raw_mark_birth
end PEqualNP.Outside.Astra178.MarkedCover.UniversalGroups
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem ToCut.final_input {s c : Fin t.length} (owner : ToCut D s c) :
    ∃ z : Fin t.length,∀ u,validSlotUse D u c → ∀ B : Fin t.length→Prop,
      FalsePath.Walk (validSlotUse D) B s u → u=z := by
  induction owner with
  | @stop c _ =>
    refine ⟨c,?_⟩
    intro u edge B walk
    exact ((Nat.not_lt_of_ge (walk_le walk)) (edge_lt edge)).elim
  | @next i j c out deg used tail ih =>
    by_cases last : j=c
    · subst j
      refine ⟨i,?_⟩
      intro u edge B walk
      cases walk with
      | nil => rfl
      | cons _ first rest =>
        obtain rfl := consumer_unique deg used _ first
        exact ((Nat.not_lt_of_ge (walk_le rest)) (edge_lt edge)).elim
    · obtain ⟨z,one⟩ := ih
      refine ⟨z,?_⟩
      intro u edge B walk
      cases walk with
      | nil => exact (last (consumer_unique deg used _ edge).symm).elim
      | cons _ first rest =>
        obtain rfl := consumer_unique deg used _ first
        exact one _ edge B rest

theorem split_source_not_at_root (nd : (t.map Action.output).Nodup) (C : LinClause Var) (s : Fin t.length)
    (ax : t[s.val]=.ax C) (own : ToCut D s D.root)
    (l r : Fin t.length) (al : D.active l) (ar : D.active r)
    (el : validSlotUse D l D.root) (er : validSlotUse D r D.root)
    (ne : l≠r) (a a' : Var→Bool) (privateA : privateAt raw C a) (privateB : privateAt raw C a')
    (left : ¬LinClauseSat a (line (t:=t) l)) (right : ¬LinClauseSat a' (line (t:=t) r)) : False := by
  have atL := actual_private_walk_to D s C (fun j _ => unique_axiom_occurrence nd s _ ax j)
    a privateA l ⟨al,left⟩
  have atR := actual_private_walk_to D s C (fun j _ => unique_axiom_occurrence nd s _ ax j)
    a' privateB r ⟨ar,right⟩
  obtain ⟨z,only⟩ := ToCut.final_input D own
  exact ne ((only l el _ atL).trans (only r er _ atR).symm)

theorem root_owner_must_be_pivot (nd : (t.map Action.output).Nodup) (b : Fin 5) (s : Fin t.length)
    (ax : t[s.val]=.ax (rowClause b)) (own : ToCut D s D.root) (x : Var)
    (l r : Fin t.length) (al : D.active l) (ar : D.active r)
    (el : validSlotUse D l D.root) (er : validSlotUse D r D.root)
    (neg : line (t:=t) l={(({x} : Finset Var),false)})
    (pos : line (t:=t) r={(({x} : Finset Var),true)}) : b=x.1 := by
  by_contra ne
  obtain ⟨a,privateA,on⟩ := private_hits_cell b x (Ne.symm ne)
  obtain ⟨a',privateB,off⟩ := row_avoids_set b {x} (by simp)
  have key := off x (by simp)
  have distinct : l≠r := by
    intro eq
    have sign := neg.symm.trans ((congrArg (line (t:=t)) eq).trans pos)
    exact Bool.false_ne_true (congrArg Prod.snd (Finset.singleton_inj.mp sign))
  apply split_source_not_at_root D nd _ s ax own l r al ar el er distinct a a' privateA privateB
  · rw [neg]
    simp [LinClauseSat,LinEqSat,Finset.filter_singleton,on]
  · rw [pos]
    simp [LinClauseSat,LinEqSat,Finset.filter_singleton,key]

#print axioms split_source_not_at_root
#print axioms root_owner_must_be_pivot
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem terminal_res_parents (A B : LinClause Var) (f : Finset Var)
    (root : t[D.root.val]=.res A B f) :
    ∃ l r : Fin t.length,D.active l ∧ D.active r ∧ validSlotUse D l D.root ∧
      validSlotUse D r D.root ∧ line (t:=t) l={(f,false)} ∧ line (t:=t) r={(f,true)} ∧ l≠r := by
  have ok := rawRule ht t[D.root.val] (List.getElem_mem _)
  rw [root] at ok
  have result := D.rootEmpty
  rw [root] at result
  change A.erase (f,false)∪B.erase (f,true)=∅ at result
  have noL : A.erase (f,false)=∅ := (Finset.union_eq_empty.mp result).1
  have noR : B.erase (f,true)=∅ := (Finset.union_eq_empty.mp result).2
  have one (C : LinClause Var) (q : Finset Var × Bool) (m : q∈C) (ne : C.erase q=∅) : C={q} := by
    calc C=insert q (C.erase q) := (Finset.insert_erase m).symm
         _={q} := by rw [ne]; rfl
  have inputL : t[D.root.val].slotInput .left=some A := by simp [root,Action.slotInput]
  have inputR : t[D.root.val].slotInput .right=some B := by simp [root,Action.slotInput]
  let l := chosenParent ht D.root .left
  let r := chosenParent ht D.root .right
  have la : line (t:=t) l={(f,false)} := (chosenParent_later ht D.root .left inputL).2.trans (one A _ ok.1 noL)
  have rb : line (t:=t) r={(f,true)} := (chosenParent_later ht D.root .right inputR).2.trans (one B _ ok.2 noR)
  refine ⟨l,r,D.parentActive _ D.rootActive .left A inputL,D.parentActive _ D.rootActive .right B inputR,
    slot_used_of_input D _ D.rootActive .left A inputL,slot_used_of_input D _ D.rootActive .right B inputR,la,rb,?_⟩
  intro eq
  have impossible := la.symm.trans ((congrArg (line (t:=t)) eq).trans rb)
  exact Bool.false_ne_true (congrArg Prod.snd (Finset.singleton_inj.mp impossible))

theorem terminal_parity_splits (nd : (t.map Action.output).Nodup) (A B : LinClause Var)
    (f : Finset Var) (root : t[D.root.val]=.res A B f)
    (C : LinClause Var) (s : Fin t.length) (ax : t[s.val]=.ax C)
    (a b : Var→Bool) (pa : privateAt raw C a) (pb : privateAt raw C b)
    (one : LinEqSat a (f,true)) (zero : LinEqSat b (f,false)) :
    ¬ToCut D s D.root := by
  intro path
  obtain ⟨l,r,al,ar,el,er,ol,or',ne⟩ := terminal_res_parents D A B f root
  apply split_source_not_at_root D nd C s ax path l r al ar el er ne a b pa pb
  · rw [ol]
    rintro ⟨q,m,sat⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact Bool.false_ne_true (sat.mp (one.mpr rfl))
  · rw [or']
    rintro ⟨q,m,sat⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact Bool.false_ne_true (zero.mp (sat.mpr rfl))

#print axioms terminal_parity_splits
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem ordinary_row_owner_last (nd : (t.map Action.output).Nodup)
    (src : Fin 5→Fin t.length) (c : Fin 5→Fin t.length) (own : ∀ b,ToCut D (src b) (c b))
    (ax : ∀ b,t[(src b).val]=.ax (rowClause b))
    (simple : ∀ i∈cuts D,∀ lit∈line (t:=t) i,∃ v : Var,lit.1={v}) :
    ∀ b,src b∉sharedNodes D → ∀ k,(c b).val≤(c k).val := by
  classical
  have inject : Function.Injective (fun i : Fin t.length => line (t:=t) i) := by
    intro a b eq
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using a.isLt) (hj:=by simpa using b.isLt)).mp
    simpa only [line,List.getElem_map] using eq
  have last (b : Fin 5) (single : src b∉sharedNodes D) (k : Fin 5) : (c b).val≤(c k).val := by
    have cut := (own b).end_is_cut
    have orig : line (t:=t) (src b)=rowClause b := by simp [line,ax b,Action.output]
    have unequal : line (t:=t) (c b)≠rowClause b := by
      intro eq
      have ids := inject (eq.trans orig.symm)
      have atCut : src b∈cuts D := ids ▸ cut
      rcases Finset.mem_insert.mp atCut with root|shared
      · have emp : line (t:=t) (src b)=∅ := by rw [root]; exact D.rootEmpty
        have pos : (({(b,0)} : Finset Var),true)∈rowClause b :=
          Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,rfl⟩
        rw [←orig,emp] at pos
        exact Finset.notMem_empty _ pos
      · exact single shared
    have form (lit) (m : lit∈line (t:=t) (c b)) : ∃ j : Fin 4,lit=(({(b,j)} : Finset Var),true) := by
      obtain ⟨v,eq⟩ := simple _ cut lit m
      obtain ⟨f,bit⟩ := lit
      change f={v} at eq
      subst f
      have units := owner_units D nd b (ax b) (own b) v
      cases bit with
      | false => exact (units.1 m).elim
      | true => exact ⟨v.2,by rw [←units.2 m]⟩
    have missing : ∃ h : Fin 4,(({(b,h)} : Finset Var),true)∉line (t:=t) (c b) := by
      by_contra! all
      apply unequal (Finset.Subset.antisymm ?_ ?_)
      · intro lit m
        obtain ⟨j,rfl⟩ := form lit m
        exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
      · intro lit m
        obtain ⟨_,e,rfl⟩ := Finset.mem_image.mp m
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp e
        exact all j
    obtain ⟨h,off⟩ := missing
    apply proper_row_last D nd _ cut b h _ k _ _ (ax k) (own k)
    intro lit m
    obtain ⟨j,rfl⟩ := form lit m
    exact ⟨j,fun eq => off (eq ▸ m),rfl⟩
  exact last

theorem ordinary_three_shared_rows (nd : (t.map Action.output).Nodup)
    (src : Fin 5→Fin t.length) (act : ∀ b,src b∈D.nodes)
    (ax : ∀ b,t[(src b).val]=.ax (rowClause b))
    (simple : ∀ i∈cuts D,∀ lit∈line (t:=t) i,∃ v : Var,lit.1={v}) :
    3≤(Finset.univ.filter (fun b => src b∈sharedNodes D)).card := by
  classical
  choose c own using fun b => choose_owner D (src b) (act b)
  have last := ordinary_row_owner_last D nd src c own ax simple
  let S := Finset.univ.filter (fun b => src b∈sharedNodes D)
  by_contra! small
  obtain ⟨n,all⟩ := (show ∀ U : Finset (Fin 5),U.card<3 → ∃ n : Fin 10,∀ i : Fin 3,tenRows n i∉U by decide) S small
  let g := tenGrids n
  have one (i : Fin 3) : src (g.row i)∉sharedNodes D := fun m =>
    all i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
  have same (i : Fin 3) : c (g.row i)=c (g.row 0) := Fin.ext (Nat.le_antisymm
    (last _ (one i) _) (last _ (one 0) _))
  exact three_fresh_impossible D nd g _ (fun i => src (g.row i)) (fun _ => ax _)
    (fun i => (same i) ▸ own (g.row i))

#print axioms ordinary_three_shared_rows
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem ordinary_four_shared_rows (nd : (t.map Action.output).Nodup)
    (src : Fin 5→Fin t.length) (act : ∀ b,src b∈D.nodes)
    (ax : ∀ b,t[(src b).val]=.ax (rowClause b))
    (simple : ∀ i∈cuts D,∀ lit∈line (t:=t) i,∃ v : Var,lit.1={v})
    (A B : LinClause Var) (x : Var) (root : t[D.root.val]=.res A B {x}) :
    4≤(Finset.univ.filter (fun b => src b∈sharedNodes D)).card := by
  classical
  choose c own using fun b => choose_owner D (src b) (act b)
  have last := ordinary_row_owner_last D nd src c own ax simple
  obtain ⟨l,r,al,ar,el,er,neg,pos,_⟩ := terminal_res_parents D A B {x} root
  let S := Finset.univ.filter fun b => src b∈sharedNodes D
  by_contra! small
  obtain ⟨b,k,bout,kout,ne⟩ := (show ∀ U : Finset (Fin 5),U.card<4 →
    ∃ b k,b∉U ∧ k∉U ∧ b≠k by decide) S small
  have sb : src b∉sharedNodes D := fun m => bout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
  have sk : src k∉sharedNodes D := fun m => kout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
  have same : c k=c b := Fin.ext (Nat.le_antisymm (last k sk b) (last b sb k))
  have pathK : ToCut D (src k) (c b) := same ▸ own k
  have noLits : line (t:=t) (c b)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨f,bit⟩ m
    obtain ⟨v,eq⟩ := simple _ (own b).end_is_cut _ m
    change f={v} at eq
    subst f
    have ob := owner_units D nd b (ax b) (own b) v
    have ok := owner_units D nd k (ax k) pathK v
    cases bit with
    | false => exact ob.1 m
    | true => exact ne ((ob.2 m).symm.trans (ok.2 m))
  have equalRoot : (c b)=D.root := by
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using (c b).isLt) (hj:=by simpa using D.root.isLt)).mp
    have e : line (t:=t) (c b)=line (t:=t) D.root := noLits.trans D.rootEmpty.symm
    simpa only [line,List.getElem_map] using e
  have birdB := root_owner_must_be_pivot D nd b _ (ax b) (equalRoot ▸ own b) x l r al ar el er neg pos
  have birdK := root_owner_must_be_pivot D nd k _ (ax k) (equalRoot ▸ pathK) x l r al ar el er neg pos
  exact ne (birdB.trans birdK.symm)

#print axioms ordinary_four_shared_rows
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.LastPivot

def colors (M : Var → Bool) (r s : Fin 4) (b : Fin 5) := xor (M (b,r)) (M (b,s))

def varies {n : Nat} (q : Fin n → Bool) := ∃ b c,q b≠q c
def away {n : Nat} (q : Fin n → Bool) (i : Fin n) := ∃ b c,b≠i ∧ c≠i ∧ q b≠q c
def offPair (q : Fin 5 → Bool) (i : Fin 10) := ∃ b c,
  b≠(pairAt i).1 ∧ b≠(pairAt i).2 ∧ c≠(pairAt i).1 ∧ c≠(pairAt i).2 ∧ q b≠q c
instance {n} (q : Fin n→Bool) : Decidable (varies q) := by unfold varies; infer_instance
instance {n} (q : Fin n→Bool) (i : Fin n) : Decidable (away q i) := by unfold away; infer_instance
instance (q : Fin 5→Bool) (i : Fin 10) : Decidable (offPair q i) := by unfold offPair; infer_instance

private theorem four_rows : ∀ q : Fin 5→Bool,varies q → 4≤(Finset.univ.filter (away q)).card := by decide
private theorem three_holes : ∀ q : Fin 4→Bool,varies q → 3≤(Finset.univ.filter (away q)).card := by decide
private theorem six_edges : ∀ q : Fin 5→Bool,varies q → 6≤(Finset.univ.filter (offPair q)).card := by decide

private theorem transpose (a b c d : Bool) : xor a b≠xor c d ↔ xor a c≠xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

noncomputable def splitRows (M : Var→Bool) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun i => ∃ r s,away (colors M r s) i

noncomputable def splitEdges (M : Var→Bool) (h : Fin 4) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun j => ∃ r s,r≠h ∧ s≠h ∧ offPair (colors M r s) j

theorem split_counts (M : Var→Bool) {r s : Fin 4} (nonconstant : varies (colors M r s)) :
    4≤(splitRows M).card ∧ 18≤∑ h,(splitEdges M h).card := by
  classical
  have rows : (Finset.univ.filter (away (colors M r s))) ⊆ splitRows M := by
    intro i m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,s,(Finset.mem_filter.mp m).2⟩
  refine ⟨(four_rows _ nonconstant).trans (Finset.card_le_card rows),?_⟩
  obtain ⟨b,c,opp⟩ := nonconstant
  let v (h : Fin 4) := xor (M (b,h)) (M (c,h))
  have hvar : varies v := ⟨r,s,(transpose _ _ _ _).mp opp⟩
  let H := Finset.univ.filter (away v)
  have per (h : Fin 4) (m : h∈H) : 6≤(splitEdges M h).card := by
    obtain ⟨j,k,jh,kh,diff⟩ := (Finset.mem_filter.mp m).2
    have bir : varies (colors M j k) := ⟨b,c,(transpose _ _ _ _).mpr diff⟩
    apply (six_edges _ bir).trans
    apply Finset.card_le_card
    intro e mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,k,jh,kh,(Finset.mem_filter.mp mem).2⟩
  have groups : 3≤H.card := three_holes v hvar
  have a := Finset.sum_le_sum (s:=H) per
  have bnd := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun h => (splitEdges M h).card)
    (Finset.subset_univ H) (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_const,smul_eq_mul] at a
  omega

#print axioms split_counts

theorem separable_or_split (M : Var→Bool) :
    (∃ u : Fin 5→Bool,∃ v : Fin 4→Bool,∀ b h,M (b,h)=xor (u b) (v h)) ∨
    (4≤(splitRows M).card ∧ 18≤∑ h,(splitEdges M h).card) := by
  classical
  by_cases any : ∃ r s,varies (colors M r s)
  · obtain ⟨r,s,hit⟩ := any
    exact Or.inr (split_counts M hit)
  · refine Or.inl ⟨fun b => M (b,0),fun h => xor (M (0,h)) (M (0,0)),?_⟩
    intro b h
    have eq : colors M h 0 b=colors M h 0 0 := by
      by_contra ne
      exact any ⟨h,0,b,0,ne⟩
    unfold colors at eq
    exact (show ∀ a c d e : Bool,xor a c=xor d e → a=xor c (xor d e) by decide) _ _ _ _ eq

#print axioms separable_or_split

theorem one_exceptional_row (M : Var→Bool) (p : Fin 5) (unsplit : p∉splitRows M) :
    ∃ u : Fin 5→Bool,∃ v : Fin 4→Bool,∃ S : Finset (Fin 4),S.card≤2 ∧
      ∀ b h,M (b,h)=xor (xor (u b) (v h)) (decide (b=p ∧ h∈S)) := by
  classical
  obtain ⟨c,cp⟩ := (show ∀ p : Fin 5,∃ c : Fin 5,c≠p by decide) p
  let v := fun h : Fin 4 => xor (M (c,h)) (M (c,0))
  let extra := fun h : Fin 4 => xor (M (p,h)) (xor (M (p,0)) (v h))
  have few : ∀ a : Fin 4→Bool,∃ bit : Bool,(Finset.univ.filter (fun h => a h≠bit)).card≤2 := by decide
  obtain ⟨bit,cap⟩ := few extra
  let S := Finset.univ.filter (fun h => extra h≠bit)
  refine ⟨fun b => if b=p then xor (M (b,0)) bit else M (b,0),v,S,cap,?_⟩
  intro b h
  by_cases same : b=p
  · subst b
    simp only [if_true,true_and,S,Finset.mem_filter,Finset.mem_univ,extra]
    cases M (p,h) <;> cases M (p,0) <;> cases v h <;> cases bit <;> decide
  · have eq : colors M h 0 b=colors M h 0 c := by
      by_contra ne
      exact unsplit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,0,b,c,same,cp,ne⟩)
    have xy := (show ∀ a c d e : Bool,xor a c=xor d e → a=xor c (xor d e) by decide) _ _ _ _ eq
    simpa [same,v] using xy

#print axioms one_exceptional_row
end PEqualNP.Outside.Astra178.LastPivot
namespace PEqualNP.Outside.Astra178.LastPivot
open PEqualNP.ProofComplexity MarkedCover.UniversalGroups PortalAffine

private def point (x : Var) (v : Var) : Bool := decide (v=x)

private theorem ans_point (f : Finset Var) (x : Var) : ans f (point x)=decide (x∈f) := by
  classical
  by_cases hit : x∈f
  · have one : (f.filter fun z => point x z=true)={x} := by
      ext z
      simp only [Finset.mem_filter,point,decide_eq_true_eq,Finset.mem_singleton]
      exact ⟨And.right,fun eq => ⟨eq ▸ hit,eq⟩⟩
    simp [ans,one,hit]
  · have none : (f.filter fun z => point x z=true)=∅ := by
      ext z
      simp only [Finset.mem_filter,point,decide_eq_true_eq,Finset.notMem_empty,iff_false]
      exact fun pair => hit (pair.2 ▸ pair.1)
    simp [ans,none,hit]

private theorem switch_value (f : Finset Var) (b c : Fin 5) (r s : Fin 4) (bc : b≠c) (rs : r≠s) :
    ans f (switchCells b c r s (fun _ => false))=
      xor (colors (fun v => decide (v∈f)) r s b) (colors (fun v => decide (v∈f)) r s c) := by
  have eq : switchCells b c r s (fun _ => false) = fun v =>
      xor (xor (point (b,r) v) (point (b,s) v)) (xor (point (c,r) v) (point (c,s) v)) := by
    funext ⟨a,h⟩
    by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases hr : h=r <;> by_cases hs : h=s <;>
      simp_all [switchCells,point,Prod.ext_iff]
  rw [eq,ans_xor,ans_xor,ans_xor,ans_point,ans_point,ans_point,ans_point]
  rfl

theorem splits_private_variants (f : Finset Var) (w : Crit)
    (split : w.2∈splitEdges (fun v => decide (v∈f)) w.1) :
    ∃ i j,ans f (variant w i)≠ans f (variant w j) := by
  classical
  let M := fun v : Var => decide (v∈f)
  obtain ⟨r,s,rh,sh,b,c,bp,bq,cp,cq,non⟩ := (Finset.mem_filter.mp split).2
  have bc : b≠c := by rintro rfl; exact non rfl
  have rs : r≠s := by rintro rfl; simp [colors] at non
  have bo : (b,w.1)∉critEdge w := by simpa [critEdge,edgeOf] using And.intro bp bq
  have co : (c,w.1)∉critEdge w := by simpa [critEdge,edgeOf] using And.intro cp cq
  obtain ⟨i,j,acts⟩ := switch_variants w b c bc bo co r s rs rh sh
  refine ⟨i,j,?_⟩
  have eq := congrArg (ans f) (acts (fun _ => false))
  rw [switch_value _ _ _ _ _ bc rs,ans_xor,ans_xor] at eq
  have zero : ans f (fun _ => false)=false := by simp [ans]
  intro same
  rw [same,zero] at eq
  change colors M r s b≠colors M r s c at non
  change xor (colors M r s b) (colors M r s c)=_ at eq
  cases l : colors M r s b <;> cases k : colors M r s c <;> simp_all

#print axioms splits_private_variants
end PEqualNP.Outside.Astra178.LastPivot
namespace PEqualNP.Outside.Astra178.LastPivot
open PEqualNP.ProofComplexity MarkedCover PortalAffine MultiCutTree MultiCutTree.RowOwners
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def earlierEdges (h : Fin 4) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun j => ∃ s∈D.nodes,t[s.val]=.ax (edgeRaw (critEdge (h,j))) ∧ ¬ToCut D s D.root

theorem split_before_root (nd : (t.map Action.output).Nodup) (A B : LinClause Var)
    (f : Finset Var) (root : t[D.root.val]=.res A B f) (h : Fin 4) :
    splitEdges (fun v => decide (v∈f)) h ⊆ earlierEdges D h := by
  classical
  intro k m
  let w : Crit := (h,k)
  obtain ⟨i,j,ne⟩ := splits_private_variants f w m
  have two : ∃ u v : Fin 6,ans f (variant w u)=true ∧ ans f (variant w v)=false := by
    cases hi : ans f (variant w i) <;> cases hj : ans f (variant w j)
    · exact (ne (hi.trans hj.symm)).elim
    · exact ⟨j,i,hj,hi⟩
    · exact ⟨i,j,hi,hj⟩
    · exact (ne (hi.trans hj.symm)).elim
  obtain ⟨u,v,yes,no⟩ := two
  obtain ⟨s,live,ax⟩ := every_raw_axiom_active D essential _ (crit_edge_raw_mem w)
  have privateInput (i : Fin 6) : privateAt raw (edgeRaw (critEdge w)) (variant w i) := by
    intro C mem diff
    by_contra bad
    exact diff (variant_sole w i C mem bad)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,live,ax,terminal_parity_splits D nd A B f root _ s ax
    _ _ (privateInput u) (privateInput v) ((literal_iff _ _ _).mpr yes) ((literal_iff _ _ _).mpr no)⟩

theorem eighteen_earlier_edges (nd : (t.map Action.output).Nodup) (A B : LinClause Var)
    (f : Finset Var) (root : t[D.root.val]=.res A B f)
    (nonseparable : ¬∃ u : Fin 5→Bool,∃ v : Fin 4→Bool,∀ b h,decide ((b,h)∈f)=xor (u b) (v h)) :
    18≤∑ h,(earlierEdges D h).card := by
  have count := ((separable_or_split (fun v => decide (v∈f))).resolve_left nonseparable).2
  exact count.trans (Finset.sum_le_sum (fun h _ => Finset.card_le_card (split_before_root D nd A B f root h)))

#print axioms eighteen_earlier_edges
end PEqualNP.Outside.Astra178.LastPivot
namespace PEqualNP.Outside.Astra178.LastPivot
open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups PortalAffine MultiCutTree MultiCutTree.RowOwners

private def rowBoard (d : Fin 4→Fin 5) (v : Var) := decide (d v.2=v.1)

private theorem ordinary_sat {d : Var → Bool} {C : Clause Var} :
    ClauseSat d C → LinClauseSat d (linOfClause C) := by
  rintro ⟨⟨v,bit⟩,mem,hit⟩
  refine ⟨_,Finset.mem_image.mpr ⟨(v,bit),mem,rfl⟩,?_⟩
  change d v=bit at hit
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases val : d v <;> cases bit <;> simp_all

private def place (p b c : Fin 5) (r s h : Fin 4) : Fin 5 :=
  if h=r then b else if h=s then c else
    let restH := (List.finRange 4).filter fun j => decide (j≠r ∧ j≠s)
    let restB := (List.finRange 5).filter fun k => decide (k≠p ∧ k≠b ∧ k≠c)
    if h=restH.getD 0 0 then restB.getD 0 0 else restB.getD 1 0

private def covers (p : Fin 5) (d : Fin 4→Fin 5) := ∀ k,k≠p → ∃ j,d j=k
private instance (p : Fin 5) (d : Fin 4→Fin 5) : Decidable (covers p d) := by unfold covers; infer_instance
private def placeFact (p : Fin 5) := ∀ b c : Fin 5,b≠p → c≠p → b≠c →
  ∀ r s : Fin 4,r≠s → covers p (place p b c r s)
private instance (p : Fin 5) : Decidable (placeFact p) := by unfold placeFact; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
private theorem place_ok : ∀ p,placeFact p := by decide +kernel

private def exchange (r s h : Fin 4) := if h=r then s else if h=s then r else h
private theorem exchange_twice (r s h : Fin 4) : exchange r s (exchange r s h)=h := by
  by_cases hr : h=r <;> by_cases hs : h=s <;> simp_all [exchange]

private theorem row_private (p : Fin 5) (d : Fin 4→Fin 5) (covered : covers p d) :
    privateAt raw (linOfClause (pigeon p)) (rowBoard d) := by
  intro C mem ne
  rcases Finset.mem_union.mp mem with row|edge
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp row
    obtain ⟨h,on⟩ := covered k (by rintro rfl; exact ne rfl)
    exact ordinary_sat ⟨((k,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
      by simp [rowBoard,on]⟩
  · obtain ⟨⟨⟨b,c⟩,h⟩,ok,rfl⟩ := Finset.mem_image.mp edge
    have diff : b≠c := by
      have lt := (Finset.mem_filter.mp (Finset.mem_product.mp ok).1).2
      rintro rfl
      exact (Nat.lt_irrefl b.val) lt
    apply ordinary_sat
    by_cases atB : d h=b
    · exact ⟨((c,h),false),by simp [collision],by simp [rowBoard,atB,diff]⟩
    · exact ⟨((b,h),false),by simp [collision],by simp [rowBoard,atB]⟩

theorem split_row_inputs (f : Finset Var) (p : Fin 5) (split : p∈splitRows (fun v => decide (v∈f))) :
    ∃ a b,privateAt raw (linOfClause (pigeon p)) a ∧ privateAt raw (linOfClause (pigeon p)) b ∧
      ans f a≠ans f b := by
  classical
  obtain ⟨r,s,b,c,bp,cp,odd⟩ := (Finset.mem_filter.mp split).2
  have bc : b≠c := by rintro rfl; exact odd rfl
  have rs : r≠s := by rintro rfl; simp [colors] at odd
  let d := place p b c r s
  let e := fun j => d (exchange r s j)
  have cover : covers p d := place_ok p b c bp cp bc r s rs
  have cover' : covers p e := by
    intro k kp
    obtain ⟨j,atK⟩ := cover k kp
    exact ⟨exchange r s j,by simpa only [e,exchange_twice] using atK⟩
  refine ⟨rowBoard d,rowBoard e,row_private _ _ cover,row_private _ _ cover',?_⟩
  have dr : d r=b := by simp [d,place]
  have ds : d s=c := by simp [d,place,Ne.symm rs]
  have flip : (fun v => xor (rowBoard d v) (rowBoard e v))=
        switchCells b c r s (fun _ => false) := by
    have two : ∀ b c k : Fin 5, b ≠ c →
        xor (decide (b=k)) (decide (c=k)) = (if k=b ∨ k=c then !false else false) := by decide
    funext ⟨k,h⟩
    by_cases hr : h=r
    · subst h
      simpa [switchCells,rowBoard,e,exchange,dr,ds] using two b c k bc
    · by_cases hs : h=s
      · subst h
        simpa [switchCells,rowBoard,e,exchange,dr,ds,Ne.symm rs,or_comm] using two c b k (Ne.symm bc)
      · simp [switchCells,rowBoard,e,exchange,hr,hs]
  have parity := congrArg (ans f) flip
  rw [ans_xor,switch_value _ _ _ _ _ bc rs] at parity
  intro same
  rw [same] at parity
  cases l : colors (fun v => decide (v∈f)) r s b <;> cases k : colors (fun v => decide (v∈f)) r s c <;> simp_all

#print axioms split_row_inputs

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def earlierRows : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun p => ∃ s∈D.nodes,t[s.val]=.ax (linOfClause (pigeon p)) ∧ ¬ToCut D s D.root

theorem rows_before_root (nd : (t.map Action.output).Nodup) (A B : LinClause Var)
    (f : Finset Var) (root : t[D.root.val]=.res A B f) :
    splitRows (fun v => decide (v∈f)) ⊆ earlierRows D := by
  classical
  intro p m
  obtain ⟨a,b,pa,pb,diff⟩ := split_row_inputs f p m
  have mem : linOfClause (pigeon p)∈raw := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)
  obtain ⟨i,live,ax⟩ := every_raw_axiom_active D essential _ mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,live,ax,?_⟩
  cases va : ans f a <;> cases vb : ans f b
  · exact (diff (va.trans vb.symm)).elim
  · exact terminal_parity_splits D nd A B f root _ i ax b a pb pa ((literal_iff _ _ _).mpr vb) ((literal_iff _ _ _).mpr va)
  · exact terminal_parity_splits D nd A B f root _ i ax a b pa pb ((literal_iff _ _ _).mpr va) ((literal_iff _ _ _).mpr vb)
  · exact (diff (va.trans vb.symm)).elim

theorem root_split_inventory (nd : (t.map Action.output).Nodup) (A B : LinClause Var)
    (f : Finset Var) (root : t[D.root.val]=.res A B f) :
    (∃ u : Fin 5→Bool,∃ v : Fin 4→Bool,∀ b h,decide ((b,h)∈f)=xor (u b) (v h)) ∨
    (4≤(earlierRows D).card ∧ 18≤∑ h,(earlierEdges D h).card) := by
  rcases separable_or_split (fun v => decide (v∈f)) with sep|cost
  · exact Or.inl sep
  · exact Or.inr ⟨cost.1.trans (Finset.card_le_card (rows_before_root D nd A B f root)),
      cost.2.trans (Finset.sum_le_sum (fun h _ => Finset.card_le_card (split_before_root D nd A B f root h)))⟩

#print axioms root_split_inventory
end PEqualNP.Outside.Astra178.LastPivot
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem forced_append {a b c : Fin t.length} (p : FalsePath.Forced (validSlotUse D) a b)
    (q : FalsePath.Forced (validSlotUse D) b c) : FalsePath.Forced (validSlotUse D) a c := by
  induction p with
  | done => exact q
  | step e only _ ih => exact .step e only (ih q)

theorem prefix_unit_bird (nd : (t.map Action.output).Nodup) {s n : Fin t.length}
    (b : Fin 5) (a : t[s.val]=.ax (rowClause b)) (p : FalsePath.Forced (validSlotUse D) s n)
    (v : Var) (m : (({v} : Finset Var),true)∈line (t:=t) n) : v.1=b := by
  by_contra ne
  obtain ⟨u,priv,on⟩ := private_hits_cell b v ne
  have bad := actual_mark_false D s n (rowClause b) (fun j _ => unique_axiom_occurrence nd s _ a j)
    p u priv
  exact bad ⟨_,m,by simp [LinEqSat,Finset.filter_singleton,on]⟩

theorem first_positive_deletion {s c : Fin t.length} (owner : ToCut D s c) (v : Var)
    (start : (({v} : Finset Var),true)∈line (t:=t) s)
    (last : (({v} : Finset Var),true)∉line (t:=t) c) :
    ∃ j i : Fin t.length,FalsePath.Forced (validSlotUse D) s j ∧ D.outdegree j=1 ∧ validSlotUse D j i ∧
      (({v} : Finset Var),true)∈line (t:=t) j ∧ (({v} : Finset Var),true)∉line (t:=t) i ∧
      ToCut D i c := by
  induction owner with
  | stop => exact (last start).elim
  | @next j i c outside deg e tail ih =>
    by_cases remains : (({v} : Finset Var),true)∈line (t:=t) i
    · obtain ⟨u,k,forced,unit,used,was,drop,rest⟩ := ih remains last
      exact ⟨u,k,.step e (consumer_unique deg e) forced,unit,used,was,drop,rest⟩
    · exact ⟨j,i,.done _,deg,e,start,remains,tail⟩

theorem slot_input_eq {j i : Fin t.length} (use : validSlotUse D j i) :
    ∃ s,t[i.val].slotInput s=some (line (t:=t) j) := by
  classical
  obtain ⟨s,sm,eq⟩ := use
  have slots : i∈D.nodes ∧ s∈t[i.val].validSlots := by simpa [TraceDAG.slotSet] using sm
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ slots.2
  rw [trace_dag_slotTarget_eq_parent D i s hC] at eq
  have out := (chosenParent_later ht i s hC).2
  have e : line (t:=t) j=C := eq ▸ out
  exact ⟨s,e.symm ▸ hC⟩

theorem deletion_kind {j i : Fin t.length} (use : validSlotUse D j i) (v : Var)
    (was : (({v} : Finset Var),true)∈line (t:=t) j) (gone : (({v} : Finset Var),true)∉line (t:=t) i) :
    (∃ Q,t[i.val]=.weak (line (t:=t) j) Q) ∨
    (∃ A,t[i.val]=.res A (line (t:=t) j) {v}) := by
  obtain ⟨s,hs⟩ := slot_input_eq D use
  cases e : t[i.val] with
  | ax C =>
    cases s <;> simp [e,Action.slotInput] at hs
  | weak A Q =>
    cases s <;> simp [e,Action.slotInput] at hs
    exact Or.inl ⟨Q,by rw [←hs]⟩
  | res A B f =>
    have avoid : (({v} : Finset Var),true)∉A.erase (f,false)∪B.erase (f,true) := by
      simpa only [line,e,Action.output] using gone
    cases s with
    | weak => simp [e,Action.slotInput] at hs
    | left =>
      simp [e,Action.slotInput] at hs
      exact (avoid (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,by simpa only [hs] using was⟩))).elim
    | right =>
      simp [e,Action.slotInput] at hs
      have fEq : f={v} := by
        by_contra ne
        refine avoid (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,by simpa only [hs] using was⟩))
        exact fun p => ne (congrArg Prod.fst p).symm
      exact Or.inr ⟨A,by rw [hs,fEq]⟩

#print axioms first_positive_deletion
#print axioms deletion_kind

theorem weak_pays_one_bird (nd : (t.map Action.output).Nodup)
    {s z i : Fin t.length} {A Q : LinClause Var} (weak : t[i.val]=.weak A Q)
    (b : Fin 5) (atRow : t[s.val]=.ax (rowClause b))
    (route : FalsePath.Forced (validSlotUse D) s z) (enters : validSlotUse D z i)
    (x : Var) (pos : (({x} : Finset Var),true)∈A) : x.1=b := by
  obtain ⟨slot,hs⟩ := slot_input_eq D enters
  have input : A=line (t:=t) z := by
    cases slot <;> simp_all [Action.slotInput]
  exact prefix_unit_bird D nd b atRow route x (input ▸ pos)

#print axioms weak_pays_one_bird
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MarkedCover.RichInventory

def recipient (left : Finset (Fin 10)) (e : Fin 10) : Fin 5 :=
  if e∈left then (pairAt e).1 else (pairAt e).2

def listed (left : Finset (Fin 10)) : Finset (Fin 5) := Finset.univ.image (recipient left)
def multiple (left : Finset (Fin 10)) : Finset (Fin 5) := Finset.univ.filter fun b =>
  2≤(Finset.univ.filter fun e => recipient left e=b).card

private def edgePairs (R : Finset (Fin 5)) := Finset.univ.filter (fun e : Fin 10 =>
  (pairAt e).1∉R ∧ (pairAt e).2∉R)

private theorem numeric (R : Finset (Fin 5)) (u : Nat) (bound : u≤5)
    (few : R.card+(edgePairs R).card≤u) : 7≤R.card+u := by
  have table : ∀ S : Finset (Fin 5),∀ n : Fin 6,S.card+(edgePairs S).card≤n.val →
      7≤S.card+n.val := by decide
  exact table R ⟨u,by omega⟩ few

theorem seven_recipients (left : Finset (Fin 10)) :
    7≤(multiple left).card+(listed left).card := by
  classical
  let wide := multiple left
  let all := listed left
  let pairs := edgePairs wide
  have belongs (e : Fin 10) : recipient left e∈all := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  have narrow (e : Fin 10) (m : e∈pairs) : recipient left e∉wide := by
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp m).2
    by_cases side : e∈left
    · simpa [recipient,side] using a
    · simpa [recipient,side] using b
  have inject : Set.InjOn (recipient left) (pairs : Set (Fin 10)) := by
    intro i im j jm eq
    by_contra ne
    have both : ({i,j} : Finset (Fin 10))⊆Finset.univ.filter (fun e => recipient left e=recipient left i) := by
      intro e m
      rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · obtain rfl := Finset.mem_singleton.mp m
        simp [eq]
    have n := Finset.card_le_card both
    apply narrow i im (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    simpa [ne] using n
  have gap : pairs.image (recipient left)⊆all\wide := by
    rintro x m
    obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_sdiff.mpr ⟨belongs _,narrow _ em⟩
  have fit := Finset.card_le_card gap
  rw [Finset.card_image_of_injOn inject] at fit
  have sub : wide⊆all := by
    intro k km
    have n := (Finset.mem_filter.mp km).2
    obtain ⟨e,m⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter (fun e => recipient left e=k)).card by omega)
    exact (Finset.mem_filter.mp m).2 ▸ belongs e
  rw [Finset.card_sdiff_of_subset sub] at fit
  have card := Finset.card_le_card sub
  exact numeric wide all.card (Finset.card_le_univ _) (by change wide.card+pairs.card≤all.card; omega)

#print axioms seven_recipients
end PEqualNP.Outside.Astra178.MarkedCover.RichInventory
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit MarkedCover.UniversalGroups MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem prefix_no_negative (nd : (t.map Action.output).Nodup) {s n : Fin t.length}
    (b : Fin 5) (ax : t[s.val]=.ax (rowClause b)) (p : FalsePath.Forced (validSlotUse D) s n)
    (v : Var) : (({v} : Finset Var),false)∉line (t:=t) n := by
  intro m
  obtain ⟨a,priv,off⟩ := row_avoids_set b {v} (by simp)
  have bad := actual_mark_false D s n (rowClause b) (fun j _ => unique_axiom_occurrence nd s _ ax j)
    p a priv
  have z := off v (by simp)
  exact bad ⟨_,m,by simp [LinEqSat,Finset.filter_singleton,z]⟩

theorem fresh_simple_deletion_live (nd : (t.map Action.output).Nodup) {s j i : Fin t.length}
    (b : Fin 5) (h : Fin 4) (ax : t[s.val]=.ax (rowClause b))
    (p : FalsePath.Forced (validSlotUse D) s j) (degree : D.outdegree j=1) (e : validSlotUse D j i)
    (A : LinClause Var) (rule : t[i.val]=.res A (line (t:=t) j) {(b,h)})
    (drop : (({(b,h)} : Finset Var),true)∉line (t:=t) i)
    (simpleA : ∀ lit∈A,∃ x : Var,lit.1={x}) (simpleJ : ∀ lit∈line (t:=t) j,∃ x : Var,lit.1={x}) :
    ¬boardZ A ∧ ¬boardZ (line (t:=t) j) := by
  have tail : FalsePath.Forced (validSlotUse D) j i := .step e (consumer_unique degree e) (.done _)
  have pi := forced_append D p tail
  have keep (q : Finset Var×Bool) (m : q∈A) (ne : q≠(({(b,h)} : Finset Var),false)) :
      q∈line (t:=t) i := by
    change q∈(t[i.val]).output
    rw [rule]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩)
  obtain ⟨c,notB⟩ := (show ∀ b : Fin 5,∃ c : Fin 5,c≠b by decide) b
  constructor
  · intro always
    let d (k : Fin 4) := if k=h then b else c
    obtain ⟨⟨f,bit⟩,mem,sat⟩ := always d
    obtain ⟨v,form⟩ := simpleA _ mem
    change f={v} at form
    subst f
    cases bit with
    | false =>
      by_cases eq : v=(b,h)
      · subst v
        simpa [LinEqSat,Finset.filter_singleton,domainAt,d] using sat
      · exact prefix_no_negative D nd b ax pi v (keep _ mem (fun x => eq (Finset.singleton_inj.mp (congrArg Prod.fst x))))
    | true =>
      have yes := keep _ mem (by simp)
      have bird := prefix_unit_bird D nd b ax pi v yes
      have other : v.2≠h := by
        intro eq
        have same : v=(b,h) := Prod.ext bird eq
        exact drop (same ▸ yes)
      simpa [LinEqSat,Finset.filter_singleton,domainAt,d,other,bird,notB] using sat
  · intro always
    obtain ⟨⟨f,bit⟩,mem,sat⟩ := always (fun _ => c)
    obtain ⟨v,form⟩ := simpleJ _ mem
    change f={v} at form
    subst f
    cases bit with
    | false => exact prefix_no_negative D nd b ax p v mem
    | true =>
      have bird := prefix_unit_bird D nd b ax p v mem
      simpa [LinEqSat,Finset.filter_singleton,domainAt,bird,notB] using sat

#print axioms fresh_simple_deletion_live
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem ordinary_outputs (h : Traced raw t) (none : total t Action.weakCost=0) :
    ∀ C∈t.map Action.output,∀ q∈C,∃ x : Var,q.1={x} := by
  induction h with
  | nil => simp
  | @cons e s tr rule inputs ih =>
    have step : e.weakCost+total s Action.weakCost=0 := none
    have rest := ih (by omega)
    intro C cm
    rcases List.mem_cons.mp cm with first|old
    · subst C
      cases e with
      | ax A => exact fun q m => Finset.card_eq_one.mp (raw_no_nonsingleton A rule q m)
      | weak A B => simp [Action.weakCost] at step
      | res A B f =>
        intro q m
        rcases Finset.mem_union.mp m with left|right
        · exact rest A (inputs A (by simp [Action.inputs])) q (Finset.mem_erase.mp left).2
        · exact rest B (inputs B (by simp [Action.inputs])) q (Finset.mem_erase.mp right).2
    · exact rest C old

theorem four_raw_rows_W0 (nd : (t.map Action.output).Nodup) (none : total t Action.weakCost=0) :
    ∃ src : Fin 5→Fin t.length,(∀ b,t[(src b).val]=.ax (rowClause b)) ∧
      4≤(Finset.univ.filter (fun b => src b∈sharedNodes D)).card := by
  classical
  have occ := every_raw_axiom_active D essential
  have sources (k : Fin 5) : ∃ j∈D.nodes,t[j.val]=.ax (rowClause k) :=
    occ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  choose src act ax using sources
  refine ⟨src,ax,?_⟩
  have old (i : Fin t.length) : line (t:=t) i∈t.map Action.output :=
    List.mem_map.mpr ⟨t[i.val],List.getElem_mem _,rfl⟩
  have simple := ordinary_outputs ht none
  have mem : t[D.root.val]∈t := List.getElem_mem _
  have ok := rawRule ht t[D.root.val] mem
  cases e : t[D.root.val] with
  | ax C =>
    rw [e] at ok
    have empty := D.rootEmpty
    rw [e] at empty
    change C=∅ at empty
    exact False.elim ((show (∅ : LinClause Var)∉raw by decide) (empty ▸ ok))
  | weak A B =>
    have seen : 1∈t.map Action.weakCost := List.mem_map.mpr ⟨_,mem,by rw [e]; rfl⟩
    have bound := List.le_sum_of_mem seen
    change _≤total t Action.weakCost at bound
    omega
  | res A B f =>
    rw [e] at ok
    obtain ⟨l,r,al,ar,el,er,ol,or',ne⟩ := terminal_res_parents D A B f e
    have m : (f,true)∈line (t:=t) r := or'.symm ▸ Finset.mem_singleton_self _
    obtain ⟨x,fx⟩ := simple _ (old r) _ m
    change f={x} at fx
    subst f
    exact ordinary_four_shared_rows D nd src act ax (fun i _ => simple _ (old i)) A B x e

#print axioms four_raw_rows_W0
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MarkedCover.RichInventory
open PEqualNP.ProofComplexity Grants UniversalGroups

def blocks : T Var→List (T Var)
  | .edge true e => [.edge true e]
  | .edge false _ | .other _ _ => []
  | .weak _ u => blocks u
  | .res f l r => if (pending l).isSome then [.res f l r] else blocks l++blocks r

def localTokens (t : T Var) := cost isCollision t+bare t

def outerWeak : T Var→Nat
  | .edge _ _ | .other _ _ => 0
  | .weak _ u => outerWeak u+if isCollision (output u) then 0 else 1
  | .res _ l r => outerWeak l+outerWeak r

theorem blocks_weak (t : T Var) : ((blocks t).map outerWeak).sum≤outerWeak t := by
  induction t with
  | edge b E => cases b <;> simp [outerWeak,blocks]
  | other b C => simp [outerWeak,blocks]
  | weak C u ih => calc
      _≤outerWeak u := ih
      _≤outerWeak (.weak C u) := Nat.le_add_right _ _
  | res f l r il ir =>
    cases hp : pending l <;> simp [blocks,hp,outerWeak]
    omega

theorem blocks_cover (t : T Var) (E : Finset Var) (m : E∈edges t) :
    ∃ B∈blocks t,E∈edges B := by
  induction t with
  | edge b e => cases b <;> simp_all [blocks,edges]
  | other b C => simp [edges] at m
  | weak C u ih => exact ih m
  | res f l r il ir =>
    cases hp : pending l with
    | some _ => exact ⟨_,by simp [blocks,hp],m⟩
    | none =>
      simp only [blocks,hp,Option.isSome_none,Bool.false_eq_true,if_false]
      rcases Finset.mem_union.mp m with a|a
      · obtain ⟨B,bm,be⟩ := il a
        exact ⟨B,List.mem_append_left _ bm,be⟩
      · obtain ⟨B,bm,be⟩ := ir a
        exact ⟨B,List.mem_append_right _ bm,be⟩

theorem blocks_tokens (t : T Var) (ok : legal raw Astra178.edges t) :
    ((blocks t).map localTokens).sum+unmarkedPortals t≤localTokens t := by
  induction t with
  | edge b E => cases b <;> simp [blocks,localTokens,bare,pending,cost,unmarkedPortals]
  | other b C => cases b <;> simp [blocks,localTokens,bare,pending,cost,unmarkedPortals]
  | weak C u ih =>
    have c := ih ok
    have bridge : bare u ≤ (if isCollision (output u) then 1 else 0) := by
      cases hp : pending u with
      | none => simp [bare,hp]
      | some E =>
        have e : u=.edge true E := by
          cases u with
          | edge b B => cases b <;> simp_all [pending]
          | other _ _ => simp [pending] at hp
          | weak _ _ => simp [pending] at hp
          | res _ _ _ => simp [pending] at hp
        subst u
        have yes : isCollision (edgeClause E)=true := by
          change decide (edgeClause E∈Astra178.edges.image edgeClause)=true
          exact decide_eq_true (Finset.mem_image.mpr ⟨E,ok,rfl⟩)
        simp [bare,pending,output,yes]
    change ((blocks u).map localTokens).sum+unmarkedPortals u≤
      (cost isCollision u+(if isCollision (output u) then 1 else 0))+0
    change ((blocks u).map localTokens).sum+unmarkedPortals u≤cost isCollision u+bare u at c
    omega
  | res f l r il ir =>
    cases hp : pending l with
    | some E => simp [blocks,hp,unmarkedPortals]
    | none =>
      have right : pending r=none := by
        cases r with
        | edge b E =>
          cases b <;> try rfl
          obtain ⟨_,_,eq⟩ := Finset.mem_image.mp ok.2.2
          exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
        | other _ _ => rfl
        | weak _ _ => rfl
        | res _ _ _ => rfl
      have a := il ok.1
      have b := ir ok.2.1
      change ((blocks l).map localTokens).sum+unmarkedPortals l≤cost isCollision l+bare l at a
      change ((blocks r).map localTokens).sum+unmarkedPortals r≤cost isCollision r+bare r at b
      have n1 : bare l=0 := by simp [bare,hp]
      have n2 : bare r=0 := by simp [bare,right]
      have n3 : localTokens (.res f l r)=cost isCollision l+cost isCollision r := rfl
      simp only [blocks,hp,Option.isSome_none,Bool.false_eq_true,if_false,List.map_append,
        List.sum_append,unmarkedPortals,n3]
      omega

#print axioms blocks_tokens

theorem blocks_inherit (P : T Var → Prop)
    (weak : ∀ C u,P (.weak C u) → P u)
    (res : ∀ f l r,P (.res f l r) → P l ∧ P r) (t : T Var) (pt : P t) :
    ∀ B∈blocks t,P B := by
  induction t with
  | edge b E => cases b <;> simp_all [blocks]
  | other b C => simp [blocks]
  | weak C u ih => exact ih (weak C u pt)
  | res f l r il ir =>
    cases hp : pending l with
    | some E => simpa [blocks,hp] using pt
    | none =>
      intro B bm
      have m : B∈blocks l++blocks r := by simpa [blocks,hp] using bm
      rcases List.mem_append.mp m with a|a
      · exact il (res f l r pt).1 B a
      · exact ir (res f l r pt).2 B a

theorem block_sound (t : T Var) (ok : legal raw Astra178.edges t) (force : forced raw t)
    (sem : weakValid t) (B : T Var) (m : B∈blocks t) :
    legal raw Astra178.edges B ∧ forced raw B ∧ weakValid B := by
  apply blocks_inherit (fun x => legal raw Astra178.edges x ∧ forced raw x ∧ weakValid x)
    _ _ t ⟨ok,force,sem⟩ B m
  · intro C u h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro f l r h
    exact ⟨⟨h.1.1,h.2.1.1,h.2.2.1⟩,⟨h.1.2.1,h.2.1.2.1,h.2.2.2⟩⟩

theorem block_kind (t : T Var) (B : T Var) (m : B∈blocks t) :
    (∃ E,B=.edge true E) ∨ ∃ f l r E,B=.res f l r ∧ pending l=some E := by
  induction t with
  | edge b E => cases b <;> simp_all [blocks]
  | other b C => simp [blocks] at m
  | weak C u ih => exact ih m
  | res f l r il ir =>
    cases hp : pending l with
    | some E =>
      have e : B=.res f l r := by simpa [blocks,hp] using m
      exact Or.inr ⟨f,l,r,E,e,hp⟩
    | none =>
      have u : B∈blocks l++blocks r := by simpa [blocks,hp] using m
      exact (List.mem_append.mp u).elim il ir

#print axioms block_sound
end PEqualNP.Outside.Astra178.MarkedCover.RichInventory
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit GadgetTree PortalAffine
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def muteCell (v : Var) (a : Var→Bool) (x : Var) : Bool := if x=v then false else a x

private theorem keep_row (w : Crit) (i : Fin 6) (v : Var) (b : Fin 5) (ne : b≠v.1) :
    LinClauseSat (muteCell v (variant w i)) (rowClause b) := by
  have rm : rowClause b∈raw := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  have diff : rowClause b≠edgeRaw (critEdge w) := by
    intro eq
    have p : (({(b,0)} : Finset Var),true)∈rowClause b :=
      Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,rfl⟩
    rw [eq] at p
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp p
    exact Bool.false_ne_true (congrArg Prod.snd e)
  have sat : LinClauseSat (variant w i) (rowClause b) := not_not.mp
    (fun fail => diff (variant_sole w i _ rm fail))
  obtain ⟨q,m,on⟩ := sat
  obtain ⟨lit,lm,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp lm
  have other : (b,h)≠v := fun ex => ne (congrArg Prod.fst ex)
  refine ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,rfl⟩,?_⟩
  simpa [LinEqSat,Finset.filter_singleton,muteCell,other] using on

theorem muted_private (w : Crit) (i : Fin 6) (v : Var) (vm : v∈critEdge w) :
    privateAt raw (rowClause v.1) (muteCell v (variant w i)) := by
  intro C cm ne
  rcases Finset.mem_union.mp cm with rm|em
  · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp rm
    exact keep_row w i v b (fun ex => ne (congrArg rowClause ex))
  · by_cases eq : C=edgeRaw (critEdge w)
    · rw [eq]
      exact ⟨_,Finset.mem_image.mpr ⟨v,vm,rfl⟩,by simp [LinEqSat,Finset.filter_singleton,muteCell]⟩
    · have sat : LinClauseSat (variant w i) C := not_not.mp (fun fail => eq (variant_sole w i _ cm fail))
      obtain ⟨⟨⟨p,q⟩,h⟩,_,rfl⟩ := Finset.mem_image.mp em
      obtain ⟨lit,lm,on⟩ := sat
      obtain ⟨l,m,rfl⟩ := Finset.mem_image.mp lm
      have sign : l.2=false := by
        rcases Finset.mem_insert.mp m with e|e
        · exact congrArg Prod.snd e
        · exact congrArg Prod.snd (Finset.mem_singleton.mp e)
      refine ⟨_,Finset.mem_image.mpr ⟨l,m,rfl⟩,?_⟩
      by_cases lv : l.1=v
      · simp [LinEqSat,sign,Finset.filter_singleton,muteCell,lv]
      · simpa [LinEqSat,sign,Finset.filter_singleton,muteCell,lv] using on

theorem bypass_all_variants (A : LinClause Var) (v : Var) (w : Crit) (vm : v∈critEdge w)
    (one : ¬LinClauseSat (variant w 0) A)
    (keep : ∀ a,privateAt raw (rowClause v.1) a →
      ¬LinClauseSat a (A.erase (({v} : Finset Var),false))) :
    ∀ w' : Crit,v∈critEdge w' → ∀ j,¬LinClauseSat (variant w' j) A := by
  intro w' mem j
  let base := variant w 0
  let dest := variant w' j
  let R := A.erase (({v} : Finset Var),false)
  have f0 : ¬LinClauseSat base R := by
    rintro ⟨l,m,on⟩
    exact one ⟨l,Finset.mem_of_mem_erase m,on⟩
  have f1 := keep _ (muted_private w 0 v vm)
  have f2 := keep _ (muted_private w' j v mem)
  have flip := false_ternary R base (muteCell v base) (muteCell v dest) f0 f1 f2
  have same : (fun x => xor (xor (base x) (muteCell v base x)) (muteCell v dest x))=dest := by
    funext x
    by_cases eq : x=v
    · subst x
      simp [base,dest,muteCell,variant_on w 0 v vm,variant_on w' j v mem]
    · simp [muteCell,eq]
  rw [same] at flip
  rintro ⟨l,m,sat⟩
  by_cases eq : l=(({v} : Finset Var),false)
  · subst l
    simpa [LinEqSat,Finset.filter_singleton,variant_on w' j v mem] using sat
  · exact flip ⟨_,Finset.mem_erase.mpr ⟨eq,m⟩,sat⟩

theorem bypass_all_paths (nd : (t.map Action.output).Nodup) {s j i left : Fin t.length}
    (v : Var) (row : t[s.val]=.ax (rowClause v.1))
    (route : FalsePath.Forced (validSlotUse D) s i) (live : D.active left)
    (rule : t[i.val]=.res (line (t:=t) left) (line (t:=t) j) {v})
    (w : Crit) (vm : v∈critEdge w) (one : ¬LinClauseSat (variant w 0) (line (t:=t) left))
    (w' : Crit) (mem : v∈critEdge w') (source : Fin t.length)
    (axiom_ : t[source.val]=.ax (edgeRaw (critEdge w'))) (k : Fin 6) :
    FalsePath.Walk (validSlotUse D) (fun z => D.active z ∧ ¬LinClauseSat (variant w' k) (line (t:=t) z)) source left := by
  have keep (a) (priv : privateAt raw (rowClause v.1) a) :
      ¬LinClauseSat a ((line (t:=t) left).erase (({v} : Finset Var),false)) := by
    have bad := actual_mark_false D s i _ (fun z _ => unique_axiom_occurrence nd s _ row z) route a priv
    rintro ⟨lit,m,on⟩
    apply bad
    refine ⟨lit,?_,on⟩
    change lit∈t[i.val].output
    rw [rule]
    exact Finset.mem_union_left _ m
  have atLeft := bypass_all_variants _ v w vm one keep w' mem k
  have priv : privateAt raw (edgeRaw (critEdge w')) (variant w' k) :=
    fun C cm diff => not_not.mp (fun bad => diff (variant_sole w' k C cm bad))
  exact actual_private_walk_to D source _ (fun z _ => unique_axiom_occurrence nd source _ axiom_ z)
    _ priv left ⟨live,atLeft⟩

#print axioms bypass_all_paths
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.HolePivots
open MarkedCover.UniversalGroups MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem z_tree_source_of (P : LinClause Var→Prop)
    (step : ∀ i : Fin t.length,P (line (t:=t) i) → (¬∃ C,t[i.val]=.ax C) →
      ∃ s C,t[i.val].slotInput s=some C ∧ C∈t[i.val].inputs ∧ P C)
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    (i : Fin t.length) (act : D.active i) (zi : boardZ (line (t:=t) i)) (pi : P (line (t:=t) i)) :
    ∃ s : Fin t.length,∃ w : Crit,t[s.val]=.ax (edgeRaw (critEdge w)) ∧ P (edgeRaw (critEdge w)) ∧
      FalsePath.Forced (validSlotUse D) s i := by
  classical
  have mem : i∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,act⟩
  by_cases ax : ∃ C,t[i.val]=.ax C
  · obtain ⟨C,e⟩ := ax
    have sound := rawRule ht t[i.val] (List.getElem_mem _)
    rw [e] at sound
    rcases source_kind C sound with ⟨b,eq⟩|⟨w,eq⟩
    · exact (raw_row_not_Z b (by simpa [line,e,Action.output,eq] using zi)).elim
    · exact ⟨i,w,eq ▸ e,by simpa [line,e,eq,Action.output] using pi,.done _⟩
  · obtain ⟨s,C,p,cin,pc⟩ := step i pi ax
    let j := chosenParent ht i s
    have later := chosenParent_later ht i s p
    have ja : D.active j := D.parentActive i act s C p
    have jn : j∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ja⟩
    have zj : boardZ (line (t:=t) j) := by
      have eq : line (t:=t) j=C := later.2
      rw [eq]
      exact (sat i mem zi).2 C cin
    have use : validSlotUse D j i := slot_used_of_input D i act s C p
    have deg : D.outdegree j=1 := by
      have lo := trace_dag_nonroot_outdegree_pos D jn (fun ex => root_sink D i (ex ▸ use))
      have hi := (sat j jn zj).1
      omega
    have lt : i.val<j.val := later.1
    have bj := j.isLt
    have eq : line (t:=t) j=C := later.2
    obtain ⟨src,w,raw,passed,path⟩ := z_tree_source_of P step sat j ja zj (eq.symm ▸ pc)
    exact ⟨src,w,raw,passed,forced_append D path (.step use (consumer_unique deg use) (.done _))⟩
termination_by t.length-i.val
decreasing_by omega

theorem z_parent_seed (nd : (t.map Action.output).Nodup)
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    {left : Fin t.length} (active : D.active left) (z : boardZ (line (t:=t) left))
    (v : Var) (pivot : (({v} : Finset Var),false)∈line (t:=t) left) :
    ∃ w : Crit,v∈critEdge w ∧ ¬LinClauseSat (variant w 0) (line (t:=t) left) := by
  have step (i : Fin t.length) (_ : True) (ax : ¬∃ C,t[i.val]=.ax C) :
      ∃ s C,t[i.val].slotInput s=some C ∧ C∈t[i.val].inputs ∧ True := by
    cases e : t[i.val] with
    | ax C => exact (ax ⟨C,e⟩).elim
    | weak A B => exact ⟨.weak,A,rfl,by simp [Action.inputs],trivial⟩
    | res A B f => exact ⟨.left,A,rfl,by simp [Action.inputs],trivial⟩
  obtain ⟨s,w,e,_,path⟩ := z_tree_source_of D (fun _ => True) step sat left active z trivial
  have own : edgeOwner (line (t:=t) left) w := fun a priv =>
    actual_mark_false D s left _ (fun j _ => unique_axiom_occurrence nd s _ e j) path a priv
  exact ⟨w,owned_edge_negative _ own _ pivot,own _ (fun C cm ne =>
    not_not.mp (fun fail => ne (variant_sole w 0 C cm fail)))⟩

#print axioms z_parent_seed

theorem z_parent_star_sound (nd : (t.map Action.output).Nodup)
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    {left : Fin t.length} (active : D.active left) (z : boardZ (line (t:=t) left))
    (v : Var) (pivot : (({v} : Finset Var),false)∈line (t:=t) left)
    (a : Var→Bool) (all : ∀ w : Crit,v∈critEdge w → LinClauseSat a (edgeRaw (critEdge w))) :
    LinClauseSat a (line (t:=t) left) := by
  by_contra bad
  have step (i : Fin t.length) (off : ¬LinClauseSat a (line (t:=t) i)) (ax : ¬∃ C,t[i.val]=.ax C) :
      ∃ s C,t[i.val].slotInput s=some C ∧ C∈t[i.val].inputs ∧ ¬LinClauseSat a C := by
    have ok := rawRule ht t[i.val] (List.getElem_mem _)
    change ¬LinClauseSat a t[i.val].output at off
    cases e : t[i.val] with
    | ax C => exact (ax ⟨C,e⟩).elim
    | weak A B =>
      rw [e] at ok off
      exact ⟨.weak,A,rfl,by simp [Action.inputs],fun yes => off (ok a yes)⟩
    | res A B f =>
      rw [e] at ok off
      by_cases yes : LinClauseSat a A
      · exact ⟨.right,B,rfl,by simp [Action.inputs],
          fun also => off (TwoExit.res_sound a ⟨f,ok.1,ok.2,rfl⟩ yes also)⟩
      · exact ⟨.left,A,rfl,by simp [Action.inputs],yes⟩
  obtain ⟨s,w,e,no,path⟩ := z_tree_source_of D (fun C => ¬LinClauseSat a C) step sat left active z bad
  have own : edgeOwner (line (t:=t) left) w := fun u priv =>
    actual_mark_false D s left _ (fun j _ => unique_axiom_occurrence nd s _ e j) path u priv
  exact no (all w (owned_edge_negative _ own _ pivot))

#print axioms z_parent_star_sound
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups GadgetTree PortalAffine

private def litBirds (v : Var) (a : Var→Bool) := (Finset.univ.erase v.1).filter fun b => a (b,v.2)=true

theorem named_pair (v : Var) (b : Fin 5) (ne : b≠v.1) :
    ∃ w : Crit,critEdge w={v,(b,v.2)} :=
  (show ∀ v : Var,∀ b : Fin 5,b≠v.1 → ∃ w : Crit,critEdge w={v,(b,v.2)} by decide) v b ne

theorem private_column_units (v : Var) (b : Fin 5) (ne : b≠v.1) :
    ∃ a : Var→Bool,privateAt raw (rowClause v.1) a ∧ a v=false ∧
      ∀ p : Fin 5,p≠v.1 → a (p,v.2)=decide (p=b) := by
  obtain ⟨w,E⟩ := named_pair v b ne
  have vm : v∈critEdge w := E ▸ Finset.mem_insert_self _ _
  have bm : (b,v.2)∈critEdge w := by simp [E]
  refine ⟨_,muted_private w 0 v vm,by simp [muteCell],?_⟩
  intro p other
  have pv : (p,v.2)≠v := fun eq => other (congrArg Prod.fst eq)
  by_cases eq : p=b
  · subst p; simp [muteCell,pv,variant_on w 0 _ bm]
  · have off : variant w 0 (p,v.2)≠true := by
      intro on
      obtain ⟨u,U⟩ := named_pair (b,v.2) p eq
      have uw := variant_only_full_edge w 0 u (by
        intro x xm
        rw [U] at xm
        rcases Finset.mem_insert.mp xm with ex|ex
        · exact ex ▸ variant_on w 0 _ bm
        · exact (Finset.mem_singleton.mp ex) ▸ on)
      have pm : (p,v.2)∈critEdge w := uw ▸ (show (p,v.2)∈critEdge u by simp [U])
      rw [E] at pm
      rcases Finset.mem_insert.mp pm with ex|ex
      · exact pv ex
      · exact eq (congrArg Prod.fst (Finset.mem_singleton.mp ex))
    cases val : variant w 0 (p,v.2) <;> simp_all [muteCell]

set_option maxHeartbeats 2400000 in
private theorem four_toggles : ∀ b : Fin 5,∀ S : Finset (Fin 5),b∉S → ¬Odd S.card →
    ∃ p q r s : Fin 5,p≠b ∧ q≠b ∧ r≠b ∧ s≠b ∧ ∀ x : Fin 5,
      xor (xor (xor (xor (decide (x∈S)) (decide (x=p))) (decide (x=q))) (decide (x=r))) (decide (x=s))=false := by
  decide +kernel

/-- An affine failure set containing all four single-bird projections and excluding
the zero projection inside the slice where the center is true projects to odd parity. -/
theorem parity_of_four_star (R : LinClause Var) (v : Var)
    (units : ∀ b : Fin 5,b≠v.1 → ∃ a : Var→Bool,¬LinClauseSat a R ∧ a v=false ∧
      ∀ p : Fin 5,p≠v.1 → a (p,v.2)=decide (p=b))
    (turnOn : ∀ a : Var→Bool,¬LinClauseSat a R →
      ¬LinClauseSat (fun x => if x=v then true else a x) R)
    (hasSome : ∀ a : Var→Bool,¬LinClauseSat a R → a v=true → ∃ b : Fin 5,b≠v.1 ∧ a (b,v.2)=true)
    (a : Var→Bool) (bad : ¬LinClauseSat a R) : Odd ((Finset.univ.erase v.1).filter fun b => a (b,v.2)=true).card := by
  classical
  by_contra even
  let S := litBirds v a
  have bm : v.1∉S := by simp [S,litBirds]
  obtain ⟨p,q,r,s,dp,dq,dr,ds,finish⟩ := four_toggles v.1 S bm even
  obtain ⟨ap,bp,op,up⟩ := units p dp
  obtain ⟨aq,bq,oq,uq⟩ := units q dq
  obtain ⟨ar,br,orr,ur⟩ := units r dr
  obtain ⟨as',bs,os,us⟩ := units s ds
  let start (x : Var) : Bool := if x=v then true else a x
  let mid (x : Var) := xor (xor (start x) (ap x)) (aq x)
  let stop (x : Var) := xor (xor (mid x) (ar x)) (as' x)
  have bs0 : ¬LinClauseSat start R := turnOn a bad
  have bs1 : ¬LinClauseSat mid R := false_ternary R start ap aq bs0 bp bq
  have bs2 : ¬LinClauseSat stop R := false_ternary R mid ar as' bs1 br bs
  obtain ⟨x,ne,on⟩ := hasSome stop bs2 (by simp [stop,mid,start,op,oq,orr,os])
  have nc : (x,v.2)≠v := fun eq => ne (congrArg Prod.fst eq)
  have bit : decide (x∈S)=a (x,v.2) := by
    cases e : a (x,v.2) <;> simp [S,litBirds,e,ne]
  have contradiction := finish x
  rw [bit] at contradiction
  change xor (xor (xor (xor (start (x,v.2)) (ap (x,v.2))) (aq (x,v.2))) (ar (x,v.2))) (as' (x,v.2))=true at on
  simp only [start,if_neg nc,up x ne,uq x ne,ur x ne,us x ne,contradiction] at on
  exact Bool.false_ne_true on

private theorem keep_center_on (A : LinClause Var) (v : Var) (w : Crit) (mem : v∈critEdge w)
    (seed : ¬LinClauseSat (variant w 0) A)
    (rows : ∀ a,privateAt raw (rowClause v.1) a → ¬LinClauseSat a (A.erase (({v} : Finset Var),false)))
    (a : Var→Bool) (bad : ¬LinClauseSat a (A.erase (({v} : Finset Var),false))) :
    ¬LinClauseSat (fun x => if x=v then true else a x) (A.erase (({v} : Finset Var),false)) := by
  by_cases init : a v=true
  · have eq : (fun x => if x=v then true else a x)=a := by funext x; by_cases m : x=v <;> simp_all
    rwa [eq]
  · have base : ¬LinClauseSat (variant w 0) (A.erase (({v} : Finset Var),false)) := by
      rintro ⟨f,m,on⟩
      exact seed ⟨_,Finset.mem_of_mem_erase m,on⟩
    have flip := false_ternary _ a (variant w 0) (muteCell v (variant w 0)) bad base
      (rows _ (muted_private w 0 v mem))
    have eq : (fun x => xor (xor (a x) (variant w 0 x)) (muteCell v (variant w 0) x))=
        (fun x => if x=v then true else a x) := by
      funext x
      by_cases m : x=v
      · subst x
        cases e : a v <;> simp_all [muteCell,variant_on w 0 v mem]
      · simp [muteCell,m]
    rwa [eq] at flip

theorem star_parity (A : LinClause Var) (v : Var) (w : Crit) (mem : v∈critEdge w)
    (seed : ¬LinClauseSat (variant w 0) A)
    (rows : ∀ a,privateAt raw (rowClause v.1) a → ¬LinClauseSat a (A.erase (({v} : Finset Var),false)))
    (fromStar : ∀ a : Var→Bool,(∀ w : Crit,v∈critEdge w → LinClauseSat a (edgeRaw (critEdge w))) → LinClauseSat a A)
    (a : Var→Bool) (bad : ¬LinClauseSat a (A.erase (({v} : Finset Var),false))) :
    Odd ((Finset.univ.erase v.1).filter fun b => a (b,v.2)=true).card := by
  classical
  apply parity_of_four_star _ v _ (keep_center_on A v w mem seed rows) _ a bad
  · intro b ne
    obtain ⟨u,priv,off,m⟩ := private_column_units v b ne
    exact ⟨u,rows _ priv,off,m⟩
  · intro u badR center
    by_contra! none
    have yes := fromStar u (by
      intro e has
      have pos : 0<((critEdge e).erase v).card := by
        rw [Finset.card_erase_of_mem has,crit_edge_card]; decide
      obtain ⟨x,xm⟩ := Finset.card_pos.mp pos
      obtain ⟨diff,hx⟩ := Finset.mem_erase.mp xm
      have home {y : Var} (m : y∈critEdge e) : y.2=e.1 := by
        change y∈{((pairAt e.2).1,e.1),((pairAt e.2).2,e.1)} at m
        rcases Finset.mem_insert.mp m with eq|eq
        · exact congrArg Prod.snd eq
        · exact congrArg Prod.snd (Finset.mem_singleton.mp eq)
      have h := (home hx).trans (home has).symm
      have d : x.1≠v.1 := fun bird => diff (Prod.ext bird h)
      have no : u x=false := by
        have n := none x.1 d
        have xx : (x.1,v.2)=x := Prod.ext rfl h.symm
        rw [xx] at n
        cases hu : u x <;> simp_all
      exact ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,by simp [LinEqSat,Finset.filter_singleton,no]⟩)
    obtain ⟨f,fm,on⟩ := yes
    by_cases eq : f=(({v} : Finset Var),false)
    · subst f; simpa [LinEqSat,Finset.filter_singleton,center] using on
    · exact badR ⟨_,Finset.mem_erase.mpr ⟨eq,fm⟩,on⟩

#print axioms star_parity

theorem deletion_enforces_odd {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (nd : (t.map Action.output).Nodup)
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    {s j i left : Fin t.length} (v : Var) (row : t[s.val]=.ax (rowClause v.1))
    (route : FalsePath.Forced (validSlotUse D) s i) (active : D.active left) (z : boardZ (line (t:=t) left))
    (rule : t[i.val]=.res (line (t:=t) left) (line (t:=t) j) {v})
    (a : Var→Bool) (fail : ¬LinClauseSat a (line (t:=t) i)) :
    Odd ((Finset.univ.erase v.1).filter fun b => a (b,v.2)=true).card := by
  have ok := TwoExit.rawRule ht t[i.val] (List.getElem_mem _)
  rw [rule] at ok
  have inherit (u : Var→Bool) (h : ¬LinClauseSat u (line (t:=t) i)) :
      ¬LinClauseSat u ((line (t:=t) left).erase (({v} : Finset Var),false)) := by
    rintro ⟨q,m,on⟩
    apply h
    refine ⟨q,?_,on⟩
    change q∈t[i.val].output
    rw [rule]
    exact Finset.mem_union_left _ m
  obtain ⟨w,mem,seed⟩ := z_parent_seed D nd sat active z v ok.1
  apply star_parity _ v w mem seed _ (z_parent_star_sound D nd sat active z v ok.1) a (inherit _ fail)
  intro u priv
  exact inherit u (actual_mark_false D s i _ (fun k _ => unique_axiom_occurrence nd s _ row k) route u priv)

#print axioms deletion_enforces_odd
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut GadgetTree PortalAffine
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def sensitive (delta : Var→Bool) (C : LinClause Var) := ∃ q∈C,ans q.1 delta=true

theorem sensitive_of_constant (C : LinClause Var) (f : Finset Var) (delta : Var→Bool)
    (nonempty : ∃ a : Var→Bool,¬LinClauseSat a C) (fixed : ∀ a,¬LinClauseSat a C → ans f a=true)
    (changes : ans f delta=true) : sensitive delta C := by
  by_contra no
  obtain ⟨a,bad⟩ := nonempty
  let shifted (v : Var) := xor (a v) (delta v)
  have bad' : ¬LinClauseSat shifted C := by
    rintro ⟨⟨g,bit⟩,m,sat⟩
    have z : ans g delta=false := by
      cases h : ans g delta with
      | false => rfl
      | true => exact (no ⟨_,m,h⟩).elim
    have eq := (literal_iff _ _ _).mp sat
    change ans g (fun v => xor (a v) (delta v))=bit at eq
    rw [ans_xor,z] at eq
    exact bad ⟨_,m,(literal_iff _ _ _).mpr (by simpa using eq)⟩
  have orig := fixed a bad
  have after := fixed shifted bad'
  change ans f (fun v => xor (a v) (delta v))=true at after
  simp [ans_xor,orig,changes] at after

def rivalMask (v : Var) : Finset Var := (Finset.univ.erase v.1).image (fun b => (b,v.2))

theorem rival_answer (v : Var) (a : Var→Bool) :
    ans (rivalMask v) a=decide (Odd ((Finset.univ.erase v.1).filter fun b => a (b,v.2)=true).card) := by
  classical
  have eq : (rivalMask v).filter (fun x => a x=true)=
      ((Finset.univ.erase v.1).filter (fun b => a (b,v.2)=true)).image (fun b => (b,v.2)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,yes⟩ := Finset.mem_filter.mp hx
      obtain ⟨b,mem,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨mem,yes⟩,rfl⟩
    · intro hx
      obtain ⟨b,m,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨mem,yes⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b,mem,rfl⟩,yes⟩
  unfold ans
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

def rowDelta (c : Fin 5) (T : Finset (Fin 4)) (x : Var) := decide (x.1=c ∧ x.2∈T)

theorem rival_changes (v : Var) (c : Fin 5) (ne : c≠v.1) (T : Finset (Fin 4)) (hm : v.2∈T) :
    ans (rivalMask v) (rowDelta c T)=true := by
  rw [rival_answer]
  have eq : (Finset.univ.erase v.1).filter (fun b => rowDelta c T (b,v.2)=true)={c} := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true,rowDelta,
      decide_eq_true_eq,Finset.mem_singleton]
    exact ⟨fun m => m.2.1,by rintro rfl; exact ⟨ne,rfl,hm⟩⟩
  simp [eq]

theorem first_sensitivity_loss {i c : Fin t.length} (path : ToCut D i c) (delta : Var→Bool)
    (start : sensitive delta (line (t:=t) i)) (stop : ¬sensitive delta (line (t:=t) c)) :
    ∃ k l : Fin t.length,FalsePath.Forced (validSlotUse D) i k ∧ D.outdegree k=1 ∧ validSlotUse D k l ∧
      sensitive delta (line (t:=t) k) ∧ ¬sensitive delta (line (t:=t) l) := by
  induction path with
  | stop _ => exact (stop start).elim
  | @next i j c outside deg e tail ih =>
    by_cases holds : sensitive delta (line (t:=t) j)
    · obtain ⟨k,l,up,one,exit,live,dead⟩ := ih holds stop
      exact ⟨k,l,.step e (consumer_unique deg e) up,one,exit,live,dead⟩
    · exact ⟨i,j,.done _,deg,e,start,holds⟩

theorem sensitivity_lost_on_pivot {k l : Fin t.length} (use : validSlotUse D k l) (delta : Var→Bool)
    (was : sensitive delta (line (t:=t) k)) (gone : ¬sensitive delta (line (t:=t) l)) :
    (∃ B,t[l.val]=.weak (line (t:=t) k) B) ∨
      ∃ A B f,t[l.val]=.res A B f ∧ ans f delta=true ∧
        ∃ bit, (f,bit)∈line (t:=t) k := by
  obtain ⟨s,inC⟩ := slot_input_eq D use
  obtain ⟨q,m,on⟩ := was
  cases e : t[l.val] with
  | ax C => cases s <;> simp [e,Action.slotInput] at inC
  | weak C Q =>
    cases s <;> simp [e,Action.slotInput] at inC
    exact Or.inl ⟨Q,by rw [inC]⟩
  | res A B f =>
    have no : q∉A.erase (f,false)∪B.erase (f,true) := by
      intro qm
      apply gone ⟨q,?_,on⟩
      change q∈t[l.val].output
      rw [e]; exact qm
    cases s with
    | weak => simp [e,Action.slotInput] at inC
    | left =>
      simp [e,Action.slotInput] at inC
      have eq : q=(f,false) := by
        by_contra ne
        exact no (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,by simpa only [inC] using m⟩))
      subst q
      exact Or.inr ⟨A,B,f,rfl,on,false,m⟩
    | right =>
      simp [e,Action.slotInput] at inC
      have eq : q=(f,true) := by
        by_contra ne
        exact no (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,by simpa only [inC] using m⟩))
      subst q
      exact Or.inr ⟨A,B,f,rfl,on,true,m⟩

theorem fresh_sensitive_pivot (nd : (t.map Action.output).Nodup) {s i c : Fin t.length}
    (b : Fin 5) (row : t[s.val]=.ax (rowClause b)) (before : FalsePath.Forced (validSlotUse D) s i)
    (path : ToCut D i c) (delta : Var→Bool) (off : ∀ x : Var,x.1=b → delta x=false)
    (start : sensitive delta (line (t:=t) i)) (stop : ¬sensitive delta (line (t:=t) c)) :
    ∃ k l : Fin t.length,FalsePath.Forced (validSlotUse D) s k ∧ D.outdegree k=1 ∧ validSlotUse D k l ∧
      ((∃ B,t[l.val]=.weak (line (t:=t) k) B) ∨
        ∃ A B f,t[l.val]=.res A B f ∧ ans f delta=true ∧ ∀ x : Var,f≠{x}) := by
  obtain ⟨k,l,p,one,e,was,gone⟩ := first_sensitivity_loss D path delta start stop
  have reach := forced_append D before p
  refine ⟨k,l,reach,one,e,?_⟩
  rcases sensitivity_lost_on_pivot D e delta was gone with weak|⟨A,B,f,act,test,bit,m⟩
  · exact Or.inl weak
  · refine Or.inr ⟨A,B,f,act,test,?_⟩
    rintro x rfl
    cases bit with
    | false => exact prefix_no_negative D nd b row reach x m
    | true =>
      have same := prefix_unit_bird D nd b row reach x m
      simp [ans,Finset.filter_singleton,off x same] at test

theorem deletion_transfers_test (nd : (t.map Action.output).Nodup)
    (sat : ∀ i∈D.nodes,MarkedCover.UniversalGroups.boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,MarkedCover.UniversalGroups.boardZ C)
    {s j i left o : Fin t.length} (v : Var) (row : t[s.val]=.ax (rowClause v.1))
    (route : FalsePath.Forced (validSlotUse D) s i) (active : D.active left)
    (z : MarkedCover.UniversalGroups.boardZ (line (t:=t) left))
    (rule : t[i.val]=.res (line (t:=t) left) (line (t:=t) j) {v})
    (path : ToCut D i o) (c : Fin 5) (ne : c≠v.1) (S : Finset (Fin 4)) (mem : v.2∈S)
    (stop : ¬sensitive (rowDelta c S) (line (t:=t) o)) :
    ∃ k l : Fin t.length,FalsePath.Forced (validSlotUse D) s k ∧ D.outdegree k=1 ∧ validSlotUse D k l ∧
      ((∃ B,t[l.val]=.weak (line (t:=t) k) B) ∨
        ∃ A B f,t[l.val]=.res A B f ∧ ans f (rowDelta c S)=true ∧ ∀ x : Var,f≠{x}) := by
  have live (a : Var→Bool) (pr : privateAt raw (rowClause v.1) a) :=
    actual_mark_false D s i _ (fun k _ => unique_axiom_occurrence nd s _ row k) route a pr
  obtain ⟨a,pr,_,_⟩ := private_column_units v c ne
  apply fresh_sensitive_pivot D nd v.1 row route path _ _ _ stop
  · intro x bx
    simp [rowDelta,bx,Ne.symm ne]
  · apply sensitive_of_constant _ (rivalMask v) _ ⟨a,live a pr⟩ _ (rival_changes v c ne S mem)
    intro u bad
    rw [rival_answer]
    exact decide_eq_true (deletion_enforces_odd D nd sat v row route active z rule u bad)

#print axioms fresh_sensitive_pivot
#print axioms deletion_transfers_test

theorem separating_test_count {ι : Type} [DecidableEq ι] (H : Finset (Fin 4)) (K : Finset ι)
    (forms : ι→Finset Var) (c : Fin 5)
    (detect : ∀ S⊆H,S.Nonempty → ∃ i∈K,ans (forms i) (rowDelta c S)=true) :
    H.card≤K.card := by
  classical
  let board (p : H→Bool) (x : Var) := if x.1=c then if h : x.2∈H then p ⟨x.2,h⟩ else false else false
  let sig (p : H→Bool) (i : K) := ans (forms i.val) (board p)
  have inj : Function.Injective sig := by
    intro p q eq
    by_contra differ
    obtain ⟨h,atH⟩ : ∃ h : H,p h≠q h := by
      by_contra! none
      exact differ (funext none)
    let S := H.filter (fun z => ∃ hz : z∈H,p ⟨z,hz⟩≠q ⟨z,hz⟩)
    have sub : S⊆H := Finset.filter_subset _ _
    have hit : S.Nonempty := ⟨h.val,Finset.mem_filter.mpr ⟨h.property,h.property,atH⟩⟩
    obtain ⟨i,im,on⟩ := detect S sub hit
    have xorBoard : rowDelta c S=(fun x => xor (board p x) (board q x)) := by
      funext x
      by_cases xc : x.1=c
      · by_cases hm : x.2∈H
        · cases hp : p ⟨x.2,hm⟩ <;> cases hq : q ⟨x.2,hm⟩ <;> simp [rowDelta,board,S,xc,hm,hp,hq]
        · simp [rowDelta,board,S,xc,hm]
      · simp [rowDelta,board,xc]
    rw [xorBoard,ans_xor] at on
    have same : ans (forms i) (board p)=ans (forms i) (board q) := congrFun eq ⟨i,im⟩
    simp [same] at on
  have fit := Fintype.card_le_of_injective sig inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at fit
  have small : H.card≤4 := Finset.card_le_univ _
  by_cases large : 4≤K.card
  · omega
  · exact (show ∀ a b : Fin 5,2^a.val≤2^b.val → a.val≤b.val by decide)
      ⟨H.card,by omega⟩ ⟨K.card,by omega⟩ fit

#print axioms separating_test_count
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups MarkedCover.TwoExit MultiCut GadgetTree PortalAffine
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem z_walk_forced
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    {P : Fin t.length→Prop} {s i : Fin t.length}
    (path : FalsePath.Walk (validSlotUse D) (fun k => D.active k ∧ P k) s i)
    (endZ : boardZ (line (t:=t) i)) : boardZ (line (t:=t) s) ∧ FalsePath.Forced (validSlotUse D) s i := by
  classical
  induction path with
  | nil => exact ⟨endZ,.done _⟩
  | @cons src mid dest live e tail ih =>
    obtain ⟨zm,p⟩ := ih endZ
    have mn : mid∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,tail.first.1⟩
    have sn : src∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,live.1⟩
    obtain ⟨slot,on⟩ := slot_input_eq D e
    have used : line (t:=t) src∈t[mid.val].inputs := by
      cases act : t[mid.val] <;> cases slot <;> simp_all [Action.slotInput,Action.inputs]
    have z := (sat mid mn zm).2 _ used
    have lo := trace_dag_nonroot_outdegree_pos D sn (fun eq => root_sink D mid (eq ▸ e))
    have hi := (sat src sn z).1
    exact ⟨z,.step e (consumer_unique (by omega) e) p⟩

private def cellBit (x : Var) (v : Var) := decide (v=x)

private theorem cell_sensitive (f : Finset Var) (x : Var) (m : x∈f) : ans f (cellBit x)=true := by
  have one : (f.filter fun z => cellBit x z=true)={x} := by
    ext z
    simp only [Finset.mem_filter,cellBit,decide_eq_true_eq,Finset.mem_singleton]
    exact ⟨And.right,fun eq => ⟨eq ▸ m,eq⟩⟩
  simp [ans,one]

theorem form_omits_muted (C : LinClause Var) (a : Var→Bool) (x : Var) (on : a x=true)
    (bad : ¬LinClauseSat a C) (off : ¬LinClauseSat (muteCell x a) C) :
    ∀ q∈C,x∉q.1 := by
  rintro ⟨f,bit⟩ fm xm
  have first : ans f a≠bit := fun h => bad ⟨_,fm,(literal_iff _ _ _).mpr h⟩
  have second : ans f (muteCell x a)≠bit := fun h => off ⟨_,fm,(literal_iff _ _ _).mpr h⟩
  have same : (fun k => xor (a k) (muteCell x a k))=cellBit x := by
    funext k
    by_cases kx : k=x
    · subst k; simp [muteCell,cellBit,on]
    · simp [muteCell,cellBit,kx]
  have parity := congrArg (ans f) same
  rw [ans_xor,cell_sensitive f x xm] at parity
  cases bit <;> cases p : ans f a <;> cases q : ans f (muteCell x a) <;> simp_all

theorem second_row_omits (nd : (t.map Action.output).Nodup)
    {o rawEd rawRow : Fin t.length} (w : Crit) (x : Var) (xm : x∈critEdge w)
    (e : t[rawEd.val]=.ax (edgeRaw (critEdge w))) (r : t[rawRow.val]=.ax (rowClause x.1))
    (edPath : FalsePath.Forced (validSlotUse D) rawEd o)
    (rowPath : FalsePath.Forced (validSlotUse D) rawRow o) :
    ∀ q∈line (t:=t) o,x∉q.1 := by
  let a := variant w 0
  have pr : privateAt raw (edgeRaw (critEdge w)) a := fun C m ne =>
    not_not.mp (fun fail => ne (variant_sole w 0 C m fail))
  apply form_omits_muted _ a x (variant_on w 0 x xm)
  · exact actual_mark_false D rawEd o _ (fun k _ => unique_axiom_occurrence nd rawEd _ e k) edPath a pr
  · exact actual_mark_false D rawRow o _ (fun k _ => unique_axiom_occurrence nd rawRow _ r k)
      rowPath _ (muted_private w 0 x xm)

theorem omitted_insensitive (C : LinClause Var) (c : Fin 5) (S : Finset (Fin 4))
    (absent : ∀ h∈S,∀ q∈C,(c,h)∉q.1) : ¬sensitive (rowDelta c S) C := by
  rintro ⟨q,qm,on⟩
  have empty : (q.1.filter (fun x => rowDelta c S x=true))=∅ := by
    ext x
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨m,hit⟩
    obtain ⟨bc,hm⟩ : x.1=c ∧ x.2∈S := decide_eq_true_eq.mp hit
    have eq : (c,x.2)=x := Prod.ext bc.symm rfl
    exact absent _ hm q qm (eq.symm ▸ m)
  simp [ans,empty] at on

theorem bypass_receiver_omits (nd : (t.map Action.output).Nodup)
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    {s j i left o rowC : Fin t.length} (v : Var) (row : t[s.val]=.ax (rowClause v.1))
    (route : FalsePath.Forced (validSlotUse D) s i) (al : D.active left) (z : boardZ (line (t:=t) left))
    (rule : t[i.val]=.res (line (t:=t) left) (line (t:=t) j) {v})
    (exit : validSlotUse D left i) (up : FalsePath.Forced (validSlotUse D) i o)
    (c : Fin 5) (ne : c≠v.1) (fresh : t[rowC.val]=.ax (rowClause c))
    (cOwn : FalsePath.Forced (validSlotUse D) rowC o) : ∀ q∈line (t:=t) o,(c,v.2)∉q.1 := by
  classical
  obtain ⟨w',eq⟩ := named_pair v c ne
  have vm : v∈critEdge w' := by simp [eq]
  have cm : (c,v.2)∈critEdge w' := by simp [eq]
  obtain ⟨rawEd,_,aEd⟩ := every_raw_axiom_active D essential _ (crit_edge_raw_mem w')
  have ok := rawRule ht t[i.val] (List.getElem_mem _)
  rw [rule] at ok
  obtain ⟨w,inc,seed⟩ := z_parent_seed D nd sat al z v ok.1
  have walk := bypass_all_paths D nd v row route al rule w inc seed w' vm rawEd aEd 0
  have p := (z_walk_forced D sat walk z).2
  have leftMem : left∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,al⟩
  have lo := trace_dag_nonroot_outdegree_pos D leftMem (fun e => root_sink D i (e ▸ exit))
  have hi := (sat left leftMem z).1
  have edgePath : FalsePath.Forced (validSlotUse D) rawEd o :=
    forced_append D p (.step exit (consumer_unique (by omega) exit) up)
  exact second_row_omits D nd w' (c,v.2) cm aEd fresh edgePath cOwn

#print axioms second_row_omits
#print axioms bypass_receiver_omits
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

/-- Edges before the destination have universal producers with one outgoing use. -/
inductive ZPath (D : TraceDAG ht) : Fin t.length → Fin t.length → Prop where
  | stop (i) : ZPath D i i
  | next {i j k} (z : boardZ (line (t:=t) i)) (d : D.outdegree i=1)
      (use : validSlotUse D i j) (tail : ZPath D j k) : ZPath D i k

theorem ZPath.join {s i k : Fin t.length} (a : ZPath D s i) (b : ZPath D i k) : ZPath D s k := by
  induction a with
  | stop => exact b
  | next z d e _ ih => exact .next z d e (ih b)

theorem ZPath.same_exit {s i k : Fin t.length} (a : ZPath D s i) (b : ZPath D s k)
    (outI : ¬boardZ (line (t:=t) i)) (outK : ¬boardZ (line (t:=t) k)) : i=k := by
  induction a with
  | stop =>
    cases b with
    | stop => rfl
    | next z _ _ _ => exact (outI z).elim
  | next z d use tail ih =>
    cases b with
    | stop => exact (outK z).elim
    | next _ _ e next =>
      obtain rfl := consumer_unique d use _ e
      first | exact ih next outI | exact ih next | exact ih next outI outK

def collisionWeakAt (i : Fin t.length) : Prop :=
  ∃ (w : Crit) (B : LinClause Var),t[i.val]=.weak (edgeRaw (critEdge w)) B

noncomputable def collisionWeakNodes (t : List (Action Var)) : Finset (Fin t.length) := by
  classical
  exact Finset.univ.filter (collisionWeakAt (t:=t))

theorem universal_donor
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    (i : Fin t.length) (active : D.active i) (z : boardZ (line (t:=t) i))
    (derived : ∀ w : Crit,line (t:=t) i≠edgeRaw (critEdge w)) :
    ∃ k : Fin t.length,collisionWeakAt (t:=t) k ∧ ZPath D k i := by
  classical
  have iMem : i∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
  have ok := rawRule ht t[i.val] (List.getElem_mem _)
  by_cases done : collisionWeakAt (t:=t) i
  · exact ⟨i,done,.stop _⟩
  · have choose : ∃ s C,t[i.val].slotInput s=some C ∧ C∈t[i.val].inputs ∧ ∀ w,C≠edgeRaw (critEdge w) := by
      cases e : t[i.val] with
      | ax C =>
        rw [e] at ok
        rcases source_kind C ok with ⟨b,bird⟩|⟨w,coll⟩
        · exact (raw_row_not_Z b (by simpa [line,e,Action.output,bird] using z)).elim
        · exact (derived w (by simpa [line,e,Action.output] using coll)).elim
      | weak A B =>
        refine ⟨.weak,A,rfl,by simp [Action.inputs],?_⟩
        intro w eq
        exact done ⟨w,B,eq ▸ e⟩
      | res A B f =>
        rw [e] at ok
        refine ⟨.right,B,rfl,by simp [Action.inputs],?_⟩
        intro w eq
        have m := ok.2
        rw [eq] at m
        obtain ⟨x,_,same⟩ := Finset.mem_image.mp m
        exact Bool.false_ne_true (congrArg Prod.snd same)
    obtain ⟨s,C,p,cin,no⟩ := choose
    let j := chosenParent ht i s
    have later := chosenParent_later ht i s p
    have eq : line (t:=t) j=C := later.2
    have ja : D.active j := D.parentActive i active s C p
    have jm : j∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ja⟩
    have zj : boardZ (line (t:=t) j) := eq.symm ▸ (sat i iMem z).2 C cin
    have edge : validSlotUse D j i := slot_used_of_input D i active s C p
    have lo := trace_dag_nonroot_outdegree_pos D jm (fun ex => root_sink D i (ex ▸ edge))
    have hi := (sat j jm zj).1
    have gt : i.val<j.val := later.1
    have bound := j.isLt
    obtain ⟨k,kw,path⟩ := universal_donor sat j ja zj (eq.symm ▸ no)
    exact ⟨k,kw,ZPath.join D path (.next zj (by omega) edge (.stop _))⟩
termination_by t.length-i.val
decreasing_by omega

theorem count_boundary_gates
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    (G : Finset (Fin t.length)) (exits : ∀ i∈G,¬boardZ (line (t:=t) i) ∧
      ∃ j : Fin t.length,D.active j ∧ boardZ (line (t:=t) j) ∧
        (∀ w : Crit,line (t:=t) j≠edgeRaw (critEdge w)) ∧ validSlotUse D j i) :
    G.card≤(collisionWeakNodes t).card := by
  classical
  let W := collisionWeakNodes t
  have payment (i : G) : ∃ k∈W,ZPath D k i.val := by
    obtain ⟨_,j,ja,z,no,use⟩ := exits i.val i.property
    obtain ⟨k,event,path⟩ := universal_donor D sat j ja z no
    have jm : j∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ja⟩
    have lo := trace_dag_nonroot_outdegree_pos D jm (fun eq => root_sink D i.val (eq ▸ use))
    have hi := (sat j jm z).1
    exact ⟨k,by simp [W,collisionWeakNodes,event],ZPath.join D path (.next z (by omega) use (.stop _))⟩
  choose pay good path using payment
  have inject : Function.Injective (fun i : G => (⟨pay i,good i⟩ : W)) := by
    intro i j eq
    have same := congrArg Subtype.val eq
    change pay i=pay j at same
    exact Subtype.ext (ZPath.same_exit D (path i) (same.symm ▸ path j)
      (exits i.val i.property).1 (exits j.val j.property).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inject

#print axioms count_boundary_gates
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.SemanticNormal
open PEqualNP.ProofComplexity MarkedCover
variable {V : Type} [DecidableEq V]

private def stepClause (C : LinClause V) (p y : V) : LinClause V :=
  (Action.res (edgeClause {p,y}) C {p}).output

inductive Spine (H : LinClause V) : List (V×V) → LinClause V → Prop where
  | nil : Spine H [] H
  | cons {ls C} (tail : Spine H ls C) (p y : V) (ne : p≠y)
      (positive : (({p} : Finset V),true)∈C) : Spine H ((p,y)::ls) (stepClause C p y)

private theorem step_positive (C : LinClause V) (p y v : V)
    (m : (({v} : Finset V),true)∈stepClause C p y) : (({v} : Finset V),true)∈C := by
  rcases Finset.mem_union.mp m with raw|old
  · obtain ⟨a,_,e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp raw).2
    exact (Bool.false_ne_true (congrArg Prod.snd e)).elim
  · exact (Finset.mem_erase.mp old).2

theorem Spine.reads_input {H C : LinClause V} {ls : List (V×V)} (tr : Spine H ls C) :
    (∀ p,(({p} : Finset V),true)∈C → (({p} : Finset V),true)∈H) ∧
    ∀ e∈ls,(({e.1} : Finset V),true)∈H := by
  induction tr with
  | nil => exact ⟨fun _ m => m,by simp⟩
  | @cons ls C tail p y ne used ih =>
    refine ⟨fun v m => ih.1 v (step_positive C p y v m),?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|old
    · exact ih.1 _ used
    · exact ih.2 e old

theorem Spine.negatives_remain {H C : LinClause V} {ls : List (V×V)} (tr : Spine H ls C) :
    ∀ e∈ls,(({e.2} : Finset V),false)∈C := by
  induction tr with
  | nil => simp
  | @cons ls C tail p y ne used ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|old
    · apply Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨y,by simp,rfl⟩⟩)
      exact fun eq => ne (Finset.singleton_inj.mp (congrArg Prod.fst eq)).symm
    · apply Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,ih e old⟩)
      intro eq
      exact Bool.false_ne_true (congrArg Prod.snd eq)

theorem spine_orientation {H C : LinClause V} {ls : List (V×V)} (tr : Spine H ls C)
    (x : V) (neg : (({x} : Finset V),false)∈C)
    (incident : ∀ e∈ls,e.1=x ∨ e.2=x)
    (irredundant : ∀ e∈ls,¬(∀ a : V→Bool,LinClauseSat a (edgeClause {e.1,e.2}) → LinClauseSat a C)) :
    ∀ e∈ls,e.2=x ∧ e.1≠x ∧ (({e.1} : Finset V),true)∈H := by
  intro e m
  have np : e.1≠x := by
    intro eqx
    apply irredundant e m
    rintro a ⟨l,mem,good⟩
    obtain ⟨b,bm,rfl⟩ := Finset.mem_image.mp mem
    rcases Finset.mem_insert.mp bm with eq|one
    · exact ⟨_,(eq.trans eqx).symm ▸ neg,good⟩
    · exact ⟨_,(Finset.mem_singleton.mp one).symm ▸ tr.negatives_remain e m,good⟩
  exact ⟨(incident e m).resolve_left np,np,tr.reads_input.2 e m⟩

#print axioms spine_orientation

theorem Spine.fresh_satellite {H C : LinClause V} {ls : List (V×V)}
    (path : Spine H ls C) (x y : V) (diff : x≠y)
    (absent : (({x} : Finset V),true)∉H) (owned : ∃ e∈ls,({e.1,e.2} : Finset V)={x,y}) :
    (({y} : Finset V),true)∈H := by
  obtain ⟨e,mem,eq⟩ := owned
  have paid := path.reads_input.2 e mem
  have included : e.1∈({x,y} : Finset V) := eq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp included with pos|pos
  · exact (absent (pos ▸ paid)).elim
  · exact (Finset.mem_singleton.mp pos) ▸ paid

#print axioms Spine.fresh_satellite
end PEqualNP.Outside.Astra178.SemanticNormal


namespace PEqualNP.Outside.Astra178.MarkedCover.HolePivots
open PEqualNP.ProofComplexity SemanticNormal Grants

def allEdgeLeaves : T Var → Finset (Finset Var)
  | .edge _ E => {E}
  | .other _ _ => ∅
  | .weak _ t => allEdgeLeaves t
  | .res _ l r => allEdgeLeaves l∪allEdgeLeaves r

private theorem no_portal_leaf {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (t : T Var) (ok : legal F K t) (free : weakFree t) (noRows : rows t=0)
    (none : users t=[]) : ∃ b E,t=.edge b E := by
  induction t with
  | edge b E => exact ⟨b,E,rfl⟩
  | other b C => cases b <;> simp [users,rows] at none noRows
  | weak C t ih => exact free.elim
  | res f l r il ir =>
    have rr : rows r=0 := by change rows l+rows r=0 at noRows; omega
    have noR : users r=[] := (List.append_eq_nil_iff.mp none).2
    obtain ⟨b,E,eq⟩ := ir ok.2.1 free.2 rr noR
    have pos := ok.2.2
    rw [eq] at pos
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp pos
    exact (Bool.false_ne_true (congrArg Prod.snd e)).elim

theorem tree_spine {F : Finset (LinClause Var)} {K : Finset (Finset Var)}
    (two : ∀ E∈K,E.card=2) (H : LinClause Var) (t : T Var) (ok : legal F K t)
    (negative : negLegal t) (free : weakFree t) (noRows : rows t=0) (one : users t=[H]) :
    ∃ ls : List (Var×Var),Spine H ls (output t) ∧
      (∀ E,E∈allEdgeLeaves t ↔ ∃ e∈ls,E={e.1,e.2}) := by
  classical
  induction t with
  | edge b E => simp [users] at one
  | other b C =>
    cases b with
    | true => simp [rows] at noRows
    | false =>
      have e : C=H := List.singleton_inj.mp one
      subst C
      exact ⟨[],.nil,by simp [allEdgeLeaves]⟩
  | weak C t ih => exact free.elim
  | res f l r il ir =>
    have lr : rows l=0 ∧ rows r=0 := by change rows l+rows r=0 at noRows; omega
    have positive := ok.2.2
    have nonempty : users r≠[] := by
      intro none
      obtain ⟨b,E,eq⟩ := no_portal_leaf r ok.2.1 free.2 lr.2 none
      rw [eq] at positive
      obtain ⟨x,_,e⟩ := Finset.mem_image.mp positive
      exact Bool.false_ne_true (congrArg Prod.snd e)
    have lenn : (users l).length+(users r).length=1 := by
      simpa [users] using congrArg List.length one
    have emptyL : users l=[] := List.length_eq_zero_iff.mp (by
      have nonzero : (users r).length≠0 := fun e => nonempty (List.length_eq_zero_iff.mp e)
      omega)
    have right : users r=[H] := by simpa [users,emptyL] using one
    obtain ⟨b,E,le⟩ := no_portal_leaf l ok.1 free.1 lr.1 emptyL
    subst l
    obtain ⟨ls,sp,orig⟩ := ir ok.2.1 negative.2.1 free.2 lr.2 right
    obtain ⟨p,pm,form⟩ := Finset.mem_image.mp negative.2.2
    have eqf : ({p} : Finset Var)=f := congrArg Prod.fst form
    subst f
    obtain ⟨u,v,uv,ev⟩ := Finset.card_eq_two.mp (two E ok.1)
    have second : ∃ y : Var,p≠y ∧ E={p,y} := by
      rw [ev] at pm
      rcases Finset.mem_insert.mp pm with rfl|k
      · exact ⟨v,uv,ev⟩
      · obtain rfl := Finset.mem_singleton.mp k
        exact ⟨u,uv.symm,ev.trans (Finset.pair_comm ..)⟩
    obtain ⟨y,ne,es⟩ := second
    rw [es]
    refine ⟨(p,y)::ls,Spine.cons sp p y ne positive,?_⟩
    intro E
    simp [allEdgeLeaves,orig E]

#print axioms tree_spine
end PEqualNP.Outside.Astra178.MarkedCover.HolePivots


namespace PEqualNP.Outside.Astra178.SemanticNormal
open PEqualNP.ProofComplexity MarkedCover MarkedCover.HolePivots

theorem Spine.untouched_positive {V : Type} [DecidableEq V] {H C : LinClause V} {ls : List (V×V)}
    (path : Spine H ls C) (v : V) (pos : (({v} : Finset V),true)∈H)
    (other : ∀ e∈ls,e.1≠v) : (({v} : Finset V),true)∈C := by
  induction path with
  | nil => exact pos
  | @cons ls C tail p y ne use ih =>
    apply Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,ih (fun e m => other e (List.mem_cons_of_mem _ m))⟩)
    intro eq
    exact other (p,y) (by simp) (Finset.singleton_inj.mp (congrArg Prod.fst eq)).symm

theorem two_edges_dedicate_hole {H C : LinClause Var} {ls : List (Var×Var)}
    (path : Spine H ls C) (h : Fin 4) (w z : Crit) (same : z.1=w.1)
    (different : critEdge z≠critEdge w)
    (query : ∀ e∈ls,e.1.2=w.1) (aw : edgeOwner C w) (az : edgeOwner C z)
    (b c : Fin 5) (ne : b≠c)
    (pb : (({(b,h)} : Finset Var),true)∈H)
    (pc : (({(c,h)} : Finset Var),true)∈H) : h=w.1 := by
  classical
  by_contra diff
  have kept (i : Fin 5) (entry : (({(i,h)} : Finset Var),true)∈H) := path.untouched_positive (i,h) entry
    (fun e m eq => diff ((congrArg Prod.snd eq).symm.trans (query e m)))
  have a := kept b pb
  have d := kept c pc
  let P : Finset Var := {(b,w.1),(c,w.1)}
  have cap : P.card=2 := by simp [P,Prod.mk.injEq,ne]
  have sub (E : Finset Var) (first : (b,w.1)∈E) (second : (c,w.1)∈E) : P⊆E := by
    intro x m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact first
    · obtain rfl := Finset.mem_singleton.mp m
      exact second
  have left : P⊆critEdge w := sub _ ((owned_edge_positive w aw b h a).2 diff)
    ((owned_edge_positive w aw c h d).2 diff)
  have off : h≠z.1 := fun e => diff (e.trans same)
  have right : P⊆critEdge z := sub _ (by simpa only [same] using (owned_edge_positive z az b h a).2 off)
    (by simpa only [same] using (owned_edge_positive z az c h d).2 off)
  have eqW := Finset.eq_of_subset_of_card_le left (show (critEdge w).card≤P.card by rw [crit_edge_card,cap])
  have eqZ := Finset.eq_of_subset_of_card_le right (show (critEdge z).card≤P.card by rw [crit_edge_card,cap])
  exact different (eqZ.symm.trans eqW)

#print axioms two_edges_dedicate_hole
end PEqualNP.Outside.Astra178.SemanticNormal

namespace PEqualNP.Outside.Astra178.MarkedCover.RichInventory
open PEqualNP.ProofComplexity Grants

theorem block_occurrences (u : T Var) (C : LinClause Var) :
    targetWaste C u+((blocks u).map (fun B => (users B).count C)).sum=(users u).count C := by
  induction u with
  | edge b E => cases b <;> simp [blocks,targetWaste,users]
  | other b H => cases b <;> by_cases e : H=C <;> simp [blocks,targetWaste,users,e,eq_comm]
  | weak B u ih => exact ih
  | res f l r il ir =>
    cases hp : pending l with
    | none =>
      simp only [blocks,targetWaste,hp,Option.isSome_none,Bool.false_eq_true,if_false,users,
        List.map_append,List.sum_append,List.count_append]
      omega
    | some E => simp [blocks,targetWaste,hp]

end PEqualNP.Outside.Astra178.MarkedCover.RichInventory

namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def realBlocks : List (T Var) :=
  (cuts D).toList.flatMap fun i => blocks (markedAt D Astra178.edges i)

theorem real_cover (nd : (t.map Action.output).Nodup) (w : Crit) :
    ∃ B∈realBlocks D,critEdge w∈MarkedCover.edges B := by
  classical
  have occ := every_raw_axiom_active D essential
  obtain ⟨i,m,em⟩ := all_edges_somewhere D Astra178.edges nd (fun E he =>
    occ (edgeClause E) (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))) _ (crit_edge_mem_edges w)
  obtain ⟨B,bm,own⟩ := blocks_cover _ _ em
  exact ⟨B,List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr m,bm⟩,own⟩

theorem real_good (nd : (t.map Action.output).Nodup) (B : T Var) (mem : B∈realBlocks D) :
    legal raw Astra178.edges B ∧ forced raw B ∧ UniversalGroups.weakValid B := by
  classical
  obtain ⟨i,im,bi⟩ := List.mem_flatMap.mp mem
  have ai := starCuts_active D (Finset.mem_toList.mp im)
  have ok := full_good D Astra178.edges nd i ai
  have sv := markTree_weakValid Astra178.edges (pieceAt D i).tree (pieceAt D i).tags (pieceAt D i).sound
  exact block_sound _ ok.1 ok.2 sv _ bi

theorem list_sum_flat {α β : Type} (l : List α) (g : α→List β) (n : β→Nat) :
    ((l.flatMap g).map n).sum=(l.map (fun x => ((g x).map n).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem real_fees (nd : (t.map Action.output).Nodup) :
    ((realBlocks D).map localTokens).sum+
      (∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i))≤ExactStar.forestCost D := by
  classical
  rw [realBlocks,list_sum_flat,sum_list_nodes,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i m => blocks_tokens _ (full_good D Astra178.edges nd i (starCuts_active D m)).1)

noncomputable def consumerVal (H : LinClause Var) : PieceVal raw t where
  val p := (users (marked Astra178.edges p)).count H
  raw _ := 0
  portal C := if C∈Astra178.edges.image edgeClause then 0 else if C=H then 1 else 0
  weakening _ _ := 0
  atRaw i C e cm := by
    change (users (classifyLeaf Astra178.edges true C)).count H=0
    rcases classifyLeaf_spec Astra178.edges true C with ⟨E,m,eq,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atPortal i := by
    change (users (classifyLeaf Astra178.edges false (line i))).count H=_
    rcases classifyLeaf_spec Astra178.edges false (line (t:=t) i) with ⟨E,m,eq,h⟩|⟨m,h⟩
    · have raw : line (t:=t) i∈Astra178.edges.image edgeClause := Finset.mem_image.mpr ⟨E,m,eq⟩
      simp [h,raw,users]
    · rw [h,if_neg m]
      by_cases same : line (t:=t) i=H
      · simp [users,same]
      · simp [users,same,Ne.symm same]
  atWeak := by intro C B p sound; change (users (.weak B (marked Astra178.edges p))).count H=_; simp [users]
  atRes := by intro C B f l r; rw [marked_fromRes]; simp [users]
  atRelabel := by intro C B eq p; rfl

theorem shared_slot_account (nd : (t.map Action.output).Nodup)
    (j : Fin t.length) (sh : j∈sharedNodes D) (no : line (t:=t) j∉Astra178.edges.image edgeClause) :
    (∑ i∈cuts D,targetWaste (line (t:=t) j) (markedAt D Astra178.edges i))+
      ((realBlocks D).map (fun B => (users B).count (line (t:=t) j))).sum=D.outdegree j := by
  classical
  let H := line (t:=t) j
  let v := consumerVal (t:=t) H
  let mass (i : Fin t.length) := v.val (pieceAt D i)
  let src (i : Fin t.length) := ∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)=j then 1 else 0
  have ji : j∈D.nodes := (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2
  have jk : j∈cuts D := Finset.mem_insert_of_mem sh
  have inj : Function.Injective (line (t:=t)) := by
    intro a b same
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using a.isLt) (hj:=by simpa using b.isLt)).mp
    simpa only [List.getElem_map] using same
  have bal (i : Fin t.length) (_ : i∈D.nodes) :
      mass i=src i + ∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)∈cuts D then 0 else mass (D.slotTarget (i,s)) := by
    have orig := v.component_balance D (cuts D) i
    have zero : v.localCost t[i.val]=0 := by cases e : t[i.val] <;> rfl
    rw [zero,Nat.zero_add] at orig
    rw [show mass i=v.val (componentTree ht (cuts D) i) from rfl,orig]
    change _=(∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)=j then 1 else 0)+_
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases eq : D.slotTarget (i,s)=j
    · simp only [eq,if_pos jk,if_pos rfl,Nat.add_zero]
      change (if line (t:=t) j∈Astra178.edges.image edgeClause then 0 else if line (t:=t) j=H then 1 else 0)=1
      rw [if_neg no,if_pos rfl]
    · have ne : line (t:=t) (D.slotTarget (i,s))≠H := fun e => eq (inj e)
      by_cases cut : D.slotTarget (i,s)∈cuts D
      · simp [cut,v,consumerVal,H,eq,ne]
      · simp [cut,eq,mass,pieceAt]
  have total := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) mass src bal
  have slots := weightedSlots D (fun k => if k=j then 1 else 0)
  have num : (∑ i∈D.nodes,src i)=D.outdegree j := slots.trans (by simp [mul_ite,ji])
  rw [realBlocks,list_sum_flat,sum_list_nodes,←Finset.sum_add_distrib,←num,←total]
  exact Finset.sum_congr rfl (fun i _ => block_occurrences (markedAt D Astra178.edges i) H)

#print axioms shared_slot_account
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.SemanticNormal
open PEqualNP.ProofComplexity MarkedCover HolePivots

private theorem keep_foreign {H C : LinClause Var} {ls : List (Var×Var)}
    (sp : Spine H ls C) (home : Fin 4) (local_ : ∀ e∈ls,e.1.2=home)
    (v : Var) (diff : v.2≠home) (m : (({v} : Finset Var),true)∈H) :
    (({v} : Finset Var),true)∈C :=
  sp.untouched_positive v m (fun e em eq => diff ((congrArg Prod.snd eq).symm.trans (local_ e em)))

/-- A producer already funding two different home edges cannot fund even one
other clean edge in another hole. -/
theorem rich_and_single_same_hole
    {H C J : LinClause Var} {ls ks : List (Var×Var)} (left : Spine H ls C) (right : Spine H ks J)
    (w z u : Crit) (home : z.1=w.1) (localL : ∀ e∈ls,e.1.2=w.1) (localR : ∀ e∈ks,e.1.2=u.1)
    (aw : edgeOwner C w) (az : edgeOwner C z) (au : edgeOwner J u)
    (p a b : Fin 5) (pa : p≠a) (pb : p≠b) (ab : a≠b)
    (first : critEdge w={(p,w.1),(a,w.1)}) (second : critEdge z={(p,w.1),(b,w.1)})
    (aPos : (({(a,w.1)} : Finset Var),true)∈H) (bPos : (({(b,w.1)} : Finset Var),true)∈H)
    (owned : ∃ e∈ks,({e.1,e.2} : Finset Var)=critEdge u) : u.1=w.1 := by
  by_contra diff
  obtain ⟨e,em,edge⟩ := owned
  have pos := right.reads_input.2 e em
  have atK := localR e em
  have atH : e.1.2≠w.1 := fun ex => diff (atK.symm.trans ex)
  have kept := keep_foreign left w.1 localL e.1 atH pos
  have b1 := (owned_edge_positive w aw e.1.1 e.1.2 kept).2 atH
  have b2 := (owned_edge_positive z az e.1.1 e.1.2 kept).2 (fun eq => atH (eq.trans home))
  rw [first] at b1
  rw [second,home] at b2
  have center : e.1.1=p := by
    rcases Finset.mem_insert.mp b1 with eq|m
    · exact congrArg Prod.fst eq
    · rcases Finset.mem_insert.mp b2 with eq|m'
      · exact congrArg Prod.fst eq
      · exact (ab ((congrArg Prod.fst (Finset.mem_singleton.mp m)).symm.trans
          (congrArg Prod.fst (Finset.mem_singleton.mp m')))).elim
  have other (x : Fin 5) (xPos : (({(x,w.1)} : Finset Var),true)∈H) : (x,u.1)∈critEdge u :=
    (owned_edge_positive u au x w.1 (keep_foreign right u.1 localR (x,w.1) (Ne.symm diff) xPos)).2 (Ne.symm diff)
  have sub : ({(a,u.1),(b,u.1)} : Finset Var)⊆critEdge u := by
    intro v m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact other a aPos
    · exact (Finset.mem_singleton.mp m).symm ▸ other b bPos
  have pair := Finset.eq_of_subset_of_card_le sub (by simp [crit_edge_card,Prod.mk.injEq,ab])
  have query : e.1∈critEdge u := edge ▸ Finset.mem_insert_self _ _
  rw [←pair] at query
  rcases Finset.mem_insert.mp query with eq|m
  · exact pa (center.symm.trans (congrArg Prod.fst eq))
  · exact pb (center.symm.trans (congrArg Prod.fst (Finset.mem_singleton.mp m)))

theorem distinct_unique_centers {H C J : LinClause Var} {ls ks : List (Var×Var)}
    (left : Spine H ls C) (right : Spine H ks J) (a b : Var) (diff : a≠b)
    (absA : (({a} : Finset Var),true)∉H) (absB : (({b} : Finset Var),true)∉H)
    (either : (∃ e∈ls,({e.1,e.2} : Finset Var)={a,b}) ∨
      ∃ e∈ks,({e.1,e.2} : Finset Var)={a,b}) : False := by
  rcases either with le|re
  · exact absB (left.fresh_satellite a b diff absA le)
  · obtain ⟨e,em,eq⟩ := re
    exact absA (right.fresh_satellite b a diff.symm absB ⟨e,em,eq.trans (Finset.pair_comm ..)⟩)

#print axioms rich_and_single_same_hole
end PEqualNP.Outside.Astra178.SemanticNormal


namespace PEqualNP.Outside.Astra178.MarkedCover.RichInventory
open PEqualNP.ProofComplexity Grants

def nakedWeak : T Var→Nat
  | .edge _ _ | .other _ _ => 0
  | .weak _ u => nakedWeak u+if isCollision (output u) then 0 else 1
  | .res _ l r => if (pending l).isSome then 0 else nakedWeak l+nakedWeak r

theorem weak_disjoint (u : T Var) :
    ((blocks u).map outerWeak).sum+nakedWeak u=outerWeak u := by
  induction u with
  | edge b E => cases b <;> simp [blocks,nakedWeak,outerWeak]
  | other b C => simp [blocks,nakedWeak,outerWeak]
  | weak C u ih => simp only [blocks,nakedWeak,outerWeak]; omega
  | res f l r il ir =>
    cases hp : pending l <;> simp [blocks,hp,nakedWeak,outerWeak] <;> omega

end PEqualNP.Outside.Astra178.MarkedCover.RichInventory

namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def freeWeak : Nat := ∑ i∈cuts D,nakedWeak (markedAt D Astra178.edges i)

noncomputable def weakVal : PieceVal raw t where
  val p := outerWeak (marked Astra178.edges p)
  raw _ := 0
  portal _ := 0
  weakening C _ := if isCollision C then 0 else 1
  atRaw i C e cm := by
    change outerWeak (classifyLeaf Astra178.edges true C)=0
    rcases classifyLeaf_spec Astra178.edges true C with ⟨E,m,eq,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atPortal i := by
    change outerWeak (classifyLeaf Astra178.edges false (line i))=0
    rcases classifyLeaf_spec Astra178.edges false (line (t:=t) i) with ⟨E,m,eq,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atWeak := by
    intro C B p sound
    change outerWeak (.weak B (marked Astra178.edges p))=_
    simp [outerWeak,marked_out,Nat.add_comm]
  atRes := by intro C B f l r; rw [marked_fromRes]; rfl
  atRelabel := by intro C B eq p; rfl

theorem real_weak_partition :
    ((realBlocks D).map outerWeak).sum+freeWeak D =
      ∑ i∈D.nodes,ExactStar.outsideWeak t[i.val] := by
  classical
  let v := weakVal (t:=t)
  let m (i : Fin t.length) := v.val (pieceAt D i)
  have bal (i : Fin t.length) (_ : i∈D.nodes) : m i=ExactStar.outsideWeak t[i.val]+
      ∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s)) := by
    have eq := v.component_balance D (cuts D) i
    have lc : v.localCost t[i.val]=ExactStar.outsideWeak t[i.val] := by
      cases e : t[i.val] with
      | ax C => rfl
      | res A B f => rfl
      | weak C E =>
        change (if decide (C∈Astra178.edges.image edgeClause) then 0 else 1)=(if C∈ExactStar.RawEdges then 0 else 1)
        have eq : (Astra178.edges.image edgeClause)=ExactStar.RawEdges := rfl
        rw [eq]
        by_cases m : C∈ExactStar.RawEdges <;> simp [m]
    rw [lc] at eq
    exact eq
  have total := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
    (fun i => ExactStar.outsideWeak t[i.val]) bal
  rw [realBlocks,list_sum_flat,sum_list_nodes,freeWeak,←Finset.sum_add_distrib,←total]
  exact Finset.sum_congr rfl (fun i _ => weak_disjoint (markedAt D Astra178.edges i))

theorem row_owner_fee (nd : (t.map Action.output).Nodup) {b : Fin 5} {s o : Fin t.length}
    (r : t[s.val]=.ax (GadgetTree.rowClause b)) (p : RowOwners.ToCut D s o) (sh : o∈sharedNodes D) :
    1≤OwnerInventory.paid D o := by
  classical
  by_contra! small
  unfold OwnerInventory.paid at small
  have above := (Finset.mem_filter.mp sh).2
  have deg : D.outdegree o=2 := by omega
  apply TargetWire.no_shared_row_path D nd (j:=s) (c:=o) ?_ r p.forced sh deg
  intro i m
  have le := Finset.single_le_sum (f:=fun i => targetWaste (line (t:=t) o) (markedAt D Astra178.edges i))
    (fun i _ => Nat.zero_le _) m
  omega

#print axioms real_weak_partition
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover RichInventory Grants MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

abbrev BlockId := Fin (realBlocks D).length
noncomputable def blockAt (i : BlockId D) := (realBlocks D)[i.val]

theorem center_exists (nd : (t.map Action.output).Nodup) (i : BlockId D) :
    ∃ x : Var,((({x} : Finset Var),false)∈MarkedCover.output (blockAt D i)) ∧ ∀ E∈MarkedCover.edges (blockAt D i),x∈E := by
  classical
  let B := blockAt D i
  have mem : B∈realBlocks D := List.getElem_mem _
  obtain ⟨ok,paths,_⟩ := real_good D nd B mem
  obtain ⟨j,jm,bm⟩ := List.mem_flatMap.mp mem
  rcases block_kind (markedAt D Astra178.edges j) B bm with ⟨E,eq⟩|⟨f,l,r,E,eq,yes⟩
  · change ∃ x : Var,((({x} : Finset Var),false)∈MarkedCover.output B) ∧ ∀ A∈MarkedCover.edges B,x∈A
    rw [eq] at ok ⊢
    obtain ⟨w,_,we⟩ := Finset.mem_image.mp (show E∈Astra178.edges from ok)
    have card : E.card=2 := we ▸ crit_edge_card w
    obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    exact ⟨x,Finset.mem_image.mpr ⟨x,xm,rfl⟩,by simpa [MarkedCover.edges] using xm⟩
  · change ∃ x : Var,((({x} : Finset Var),false)∈MarkedCover.output B) ∧ ∀ A∈MarkedCover.edges B,x∈A
    rw [eq] at ok paths ⊢
    exact joint_center yes ok paths

noncomputable def blockCenter (nd : (t.map Action.output).Nodup) (i : BlockId D) :=
  Classical.choose (center_exists D nd i)

theorem center_hits (nd : (t.map Action.output).Nodup) (i : BlockId D) :
    ∀ E∈MarkedCover.edges (blockAt D i),blockCenter D nd i∈E := (Classical.choose_spec (center_exists D nd i)).2

theorem center_neg (nd : (t.map Action.output).Nodup) (i : BlockId D) :
    (({blockCenter D nd i} : Finset Var),false)∈MarkedCover.output (blockAt D i) :=
  (Classical.choose_spec (center_exists D nd i)).1

theorem placement_exists (nd : (t.map Action.output).Nodup) (w : Crit) :
    ∃ i : BlockId D,critEdge w∈MarkedCover.edges (blockAt D i) := by
  obtain ⟨B,m,edge⟩ := real_cover D nd w
  obtain ⟨j,h,eq⟩ := List.mem_iff_getElem.mp m
  exact ⟨⟨j,h⟩,by simpa only [blockAt,eq] using edge⟩

noncomputable def placement (nd : (t.map Action.output).Nodup) (w : Crit) :=
  Classical.choose (placement_exists D nd w)

theorem placed (nd : (t.map Action.output).Nodup) (w : Crit) :
    critEdge w∈MarkedCover.edges (blockAt D (placement D nd w)) := Classical.choose_spec (placement_exists D nd w)

noncomputable def paysLeft (nd : (t.map Action.output).Nodup) (h : Fin 4) : Finset (Fin 10) :=
  Finset.univ.filter (fun e => (blockCenter D nd (placement D nd (h,e))).1=(pairAt e).1)

theorem allocated_cell (nd : (t.map Action.output).Nodup) (h : Fin 4) (q : Fin 10) :
    blockCenter D nd (placement D nd (h,q))=(recipient (paysLeft D nd h) q,h) := by
  have inv := center_hits D nd (placement D nd (h,q)) _ (placed D nd (h,q))
  change _∈{((pairAt q).1,h),((pairAt q).2,h)} at inv
  by_cases left : (blockCenter D nd (placement D nd (h,q))).1=(pairAt q).1
  · have hEq : (blockCenter D nd (placement D nd (h,q))).2=h := by
      rcases Finset.mem_insert.mp inv with eq|eq
      · exact congrArg Prod.snd eq
      · exact congrArg Prod.snd (Finset.mem_singleton.mp eq)
    simpa [recipient,paysLeft,left] using Prod.ext left hEq
  · have right := Finset.mem_singleton.mp ((Finset.mem_insert.mp inv).resolve_left (fun eq => left (congrArg Prod.fst eq)))
    simpa [recipient,paysLeft,left] using right

theorem real_tournament (nd : (t.map Action.output).Nodup) :
    28≤(∑ h : Fin 4,(multiple (paysLeft D nd h)).card)+(∑ h : Fin 4,(listed (paysLeft D nd h)).card) := by
  have all := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun h _ => seven_recipients (paysLeft D nd h))
  simpa [Finset.sum_add_distrib] using all

#print axioms real_tournament
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover RichInventory MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

noncomputable def homeIds (h : Fin 4) : Finset (BlockId D) := Finset.univ.filter (fun i => (blockCenter D nd i).2=h)
noncomputable def centerIds (h : Fin 4) (b : Fin 5) := (homeIds D nd h).filter (fun i => (blockCenter D nd i).1=b)
noncomputable def uniqueRich (h : Fin 4) := (multiple (paysLeft D nd h)).filter (fun b => (centerIds D nd h b).card=1)

theorem fibers_total {α β : Type} [DecidableEq β] [Fintype β] (F : Finset α) (g : α→β) :
    (∑ x : β,(F.filter (fun i => g i=x)).card)=F.card := by
  classical
  have eq := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=Finset.univ) (g:=g) (f:=fun _ : α => 1)
    (fun _ _ => Finset.mem_univ _)
  simpa using eq

private theorem count_ones {α : Type} [DecidableEq α] [Fintype α] (A : Finset α) :
    (∑ x : α,if x∈A then 1 else 0)=A.card := by
  rw [←Finset.sum_filter]
  simp

theorem unique_rich_count (h : Fin 4) : 7≤(homeIds D nd h).card+(uniqueRich D nd h).card := by
  classical
  let U := listed (paysLeft D nd h)
  let M := multiple (paysLeft D nd h)
  have rich_used : M⊆U := by
    intro b m
    have n := (Finset.mem_filter.mp m).2
    obtain ⟨e,em⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter (fun q => recipient (paysLeft D nd h) q=b)).card by omega)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,(Finset.mem_filter.mp em).2⟩
  have used (b) (bm : b∈U) : 1≤(centerIds D nd h b).card := by
    obtain ⟨e,_,ee⟩ := Finset.mem_image.mp bm
    have pos := allocated_cell D nd h e
    rw [ee] at pos
    apply Finset.card_pos.mpr
    refine ⟨placement D nd (h,e),?_⟩
    simp [centerIds,homeIds,pos]
  have each (b : Fin 5) : (if b∈M then 1 else 0)+(if b∈U then 1 else 0)≤
      (centerIds D nd h b).card+(if b∈uniqueRich D nd h then 1 else 0) := by
    by_cases m : b∈M
    · have u := rich_used m
      have n := used b u
      by_cases single : (centerIds D nd h b).card=1
      · have inSet : b∈uniqueRich D nd h := Finset.mem_filter.mpr ⟨m,single⟩
        simp [m,u,inSet,single]
      · have none : b∉uniqueRich D nd h := fun x => single (Finset.mem_filter.mp x).2
        simp [m,u,none]
        omega
    · by_cases u : b∈U
      · exact (by simpa [m,u] using (used b u).trans (Nat.le_add_right _ _))
      · simp [m,u]
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun b _ => each b)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count_ones,count_ones,count_ones] at sum
  have fiber := fibers_total (homeIds D nd h) (fun j => (blockCenter D nd j).1)
  change (∑ b : Fin 5,(centerIds D nd h b).card)=(homeIds D nd h).card at fiber
  rw [fiber] at sum
  exact (seven_recipients (paysLeft D nd h)).trans sum

theorem real_unique_rich_count :
    28≤(realBlocks D).length+∑ h : Fin 4,(uniqueRich D nd h).card := by
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun h _ => unique_rich_count D nd h)
  have fiber := fibers_total (Finset.univ : Finset (BlockId D)) (fun i => (blockCenter D nd i).2)
  change (∑ h : Fin 4,(homeIds D nd h).card)=_ at fiber
  simpa [Finset.sum_add_distrib,fiber,BlockId] using sum

#print axioms real_unique_rich_count
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.RichInventory MarkedCover.Grants MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem no_phantom_users (H : LinClause Var)
    (absent : ∀ j∈sharedNodes D,line (t:=t) j≠H) :
    (∑ i∈cuts D,(users (markedAt D Astra178.edges i)).count H)=0 := by
  classical
  let v := consumerVal (t:=t) H
  let m (i : Fin t.length) := v.val (pieceAt D i)
  have bal (i : Fin t.length) (hi : i∈D.nodes) : m i=0+
      ∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s)) := by
    have eq := v.component_balance D (cuts D) i
    have zero : v.localCost t[i.val]=0 := by cases e : t[i.val] <;> rfl
    rw [zero] at eq
    rw [show m i=v.val (componentTree ht (cuts D) i) from rfl,eq]
    congr 1
    apply Finset.sum_congr rfl
    intro s sm
    by_cases cut : D.slotTarget (i,s)∈cuts D
    · have use : validSlotUse D (D.slotTarget (i,s)) i :=
        ⟨s,(by simpa [TraceDAG.slotSet] using And.intro hi sm),rfl⟩
      have sh := (Finset.mem_insert.mp cut).resolve_left (fun e => TwoExit.root_sink D i (e ▸ use))
      have ne := absent _ sh
      by_cases ed : line (t:=t) (D.slotTarget (i,s))∈Astra178.edges.image edgeClause <;>
        simp [cut,v,consumerVal,ne,ed]
    · simp [cut,m,pieceAt]
  have eq := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m (fun _ => 0) bal
  simpa [m,v,consumerVal,markedAt] using eq

theorem origin_of_block_user (B : T Var) (bm : B∈realBlocks D) (H : LinClause Var) (mem : H∈users B) :
    ∃ j∈sharedNodes D,line (t:=t) j=H := by
  classical
  by_contra! none
  have empty := no_phantom_users D H none
  obtain ⟨i,im,bi⟩ := List.mem_flatMap.mp bm
  have inTree : H∈users (markedAt D Astra178.edges i) := by
    by_contra missing
    have keep : ∀ u∈blocks (markedAt D Astra178.edges i),H∉users u := by
      apply blocks_inherit (fun u => H∉users u) _ _ _ missing
      · intro C u hm; exact hm
      · intro f l r hm
        exact ⟨fun a => hm (List.mem_append_left _ a),fun a => hm (List.mem_append_right _ a)⟩
    exact keep B bi mem
  have cap := Finset.single_le_sum (f:=fun j => (users (markedAt D Astra178.edges j)).count H)
    (fun _ _ => Nat.zero_le _) (Finset.mem_toList.mp im)
  have pos := List.count_pos_iff.mpr inTree
  omega

#print axioms origin_of_block_user
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots

namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.RichInventory MarkedCover.Grants
open MarkedCover.UniversalGroups MarkedCover.HolePivots MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem saturated_no_raw_share
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C) :
    ∀ i∈sharedNodes D,line (t:=t) i∉Astra178.edges.image edgeClause := by
  intro i sh m
  obtain ⟨E,em,eq⟩ := Finset.mem_image.mp m
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp em
  have yes : boardZ (line (t:=t) i) := by
    rw [←eq]
    exact fun d => same_column_edge w d _ (fun _ => rfl)
  have hi := (sat i (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2 yes).1
  have lo := (Finset.mem_filter.mp sh).2
  omega

def noBorrow : T Var→Prop
  | .edge fresh _ => fresh=true
  | .other _ _ => True
  | .weak _ u => noBorrow u
  | .res _ l r => noBorrow l ∧ noBorrow r

private theorem marks_fresh (tr : DerivTree Var) (ls : List (Origin t.length))
    (aligned : leaves tr=ls.map (originLine (line (t:=t))))
    (clean : ∀ j,Origin.portal j∈ls → line (t:=t) j∉Astra178.edges.image edgeClause) :
    noBorrow (markTree Astra178.edges tr ls) := by
  induction tr generalizing ls with
  | ax C =>
    have len := congrArg List.length aligned
    simp only [leaves,List.length_singleton,List.length_map] at len
    obtain ⟨o,rfl⟩ := List.length_eq_one_iff.mp len.symm
    have eq : C=originLine (line (t:=t)) o := by simpa [leaves] using aligned
    cases o with
    | raw j =>
      change noBorrow (classifyLeaf Astra178.edges true C)
      rcases classifyLeaf_spec Astra178.edges true C with ⟨_,_,_,e⟩|⟨_,e⟩ <;> rw [e] <;> trivial
    | portal j =>
      change C=line (t:=t) j at eq
      change noBorrow (classifyLeaf Astra178.edges false C)
      rcases classifyLeaf_spec Astra178.edges false C with ⟨E,m,e,_⟩|⟨_,e⟩
      · exact (clean j (by simp) (Finset.mem_image.mpr ⟨E,m,e.trans eq⟩)).elim
      · rw [e]; trivial
  | weak C u ih => exact ih ls aligned clean
  | res f l r il ir =>
    let k := (leaves l).length
    have la : leaves l=(ls.take k).map (originLine (line (t:=t))) := by
      simpa [leaves,k] using congrArg (List.take (leaves l).length) aligned
    have ra : leaves r=(ls.drop k).map (originLine (line (t:=t))) := by
      simpa [leaves,k] using congrArg (List.drop (leaves l).length) aligned
    refine ⟨il _ la (fun j m => clean j ?_),ir _ ra (fun j m => clean j ?_)⟩
    · rw [←List.take_append_drop k ls]
      exact List.mem_append_left _ m
    · rw [←List.take_append_drop k ls]
      exact List.mem_append_right _ m

theorem real_no_borrow (unshared : ∀ j∈sharedNodes D,line (t:=t) j∉Astra178.edges.image edgeClause)
    (B : T Var) (bm : B∈realBlocks D) : noBorrow B := by
  classical
  obtain ⟨i,im,bi⟩ := List.mem_flatMap.mp bm
  have act := starCuts_active D (Finset.mem_toList.mp im)
  apply blocks_inherit noBorrow (fun _ _ h => h) (fun _ _ _ h => h) _ _ B bi
  apply marks_fresh _ _ (pieceAt D i).split
  intro j m
  obtain ⟨cut,lt⟩ := PortalOrigins.componentTree_portalTags D (cuts D) i act j m
  have le := D.activeIndicesAfterRoot i (Finset.mem_filter.mp act).2
  exact unshared j ((Finset.mem_insert.mp cut).resolve_left (by rintro rfl; omega))

theorem no_borrow_edges (B : T Var) (clean : noBorrow B) : allEdgeLeaves B=MarkedCover.edges B := by
  induction B with
  | edge b E => cases b <;> simp_all [noBorrow,allEdgeLeaves,MarkedCover.edges]
  | other b C => cases b <;> rfl
  | weak C u ih => exact ih clean
  | res f l r il ir => simp [allEdgeLeaves,MarkedCover.edges,il clean.1,ir clean.2]

theorem real_neg_legal (B : T Var) (bm : B∈realBlocks D) : negLegal B := by
  classical
  obtain ⟨i,im,bi⟩ := List.mem_flatMap.mp bm
  have full := trace_negative_members D Astra178.edges i (starCuts_active D (Finset.mem_toList.mp im))
  exact blocks_inherit negLegal (fun _ _ h => h) (fun _ _ _ h => ⟨h.1,h.2.1⟩) _ full B bi

theorem real_no_birth [DecidablePred boardZ]
    (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    (B : T Var) (bm : B∈realBlocks D) : birthCount boardZ B=0 := by
  classical
  have clean (i : Fin t.length) (im : i∈D.nodes) : BirthFlow.actionFee boardZ t[i.val]=0 := by
    have parents (out : boardZ t[i.val].output) := (sat i im out).2
    cases e : t[i.val] with
    | ax C => rfl
    | weak A C =>
      simp only [BirthFlow.actionFee]
      apply if_neg
      rintro ⟨z,notA⟩
      exact notA (parents (by simpa [e,Action.output] using z) A (by simp [e,Action.inputs]))
    | res A C f =>
      simp only [BirthFlow.actionFee]
      apply if_neg
      rintro ⟨z,no⟩
      have both := parents (by simpa [e] using z)
      exact no ⟨both A (by simp [e,Action.inputs]),both C (by simp [e,Action.inputs])⟩
  obtain ⟨i,im,bi⟩ := List.mem_flatMap.mp bm
  have mass := BirthFlow.forest_birth_identity Astra178.edges boardZ D
  rw [Finset.sum_eq_zero clean] at mass
  have small := Finset.single_le_sum (f:=fun i => birthCount boardZ (markedAt D Astra178.edges i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_toList.mp im)
  apply blocks_inherit (fun u => birthCount boardZ u=0) _ _ _ (by omega) B bi
  · intro C u h
    change birthCount boardZ u+_=0 at h
    omega
  · intro f l r h
    change birthCount boardZ l+birthCount boardZ r+_=0 at h
    exact ⟨by omega,by omega⟩

#print axioms real_no_borrow
#print axioms real_no_birth
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots

namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.RichInventory MarkedCover.Grants
open MarkedCover.UniversalGroups MarkedCover.HolePivots MultiCut SemanticNormal
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

theorem portal_len (B : T Var) : otherPortalCount B=(users B).length := by
  induction B with
  | edge _ _ => rfl
  | other b C => cases b <;> rfl
  | weak C u ih => exact ih
  | res f l r il ir => simp [otherPortalCount,users,il,ir]

theorem all_weak_free (B : T Var) (rw0 : rawWeakCount isCollision B=0) (other : outerWeak B=0) :
    weakFree B := by
  induction B with
  | edge _ _ | other _ _ => trivial
  | weak C u ih =>
    cases e : isCollision (MarkedCover.output u) <;> simp [outerWeak,rawWeakCount,e] at other rw0
  | res f l r il ir =>
    change rawWeakCount isCollision l+rawWeakCount isCollision r=0 at rw0
    change outerWeak l+outerWeak r=0 at other
    exact ⟨il (by omega) (by omega),ir (by omega) (by omega)⟩

structure CleanSpine (D : TraceDAG ht) (nd : (t.map Action.output).Nodup) (i : BlockId D)
    (H : LinClause Var) where
  ls : List (Var×Var)
  path : Spine H ls (MarkedCover.output (blockAt D i))
  localHole : ∀ e∈ls,e.1.2=(blockCenter D nd i).2
  actualEdges : ∀ E,E∈MarkedCover.edges (blockAt D i) ↔ ∃ e∈ls,E={e.1,e.2}
  owns : ∀ w : Crit,critEdge w∈MarkedCover.edges (blockAt D i) → edgeOwner (MarkedCover.output (blockAt D i)) w
  centerAbsent : (({blockCenter D nd i} : Finset Var),true)∉H

theorem clean_spine (sat : ∀ i∈D.nodes,boardZ (line (t:=t) i) →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C)
    (unshared : ∀ j∈sharedNodes D,line (t:=t) j∉Astra178.edges.image edgeClause)
    (i : BlockId D) (H : LinClause Var) (mem : H∈users (blockAt D i))
    (cheap : localTokens (blockAt D i)=1) (dry : outerWeak (blockAt D i)=0) :
    Nonempty (CleanSpine D nd i H) := by
  classical
  let B := blockAt D i
  have real : B∈realBlocks D := List.getElem_mem _
  obtain ⟨ok,pf,valid⟩ := real_good D nd B real
  obtain ⟨occ,sh,orig⟩ := origin_of_block_user D B real H mem
  have nonZ : ¬boardZ H := by
    intro yes
    have active := (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2
    have small := (sat occ active (orig.symm ▸ yes)).1
    have big := (Finset.mem_filter.mp sh).2
    omega
  have low : 0<(users B).length := List.length_pos_iff_exists_mem.mpr ⟨H,mem⟩
  change cost isCollision B+bare B=1 at cheap
  have fees := cost_split isCollision B
  rw [portal_len] at fees
  have one : users B=[H] := by
    obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp (show (users B).length=1 by omega)
    have same : H=u := List.mem_singleton.mp (eq ▸ mem)
    exact eq.trans (congrArg (fun C => [C]) same.symm)
  have free := all_weak_free B (by omega) dry
  have two (E : Finset Var) (m : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    exact crit_edge_card w
  obtain ⟨root,rm,bm⟩ := List.mem_flatMap.mp real
  have markedCase : ∃ f l r E,B=.res f l r ∧ pending l=some E := by
    rcases block_kind (markedAt D Astra178.edges root) B bm with ⟨E,eq⟩|yes
    · change H∈users B at mem
      simp [eq,users] at mem
    · exact yes
  obtain ⟨f,l,r,E,be,pend⟩ := markedCase
  have marks := marks_of_forced raw Astra178.edges two edge_private_off row_private_off B ok pf
  have noRows : rows B=0 := by
    rw [be] at marks ⊢
    exact (marks.2.2.2 E pend).1
  have own (w : Crit) (m : critEdge w∈MarkedCover.edges B) : edgeOwner (MarkedCover.output B) w := by
    rw [be] at m pf ⊢
    have source : edgeClause (critEdge w)∈sources (.res f l r) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,m,rfl⟩)
    exact pf.2.2 E pend _ source
  obtain ⟨qs,path,edgesOf⟩ := tree_spine two H B ok (real_neg_legal D B real) free noRows one
  rw [no_borrow_edges B (real_no_borrow D unshared B real)] at edgesOf
  have zfree := real_no_birth D sat B real
  have outNot : ¬boardZ (MarkedCover.output B) := fun yes =>
    nonZ (users_if_leaves _ B (zero_births_all_leaves _ B zfree yes) _ mem)
  obtain ⟨d,dOff⟩ : ∃ d : Fin 4→Fin 5,¬LinClauseSat (domainAt d) (MarkedCover.output B) := not_forall.mp outNot
  have dPortal : ¬LinClauseSat (domainAt d) H := by
    intro yes
    apply dOff (tree_true _ B valid ?_)
    apply leaves_from_users _ _ B ok noRows
    · intro C cm
      have only : C=H := List.mem_singleton.mp (one ▸ cm)
      exact only.symm ▸ yes
    · intro edge em
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp em
      exact same_column_edge w d _ (fun _ => rfl)
  have centerOn : domainAt d (blockCenter D nd i)=true := by
    cases h : domainAt d (blockCenter D nd i) with
    | true => rfl
    | false => exact (dOff ⟨_,center_neg D nd i,by simp [LinEqSat,Finset.filter_singleton,h]⟩).elim
  refine ⟨⟨qs,path,?_,edgesOf,own,?_⟩⟩
  · intro e em
    have m := (edgesOf {e.1,e.2}).2 ⟨e,em,rfl⟩
    have cc := center_hits D nd i _ m
    have kEdge : ({e.1,e.2} : Finset Var)∈Astra178.edges := (Grants.source_legal B ok).1 _ m
    obtain ⟨w,_,ew⟩ := Finset.mem_image.mp kEdge
    have home (x : Var) (xm : x∈({e.1,e.2} : Finset Var)) : x.2=w.1 := by
      rw [←ew] at xm
      change x∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at xm
      rcases Finset.mem_insert.mp xm with ex|ex
      · exact congrArg Prod.snd ex
      · exact congrArg Prod.snd (Finset.mem_singleton.mp ex)
    exact (home e.1 (by simp)).trans (home _ cc).symm
  · intro pos
    exact dPortal ⟨_,pos,by simp [LinEqSat,Finset.filter_singleton,centerOn]⟩

#print axioms clean_spine
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.RichInventory MarkedCover.TwoExit
open MultiCut RowOwners ExactStar GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private noncomputable def weakChild {e : Action Var} (child : ∀ s C,e.slotInput s=some C → Piece raw t C)
    (s : InputSlot) : Nat := match hs : e.slotInput s with
    | some C => nakedWeak (marked Astra178.edges (child s C hs))
    | none => 0

private theorem weak_assembled (i : Fin t.length) (e : Action Var) (eq : e=t[i.val]) (sound : e.sound raw)
    (child : ∀ s C,e.slotInput s=some C → Piece raw t C)
    (ok : legal raw Astra178.edges (marked Astra178.edges (assemble i e eq sound child)))
    (no : ¬HasNeg e.output) :
    nakedWeak (marked Astra178.edges (assemble i e eq sound child))=
      outsideWeak e + ∑ s∈e.validSlots,weakChild child s := by
  cases e with
  | ax C =>
    change nakedWeak (classifyLeaf Astra178.edges true C)=_
    rcases classifyLeaf_spec Astra178.edges true C with ⟨_,_,_,e⟩|⟨_,e⟩ <;> simp [e,nakedWeak,Action.validSlots,outsideWeak]
  | weak C B =>
    change nakedWeak (.weak B (marked Astra178.edges (child .weak C rfl)))=_
    simp [nakedWeak,marked_out,weakChild,Action.validSlots,Action.slotInput,outsideWeak,isCollision,
      ExactStar.RawEdges] <;> exact Nat.add_comm ..
  | res C B f =>
    let l := marked Astra178.edges (child .left C rfl)
    let r := marked Astra178.edges (child .right B rfl)
    have m : marked Astra178.edges (assemble i (.res C B f) eq sound child)=.res f l r :=
      marked_fromRes Astra178.edges f (child .left C rfl) (child .right B rfl)
    have legalR : legal raw Astra178.edges (.res f l r) := m ▸ ok
    have out : MarkedCover.output (.res f l r)=(Action.res C B f).output := by
      change (MarkedCover.output l).erase _ ∪ (MarkedCover.output r).erase _=_
      rw [show MarkedCover.output l=C from marked_out _ _,show MarkedCover.output r=B from marked_out _ _]
      rfl
    have two (E : Finset Var) (em : E∈Astra178.edges) : E.card=2 := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp em
      exact crit_edge_card w
    have clear : (pending l).isSome=false := by
      cases yes : (pending l).isSome with
      | false => rfl
      | true => exact (no (out ▸ pending_keeps_neg two legalR yes)).elim
    rw [m]
    simp [nakedWeak,clear,l,r,weakChild,Action.validSlots,Action.slotInput,outsideWeak]

theorem fresh_weak_balance (nd : (t.map Action.output).Nodup) (i : Fin t.length) (im : i∈D.nodes)
    (no : ¬HasNeg (line (t:=t) i)) :
    nakedWeak (markedAt D Astra178.edges i)=outsideWeak t[i.val]+∑ s∈t[i.val].validSlots,
      if D.slotTarget (i,s)∈cuts D then 0 else nakedWeak (markedAt D Astra178.edges (D.slotTarget (i,s))) := by
  classical
  let childrenAt := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i childrenAt s C hs
  have cur : pieceAt D i=assemble i t[i.val] rfl (rawRule ht _ (List.getElem_mem _)) child := componentTree_eq ht _ _
  have ok := (full_good D Astra178.edges nd i im).1
  change legal raw Astra178.edges (marked Astra178.edges (pieceAt D i)) at ok
  rw [cur] at ok
  change nakedWeak (marked Astra178.edges (pieceAt D i))=_
  rw [cur,weak_assembled i _ _ _ child ok no]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ hs
  rw [trace_dag_slotTarget_eq_parent D i s hC]
  unfold weakChild
  split
  · rename_i B hB
    by_cases cut : chosenParent ht i s∈cuts D
    · simp only [child,cutChild,dif_pos cut,if_pos cut]
      change nakedWeak (classifyLeaf Astra178.edges false (line (chosenParent ht i s)))=0
      rcases classifyLeaf_spec Astra178.edges false (line (t:=t) (chosenParent ht i s)) with
        ⟨_,_,_,e⟩|⟨_,e⟩ <;> rw [e] <;> rfl
    · simp only [child,cutChild,dif_neg cut,if_neg cut]; rfl
  · rename_i none; rw [hC] at none; contradiction

theorem row_weak_is_naked (nd : (t.map Action.output).Nodup) (b : Fin 5) {s i o : Fin t.length}
    (row : t[s.val]=.ax (rowClause b)) (before : FalsePath.Forced (validSlotUse D) s i) (im : i∈D.nodes)
    (rest : ToCut D i o) (pos : 1≤nakedWeak (markedAt D Astra178.edges i)) : 1≤freeWeak D := by
  classical
  induction rest with
  | stop cut =>
    exact pos.trans (Finset.single_le_sum (f:=fun j => nakedWeak (markedAt D Astra178.edges j)) (fun _ _ => Nat.zero_le _) cut)
  | @next prev next o outside degree used tail ih =>
    obtain ⟨slot,sm,eq⟩ := used
    have part : next∈D.nodes ∧ slot∈t[next.val].validSlots := by simpa [TraceDAG.slotSet] using sm
    have e : validSlotUse D prev next := ⟨slot,sm,eq⟩
    have reach := forced_append D before (.step e (consumer_unique degree e) (.done _))
    have no : ¬HasNeg (line (t:=t) next) := fun ⟨v,m⟩ => prefix_no_negative D nd b row reach v m
    have bal := fresh_weak_balance D nd next part.1 no
    have each := Finset.single_le_sum (f:=fun q => if D.slotTarget (next,q)∈cuts D then 0
      else nakedWeak (markedAt D Astra178.edges (D.slotTarget (next,q)))) (fun _ _ => Nat.zero_le _) part.2
    rw [eq,if_neg outside] at each
    exact ih reach part.1 (by omega)

#print axioms row_weak_is_naked

theorem zero_naked_forces_resolution (nd : (t.map Action.output).Nodup) (zero : freeWeak D=0)
    (b : Fin 5) {s o : Fin t.length} (row : t[s.val]=.ax (rowClause b)) (own : ToCut D s o)
    (v : Var) (start : (({v} : Finset Var),true)∈line (t:=t) s)
    (finish : (({v} : Finset Var),true)∉line (t:=t) o) :
    ∃ j i : Fin t.length,FalsePath.Forced (validSlotUse D) s j ∧ D.outdegree j=1 ∧ validSlotUse D j i ∧
      ∃ A,t[i.val]=.res A (line (t:=t) j) {v} := by
  classical
  obtain ⟨j,i,reach,one,edge,was,gone,tail⟩ := first_positive_deletion D own v start finish
  refine ⟨j,i,reach,one,edge,?_⟩
  rcases deletion_kind D edge v was gone with ⟨B,step⟩|res
  · have notRaw : line (t:=t) j∉ExactStar.RawEdges := by
      rintro m
      obtain ⟨E,_,eq⟩ := Finset.mem_image.mp m
      rw [←eq] at was
      obtain ⟨x,_,same⟩ := Finset.mem_image.mp was
      exact Bool.false_ne_true (congrArg Prod.snd same)
    have charged : outsideWeak t[i.val]=1 := by simp [step,outsideWeak,notRaw]
    have active : i∈D.nodes := by
      obtain ⟨ss,sm,_⟩ := edge
      exact (show i∈D.nodes ∧ ss∈t[i.val].validSlots by simpa [TraceDAG.slotSet] using sm).1
    have path := forced_append D reach (.step edge (consumer_unique one edge) (.done _))
    have no : ¬HasNeg (line (t:=t) i) := fun ⟨x,m⟩ => prefix_no_negative D nd b row path x m
    have bal := fresh_weak_balance D nd i active no
    have positive := row_weak_is_naked D nd b row path active tail (by omega)
    omega
  · exact res

#print axioms zero_naked_forces_resolution
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut RowOwners GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def otherOwners (o : Fin 5→Fin t.length) := (Finset.univ.image o).erase D.root
noncomputable def lostBirds (o : Fin 5→Fin t.length) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun b => o b=D.root ∨ ∃ c : Fin 5,c≠b ∧ o c=o b)

theorem four_lost_rows (nd : (t.map Action.output).Nodup) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b))
    (few : (otherOwners D o).card≤2) : 4≤(lostBirds D o).card := by
  classical
  let L := lostBirds D o
  have single (b : Fin 5) (bm : b∉L) : o b≠D.root ∧ ∀ c,o c=o b → c=b := by
    refine ⟨fun r => bm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl r⟩),?_⟩
    intro c eq
    by_contra ne
    exact bm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨c,ne,eq⟩⟩)
  by_contra! small
  change L.card<4 at small
  have many : 1<(Finset.univ\L).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    change 1<5-L.card
    omega
  obtain ⟨b,bm,c,cm,diff⟩ := Finset.one_lt_card.mp many
  obtain ⟨bn,bs⟩ := single b (Finset.mem_sdiff.mp bm).2
  obtain ⟨cn,cs⟩ := single c (Finset.mem_sdiff.mp cm).2
  have neq : o b≠o c := fun eq => diff (cs b eq)
  have member (x : Fin 5) (ne : o x≠D.root) : o x∈otherOwners D o :=
    Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  have pair : ({o b,o c} : Finset (Fin t.length))=otherOwners D o := by
    apply Finset.eq_of_subset_of_card_le
    · intro x xm
      rcases Finset.mem_insert.mp xm with rfl|m
      · exact member b bn
      · exact (Finset.mem_singleton.mp m).symm ▸ member c cn
    · simpa [neq] using few
  obtain ⟨n,clean⟩ := (show ∀ b c : Fin 5,b≠c → ∃ n : Fin 10,∀ k : Fin 3,tenRows n k≠b ∧ tenRows n k≠c by decide) b c diff
  apply three_fresh_impossible D nd (tenGrids n) D.root (fun k => s (tenRows n k)) (fun k => rows _)
  intro k
  have root : o (tenRows n k)=D.root := by
    by_contra nr
    have mem := member _ nr
    rw [←pair] at mem
    rcases Finset.mem_insert.mp mem with a|a
    · exact (clean k).1 (bs _ a)
    · exact (clean k).2 (cs _ (Finset.mem_singleton.mp a))
  exact root ▸ owns _

theorem actual_sixteen_deletions (nd : (t.map Action.output).Nodup) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b))
    (few : (otherOwners D o).card≤2) (noWeak : freeWeak D=0) :
    ∃ P : Finset Var,16≤P.card ∧ ∀ v∈P,∃ j i : Fin t.length,
      FalsePath.Forced (validSlotUse D) (s v.1) j ∧ D.outdegree j=1 ∧ validSlotUse D j i ∧
      ∃ A,t[i.val]=.res A (line (t:=t) j) {v} := by
  classical
  refine ⟨(lostBirds D o).product Finset.univ,?_,?_⟩
  · have count := Finset.card_product (lostBirds D o) (Finset.univ : Finset (Fin 4))
    change ((lostBirds D o).product (Finset.univ : Finset (Fin 4))).card=(lostBirds D o).card*4 at count
    rw [count]
    have lost := four_lost_rows D nd s o rows owns few
    change 16≤(lostBirds D o).card*4
    omega
  intro v vm
  have original : (({v} : Finset Var),true)∈line (t:=t) (s v.1) := by
    change _∈t[(s v.1).val].output
    rw [rows]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨v.2,Finset.mem_univ _,rfl⟩,rfl⟩
  apply zero_naked_forces_resolution D nd noWeak v.1 (rows _) (owns _) v original
  rcases (Finset.mem_filter.mp (Finset.mem_product.mp vm).1).2 with root|⟨c,different,same⟩
  · rw [root]
    change _∉t[D.root.val].output
    rw [D.rootEmpty]; simp
  · intro pos
    have posC : (({v} : Finset Var),true)∈line (t:=t) (o c) := same.symm ▸ pos
    exact different ((owner_units D nd c (rows c) (owns c) v).2 posC).symm

#print axioms actual_sixteen_deletions
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups MultiCut RowOwners GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def Saturated := ∀ i∈D.nodes,boardZ (line (t:=t) i) →
  D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,boardZ C

theorem forced_Z (sat : Saturated D) {s j : Fin t.length}
    (p : FalsePath.Forced (validSlotUse D) s j) (z : boardZ (line (t:=t) j)) :
    boardZ (line (t:=t) s) := by
  classical
  induction p with
  | done => exact z
  | @step a b c e only tail ih =>
    have zb := ih z
    obtain ⟨slot,on⟩ := slot_input_eq D e
    obtain ⟨q,qm,_⟩ := e
    have active : b∈D.nodes ∧ q∈t[b.val].validSlots := by simpa [TraceDAG.slotSet] using qm
    apply (sat b active.1 zb).2
    cases act : t[b.val] <;> cases slot <;> simp_all [Action.slotInput,Action.inputs]

def Boundary (i : Fin t.length) := ¬boardZ (line (t:=t) i) ∧
  ∃ j : Fin t.length,D.active j ∧ boardZ (line (t:=t) j) ∧
    (∀ w : Crit,line (t:=t) j≠edgeRaw (critEdge w)) ∧ validSlotUse D j i

def retainedCellAt {t : List (Action Var)} (v : Var) (i : Fin t.length) :=
  ∃ A B,t[i.val]=.res A B {v} ∧ ¬boardZ A ∧ ¬boardZ B

theorem deletion_fee (nd : (t.map Action.output).Nodup) (sat : Saturated D)
    {s j i : Fin t.length} (v : Var) (row : t[s.val]=.ax (rowClause v.1))
    (path : FalsePath.Forced (validSlotUse D) s j) (one : D.outdegree j=1)
    (edge : validSlotUse D j i) (A : LinClause Var) (act : t[i.val]=.res A (line (t:=t) j) {v}) :
    retainedCellAt v i ∨ Boundary D i := by
  classical
  have start : ¬boardZ (line (t:=t) s) := by simpa [line,row,Action.output] using raw_row_not_Z v.1
  have endPath := forced_append D path (.step edge (consumer_unique one edge) (.done _))
  have notZ := fun z => start (forced_Z D sat path z)
  by_cases z : boardZ A
  · right
    have noRaw (w : Crit) : A≠edgeRaw (critEdge w) := by
      intro eq
      have card := crit_edge_card w
      obtain ⟨a,am,b,bm,ne⟩ := Finset.one_lt_card.mp (show 1<(critEdge w).card by omega)
      have pick : ∃ y∈critEdge w,y≠v := by
        by_cases av : a=v
        · exact ⟨b,bm,fun bv => ne (av.trans bv.symm)⟩
        · exact ⟨a,am,av⟩
      obtain ⟨y,ym,diff⟩ := pick
      apply prefix_no_negative D nd v.1 row endPath y
      change _∈t[i.val].output
      rw [act]
      apply Finset.mem_union_left
      apply Finset.mem_erase.mpr
      refine ⟨fun e => diff (Finset.singleton_inj.mp (congrArg Prod.fst e)),?_⟩
      rw [eq]
      exact Finset.mem_image.mpr ⟨y,ym,rfl⟩
    obtain ⟨sl,sm,_⟩ := edge
    have live : i∈D.nodes ∧ sl∈t[i.val].validSlots := by simpa [TraceDAG.slotSet] using sm
    have active := (Finset.mem_filter.mp live.1).2
    have input : t[i.val].slotInput .left=some A := by rw [act]; rfl
    let left := chosenParent ht i .left
    have eq : line (t:=t) left=A := (chosenParent_later ht i .left input).2
    exact ⟨fun zi => start (forced_Z D sat endPath zi),left,D.parentActive i active _ A input,
      eq.symm ▸ z,eq.symm ▸ noRaw,slot_used_of_input D i active _ A input⟩
  · exact Or.inl ⟨A,_,act,z,notZ⟩

noncomputable def retainedCells (t : List (Action Var)) : Finset Var := by
  classical
  exact Finset.univ.filter (fun v => ∃ i : Fin t.length,retainedCellAt v i)

theorem sixteen_with_donors (nd : (t.map Action.output).Nodup) (sat : Saturated D)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) (few : (otherOwners D o).card≤2) (noWeak : freeWeak D=0) :
    16≤(retainedCells t).card+(collisionWeakNodes t).card := by
  classical
  obtain ⟨P,many,each⟩ := actual_sixteen_deletions D nd s o rows owns few noWeak
  let E := P \ retainedCells t
  have chooseGate (v : E) : ∃ i : Fin t.length,Boundary D i ∧
      ∃ A B,t[i.val]=.res A B {v.val} := by
    obtain ⟨j,i,p,d,e,A,act⟩ := each v.val (Finset.mem_sdiff.mp v.property).1
    have fee := deletion_fee D nd sat v.val (rows _) p d e A act
    rcases fee with r|b
    · exact False.elim ((Finset.mem_sdiff.mp v.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,r⟩))
    · exact ⟨i,b,A,_,act⟩
  choose gate ok pivot using chooseGate
  have inj : Function.Injective gate := by
    intro a b eq
    obtain ⟨A,B,pa⟩ := pivot a
    obtain ⟨C,F,pb⟩ := pivot b
    rw [eq,pb] at pa
    injection pa with _ _ piv
    exact Subtype.ext (Finset.singleton_inj.mp piv.symm)
  let G := Finset.univ.image gate
  have pay := count_boundary_gates D sat G (by
    intro i im
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp im
    exact ok v)
  have size : G.card=E.card := by simp [G,Finset.card_image_of_injective _ inj]
  have x := Finset.card_le_card (Finset.inter_subset_right (s₁:=P) (s₂:=retainedCells t))
  have balance := Finset.card_sdiff_add_card_inter P (retainedCells t)
  change (P \ retainedCells t).card+(P∩retainedCells t).card=P.card at balance
  change G.card=(P \ retainedCells t).card at size
  omega

#print axioms sixteen_with_donors
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MarkedCover.UniversalGroups
open MarkedCover.HolePivots MultiCut SemanticNormal
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

theorem centerIds_iff {h b} {i : BlockId D} : i∈centerIds D nd h b ↔ blockCenter D nd i=(b,h) := by
  simp only [centerIds,homeIds,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun m => Prod.ext m.2 m.1,fun m => ⟨congrArg Prod.snd m,congrArg Prod.fst m⟩⟩

theorem same_single_center {i j : BlockId D} (only : (centerIds D nd (blockCenter D nd i).2 (blockCenter D nd i).1).card=1)
    (eq : blockCenter D nd j=blockCenter D nd i) : j=i := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp only
  have a : j∈centerIds D nd (blockCenter D nd i).2 (blockCenter D nd i).1 := (centerIds_iff D nd).2 eq
  have b : i∈centerIds D nd (blockCenter D nd i).2 (blockCenter D nd i).1 := (centerIds_iff D nd).2 rfl
  rw [hk] at a b
  exact (Finset.mem_singleton.mp a).trans (Finset.mem_singleton.mp b).symm

theorem two_at_center {i : BlockId D} (m : (blockCenter D nd i).1∈uniqueRich D nd (blockCenter D nd i).2) :
    ∃ q k : Fin 10,q≠k ∧ critEdge ((blockCenter D nd i).2,q)∈MarkedCover.edges (blockAt D i) ∧
      critEdge ((blockCenter D nd i).2,k)∈MarkedCover.edges (blockAt D i) := by
  classical
  obtain ⟨multiple_,single⟩ := Finset.mem_filter.mp m
  have atleast := (Finset.mem_filter.mp multiple_).2
  obtain ⟨q,qm,k,km,diff⟩ := Finset.one_lt_card.mp atleast
  have belongs (j : Fin 10) (atC : recipient (paysLeft D nd (blockCenter D nd i).2) j=(blockCenter D nd i).1) :
      critEdge ((blockCenter D nd i).2,j)∈MarkedCover.edges (blockAt D i) := by
    let h := (blockCenter D nd i).2
    have place := allocated_cell D nd h j
    rw [atC] at place
    have eq := same_single_center D nd single place
    have m := placed D nd (h,j)
    rw [eq] at m
    exact m
  exact ⟨q,k,diff,belongs q (Finset.mem_filter.mp qm).2,belongs k (Finset.mem_filter.mp km).2⟩

theorem at_least_one_at_home (i : BlockId D) : ∃ q : Fin 10,
    critEdge ((blockCenter D nd i).2,q)∈MarkedCover.edges (blockAt D i) := by
  let B := blockAt D i
  have mem : B∈realBlocks D := List.getElem_mem _
  obtain ⟨j,jm,bm⟩ := List.mem_flatMap.mp mem
  obtain ⟨ok,_,_⟩ := real_good D nd B mem
  have ex : ∃ E,E∈MarkedCover.edges B := by
    rcases block_kind (markedAt D Astra178.edges j) B bm with ⟨E,eq⟩|⟨f,l,r,E,eq,yes⟩
    · exact ⟨E,by simp [eq,MarkedCover.edges]⟩
    · have lp : l=.edge true E := by cases l with
        | edge b A => cases b <;> simp_all [pending]
        | other _ _ => simp [pending] at yes
        | weak _ _ => simp [pending] at yes
        | res _ _ _ => simp [pending] at yes
      exact ⟨E,by simp [eq,lp,MarkedCover.edges]⟩
  obtain ⟨E,em⟩ := ex
  obtain ⟨⟨h,q⟩,_,rfl⟩ := Finset.mem_image.mp ((Grants.source_legal B ok).1 E em)
  have hit := center_hits D nd i _ em
  change _∈{((pairAt q).1,h),((pairAt q).2,h)} at hit
  have same : (blockCenter D nd i).2=h := by
    rcases Finset.mem_insert.mp hit with z|z
    · exact congrArg Prod.snd z
    · exact congrArg Prod.snd (Finset.mem_singleton.mp z)
  change critEdge (h,q)∈MarkedCover.edges (blockAt D i) at em
  exact ⟨q,by rw [same]; exact em⟩

theorem other_bird (h : Fin 4) (b : Fin 5) (q : Fin 10) (hit : (b,h)∈critEdge (h,q)) :
    ∃ a : Fin 5,b≠a ∧ critEdge (h,q)={(b,h),(a,h)} := by
  have distinct := (show ∀ q : Fin 10,(pairAt q).1≠(pairAt q).2 by decide) q
  change (b,h)∈{((pairAt q).1,h),((pairAt q).2,h)} at hit
  rcases Finset.mem_insert.mp hit with first|second
  · obtain rfl := congrArg Prod.fst first
    exact ⟨_,distinct,rfl⟩
  · obtain rfl := congrArg Prod.fst (Finset.mem_singleton.mp second)
    exact ⟨_,distinct.symm,Finset.pair_comm ..⟩

theorem clean_rich_dedication {i j : BlockId D} {H : LinClause Var}
    (a : CleanSpine D nd i H) (b : CleanSpine D nd j H)
    (rich : (blockCenter D nd i).1∈uniqueRich D nd (blockCenter D nd i).2)
    (single : (centerIds D nd (blockCenter D nd j).2 (blockCenter D nd j).1).card=1) : i=j := by
  classical
  let c := blockCenter D nd i
  let d := blockCenter D nd j
  obtain ⟨q,k,diff,eq,ek⟩ := two_at_center D nd rich
  obtain ⟨u,eu⟩ := at_least_one_at_home D nd j
  obtain ⟨x,cx,fx⟩ := other_bird c.2 c.1 q (center_hits D nd i _ eq)
  obtain ⟨y,cy,fy⟩ := other_bird c.2 c.1 k (center_hits D nd i _ ek)
  have xy : x≠y := by
    intro same
    have equalE := fx.trans ((same.symm ▸ fy).symm)
    have inj := (show ∀ h : Fin 4, Function.Injective (fun j : Fin 10 => critEdge (h,j)) by decide) c.2
    exact diff (inj equalE)
  have positive (q : Fin 10) (edge : critEdge (c.2,q)∈MarkedCover.edges (blockAt D i))
      (x : Fin 5) (ne : c.1≠x) (shape : critEdge (c.2,q)={c,(x,c.2)}) : (({(x,c.2)} : Finset Var),true)∈H := by
    apply a.path.fresh_satellite c (x,c.2) (fun x => ne (congrArg Prod.fst x)) a.centerAbsent
    obtain ⟨e,em,ex⟩ := (a.actualEdges _).1 edge
    exact ⟨e,em,ex.symm.trans shape⟩
  obtain ⟨e,em,es⟩ := (b.actualEdges _).1 eu
  have same : d.2=c.2 := rich_and_single_same_hole a.path b.path (c.2,q) (c.2,k) (d.2,u) rfl a.localHole b.localHole
    (a.owns _ eq) (a.owns _ ek) (b.owns _ eu) c.1 x y cx cy xy fx fy (positive q eq x cx fx) (positive k ek y cy fy) ⟨e,em,es.symm⟩
  by_cases equal : c=d
  · exact same_single_center D nd single equal
  · have different : d.1≠c.1 := fun ex => equal (Prod.ext ex same).symm
    obtain ⟨w,form⟩ := RowOwners.named_pair c d.1 different
    have dc : (d.1,c.2)=d := Prod.ext rfl same.symm
    have both : critEdge w={c,d} := by rw [dc] at form; exact form
    have assignment := center_hits D nd (placement D nd w) _ (placed D nd w)
    rw [both] at assignment
    apply False.elim (distinct_unique_centers a.path b.path c d equal a.centerAbsent b.centerAbsent ?_)
    rcases Finset.mem_insert.mp assignment with atI|atJ
    · have id := same_single_center D nd (Finset.mem_filter.mp rich).2 atI
      have mem := placed D nd w
      rw [id] at mem
      obtain ⟨edge,member,shape⟩ := (a.actualEdges _).1 mem
      exact Or.inl ⟨edge,member,shape.symm.trans both⟩
    · have id := same_single_center D nd single (Finset.mem_singleton.mp atJ)
      have mem := placed D nd w
      rw [id] at mem
      obtain ⟨edge,member,shape⟩ := (b.actualEdges _).1 mem
      exact Or.inr ⟨edge,member,shape.symm.trans both⟩

#print axioms clean_rich_dedication
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

include nd in
theorem block_nonempty_fee (i : BlockId D) : 1≤localTokens (blockAt D i) := by
  have actual : blockAt D i∈realBlocks D := List.getElem_mem _
  obtain ⟨ok,paths,_⟩ := real_good D nd _ actual
  obtain ⟨gs,cap,cover,_⟩ := Grants.make_plan _ ok paths
  obtain ⟨e,em⟩ := at_least_one_at_home D nd i
  obtain ⟨g,gm,_⟩ := cover _ em
  have member_le (xs : List Group) (z : Group) (m : z∈xs) : z.charge≤(xs.map Group.charge).sum := by
    induction xs with
    | nil => simp at m
    | cons a xs ih =>
      change _≤a.charge+(xs.map Group.charge).sum
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have h := ih m; omega
  have fee := member_le gs g gm
  have one := g.nonempty
  change _≤localTokens (blockAt D i) at cap
  omega

noncomputable def richIds := (Finset.univ : Finset (BlockId D)).filter
  (fun i => (blockCenter D nd i).1∈uniqueRich D nd (blockCenter D nd i).2)

noncomputable def cleanIds := (richIds D nd).filter (fun i => localTokens (blockAt D i)=1 ∧
    outerWeak (blockAt D i)=0 ∧ (∃ H,H∈users (blockAt D i)))

theorem richId_count : 28≤(realBlocks D).length+(richIds D nd).card := by
  classical
  let U (h : Fin 4) := uniqueRich D nd h
  have each (h : Fin 4) : (U h).card ≤ ((richIds D nd).filter (fun i => (blockCenter D nd i).2=h)).card := by
    have covers (b : Fin 5) (bm : b∈U h) : ∃ i∈(richIds D nd).filter (fun i => (blockCenter D nd i).2=h),
        (blockCenter D nd i).1=b := by
      obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0<(centerIds D nd h b).card by rw [(Finset.mem_filter.mp bm).2]; decide)
      have eq := (centerIds_iff D nd).1 m
      exact ⟨i,by simpa [richIds,eq,U] using bm,congrArg Prod.fst eq⟩
    have sub : U h⊆(((richIds D nd).filter (fun i => (blockCenter D nd i).2=h)).image (fun i => (blockCenter D nd i).1)) := by
      intro b bm
      exact Finset.mem_image.mpr (covers b bm)
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun h _ => each h)
  rw [fibers_total] at sum
  exact (real_unique_rich_count D nd).trans (Nat.add_le_add_left sum _)

theorem rich_no_bare (i : BlockId D) (m : i∈richIds D nd) : bare (blockAt D i)=0 := by
  have rich := (Finset.mem_filter.mp m).2
  obtain ⟨q,k,ne,atQ,atK⟩ := two_at_center D nd rich
  cases e : blockAt D i with
  | edge b E =>
    rw [e] at atQ atK
    cases b with
    | false => simp [MarkedCover.edges] at atQ
    | true =>
      have a := Finset.mem_singleton.mp atQ
      have b := Finset.mem_singleton.mp atK
      have inj := (show ∀ h : Fin 4,Function.Injective (fun j : Fin 10 => critEdge (h,j)) by decide) (blockCenter D nd i).2
      exact (ne (inj (a.trans b.symm))).elim
  | other _ _ => rfl
  | weak _ _ => rfl
  | res _ _ _ => rfl

theorem rich_lower_charge :
    28≤(∑ i : BlockId D,localTokens (blockAt D i))+(cleanIds D nd).card+
      (∑ i : BlockId D,outerWeak (blockAt D i))+
      (∑ i : BlockId D,rawWeakCount isCollision (blockAt D i)) := by
  classical
  have each (i : BlockId D) : 1+(if i∈richIds D nd then 1 else 0) ≤ localTokens (blockAt D i)+
      (if i∈cleanIds D nd then 1 else 0)+outerWeak (blockAt D i)+rawWeakCount isCollision (blockAt D i) := by
    have nonemptyFee := block_nonempty_fee D nd i
    by_cases r : i∈richIds D nd
    · rw [if_pos r]
      by_cases c : i∈cleanIds D nd
      · rw [if_pos c]; omega
      · rw [if_neg c]
        by_contra! small
        have fee : localTokens (blockAt D i)=1 := by omega
        have dry : outerWeak (blockAt D i)=0 := by omega
        have zero : rawWeakCount isCollision (blockAt D i)=0 := by omega
        have split := cost_split isCollision (blockAt D i)
        rw [portal_len] at split
        have fee0 := fee
        unfold localTokens at fee
        rw [rich_no_bare D nd i r] at fee
        have pos : 0<(users (blockAt D i)).length := by omega
        exact c (Finset.mem_filter.mpr ⟨r,fee0,dry,List.length_pos_iff_exists_mem.mp pos⟩)
    · rw [if_neg r]; omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (BlockId D))) (fun i _ => each i)
  simp only [Finset.sum_add_distrib] at sum
  have indicator (A : Finset (BlockId D)) : (∑ i : BlockId D,if i∈A then 1 else 0)=A.card := by
    rw [←Finset.sum_filter]; simp
  rw [indicator,indicator] at sum
  have n : (∑ _ : BlockId D,1)=(realBlocks D).length := by simp [BlockId]
  rw [n] at sum
  exact (richId_count D nd).trans sum

#print axioms rich_lower_charge
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

noncomputable def repeatFee (i : BlockId D) := if (centerIds D nd (blockCenter D nd i).2 (blockCenter D nd i).1).card=1 then 0 else 1

theorem duplicate_center_slots :
    (∑ i : BlockId D,repeatFee D nd i)+32≤2*(realBlocks D).length := by
  classical
  let I := (Finset.univ : Finset (BlockId D))
  let c := blockCenter D nd
  let X := I.image c
  let fiber (x : Var) := I.filter (fun i => c i=x)
  have centers : 16≤X.card := Grants.at_least_sixteen X (fun w => ⟨c (placement D nd w),
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,center_hits D nd _ _ (placed D nd w)⟩)
  have feq (x : Var) : fiber x=centerIds D nd x.2 x.1 := by
    ext i
    simp [fiber,I,c,centerIds_iff]
  have lean (x : Var) (xm : x∈X) : (∑ i∈fiber x,repeatFee D nd i)+2≤2*(fiber x).card := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp xm
    have mem : i∈fiber x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    have pos := Finset.card_pos.mpr ⟨_,mem⟩
    by_cases one : (fiber x).card=1
    · have zero := Finset.sum_eq_zero (s:=fiber x) (f:=repeatFee D nd) (fun j jmem => by
        have same : c j=x := (Finset.mem_filter.mp jmem).2
        change (if (centerIds D nd (c j).2 (c j).1).card=1 then 0 else 1)=0
        rw [same,←feq,one,if_pos rfl])
      omega
    · have lim : (∑ j∈fiber x,repeatFee D nd j)≤(fiber x).card := by
        simpa using Finset.sum_le_sum (s:=fiber x) (f:=repeatFee D nd) (g:=fun _ => 1) (fun j _ => by unfold repeatFee; split <;> decide)
      omega
  have all (w : BlockId D→Nat) : (∑ x∈X,∑ i∈fiber x,w i)=∑ i∈I,w i :=
    Finset.sum_fiberwise_of_maps_to (s:=I) (t:=X) (g:=c) (f:=w) (fun j m => Finset.mem_image.mpr ⟨j,m,rfl⟩)
  have sum := Finset.sum_le_sum (s:=X) lean
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,all,Finset.sum_const,smul_eq_mul] at sum
  have N := all (fun _ => 1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at N
  have len : I.card=(realBlocks D).length := by simp [I,BlockId]
  rw [len] at N
  change (∑ i : BlockId D,repeatFee D nd i)+X.card*2≤2*(∑ x∈X,(fiber x).card) at sum
  omega

#print axioms duplicate_center_slots
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MarkedCover.UniversalGroups
open MarkedCover.HolePivots MultiCut SemanticNormal
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

theorem origin_exists (i : cleanIds D nd) :
    ∃ j∈sharedNodes D,line (t:=t) j∈users (blockAt D i.val) := by
  obtain ⟨_,_,_,H,hm⟩ := Finset.mem_filter.mp i.property
  obtain ⟨j,jm,eq⟩ := origin_of_block_user D _ (List.getElem_mem _) H hm
  exact ⟨j,jm,eq.symm ▸ hm⟩

noncomputable def donor (i : cleanIds D nd) := Classical.choose (origin_exists D nd i)
theorem donor_shared (i : cleanIds D nd) : donor D nd i∈sharedNodes D := (Classical.choose_spec (origin_exists D nd i)).1
theorem donor_used (i : cleanIds D nd) : line (t:=t) (donor D nd i)∈users (blockAt D i.val) := (Classical.choose_spec (origin_exists D nd i)).2

theorem donor_clean (sat : Saturated D) (i : cleanIds D nd) :
    Nonempty (CleanSpine D nd i.val (line (t:=t) (donor D nd i))) := by
  obtain ⟨_,one,dry,_⟩ := Finset.mem_filter.mp i.property
  exact clean_spine D nd sat (saturated_no_raw_share D sat) i.val _ (donor_used D nd i) one dry

theorem donor_injective (sat : Saturated D) : Function.Injective (donor D nd) := by
  intro i j eq
  obtain ⟨si⟩ := donor_clean D nd sat i
  obtain ⟨sj⟩ := donor_clean D nd sat j
  rw [←eq] at sj
  have iRich := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  have jRich := (Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1).2
  exact Subtype.ext (clean_rich_dedication D nd si sj iRich (Finset.mem_filter.mp jRich).2)

theorem donors_not_row (sat : Saturated D) (i : cleanIds D nd) (b : Fin 5) {s o : Fin t.length}
    (row : t[s.val]=.ax (GadgetTree.rowClause b)) (own : RowOwners.ToCut D s o) : donor D nd i≠o := by
  intro same
  obtain ⟨sp⟩ := donor_clean D nd sat i
  rw [same] at sp
  let c := blockCenter D nd i.val
  have rich := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  obtain ⟨q,k,different,emq,emk⟩ := two_at_center D nd rich
  have every (e : Fin 10) (m : critEdge (c.2,e)∈MarkedCover.edges (blockAt D i.val)) :
      critEdge (c.2,e)={c,(b,c.2)} := by
    obtain ⟨x,ne,shape⟩ := other_bird c.2 c.1 e (center_hits D nd i.val _ m)
    obtain ⟨p,pm,eq⟩ := (sp.actualEdges _).1 m
    have pos := sp.path.fresh_satellite c (x,c.2) (fun ex => ne (congrArg Prod.fst ex)) sp.centerAbsent ⟨p,pm,eq.symm.trans shape⟩
    have xb : x=b := (RowOwners.owner_units D nd b row own (x,c.2)).2 pos
    simpa [xb] using shape
  have inj := (show ∀ h : Fin 4,Function.Injective (fun j : Fin 10 => critEdge (h,j)) by decide) c.2
  exact different (inj ((every q emq).trans (every k emk).symm))

private theorem donorLabel_inj (sat : Saturated D) : Function.Injective (fun i : cleanIds D nd => line (t:=t) (donor D nd i)) := by
  intro i j eq
  apply donor_injective D nd sat
  apply Fin.ext
  apply (nd.getElem_inj_iff (hi:=by simpa using (donor D nd i).isLt) (hj:=by simpa using (donor D nd j).isLt)).mp
  simpa only [List.getElem_map] using eq

theorem counts_le_len {α β : Type} [Fintype α] [DecidableEq β] (f : α→β)
    (inject : Function.Injective f) (xs : List β) : (∑ i : α,xs.count (f i))≤xs.length := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases exists_ : ∃ i,f i=x
    · obtain ⟨j,rfl⟩ := exists_
      have eq (k : α) : f j=f k ↔ k=j := ⟨fun h => (inject h).symm,fun h => h ▸ rfl⟩
      have each (k : α) : (f j::xs).count (f k)=xs.count (f k)+(if k=j then 1 else 0) := by
        by_cases h : k=j <;> simp [List.count_cons,eq,h,beq_iff_eq,eq_comm]
      simp_rw [each]
      simp [Finset.sum_add_distrib] at *
      omega
    · have each (k : α) : (x::xs).count (f k)=xs.count (f k) := by
        have ne : x≠f k := fun eq => exists_ ⟨k,eq.symm⟩
        simp [List.count_cons,ne,Ne.symm ne,beq_iff_eq]
      simp_rw [each]
      simpa using ih.trans (Nat.le_succ _)

theorem block_outlet_cap (sat : Saturated D) (j : BlockId D) :
    (∑ i : cleanIds D nd,(users (blockAt D j)).count (line (t:=t) (donor D nd i))) ≤
    (if j∈cleanIds D nd then 1 else 0)+2*(localTokens (blockAt D j)-1)+repeatFee D nd j+outerWeak (blockAt D j) := by
  classical
  let B := blockAt D j
  let hits := ∑ i : cleanIds D nd,(users B).count (line (t:=t) (donor D nd i))
  have total : hits≤(users B).length := counts_le_len _ (donorLabel_inj D nd sat) (users B)
  change hits≤(if j∈cleanIds D nd then 1 else 0)+2*(localTokens B-1)+repeatFee D nd j+outerWeak B
  have split := cost_split isCollision B
  rw [portal_len] at split
  have budget : (users B).length≤localTokens B := by unfold localTokens; omega
  have pos := block_nonempty_fee D nd j
  change 1≤localTokens B at pos
  by_cases one : localTokens B=1
  · by_cases dry : outerWeak B=0
    · by_cases uni : (centerIds D nd (blockCenter D nd j).2 (blockCenter D nd j).1).card=1
      · by_cases c : j∈cleanIds D nd
        · simp only [if_pos c]; change hits≤1+2*(localTokens B-1)+_+outerWeak B; omega
        · have absent (i : cleanIds D nd) : line (t:=t) (donor D nd i)∉users B := by
            intro use
            obtain ⟨sp⟩ := donor_clean D nd sat i
            obtain ⟨jp⟩ := clean_spine D nd sat (saturated_no_raw_share D sat) j _ use one dry
            have rich := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
            exact c ((clean_rich_dedication D nd sp jp rich uni) ▸ i.property)
          have zero := Finset.sum_eq_zero (s:=(Finset.univ : Finset (cleanIds D nd))) (fun i _ => List.count_eq_zero.mpr (absent i))
          exact zero.le.trans (Nat.zero_le _)
      · have rf : repeatFee D nd j=1 := by simp [repeatFee,uni]
        change hits≤_+2*(localTokens B-1)+repeatFee D nd j+outerWeak B
        omega
    · change hits≤_+2*(localTokens B-1)+repeatFee D nd j+outerWeak B
      omega
  · change hits≤_+2*(localTokens B-1)+repeatFee D nd j+outerWeak B
    omega

#print axioms block_outlet_cap
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots



namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MarkedCover.UniversalGroups
open MarkedCover.HolePivots MultiCut RowOwners
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

private theorem sum_numeric {c p g n rem slack spare hits repeatFees weak : Nat}
    (rowBudget : p+spare≤slack) (supply : c*2≤spare+hits)
    (cap : hits≤c+2*rem+repeatFees+weak) (repeats : repeatFees+32≤2*g)
    (balance : rem+g=n) : c+p+32≤slack+2*n+weak := by omega

theorem second_sum (sat : Saturated D) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (GadgetTree.rowClause b)) (owns : ∀ b,ToCut D (s b) (o b)) :
    (cleanIds D nd).card+(otherOwners D o).card+32 ≤ OwnerInventory.slack D+
      2*(∑ j : BlockId D,localTokens (blockAt D j))+(∑ j : BlockId D,outerWeak (blockAt D j)) := by
  classical
  let V := cleanIds D nd
  let f : V→Fin t.length := donor D nd
  let Q := otherOwners D o
  let R := Finset.univ.image f
  have inj : Function.Injective f := donor_injective D nd sat
  have qfacts (i : Fin t.length) (im : i∈Q) : i∈D.nodes ∧ 1≤OwnerInventory.paid D i := by
    obtain ⟨nr,mem⟩ := Finset.mem_erase.mp im
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
    have sh := (Finset.mem_insert.mp (owns b).end_is_cut).resolve_left nr
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2,row_owner_fee D nd (rows b) (owns b) sh⟩
  have split : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro j jr jq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp jr
    obtain ⟨b,_,eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp jq).2
    exact donors_not_row D nd sat i b (rows b) (owns b) eq.symm
  have live : R∪Q⊆D.nodes := by
    intro j jm
    rcases Finset.mem_union.mp jm with m|m
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (donor_shared D nd i)).1).2
    · exact (qfacts j m).1
  have inventory := OwnerInventory.inventory D nd (R∪Q) live
  rw [Finset.sum_union split] at inventory
  have qlower : Q.card≤∑ i∈Q,OwnerInventory.paid D i := by
    simpa using Finset.sum_le_sum (s:=Q) (f:=fun _ => 1) (fun i im => (qfacts i im).2)
  have rsum : (∑ j∈R,OwnerInventory.paid D j)=∑ i : V,OwnerInventory.paid D (f i) :=
    Finset.sum_image (fun _ _ _ _ x => inj x)
  rw [rsum] at inventory
  let naked (i : V) := ∑ c∈cuts D,targetWaste (line (t:=t) (f i)) (markedAt D Astra178.edges c)
  have nle := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (f:=naked) (g:=fun i => OwnerInventory.paid D (f i))
    (fun i _ => Nat.le_add_right _ _)
  let hit (i : V) (j : BlockId D) := (users (blockAt D j)).count (line (t:=t) (f i))
  have paid (i : V) : 2≤naked i+∑ j : BlockId D,hit i j := by
    have sh := donor_shared D nd i
    have all := shared_slot_account D nd (f i) sh (saturated_no_raw_share D sat (f i) sh)
    rw [full_cost_sum] at all
    have degree : 2≤D.outdegree (f i) := (Finset.mem_filter.mp sh).2
    exact degree.trans_eq all.symm
  have each := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun i _ => paid i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at each
  rw [Finset.sum_comm (s:=(Finset.univ : Finset V)) (t:=(Finset.univ : Finset (BlockId D)))] at each
  let tok (i : BlockId D) := localTokens (blockAt D i)
  let weak (i : BlockId D) := outerWeak (blockAt D i)
  have block := Finset.sum_le_sum (s:=(Finset.univ : Finset (BlockId D))) (fun j _ => block_outlet_cap D nd sat j)
  change (∑ j : BlockId D,∑ i : V,hit i j)≤∑ j : BlockId D,((if j∈V then 1 else 0)+2*(tok j-1)+repeatFee D nd j+weak j) at block
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at block
  have ind : (∑ j : BlockId D,if j∈V then 1 else 0)=V.card := by rw [←Finset.sum_filter]; simp
  rw [ind] at block
  have repeated :=  duplicate_center_slots D nd
  have add (j : BlockId D) : tok j-1+1=tok j := by have h := block_nonempty_fee D nd j; change 1≤tok j at h; omega
  have bal := Finset.sum_congr (s₁:=(Finset.univ : Finset (BlockId D))) rfl (fun j _ => add j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at bal
  have cardinal : Fintype.card (BlockId D)=(realBlocks D).length := by simp [BlockId]
  rw [cardinal] at bal
  change V.card+Q.card+32≤OwnerInventory.slack D+2*(∑ j : BlockId D,tok j)+(∑ j : BlockId D,weak j)
  apply sum_numeric (g:=(realBlocks D).length) (rem:=∑ j : BlockId D,(tok j-1))
    (spare:=∑ i : V,naked i) (hits:=∑ j : BlockId D,∑ i : V, hit i j)
    (repeatFees:=∑ j : BlockId D,repeatFee D nd j)
  · exact (Nat.add_le_add qlower nle).trans (by rw [Nat.add_comm]; exact inventory)
  · exact each
  · exact block
  · exact repeated
  · exact bal

#print axioms second_sum
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots




namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MarkedCover.RichInventory MultiCut ExactStar CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def rawFeeVal : PieceVal raw t where
  val p := rawWeakCount isCollision (marked Astra178.edges p)
  raw _ := 0
  portal _ := 0
  weakening C _ := if isCollision C then 1 else 0
  atRaw i C e cm := by
    change rawWeakCount isCollision (classifyLeaf Astra178.edges true C)=0
    rcases classifyLeaf_spec Astra178.edges true C with ⟨E,m,eq,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atPortal i := by
    change rawWeakCount isCollision (classifyLeaf Astra178.edges false (line i))=0
    rcases classifyLeaf_spec Astra178.edges false (line (t:=t) i) with ⟨E,m,eq,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atWeak := by
    intro C B p sound
    change rawWeakCount isCollision (.weak B (marked Astra178.edges p))=_
    simp [rawWeakCount,marked_out,Nat.add_comm]
  atRes := by intro C B f l r; rw [marked_fromRes]; rfl
  atRelabel := by intro C B eq p; rfl

theorem block_raw_fee (tr : T Var) :
    ((blocks tr).map (rawWeakCount isCollision)).sum≤rawWeakCount isCollision tr := by
  induction tr with
  | edge b E => cases b <;> simp [blocks,rawWeakCount]
  | other b C => simp [blocks,rawWeakCount]
  | weak C t ih => change _≤rawWeakCount isCollision t+_; exact ih.trans (Nat.le_add_right _ _)
  | res f l r il ir =>
    cases hp : pending l <;> simp [blocks,hp,rawWeakCount] <;> omega

theorem active_le_full (v : Action Var→Nat) : (∑ i∈D.nodes,v t[i.val])≤total t v := by
  rw [total,full_cost_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem raw_block_sum : (∑ i : BlockId D,rawWeakCount isCollision (blockAt D i))≤total t (rawWeak RawEdges) := by
  classical
  let v := rawFeeVal (t:=t)
  let m (i : Fin t.length) := v.val (pieceAt D i)
  have bal (i : Fin t.length) (_ : i∈D.nodes) : m i=rawWeak RawEdges t[i.val]+
      ∑ s∈t[i.val].validSlots,if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s)) := by
    have eq := v.component_balance D (cuts D) i
    have lc : v.localCost t[i.val]=rawWeak RawEdges t[i.val] := by
      cases e : t[i.val] with
      | ax C => rfl
      | res A B f => rfl
      | weak C B =>
        change (if decide (C∈Astra178.edges.image edgeClause) then 1 else 0)=(if C∈RawEdges then 1 else 0)
        rw [show Astra178.edges.image edgeClause=RawEdges by rfl]
        by_cases m : C∈RawEdges <;> simp [m]
    rw [lc] at eq
    exact eq
  have total_ := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
    (fun i => rawWeak RawEdges t[i.val]) bal
  apply le_trans _ (active_le_full D (rawWeak RawEdges))
  rw [←total_]
  change (∑ i : Fin (realBlocks D).length,rawWeakCount isCollision (realBlocks D)[i.val])≤_
  rw [←full_cost_sum,realBlocks,list_sum_flat,sum_list_nodes]
  exact Finset.sum_le_sum (fun i _ => block_raw_fee (markedAt D Astra178.edges i))

theorem tokens_with_slack (nd : (t.map Action.output).Nodup) :
    (∑ i : BlockId D,localTokens (blockAt D i))+OwnerInventory.slack D≤total t (rawWeak RawEdges)+2*dagReuseExcess D := by
  classical
  have fees := real_fees D nd
  rw [full_cost_sum] at fees
  change (∑ i : BlockId D,localTokens (blockAt D i))+_≤forestCost D at fees
  have cost := actual_cost_funded D nd
  let fee (j : Fin t.length) := if t[j.val].output∈RawEdges then 1 else D.outdegree j
  change forestCost D≤_+∑ j∈sharedNodes D,fee j at cost
  have compare (k : Fin t.length) (km : k∈D.nodes) :
      (if k∈sharedNodes D then fee k else 0)+(D.outdegree k-2)≤2*(D.outdegree k-1) := by
    by_cases sh : k∈sharedNodes D
    · have lo := (Finset.mem_filter.mp sh).2
      rw [if_pos sh]
      unfold fee; split <;> omega
    · have low : D.outdegree k≤1 := by
        by_cases root : k=D.root
        · subst k; simp [trace_dag_root_outdegree_zero]
        · exact (nonshared_degree_one D km root sh).le
      rw [if_neg sh]; omega
  have sum := Finset.sum_le_sum (s:=D.nodes) compare
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter] at sum
  have subs : (D.nodes.filter (fun i => i∈sharedNodes D))=sharedNodes D := by
    ext i
    exact ⟨fun m => (Finset.mem_filter.mp m).2,fun m => Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2,m⟩⟩
  rw [subs] at sum
  have root : D.root∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have erase := Finset.sum_erase_add D.nodes (fun j => D.outdegree j-1) root
  rw [trace_dag_root_outdegree_zero] at erase
  have ex : (∑ j∈D.nodes,(D.outdegree j-1))=dagReuseExcess D := by simpa [dagReuseExcess] using erase.symm
  rw [ex] at sum
  have paid := active_le_full D (rawWeak RawEdges)
  unfold OwnerInventory.slack
  omega

#print axioms tokens_with_slack
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots

namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover MarkedCover.RichInventory MultiCut ExactStar CollisionCount RowOwners GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

include nd in
theorem second_slot_budget (sat : Saturated D) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b)) :
    (otherOwners D o).card+2*freeWeak D+60+2*OwnerInventory.slack D ≤
      6*dagReuseExcess D+2*total t (rawWeak RawEdges)+2*total t Action.weakCost := by
  have lo := rich_lower_charge D nd
  have hi := second_sum D nd sat s o rows owns
  have raw := raw_block_sum D
  have fee := tokens_with_slack D nd
  have outer := real_weak_partition D
  rw [full_cost_sum] at outer
  change (∑ j : BlockId D,outerWeak (blockAt D j))+freeWeak D= _ at outer
  have le := active_le_full D outsideWeak
  have split := weak_partition t
  omega

include nd in
theorem minimal_forces_two (sat : Saturated D) (short : t.length≤103)
    (cases_ : (total t Action.weakCost=5 ∧ total t (rawWeak RawEdges)=2) ∨
              (total t Action.weakCost=6 ∧ total t (rawWeak RawEdges)=4)) :
    ∃ s o : Fin 5→Fin t.length,(∀ b,t[(s b).val]=.ax (rowClause b)) ∧ (∀ b,ToCut D (s b) (o b)) ∧
      (otherOwners D o).card=2 ∧ freeWeak D=0 := by
  classical
  have occ := every_raw_axiom_active D essential
  obtain ⟨s,o,b,d,rows,owns,bsh,dsh,ne⟩ := two_owners D nd occ
  have budget := second_slot_budget D nd sat s o rows owns
  have lower := three_star_tokens D nd occ
  have full := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at full
  have member (b : Fin 5) (sh : o b∈sharedNodes D) : o b∈otherOwners D o :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).1,
      Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
  have two := Finset.one_lt_card.mpr ⟨_,member b bsh,_,member d dsh,ne⟩
  exact ⟨s,o,rows,owns,by rcases cases_ with h|h <;> omega,by rcases cases_ with h|h <;> omega⟩

#print axioms second_slot_budget
#print axioms minimal_forces_two
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity MarkedCover.UniversalGroups RowOwners Missing CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem retainedCells_subset (t : List (Action Var)) : retainedCells t⊆unitCells (retained t) := by
  classical
  intro v vm
  obtain ⟨i,A,B,eq,na,nb⟩ := (Finset.mem_filter.mp vm).2
  rw [(unit_occurrences t).2]
  apply mem_collect.mpr
  refine ⟨t[i.val],List.getElem_mem _,?_⟩
  rw [eq]
  have h : ¬(universal A ∨ universal B) := fun z => z.elim na nb
  simp [unitAt,h]

theorem collisionWeakNodes_le (t : List (Action Var)) :
    (collisionWeakNodes t).card≤total t (rawWeak ExactStar.RawEdges) := by
  classical
  unfold total
  rw [full_cost_sum]
  calc
    (collisionWeakNodes t).card = ∑ i : Fin t.length,if collisionWeakAt (t:=t) i then 1 else 0 := by
      rw [←Finset.sum_filter]
      simp [collisionWeakNodes]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      by_cases yes : collisionWeakAt (t:=t) i
      · obtain ⟨w,B,eq⟩ := yes
        have m : edgeRaw (critEdge w)∈ExactStar.RawEdges := Finset.mem_image.mpr ⟨_,crit_edge_mem_edges w,rfl⟩
        simp [if_pos (show collisionWeakAt (t:=t) i from ⟨w,B,eq⟩),eq,rawWeak,m]
      · simp [yes])

theorem lost_cost (nd : (t.map Action.output).Nodup) (sat : Saturated D)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (GadgetTree.rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) (few : (otherOwners D o).card≤2) (noWeak : freeWeak D=0) :
    16+(otherForms (retained t)).length≤(retained t).length+total t (rawWeak ExactStar.RawEdges) := by
  have a := sixteen_with_donors D nd sat s o rows owns few noWeak
  have b := Finset.card_le_card (retainedCells_subset t)
  have c := collisionWeakNodes_le t
  have d := split_forms_cost (retained t)
  omega

#print axioms lost_cost
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots




namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots
open PEqualNP.ProofComplexity ExactStar CollisionCount Missing
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)

include D nd in
theorem exclude_minimal_raw (short : t.length≤103)
    (cases_ : ((otherForms (retained t)).length=2 ∧ total t Action.weakCost=5 ∧ total t (rawWeak RawEdges)=2) ∨
              ((otherForms (retained t)).length=3 ∧ total t Action.weakCost=6 ∧ total t (rawWeak RawEdges)=4)) : False := by
  have sat : Saturated D := saturated_universal_nodes D short (by
    rcases cases_ with h|h
    · exact Or.inl ⟨h.1.le,h.2.1.ge⟩
    · exact Or.inr ⟨h.1.le,h.2.1.ge⟩)
  obtain ⟨s,o,rows,owns,few,dry⟩ := minimal_forces_two D nd sat short (cases_.imp And.right And.right)
  have lost := lost_cost D nd sat s o rows owns few.le dry
  have budget := retained_with_universal_flow D
  rcases cases_ with h|h <;> omega

#print axioms exclude_minimal_raw
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots


