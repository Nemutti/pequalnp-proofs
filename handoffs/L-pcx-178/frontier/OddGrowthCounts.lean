import OddRowGrowth
-- ab558a79ecfb9b7e31e6451f609147073ff28eb5ee157b3804af8e354aa66db8
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

/-- Four size-four invoices, each meeting the other three at at most one
point, and no point charged to three invoices, require fourteen distinct points. -/
theorem matching_union_lower {α : Type} [DecidableEq α] {n : Nat} (S : Fin n→Finset α)
    (large : ∀ b,4≤(S b).card)
    (atMostTwo : ∀ i, (Finset.univ.filter (fun b => i∈S b)).card≤2)
    (paired : ∀ b,((S b).filter (fun i => ∃ c : Fin n,c≠b ∧ i∈S c)).card≤1) :
    7*n≤2*(Finset.univ.biUnion S).card := by
  classical
  let U := Finset.univ.biUnion S
  let owner (i : α) := Finset.univ.filter (fun b => i∈S b)
  let pairs := U.filter (fun i => (owner i).card=2)
  have tally (V : Finset α) :
      ∑ b : Fin n,(V.filter (fun i => i∈S b)).card=∑ i∈V,(owner i).card := by
    simp only [owner,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  have shared (b : Fin n) : (pairs.filter (fun i => i∈S b)).card≤1 := by
    apply (Finset.card_le_card (t:=((S b).filter (fun i => ∃ c : Fin n,c≠b ∧ i∈S c))) ?_).trans (paired b)
    intro i im
    obtain ⟨pair,own⟩ := Finset.mem_filter.mp im
    have two := (Finset.mem_filter.mp pair).2
    have yes : 1<(owner i).card := by omega
    obtain ⟨c,cm,d,dm,ne⟩ := Finset.one_lt_card.mp yes
    refine Finset.mem_filter.mpr ⟨own,?_⟩
    by_cases cb : c=b
    · exact ⟨d,fun eq => ne (cb.trans eq.symm),(Finset.mem_filter.mp dm).2⟩
    · exact ⟨c,cb,(Finset.mem_filter.mp cm).2⟩
  have p : pairs.card*2≤n := by
    have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun b _ => shared b)
    rw [tally] at hh
    calc
      pairs.card*2 = ∑ i∈pairs,2 := by simp
      _ = ∑ i∈pairs,(owner i).card := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2.symm)
      _ ≤ n := by simpa using hh
  have sub (b : Fin n) : U.filter (fun i => i∈S b)=S b := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,h⟩,h⟩⟩
  have lower : n*4≤∑ i∈U,(owner i).card := by
    rw [←tally]
    simpa only [sub,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun b _ => large b))
  have upper : (∑ i∈U,(owner i).card)≤U.card+pairs.card := by
    calc
      _ ≤ ∑ i∈U,(1 + if (owner i).card=2 then 1 else 0) := Finset.sum_le_sum (fun i _ => by
        have h := atMostTwo i
        change (owner i).card≤2 at h
        split <;> omega)
      _ = _ := by simp [pairs,Finset.sum_add_distrib,←Finset.sum_filter]
  change 7*n≤2*U.card
  omega

theorem four_union_four {α : Type} [DecidableEq α] (S : Fin 4→Finset α)
    (large : ∀ b,4≤(S b).card)
    (atMostTwo : ∀ i,(Finset.univ.filter (fun b => i∈S b)).card≤2)
    (paired : ∀ b,((S b).filter (fun i => ∃ c : Fin 4,c≠b ∧ i∈S c)).card≤1) :
    14≤(Finset.univ.biUnion S).card := by
  have bound := matching_union_lower S large atMostTwo paired
  omega

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners



namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover GadgetTree
variable {n : Nat} {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem charge_slots (nd : (t.map Action.output).Nodup) (B : Fin n→Fin 5) (inj : Function.Injective B)
    (s : Fin n→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause (B b)))
    (S : Fin n→Finset (Fin t.length)) (charged : ∀ b i,i∈S b → Grows D (B b) (s b) i) (i : Fin t.length) :
    (Finset.univ.filter (fun b => i∈S b)).card≤2 := by
  classical
  let X := Finset.univ.filter (fun b => i∈S b)
  have chooseSlot (b : Fin n) (h : b∈X) :
      ∃ a : InputSlot, (i,a)∈D.slotSet ∧
        FalsePath.Forced (validSlotUse D) (s b) (D.slotTarget (i,a)) ∧
        rowSize (t:=t) (B b) (D.slotTarget (i,a)) < rowSize (t:=t) (B b) i := by
    obtain ⟨j,p,_,⟨a,am,eq⟩,grow⟩ := charged b i (Finset.mem_filter.mp h).2
    exact ⟨a,am,eq.symm ▸ p,eq.symm ▸ grow⟩
  let a (b : Fin n) := if h : b∈X then (chooseSlot b h).choose else InputSlot.weak
  have chosen (b : Fin n) (m : b∈X) : (i,a b)∈D.slotSet ∧
      FalsePath.Forced (validSlotUse D) (s b) (D.slotTarget (i,a b)) ∧
      rowSize (t:=t) (B b) (D.slotTarget (i,a b)) < rowSize (t:=t) (B b) i := by
    simpa [a,m] using (chooseSlot b m).choose_spec
  have one : Set.InjOn a X := by
    intro b bm c cm eq
    by_contra diff
    have l := chosen b bm
    have r := chosen c cm
    rw [←eq] at r
    have full := double_owner_16 D nd _ _ (fun h => diff (inj h)) (rows b) (rows c) l.2.1 r.2.1
    change rowSize (t:=t) (B b) (D.slotTarget (i,a b))=16 at full
    have cap := Finset.card_le_univ (rowPatterns (B b) columnFrame (line (t:=t) i))
    change rowSize (t:=t) (B b) i≤Fintype.card (Fin 4→Bool) at cap
    have n : Fintype.card (Fin 4→Bool)=16 := by decide
    omega
  have subset : X.image a ⊆ t[i.val].validSlots := by
    intro q qm
    obtain ⟨b,bm,rfl⟩ := Finset.mem_image.mp qm
    have both : i∈D.nodes ∧ a b∈t[i.val].validSlots := by
      simpa [TraceDAG.slotSet] using (chosen b bm).1
    exact both.2
  have bound := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn one,Action.validSlots_card] at bound
  have small : t[i.val].inputs.length≤2 := by cases t[i.val] <;> simp [Action.inputs]
  exact bound.trans small

theorem charge_matching (nd : (t.map Action.output).Nodup) (B : Fin n→Fin 5) (inj : Function.Injective B)
    (s : Fin n→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause (B b)))
    (S : Fin n→Finset (Fin t.length)) (charged : ∀ b i,i∈S b → Grows D (B b) (s b) i) (b : Fin n) :
    ((S b).filter (fun i => ∃ c : Fin n,c≠b ∧ i∈S c)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ib,c,cb,ic⟩ := Finset.mem_filter.mp hi
  obtain ⟨jb,d,db,jd⟩ := Finset.mem_filter.mp hj
  apply Fin.ext
  apply Nat.le_antisymm
  · exact no_growth_after_join D nd _ _ (fun eq => cb (inj eq).symm) (rows b) (rows c)
      (grows_reached D (charged b i ib)) (grows_reached D (charged c i ic)) (charged b j jb)
  · exact no_growth_after_join D nd _ _ (fun eq => db (inj eq).symm) (rows b) (rows d)
      (grows_reached D (charged b j jb)) (grows_reached D (charged d j jd)) (charged b i ib)

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners




namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups GadgetTree PortalAffine Missing CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem odd_total (t : List (Action Var)) :
    total t oddStep+(otherForms (retained t)).length=(retained t).length+total t nonUnitStep := by
  classical
  induction t with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | ax C => simpa [total,oddStep,nonUnitStep,retained] using ih
    | weak C Q => simpa [total,oddStep,nonUnitStep,retained] using ih
    | res A B f =>
      by_cases z : universal A ∨ universal B <;> by_cases u : f.card=1 <;>
        have bz : (boardZ A ∨ boardZ B) ↔ (universal A ∨ universal B) := Iff.rfl <;>
        simp [total,oddStep,nonUnitStep,retained,otherForms,bz,z,u,List.filter_cons] at * <;> omega

theorem odd_four_lower (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (B : Fin 4→Fin 5) (inj : Function.Injective B) (s o : Fin 4→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause (B b))) (owns : ∀ b,ToCut D (s b) (o b))
    (full : ∀ b,rowSize (t:=t) (B b) (o b)=16) :
    14+(otherForms (retained t)).length≤(retained t).length+total t nonUnitStep := by
  classical
  choose S size pay using fun b => four_growths D nd sat (B b) (rows b) (owns b) (full b)
  let U := Finset.univ.biUnion S
  have large : 14≤U.card := four_union_four S size (charge_slots D nd B inj s rows S pay)
    (charge_matching D nd B inj s rows S pay)
  have cost (i : Fin t.length) (im : i∈U) : 1≤oddStep t[i.val] := by
    obtain ⟨b,_,bm⟩ := Finset.mem_biUnion.mp im
    obtain ⟨j,p,deg,edge,inc⟩ := pay b i bm
    have bound := fresh_pattern_step D nd sat (B b) (rows b) p deg edge
    change rowSize (t:=t) (B b) i≤(oddStep t[i.val]+1)*rowSize (t:=t) (B b) j at bound
    by_contra! zero
    have z : oddStep t[i.val]=0 := by omega
    simp [z] at bound
    omega
  have all : U.card≤total t oddStep := by
    unfold total
    rw [full_cost_sum]
    calc
      U.card = ∑ _∈U,1 := by simp
      _ ≤ ∑ i∈U,oddStep t[i.val] := Finset.sum_le_sum cost
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have total_ := odd_total t
  omega

theorem root_16 (b : Fin 5) : rowSize (t:=t) b D.root=16 := by
  classical
  obtain ⟨c,ne⟩ := (show ∀ b : Fin 5,∃ c : Fin 5,c≠b by decide) b
  have every (r : Fin 4→Bool) : r∈rowPatterns b columnFrame (line (t:=t) D.root) := by
    let d (h : Fin 4) := if r h then b else c
    refine (pattern_mem ..).mpr ⟨domainAt d,one_per_column _,?_,?_⟩
    · change ¬LinClauseSat _ t[D.root.val].output
      rw [D.rootEmpty]; simp [LinClauseSat]
    · funext h
      cases eq : r h <;> simp [rowOf,domainAt,d,eq,ne]
  change (rowPatterns b columnFrame (line (t:=t) D.root)).card=16
  rw [Finset.eq_univ_of_forall every]
  decide

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover GadgetTree Missing CollisionCount SecondSlots
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem lost_fourteen (nd : (t.map Action.output).Nodup) (sat : Saturated D)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) (lost : 4≤(lostBirds D o).card) :
    14+(otherForms (retained t)).length≤(retained t).length+total t nonUnitStep := by
  classical
  let L := lostBirds D o
  have many : 4≤Fintype.card L := by simpa [Fintype.card_coe,L] using lost
  let indexed (k : Fin 4) : L := (Fintype.equivFin L).symm (Fin.castLE many k)
  let B (k : Fin 4) : Fin 5 := (indexed k).val
  have inj : Function.Injective B := by
    intro j k eq
    have st : indexed j=indexed k := Subtype.ext eq
    have jj := (Fintype.equivFin L).symm.injective st
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card L) => x.val) jj)
  apply odd_four_lower D nd sat B inj (fun k => s (B k)) (fun k => o (B k)) (fun k => rows _) (fun k => owns _)
  intro k
  have member : B k∈lostBirds D o := (indexed k).property
  rcases (Finset.mem_filter.mp member).2 with root|⟨c,ne,eq⟩
  · rw [root]; exact root_16 D _
  · exact double_owner_16 D nd _ c ne.symm (rows _) (rows c) (owns _).forced (eq ▸ (owns c).forced)

theorem five_weak_four_lost (nd : (t.map Action.output).Nodup) (sat : Saturated D)
    (zero : (∅ : Guard)∈t.map Action.output) (short : t.length≤103)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) (lost : 4≤(lostBirds D o).card)
    (two : (otherForms (retained t)).length=2) (five : total t Action.weakCost=5) :
    total t nonUnitStep=3 ∧ total t (rawWeak ExactStar.RawEdges)=3 ∧ (retained t).length=13 := by
  have rank := lost_fourteen D nd sat s o rows owns lost
  have simple := (retained_size_facts ht zero).1
  have lower : 3≤total t nonUnitStep := by omega
  have star := ExactStar.fourth_amortized_length D nd
  have q := ExactStar.no_direct_le_raw_weak ht zero
  have bound : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+8 := by
    change 198+2*total t Action.weakCost≤2*t.length+ExactStar.noDirect t at star
    change ExactStar.noDirect t≤total t (rawWeak (edges.image encode)) at q
    omega
  have cap := pivot_budget_eight ht zero short bound lower
  change total t nonUnitStep≤4 ∧ _ ∧ _ ∧
    total t Action.weakCost - total t (rawWeak ExactStar.RawEdges)=2 ∧
    (total t nonUnitStep=4 → 6≤total t Action.weakCost ∧ _) ∧ _ at cap
  omega

#print axioms lost_fourteen
#print axioms five_weak_four_lost
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

