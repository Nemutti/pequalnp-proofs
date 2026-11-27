import OddGrowthCounts
-- 09516c77e0dc2ff6c447eab585601d6afc97f7debfd3d12b52f83d0bf7b1afe7
import UnqueriedFiber
-- f970119edc874b0075d69680ae2c6eff7e5b28d7e6d4ee96511240483a3804e4
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups GadgetTree Missing CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def oddNodes (t : List (Action Var)) : Finset (Fin t.length) := by
  classical exact Finset.univ.filter (fun i : Fin t.length => oddStep t[i.val]=1)

theorem odd_card (t : List (Action Var)) : (oddNodes t).card=total t oddStep := by
  classical
  unfold total
  rw [full_cost_sum]
  change (Finset.univ.filter (fun i : Fin t.length => oddStep t[i.val]=1)).card=_
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases e : t[i.val] <;> simp [oddStep] <;> split <;> simp_all

theorem growth_live (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (b : Fin 5) {s i : Fin t.length} (row : t[s.val]=.ax (rowClause b))
    (grow : Grows D b s i) : i∈oddNodes t := by
  classical
  obtain ⟨j,p,deg,edge,inc⟩ := grow
  have cap := fresh_pattern_step D nd sat b row p deg edge
  change rowSize (t:=t) b i≤(oddStep t[i.val]+1)*rowSize (t:=t) b j at cap
  have yes : oddStep t[i.val]≠0 := by intro zero; simp [zero] at cap; omega
  have size : oddStep t[i.val]≤1 := by cases e : t[i.val] <;> simp [oddStep] <;> split <;> omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem single_charge_bird (nd : (t.map Action.output).Nodup) (b : Fin 5)
    {s i : Fin t.length} (row : t[s.val]=.ax (rowClause b)) (grow : Grows D b s i)
    (v : Var) {A B : Missing.Guard} (act : t[i.val]=.res A B {v}) : v.1=b := by
  obtain ⟨j,path,_,edge,_⟩ := grow
  obtain ⟨q,input⟩ := slot_input_eq D edge
  have rule := rawRule ht t[i.val] (List.getElem_mem _)
  rw [act] at input rule
  cases q with
  | left =>
    have eq : A=line (t:=t) j := Option.some.inj input
    exact (prefix_no_negative D nd b row path v (by rw [←eq]; exact rule.1)).elim
  | right =>
    have eq : B=line (t:=t) j := Option.some.inj input
    exact prefix_unit_bird D nd b row path v (by rw [←eq]; exact rule.2)
  | weak => contradiction

theorem cell_node (t : List (Action Var)) (v : Var) (mem : v∈unitCells (retained t)) :
    ∃ i∈oddNodes t, ∃ A B,t[i.val]=.res A B {v} := by
  classical
  rw [(unit_occurrences t).2] at mem
  obtain ⟨e,et,vm⟩ := mem_collect.mp mem
  obtain ⟨idx,bound,atE⟩ := List.mem_iff_getElem.mp et
  let i : Fin t.length := ⟨idx,bound⟩
  have ie : t[i.val]=e := atE
  cases e with
  | ax C => simp [unitAt] at vm
  | weak A B => simp [unitAt] at vm
  | res A B f =>
    by_cases keep : ¬(universal A ∨ universal B) ∧ f.card=1
    · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp keep.2
      have same : v=w := by simpa [unitAt,keep] using vm
      subst w
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,A,B,ie⟩
      have no : ¬(boardZ A ∨ boardZ B) := keep.1
      simp [ie,oddStep,no]
    · simp only [unitAt,if_neg keep,Finset.notMem_empty] at vm

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners


namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover GadgetTree Missing CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem full_of_absent {fs gs} (pg : Missing.ProgramOn fs gs) (ready : ∃ C,Missing.Reg gs C ∧ ∀ d,Missing.bad C d)
    (two : (otherForms fs).length≤2) (e : Fin 5) (absent : ∀ h,(e,h)∉unitCells fs) :
    ∃ b : Fin 5,∀ h : Fin 4,(b,h)∈unitCells fs := by
  classical
  by_contra! missing
  let us := otherForms fs
  let f := us.getD 0 ∅
  let g := us.getD 1 ∅
  have bad := MissingPath4.unqueried_without_full (unitCells fs) f g e absent missing
  obtain ⟨d,hit⟩ := from_badFiber _ f g bad
  obtain ⟨C,reg,full⟩ := ready
  obtain ⟨b,serves⟩ := program_signature pg d C reg
  obtain ⟨x,h,present,units,first,second⟩ := hit b
  apply serves x (split_forms_signature fs x d units ?_) (full x) h present
  intro z member
  rcases at_most_two_forms us two ∅ z member with eq|eq
  · exact eq ▸ first
  · exact eq ▸ second

theorem four_rows_over_fourteen (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (zero : (∅ : Missing.Guard)∈t.map Action.output) (two : (otherForms (retained t)).length≤2)
    (B : Fin 4→Fin 5) (inj : Function.Injective B) (s o : Fin 4→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause (B b))) (owns : ∀ b,ToCut D (s b) (o b))
    (full : ∀ b,rowSize (t:=t) (B b) (o b)=16) : 15≤(oddNodes t).card := by
  classical
  by_contra! small
  choose S size pay using fun b => four_growths D nd sat (B b) (rows b) (owns b) (full b)
  let U := Finset.univ.biUnion S
  have large : 14≤U.card := four_union_four S size (charge_slots D nd B inj s rows S pay) (charge_matching D nd B inj s rows S pay)
  have subset : U⊆oddNodes t := by
    intro i mem
    obtain ⟨b,_,own⟩ := Finset.mem_biUnion.mp mem
    exact growth_live D nd sat _ (rows b) (pay b i own)
  have equal : U=oddNodes t := Finset.eq_of_subset_of_card_le subset (by omega)
  have omitted : ∃ e,∀ b,B b≠e := by
    by_contra! sur
    have cap : Fintype.card (Fin 5)≤Fintype.card (Fin 4) := Fintype.card_le_of_surjective B sur
    change 5≤4 at cap
    omega
  obtain ⟨e,out⟩ := omitted
  have absent : ∀ h,(e,h)∉unitCells (retained t) := by
    intro h hm
    obtain ⟨i,live,A,C,rule⟩ := cell_node t (e,h) hm
    rw [←equal] at live
    obtain ⟨b,_,own⟩ := Finset.mem_biUnion.mp live
    exact out b (single_charge_bird D nd _ (rows b) (pay b i own) _ rule).symm
  obtain ⟨gs,pg,_,av⟩ := compileTracked ht
  obtain ⟨C,reg,serves⟩ := av ∅ zero
  obtain ⟨b,all⟩ := full_of_absent pg ⟨C,reg,fun d => serves d (by simp [Missing.bad,LinClauseSat])⟩ two e absent
  choose gates live A Q acts using fun h => cell_node t (b,h) (all h)
  have inject : Function.Injective gates := by
    intro h k same
    have eq : Action.res (A h) (Q h) {(b,h)}=Action.res (A k) (Q k) {(b,k)} := (acts h).symm.trans (by simpa only [same] using (acts k))
    injection eq with _ _ p
    have pair := Finset.singleton_injective p
    exact congrArg Prod.snd pair
  have g0 := live 0
  rw [←equal] at g0
  obtain ⟨main,_,own0⟩ := Finset.mem_biUnion.mp g0
  have bird : b=B main := single_charge_bird D nd _ (rows main) (pay main _ own0) _ (acts 0)
  obtain ⟨others,distinct,skip⟩ := (show ∀ main : Fin 4,∃ u : Fin 3→Fin 4,Function.Injective u ∧ ∀ j,u j≠main by decide) main
  let tail (k : Fin 3) := S (others k)
  let V := Finset.univ.biUnion tail
  let T := Finset.univ.image gates
  have restInj : Function.Injective (fun k => B (others k)) := inj.comp distinct
  have hcap := charge_slots D nd _ restInj (fun k => s (others k)) (fun k => rows _) tail (fun k => pay (others k))
  have hpair := charge_matching D nd _ restInj (fun k => s (others k)) (fun k => rows _) tail (fun k => pay (others k))
  have big := matching_union_lower tail (fun k => size (others k)) hcap hpair
  change 7*3≤2*V.card at big
  have tcount : T.card=4 := by rw [Finset.card_image_of_injective _ inject]; decide
  have sep : Disjoint V T := by
    apply Finset.disjoint_left.mpr
    intro i vi ti
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp ti
    obtain ⟨k,_,km⟩ := Finset.mem_biUnion.mp vi
    have same := single_charge_bird D nd _ (rows (others k)) (pay _ _ km) _ (acts h)
    exact skip k (inj (same.symm.trans bird))
  have inside : V∪T⊆oddNodes t := by
    intro i im
    rcases Finset.mem_union.mp im with im|im
    · obtain ⟨k,_,km⟩ := Finset.mem_biUnion.mp im
      exact growth_live D nd sat _ (rows _) (pay (others k) i km)
    · obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp im
      exact live h
  have finish := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint sep] at finish
  omega

#print axioms four_rows_over_fourteen
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners


namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover GadgetTree SecondSlots Missing CollisionCount
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem two_parities_five_weak_few_lost (nd : (t.map Action.output).Nodup) (zero : (∅ : Guard)∈t.map Action.output)
    (short : t.length≤103) (two : (otherForms (retained t)).length=2) (five : total t Action.weakCost=5)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b)) :
    (lostBirds D o).card≤3 := by
  classical
  by_contra! lost
  have sat : Saturated D := saturated_universal_nodes D short (Or.inl ⟨two.le,five.ge⟩)
  have four : 4≤(lostBirds D o).card := by omega
  obtain ⟨three,_,thirteen⟩ := five_weak_four_lost D nd sat zero short s o rows owns four two five
  let L := lostBirds D o
  have many : 4≤Fintype.card L := by simpa [Fintype.card_coe,L] using four
  let indexed (k : Fin 4) : L := (Fintype.equivFin L).symm (Fin.castLE many k)
  let B (k : Fin 4) : Fin 5 := (indexed k).val
  have inj : Function.Injective B := by
    intro j k eq
    have st : indexed j=indexed k := Subtype.ext eq
    have jj := (Fintype.equivFin L).symm.injective st
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card L) => x.val) jj)
  have filled (k : Fin 4) : rowSize (t:=t) (B k) (o (B k))=16 := by
    have member : B k∈lostBirds D o := (indexed k).property
    rcases (Finset.mem_filter.mp member).2 with root|⟨c,ne,eq⟩
    · rw [root]; exact root_16 D _
    · exact double_owner_16 D nd _ c ne.symm (rows _) (rows c) (owns _).forced (eq ▸ (owns c).forced)
  have many := four_rows_over_fourteen D nd sat zero two.le B inj (fun k => s (B k))
    (fun k => o (B k)) (fun k => rows _) (fun k => owns _) filled
  rw [odd_card] at many
  have cost := odd_total t
  omega

#print axioms two_parities_five_weak_few_lost
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

