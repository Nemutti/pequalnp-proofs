import PinBoardClose
-- ea59d327e875670fd25881a8f0877ee47fe23d954834c9f3f0936d37cae266b5
import PinOwners
-- b2a0030cb56bc2a601be4d22fba5a189652a7947f84e4c6a2fc4f27259eb4fd1
import OddGrowthFrontier
-- 2f5620f10466786206450d6cd53bb12e0aa43376afc989725eace8fc62b2b953
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut ExactStar OwnerInventory GrantFlow RowOwners SecondSlots
open Missing CollisionCount GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem three_actual_owners (nd : (t.map Action.output).Nodup) (sat : Saturated D) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b))
    (count : (otherOwners D o).card=3) (fee : slack D=3) :
    200+2*total t Action.weakCost≤2*t.length+noDirect t := by
  classical
  obtain ⟨ts,budget,cov,control⟩ := trace_ledger D nd
  obtain ⟨pinOne,guarded⟩ := enables D nd ts control
  obtain ⟨on,off⟩ := exact_owners D nd s o rows owns (count.trans fee.symm)
  let Q := otherOwners D o
  have qc : Fintype.card Q=3 := by simpa [Fintype.card_coe,Q] using count
  let index : Fin 3≃Q := (finCongr qc.symm).trans (Fintype.equivFin Q).symm
  let owner (i : Fin 3) := (index i).val
  have inj : Function.Injective owner := fun _ _ eq => index.injective (Subtype.ext eq)
  have own (i : Fin 3) : owner i∈Q := (index i).property
  have shared (i) := (owner_members D nd s o rows owns _ (own i)).1
  have pin (i) := (pinOne _ (shared i) (saturated_no_raw_share D sat _ (shared i))
    (on _ (own i)).1 (on _ (own i)).2).some
  have unknown (c : Fin t.length) (out : ∀ i,c≠owner i) : c∉Q := by
    intro cm
    let x : Q := ⟨c,cm⟩
    exact out (index.symm x) ((congrArg Subtype.val (index.apply_symm_apply x)).symm)
  have select (c : Fin t.length) : ∃ g : Finset Var,
      c∈sharedNodes D → (∀ i,c≠owner i) → g.card≤2 ∧ g⊆issuerGrants (t:=t) ts c ∧ guardsAll D g c := by
    by_cases ok : c∈sharedNodes D ∧ ∀ i,c≠owner i
    · obtain ⟨none,deg⟩ := off c ok.1 (unknown c ok.2)
      have marks := guarded c ok.1 (saturated_no_raw_share D sat c ok.1) (by omega)
      obtain ⟨G,sub,small,guards⟩ := choose_cells D marks
      exact ⟨G,fun _ _ => ⟨by omega,sub,guards⟩⟩
    · exact ⟨∅,fun a b => (ok ⟨a,b⟩).elim⟩
  choose g fit using select
  have need := three_pins_force_nineteen D nd ts cov s rows owner inj (fun i => Finset.mem_insert_of_mem (shared i)) pin g fit
  omega

include D in
theorem exclude_two_five_three (nd : (t.map Action.output).Nodup) (zero : (∅ : Missing.Guard)∈t.map Action.output)
    (short : t.length≤103) (two : (otherForms (retained t)).length=2) (five : total t Action.weakCost=5)
    (three : total t (rawWeak RawEdges)=3) : False := by
  classical
  have sat : Saturated D := saturated_universal_nodes D short (Or.inl ⟨two.le,five.ge⟩)
  have occ := every_raw_axiom_active D essential
  obtain ⟨s,o,b,c,rows,owns,_⟩ := two_owners D nd occ
  have few := two_parities_five_weak_few_lost D nd zero short two five s o rows owns
  have many : 3≤(otherOwners D o).card := by
    by_contra! small
    have four := four_lost_rows D nd s o rows owns (by omega)
    omega
  have receipts := second_slot_budget D nd sat s o rows owns
  have size := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at size
  have cs := owner_le_slack D nd s o rows owns
  have count : (otherOwners D o).card=3 := by omega
  have fee : slack D=3 := by omega
  have bound := three_actual_owners D nd sat s o rows owns count fee
  have r := no_direct_le_raw_weak ht zero
  omega

#print axioms three_actual_owners
#print axioms exclude_two_five_three
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
