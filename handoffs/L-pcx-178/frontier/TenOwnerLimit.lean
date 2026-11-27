import TightSaturation
-- db2e399cec184b4c72c726ede822ba95fc769bd66a57d5dcb35a07d8a572dae1
import HighParityLimit
-- 40f0517b44d2b5c290775566720000db8063443d74d29b3e44328613399bab8b
import PinNonminimal
-- 150ca971cc24529870254c95c2f8d01a95343e3a1f7e1387cc252473a38534f0
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover GadgetTree Missing CollisionCount ExactStar SecondSlots RowOwners OwnerInventory
open MultiCut GrantFlow MarkedCover.Grants
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem ten_parity_eleven_weak_owners (nd : (t.map Action.output).Nodup)
    (empty : (∅ : Guard)∈t.map Action.output) (short : t.length≤106)
    (ten : (otherForms (retained t)).length=10) (eleven : total t Action.weakCost=11)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) :
    Saturated D ∧ (retained t).length=10 ∧
      3≤(otherOwners D o).card ∧ 4≤slack D := by
  have inventory := ten_parity_inventory ht empty nd short ten
  dsimp only at inventory
  obtain ⟨l,cases_⟩ := inventory
  have rawCount : total t (rawWeak RawEdges)=8 := by rcases cases_ with h|h|h|h <;> omega
  have ns : total t nonUnitStep≤11 := by
    rcases cases_ with h|h|⟨_,_,_,h|h⟩|h <;> omega
  have price := (retained_size_facts ht empty).1
  have split := split_forms_cost (retained t)
  rw [ten] at split
  have size : (retained t).length=10 := by omega
  have sat := saturated_at_price D (by omega)
  have enough : 3≤(otherOwners D o).card := by
    by_contra! few
    have four := four_lost_rows D nd s o rows owns (by omega)
    have wrong := lost_fourteen D nd sat s o rows owns four
    rw [ten,size] at wrong
    omega
  have owed := owner_le_slack D nd s o rows owns
  refine ⟨sat,size,enough,?_⟩
  by_contra! low
  have actual := three_actual_owners D nd sat s o rows owns (by omega) (by omega)
  have bound := no_direct_le_raw_weak ht empty
  omega

#print axioms ten_parity_eleven_weak_owners

theorem ten_parity_eleven_exact_cover (nd : (t.map Action.output).Nodup)
    (empty : (∅ : Guard)∈t.map Action.output) (short : t.length≤106)
    (ten : (otherForms (retained t)).length=10) (eleven : total t Action.weakCost=11)
    (s o : Fin 5→Fin t.length) (rows : ∀ b,t[(s b).val]=.ax (rowClause b))
    (owns : ∀ b,ToCut D (s b) (o b)) :
    slack D=4 ∧ noDirect t=8 ∧ ∃ ts : List Token,ts.length=16 ∧
      (ts.map Prod.snd).toFinset.card=16 ∧ covers ts ∧
      ∀ H j,j∈cuts D → residual H (grants ts H) (markedAt D Astra178.edges j)≤
        targetWaste H (markedAt D Astra178.edges j) := by
  classical
  obtain ⟨_,_,_,lo⟩ := ten_parity_eleven_weak_owners D nd empty short ten eleven s o rows owns
  obtain ⟨ts,budget,all_,uses⟩ := trace_ledger D nd
  let centers := (ts.map Prod.snd).toFinset
  have low : 16≤centers.card := MarkedCover.Grants.at_least_sixteen centers (by
    intro w
    obtain ⟨a,x,mem,edge⟩ := all_ w
    exact ⟨x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,x),mem,rfl⟩),edge⟩)
  have sizes : centers.card≤ts.length := by simpa [centers] using List.toFinset_card_le (ts.map Prod.snd)
  have inv := (ten_parity_inventory ht empty nd short ten).2
  have rawCount : total t (rawWeak RawEdges)=8 := by rcases inv with h|h|h|h <;> omega
  have direct := no_direct_le_raw_weak ht empty
  refine ⟨by omega,by omega,ts,by omega,?_,all_,uses⟩
  change centers.card=16
  omega

#print axioms ten_parity_eleven_exact_cover
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
