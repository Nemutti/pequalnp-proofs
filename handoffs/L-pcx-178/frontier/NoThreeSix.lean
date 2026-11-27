import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots

open PEqualNP.ProofComplexity CollisionCount ExactStar Missing

theorem no_three_six {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (three : (otherForms (retained t)).length=3)
    (six : total t Action.weakCost=6) : False := by
  have spectrum := spectrum_fourth_103 ht zero nd short (by omega)
  have parts := ExactStar.weak_partition t
  change (((otherForms (retained t)).length=2 ∧ total t Action.weakCost≤5) ∨ ((otherForms (retained t)).length=3 ∧ 5≤total t Action.weakCost ∧ total t Action.weakCost≤6 ∧ total t outsideWeak=2) ∨
    ((otherForms (retained t)).length=4 ∧ total t Action.weakCost=6 ∧ total t outsideWeak=2)) at spectrum
  have four : total t (rawWeak RawEdges)=4 := by
    rcases spectrum with ⟨h,_⟩|⟨_,_,_,h⟩|⟨h,_⟩ <;> omega
  exact exclude_minimal_raw (traced_to_indexed_dag ht zero) nd short (Or.inr ⟨three,six,four⟩)

#print axioms no_three_six
end PEqualNP.Outside.Astra178.MultiCutTree.SecondSlots

