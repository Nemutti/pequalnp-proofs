import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity

private theorem from_parents_zero (e : Action Var) (out : universal e.output)
    (zero : universalBirth e=0) : ∀ C∈e.inputs,universal C := by
  classical
  cases e with
  | ax C => simp [Action.inputs]
  | weak C B =>
    change universal B at out
    by_cases c : universal C
    · simpa [Action.inputs] using c
    · simp [universalBirth,paid,weight,universalAxiom,Action.inputs,Action.output,c,out] at zero
  | res C B f =>
    change universal (C.erase (f,false) ∪ B.erase (f,true)) at out
    by_cases c : universal C <;> by_cases b : universal B <;>
      simp_all [universalBirth,paid,weight,universalAxiom,Action.inputs,Action.output]

theorem saturated_at_price {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (tight : t.length≤85+total t Action.weakCost+(retained t).length) :
    MultiCutTree.SecondSlots.Saturated D := by
  classical
  have price := retained_with_universal_flow D
  have fee : universalReuse D+universalBirths D=0 := by omega
  intro i hi yes
  change universal t[i.val].output at yes
  have u := Finset.single_le_sum (f:=fun j : Fin t.length => (D.outdegree j-1)*weight t[j.val].output)
    (fun _ _ => Nat.zero_le _) hi
  have b := Finset.single_le_sum (f:=fun j : Fin t.length => universalBirth t[j.val]) (fun _ _ => Nat.zero_le _) hi
  change (D.outdegree i-1)*weight t[i.val].output≤universalReuse D at u
  change universalBirth t[i.val]≤universalBirths D at b
  simp [weight,yes] at u
  exact ⟨by omega,from_parents_zero _ yes (by omega)⟩

#print axioms saturated_at_price
end PEqualNP.Outside.Astra178.Missing
