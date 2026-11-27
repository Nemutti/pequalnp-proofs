import ActualSmallGame
-- 460bf201885c158644ac8dbf8a94aa2f33ff2309bd88b1a0d24fda1491e22570
import SmallIndexedWires
-- d9a3c5e0e3075dbadffbee33de3f4201cb669490fb79843bb2430e9ebc4f9f61
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity CollisionCount

theorem fourth_case_indexed_circuit {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (four : (otherForms (retained t)).length=4) :
    ∃ ws G prior,Wired ws (G::prior) ∧ ws.length≤7 ∧ (ws.map (fun w => probeFee w.q)).sum≤4 ∧
      (∀ p,G p) ∧ ∀ H∈prior,∃ p,¬H p := by
  obtain ⟨qs,pool,program,size,fee,G,root,full⟩ := fourth_case_small_circuit tr empty nd short many four
  obtain ⟨q,rs,H,prior,sub,all,nontrivial,small,paid⟩ := proper_prefix program ⟨G,root,full⟩
  obtain ⟨ws,graph,labels⟩ := index_wires sub
  have ln := congrArg List.length labels
  simp only [List.length_map] at ln
  have eq : (ws.map (fun w => probeFee w.q)).sum=((q::rs).map probeFee).sum := by
    rw [←labels,List.map_map]
    rfl
  exact ⟨ws,H,prior,graph,by omega,by omega,all,nontrivial⟩

#print axioms fourth_case_indexed_circuit
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
