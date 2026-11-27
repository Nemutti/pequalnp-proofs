import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_36 :
    ∀ j : Fin 24,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 36 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 36 j.val)))
        (candidateProfile11 ⟨3348 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 36 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
