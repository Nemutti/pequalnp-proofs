import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_12 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 12 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 12 j.val)))
        (candidateProfile11 ⟨1116 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 12 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_13 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 13 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 13 j.val)))
        (candidateProfile11 ⟨1209 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 13 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_14 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 14 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 14 j.val)))
        (candidateProfile11 ⟨1302 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 14 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_15 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 15 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 15 j.val)))
        (candidateProfile11 ⟨1395 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 15 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
