import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_32 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 32 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 32 j.val)))
        (candidateProfile11 ⟨2976 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 32 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_33 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 33 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 33 j.val)))
        (candidateProfile11 ⟨3069 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 33 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_34 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 34 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 34 j.val)))
        (candidateProfile11 ⟨3162 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 34 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_35 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 35 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 35 j.val)))
        (candidateProfile11 ⟨3255 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 35 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
