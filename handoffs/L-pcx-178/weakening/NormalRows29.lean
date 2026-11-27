import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_28 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 28 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 28 j.val)))
        (candidateProfile11 ⟨2604 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 28 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_29 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 29 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 29 j.val)))
        (candidateProfile11 ⟨2697 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 29 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_30 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 30 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 30 j.val)))
        (candidateProfile11 ⟨2790 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 30 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_31 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 31 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 31 j.val)))
        (candidateProfile11 ⟨2883 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 31 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
