import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_08 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 8 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 8 j.val)))
        (candidateProfile11 ⟨744 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 8 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_09 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 9 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 9 j.val)))
        (candidateProfile11 ⟨837 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 9 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_10 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 10 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 10 j.val)))
        (candidateProfile11 ⟨930 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 10 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_11 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 11 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 11 j.val)))
        (candidateProfile11 ⟨1023 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 11 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
