import NormalData
-- 91b4a031c3f93d4a5d9897fcd573490e635d435eebbb33e1ec259b1cade03967
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_04 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 4 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 4 j.val)))
        (candidateProfile11 ⟨372 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 4 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_05 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 5 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 5 j.val)))
        (candidateProfile11 ⟨465 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 5 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_06 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 6 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 6 j.val)))
        (candidateProfile11 ⟨558 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 6 j.val)) := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem candidate_table_block_07 :
    ∀ j : Fin 93,
      rename (codedHolePerm (witnessHole (candidateWitnessBlock 7 j.val)))
        (codedBirdPerm (witnessBird (candidateWitnessBlock 7 j.val)))
        (candidateProfile11 ⟨651 + j.val, by have hj := j.isLt; omega⟩) =
          logProfile (witnessLog (candidateWitnessBlock 7 j.val)) := by
  intro j
  fin_cases j <;> decide


end PEqualNP.Outside.Ordinary11Orbit
