import Ordinary20
import ActualTrace
-- a0d38d16063a409c4f4f08e03d90addfce96a4ce61498fec96e8943f39175bd7,7463bee377c6afb38d6866022dd29552d82e5b29c1db3fc1039cb0b102be94ab
namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity

theorem at_most_two_length_105 {t : List (Action Var)}
    (tr : Traced raw t) (empty : (∅ : Guard) ∈ t.map Action.output)
    (few : total t Action.weakCost ≤ 2) :
    105 + total t Action.weakCost ≤ t.length := by
  obtain ⟨vs,budget,game⟩ := at_most_two_weaks_game tr empty few
  have lower := PEqualNP.Outside.Ordinary11Orbit.twenty_of_profiles
    PEqualNP.Outside.Ordinary11Orbit.rejects_eleven_profiles game
  omega

end PEqualNP.Outside.Astra178.Missing

#print axioms PEqualNP.Outside.Ordinary11Orbit.twelve_of_profiles
#print axioms PEqualNP.Outside.Ordinary11Orbit.twenty_of_profiles
#print axioms PEqualNP.Outside.Ordinary11Orbit.rejects_eleven_profiles
#print axioms PEqualNP.Outside.Astra178.Missing.at_most_two_length_105
