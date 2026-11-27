import Actual105
-- 4c9adaffa50ad2eaf5630bd6479816d973ec1cf2aa8207c2081f089d44b972ab
namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity

theorem exactly_two_weakenings_107 (π : List (LinClause Var)) (ref : IsLinRefutation (PHP 5 4) π)
    {t : List (Action Var)} (valid : Traced raw t) (lines : t.map Action.output=π)
    (two : total t Action.weakCost=2) : 107≤π.length := by
  have empty : (∅ : LinClause Var)∈t.map Action.output := lines.symm ▸ ref.2
  have bound := Missing.at_most_two_length_105 valid empty (by omega)
  rw [←lines,List.length_map]
  omega

#print axioms exactly_two_weakenings_107
end PEqualNP.Outside.Astra178
