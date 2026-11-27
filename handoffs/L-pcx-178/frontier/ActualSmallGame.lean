import CompileSmallGame
-- 5ecefe739c5937f01255c2319b251857e5816f647ff2146407875cfb4843260f
import ActualFourProjection
-- 8f6f6a1db44e70de91c690472f96002a9ca2a749e15e60a28f78d01ae5db88d5
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity CollisionCount

theorem fourth_case_small_circuit {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (four : (otherForms (retained t)).length=4) :
    ∃ qs pool,Built qs pool ∧ qs.length≤7 ∧ (qs.map probeFee).sum=4 ∧
      ∃ G,Available pool G ∧ ∀ p,G p := by
  obtain ⟨c,R,fs,hs,_,_,kept,tiny,count,program,G,reg,win⟩ := fourth_gate_minor_game tr empty nd short many four
  obtain ⟨qs,pool,built,len,fee,transfer⟩ := compile_minor c program kept
  obtain ⟨P,registered,accepts⟩ := transfer G reg
  exact ⟨qs,pool,built,by omega,fee.trans count,P,registered,fun p => accepts p (win p)⟩

#print axioms fourth_case_small_circuit
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
