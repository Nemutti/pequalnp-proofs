import HighParity107
-- 37629db51d20cf3f45a95ef9700327782e454c70cf72a37d8683df4acd589362
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount ExactStar

theorem intermediate_parity_inventory {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤105) :
    let k := (otherForms (retained t)).length
    let n := total t nonUnitStep
    let W := total t Action.weakCost
    let r := total t (rawWeak RawEdges)
    let z := total t (noNegWeak RawEdges)
    k≤8 ∧ (8≤k → t.length=105 ∧ n=8 ∧ W=9 ∧ r=6 ∧ z=2 ∧ noDirect t=6) ∧
    (t.length≤104 → k≤5 ∧ (5≤k → t.length=104 ∧ n=5 ∧ z=2 ∧
      ((W=6 ∧ r=4) ∨ (W=7 ∧ (r=4 ∨ r=5)) ∨ (W=8 ∧ r=6)))) := by
  let K := edges.image encode
  let k := (otherForms (retained t)).length
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  let r := total t (rawWeak K)
  let z := total t (noNegWeak K)
  let x := total t (overlap K (collect (resUse K) t) (collect (star K) t))
  have stars := fourth_amortized_length (traced_to_indexed_dag ht empty) nd
  have direct := no_direct_le_raw_weak ht empty
  change 198+2*W≤2*t.length+noDirect t at stars
  change noDirect t≤r at direct
  have part : r+z≤W := raw_and_empty_cost K t
  have kept := retained_size_facts ht empty
  have split := split_forms_cost (retained t)
  change _+k≤(retained t).length at split
  have price : 85+W+(retained t).length≤t.length := kept.1
  have kn : k≤n := by
    have same : nonUnit=nonUnitStep := by funext e;cases e <;> rfl
    simpa only [k,n,←same] using kept.2
  have six : W≤r+6 := by omega
  have counts := trace_103_charge ht empty six
  change 101+n+z≤t.length+x at counts
  have limit := overlap_rows ht empty
  change x≤r ∧ (0<x → 6+r≤W+2*z) at limit
  have two (e : W=r+2) (a : z=2) : 99+n≤t.length := two_empty_inputs_budget ht empty e a
  change k≤8 ∧ (8≤k → t.length=105 ∧ n=8 ∧ W=9 ∧ r=6 ∧ z=2 ∧ noDirect t=6) ∧
    (t.length≤104 → k≤5 ∧ (5≤k → t.length=104 ∧ n=5 ∧ z=2 ∧
      ((W=6 ∧ r=4) ∨ (W=7 ∧ (r=4 ∨ r=5)) ∨ (W=8 ∧ r=6))))
  by_cases xx : 0<x
  · have rows := limit.2 xx
    by_cases eq : W=r+2 ∧ z=2
    · have cut := two eq.1 eq.2
      omega
    · omega
  · omega

#print axioms intermediate_parity_inventory
end PEqualNP.Outside.Astra178.Missing
