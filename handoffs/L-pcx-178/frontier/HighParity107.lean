import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount ExactStar

theorem raw_and_empty_cost (K : Finset Guard) (t : List (Action Var)) :
    total t (rawWeak K)+total t (noNegWeak K)≤total t Action.weakCost := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have h : rawWeak K e+noNegWeak K e≤e.weakCost := by
      cases e with
      | ax => rfl
      | res => rfl
      | weak C D =>
        by_cases c : C∈K <;> by_cases n : negVars C=∅ <;>
          simp [rawWeak,noNegWeak,Action.weakCost,c,n]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem large_pivot_price {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (short : t.length≤106)
    (big : 8≤total t nonUnitStep) (few : total t Action.weakCost≤total t (rawWeak RawEdges)+6) :
    106+total t nonUnitStep≤t.length+total t Action.weakCost := by
  let K := edges.image encode
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  let r := total t (rawWeak K)
  let z := total t (noNegWeak K)
  let x := total t (overlap K (collect (resUse K) t) (collect (star K) t))
  change 8≤n at big
  change 106+n≤t.length+W
  have partition : r+z≤W := raw_and_empty_cost K t
  have counted := trace_103_charge ht empty few
  change 101+n+z≤t.length+x at counted
  have overlapCost := overlap_rows ht empty
  change x≤r ∧ (0<x → 6+r≤W+2*z) at overlapCost
  have row := overlapCost.2 (by omega)
  have spare (a : W=r+2) (b : z=2) : 99+n≤t.length :=
    two_empty_inputs_budget ht empty a b
  by_cases a : W=r+2
  · by_cases b : z=2
    · have := spare a b; omega
    · omega
  · omega

theorem high_parity_frontier {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤106) :
    let k := (otherForms (retained t)).length
    let W := total t Action.weakCost
    let r := total t (rawWeak RawEdges)
    (8≤k → k≤W ∨ (W=7 ∧ r=0)) ∧
    (11≤k → W=7 ∧ r=0 ∧ t.length=106 ∧ k≤14) := by
  let K := edges.image encode
  let k := (otherForms (retained t)).length
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  let r := total t (rawWeak K)
  have bound := fourth_amortized_length (traced_to_indexed_dag ht empty) nd
  have direct := no_direct_le_raw_weak ht empty
  change 198+2*W≤2*t.length+noDirect t at bound
  change noDirect t≤r at direct
  have kept := retained_size_facts ht empty
  have split := split_forms_cost (retained t)
  change _+k≤(retained t).length at split
  have kn : k≤n := by
    have same : nonUnit=nonUnitStep := by funext e; cases e <;> rfl
    simpa only [k,n,←same] using kept.2
  have budget : 85+W+(retained t).length≤t.length := kept.1
  have exceptional (few : ¬W≤r+6) : W=7 ∧ r=0 ∧ t.length=106 := by omega
  have strong (big : 8≤k) (few : W≤r+6) : k≤W := by
    have nBig : 8≤n := by omega
    have price : 106+n≤t.length+W := large_pivot_price ht empty short nBig few
    omega
  change (8≤k → k≤W ∨ (W=7 ∧ r=0)) ∧ (11≤k → W=7 ∧ r=0 ∧ t.length=106 ∧ k≤14)
  constructor
  · intro big
    by_cases few : W≤r+6
    · exact Or.inl (strong big few)
    · obtain ⟨w,rr,_⟩ := exceptional few
      exact Or.inr ⟨w,rr⟩
  · intro big
    by_cases few : W≤r+6
    · have := strong (by omega) few
      omega
    · obtain ⟨w,rr,l⟩ := exceptional few
      exact ⟨w,rr,l,by omega⟩

#print axioms high_parity_frontier
end PEqualNP.Outside.Astra178.Missing
