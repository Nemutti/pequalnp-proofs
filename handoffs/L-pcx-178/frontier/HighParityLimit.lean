import HighParity107
-- 37629db51d20cf3f45a95ef9700327782e454c70cf72a37d8683df4acd589362
import SevenMaskCharge
-- 29cf178be3e3fafe8e830d4bfa3afd9260d85382b977c964a8848565d39fcf42
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount ExactStar

theorem at_most_ten_parities {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤106) : (otherForms (retained t)).length≤10 := by
  by_contra! big
  obtain ⟨w,r,_,_⟩ := (high_parity_frontier ht empty nd short).2 big
  let K := edges.image encode
  let x := total t (overlap K (collect (resUse K) t) (collect (star K) t))
  have limited := (overlap_rows ht empty).1
  change x≤total t (rawWeak K) at limited
  change total t (rawWeak K)=0 at r
  have few : total t Action.weakCost≤total t (rawWeak K)+7 := by omega
  have price := trace_seven_mask_charge ht empty few
  change 98+total t nonUnitStep+total t (noNegWeak K)≤t.length+x at price
  have same : nonUnit=nonUnitStep := by funext e; cases e <;> rfl
  have cap := (retained_size_facts ht empty).2
  rw [same] at cap
  omega

#print axioms at_most_ten_parities

theorem ten_parity_inventory {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤106) (ten : (otherForms (retained t)).length=10) :
    let W := total t Action.weakCost
    let r := total t (rawWeak RawEdges)
    let z := total t (noNegWeak RawEdges)
    let n := total t nonUnitStep
    t.length=106 ∧ ((W=10 ∧ r=6 ∧ z=1 ∧ n=10) ∨ (W=10 ∧ r=7 ∧ z=2 ∧ n=10) ∨
      (W=11 ∧ r=8 ∧ z=2 ∧ (n=10 ∨ n=11)) ∨ (W=11 ∧ r=8 ∧ z=3 ∧ n=10)) := by
  let K := edges.image encode
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  let r := total t (rawWeak K)
  let z := total t (noNegWeak K)
  let x := total t (overlap K (collect (resUse K) t) (collect (star K) t))
  have star := fourth_amortized_length (traced_to_indexed_dag ht empty) nd
  have direct := no_direct_le_raw_weak ht empty
  change 198+2*W≤2*t.length+noDirect t at star
  change noDirect t≤r at direct
  have retainedCost := retained_size_facts ht empty
  have split := split_forms_cost (retained t)
  rw [ten] at split
  have budget : 85+W+(retained t).length≤t.length := retainedCost.1
  have same : nonUnit=nonUnitStep := by funext e; cases e <;> rfl
  have kn := retainedCost.2
  rw [ten,same] at kn
  change 10≤n at kn
  have cap := overlap_rows ht empty
  change x≤r ∧ (0<x → 6+r≤W+2*z) at cap
  by_cases few : W≤r+6
  · have nBig : 8≤n := by omega
    have price : 106+n≤t.length+W := large_pivot_price ht empty short nBig few
    have charge := trace_103_charge ht empty few
    change 101+n+z≤t.length+x at charge
    have row := cap.2 (by omega)
    have partition : r+z≤W := raw_and_empty_cost K t
    have twice (a : W=r+2) (b : z=2) : 99+n≤t.length := two_empty_inputs_budget ht empty a b
    change t.length=106 ∧ ((W=10 ∧ r=6 ∧ z=1 ∧ n=10) ∨ (W=10 ∧ r=7 ∧ z=2 ∧ n=10) ∨
      (W=11 ∧ r=8 ∧ z=2 ∧ (n=10 ∨ n=11)) ∨ (W=11 ∧ r=8 ∧ z=3 ∧ n=10))
    by_cases a : W=r+2
    · by_cases b : z=2
      · have := twice a b; omega
      · omega
    · omega
  · have extra : W≤r+7 := by omega
    have charge := trace_seven_mask_charge ht empty extra
    change 98+n+z≤t.length+x at charge
    omega

#print axioms ten_parity_inventory
end PEqualNP.Outside.Astra178.Missing
