import AlignedBirds
-- 39aecdab3336d9c30434a5199fabf089ed7fb56ff875f71acfa42c82d3e1e4b1
import FourExposedCount
-- 352361210dc1d4e118cb55d991da906088db571c3ffcf97e562af019b1015497
namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity

theorem four_exposed_count {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤103)
    (weak : total t Action.weakCost≤6)
    (two : total t Action.weakCost=total t (rawWeak (edges.image encode))+2)
    (four : 4≤total t nonUnitStep) :
    let T := collect (star (edges.image encode)) t
    T.card=12 ∧ (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T).card=4 ∧
      ∀ w : Crit, Disjoint (critEdge w) T → exposed t w := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  let H := Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T ∧ encode (critEdge w)∈R
  let U := Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T
  let x := total t (overlap K R T)
  let C := total t (rawWeak K)
  let z := total t (noNegWeak K)
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  change W=C+2 at two
  change W≤6 at weak
  change 4≤n at four
  have part := four_weak_partition K t
  change C+z+_=W at part
  have fee := trace_103_charge ht empty (by change W≤C+6; omega)
  change 101+n+z≤t.length+x at fee
  have uncovered := overlap_rows ht empty
  change x≤C ∧ (0<x → 6+C≤W+2*z) at uncovered
  have strict := uncovered.2 (by omega)
  have zeq : z=2 := by omega
  have stats := two_empty_stats ht empty two zeq
  change 12≤T.card+H.card ∧ 87+n+T.card+H.card≤t.length ∧ H.card+x≤C at stats
  have zeroH : H=∅ := Finset.card_eq_zero.mp (by omega)
  have capT : T.card=12 := by omega
  have ex (w : Crit) (out : Disjoint (critEdge w) T) : exposed t w := by
    refine ⟨out,?_⟩
    intro used
    have m : w∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,used⟩
    rw [zeroH] at m
    exact Finset.notMem_empty _ m
  let lab (w : Crit) := encode (critEdge w)
  have inj : Function.Injective lab := by
    intro a b h
    apply four_edge_injective
    exact encode_inj h
  have weakUse : U.image lab ⊆ collect ExactStar.weakEdges t := by
    intro A m
    obtain ⟨w,belongs,rfl⟩ := Finset.mem_image.mp m
    have out : Disjoint (critEdge w) T := (Finset.mem_filter.mp belongs).2
    have rawKey : lab w∈K := Finset.mem_image.mpr ⟨_,crit_edge_mem_edges w,rfl⟩
    have all := all_use edges edges_sub_raw ht empty nonempty_edge essential
    obtain ⟨e,em,got⟩ := mem_collect.mp (all rawKey)
    cases e with
    | ax A => simp [use] at got
    | res A B f =>
      exact ((ex w out).2 (mem_collect.mpr ⟨_,em,got⟩)).elim
    | weak A B => exact mem_collect.mpr ⟨_,em,got⟩
  have top := (Finset.card_le_card weakUse).trans (collect_card_le ExactStar.weakEdges t)
  rw [Finset.card_image_of_injective _ inj] at top
  have countWeak : (fun e => (ExactStar.weakEdges e).card)=rawWeak K := by
    funext e
    cases e with
    | ax A | res A B f => rfl
    | weak A B =>
      change (if A∈K then ({A} : Finset (LinClause Var)) else ∅).card=(if A∈K then 1 else 0)
      by_cases inside : A∈K <;> simp [inside]
  rw [countWeak] at top
  change U.card≤C at top
  have lo := crit_inventory_sharp T
  change 16≤1*T.card+U.card at lo
  exact ⟨capT,by change U.card=4; omega,ex⟩

#print axioms four_exposed_count

def starSlice (T : Finset Var) (h : Fin 4) := Finset.univ.filter fun b : Fin 5 => (b,h)∈T
def missingPairs (Q : Finset (Fin 5)) :=
  Finset.univ.filter fun j : Fin 10 => (pairAt j).1∉Q ∧ (pairAt j).2∉Q

private theorem sharp_slices (T : Finset Var) (twelve : T.card=12)
    (four : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T).card=4) :
    ∀ h, (starSlice T h).card=3 := by
  have totalS : ∑ h,(starSlice T h).card=T.card := by
    calc
      _ = ∑ h : Fin 4,∑ b : Fin 5,if (b,h)∈T then 1 else 0 := by simp only [starSlice,Finset.card_filter]
      _ = ∑ b : Fin 5,∑ h : Fin 4,if (b,h)∈T then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Var,if v∈T then 1 else 0 := (Fintype.sum_prod_type (fun v : Var => if v∈T then (1:Nat) else 0)).symm
      _ = _ := by rw [← Finset.card_filter]; simp
  have totalP : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T).card=
      ∑ h,(missingPairs (starSlice T h)).card := by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    simp only [missingPairs,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp [critEdge,edgeOf,starSlice,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
  have per : ∀ Q : Finset (Fin 5),4≤Q.card+(missingPairs Q).card ∧
      (Q.card+(missingPairs Q).card=4 → 3≤Q.card) := by decide
  have exacts (h : Fin 4) := per (starSlice T h)
  rw [twelve] at totalS
  rw [four] at totalP
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.succ_zero_eq_one] at totalS totalP
  have b0 := exacts 0
  have b1 := exacts 1
  have b2 := exacts 2
  have b3 := exacts 3
  change (starSlice T 0).card+((starSlice T 1).card+((starSlice T 2).card+((starSlice T 3).card+0)))=12 at totalS
  change 4=(missingPairs (starSlice T 0)).card+((missingPairs (starSlice T 1)).card+
    ((missingPairs (starSlice T 2)).card+((missingPairs (starSlice T 3)).card+0))) at totalP
  intro h
  fin_cases h
  · change (starSlice T 0).card=3; omega
  · change (starSlice T 1).card=3; omega
  · change (starSlice T 2).card=3; omega
  · change (starSlice T 3).card=3; omega

theorem four_same_missing_birds {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤103)
    (weak : total t Action.weakCost≤6)
    (two : total t Action.weakCost=total t (rawWeak (edges.image encode))+2)
    (four : 4≤total t nonUnitStep) :
    ∃ Q : Finset (Fin 5),Q.card=3 ∧
      ∀ h : Fin 4,starSlice (collect (star (edges.image encode)) t) h=Q := by
  classical
  let T := collect (star (edges.image encode)) t
  obtain ⟨twelve,count,exposedAll⟩ := four_exposed_count ht empty short weak two four
  have every := sharp_slices T twelve count
  have localPair : ∀ Q : Finset (Fin 5),Q.card=3 →
      ∃ j : Fin 10,∀ b : Fin 5,b∉Q ↔ b=(pairAt j).1 ∨ b=(pairAt j).2 := by decide
  obtain ⟨j,miss⟩ := localPair (starSlice T 0) (every 0)
  have baseFree : Disjoint (critEdge ((0,j) : Crit)) T := by
    have l := (miss _).mpr (Or.inl rfl)
    have r := (miss _).mpr (Or.inr rfl)
    simpa [starSlice,critEdge,edgeOf,Finset.disjoint_insert_left,Finset.disjoint_singleton_left] using And.intro l r
  refine ⟨starSlice T 0,every 0,?_⟩
  intro h
  by_cases zero : h=0
  · rw [zero]
  obtain ⟨k,atH⟩ := localPair (starSlice T h) (every h)
  have free : Disjoint (critEdge ((h,k) : Crit)) T := by
    have l := (atH _).mpr (Or.inl rfl)
    have r := (atH _).mpr (Or.inr rfl)
    simpa [starSlice,critEdge,edgeOf,Finset.disjoint_insert_left,Finset.disjoint_singleton_left] using And.intro l r
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [every 0,every h])
  intro b mem
  by_contra no
  have belongs : (b,h)∈critEdge ((h,k) : Crit) := by
    rcases (atH b).mp no with eq|eq <;> simp [critEdge,edgeOf,eq]
  have a := exposed_birds_align ht empty two (exposedAll _ baseFree) (exposedAll _ free) zero (b,h) belongs
  have off := Finset.disjoint_left.mp baseFree a
  exact off ((Finset.mem_filter.mp mem).2)

#print axioms four_same_missing_birds
end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

theorem four_queries_use_three_birds {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (four : (otherForms (retained t)).length=4) :
    ∃ Q : Finset (Fin 5),Q.card=3 ∧ ∀ v∈unitCells (retained t),v.1∈Q := by
  have shapes := spectrum_fourth_103 ht empty nd short many
  let k := (otherForms (retained t)).length
  let W := total t Action.weakCost
  let E := total t ExactStar.outsideWeak
  change k=4 at four
  change (k=2 ∧ W≤5) ∨ (k=3 ∧ 5≤W ∧ W≤6 ∧ E=2) ∨ (k=4 ∧ W=6 ∧ E=2) at shapes
  have part := ExactStar.weak_partition t
  change total t (rawWeak (edges.image encode))+E=W at part
  have non := (retained_size_facts ht empty).2
  have eq : nonUnitStep=nonUnit := by funext e; cases e <;> rfl
  rw [←eq] at non
  change k≤total t nonUnitStep at non
  obtain ⟨Q,size,eqs⟩ := four_same_missing_birds ht empty short (by change W≤6; omega)
    (by change W=_; omega) (by omega)
  refine ⟨Q,size,?_⟩
  intro v contained
  rw [(unit_occurrences t).2] at contained
  obtain ⟨e,em,hit⟩ := mem_collect.mp contained
  have vhit := (unitAt_star e) hit
  have whole := mem_collect.mpr (show ∃ a∈t,v∈star (edges.image encode) a from ⟨e,em,vhit⟩)
  rw [←eqs v.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,whole⟩

#print axioms four_queries_use_three_birds
end PEqualNP.Outside.Astra178.Missing
