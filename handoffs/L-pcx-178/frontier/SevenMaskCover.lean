import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity

private theorem same_column_pair : ∀ x y : Var,x.2=y.2 → x≠y → ∃ w : Crit,critEdge w={x,y} := by decide

theorem edge_free_at_most_four (N : Finset Var) (h : edgeFree N) : N.card≤4 := by
  have inj : Set.InjOn Prod.snd (N : Set Var) := by
    intro a ha b hb eq
    by_contra ne
    obtain ⟨w,ab⟩ := same_column_pair a b eq ne
    apply h w
    rw [ab]
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have cap := Finset.card_le_univ (N.image Prod.snd)
  rw [Finset.card_image_of_injOn inj] at cap
  exact cap

theorem mask_cover_normalize_seven (T : Finset Var) (B : Finset (Finset Var))
    (few : (B.filter edgeFree).card≤7) (size : ∀ N∈B,2≤N.card)
    (cover : ∀ w,Disjoint (critEdge w) T → ∀ i,∃ N∈B,
      (∃ x∈critEdge w,x∈N) ∧ ∀ x∈N,variant w i x=true) : 13≤T.card+B.card := by
  classical
  by_cases small : (B.filter edgeFree).card≤6
  · have := mask_cover_normalize_six T B small size cover
    omega
  obtain ⟨N,mem⟩ := Finset.card_pos.mp (show 0<(B.filter edgeFree).card by omega)
  obtain ⟨inB,free⟩ := Finset.mem_filter.mp mem
  have width := edge_free_at_most_four N free
  have filt : (B.erase N).filter edgeFree=(B.filter edgeFree).erase N := by ext x; simp [and_assoc,and_left_comm,and_comm]
  have remain : ((B.erase N).filter edgeFree).card≤6 := by rw [filt,Finset.card_erase_of_mem mem]; omega
  have fee := mask_cover_normalize_six (T∪N) (B.erase N) remain
    (fun M hm => size M (Finset.mem_erase.mp hm).2) (by
      intro w dis i
      obtain ⟨M,hm,⟨v,edge,inside⟩,good⟩ := cover w (dis.mono_right Finset.subset_union_left) i
      have other : M≠N := by
        intro eq
        exact (Finset.disjoint_left.mp dis edge) (Finset.mem_union_right _ (eq ▸ inside))
      exact ⟨M,Finset.mem_erase.mpr ⟨other,hm⟩,⟨v,edge,inside⟩,good⟩)
  rw [Finset.card_erase_of_mem inB] at fee
  have cap := Finset.card_union_le T N
  have positive : 0<B.card := Finset.card_pos.mpr ⟨N,inB⟩
  omega

#print axioms mask_cover_normalize_seven
end PEqualNP.Outside.Astra178
