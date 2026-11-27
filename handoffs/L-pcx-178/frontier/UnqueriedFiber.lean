import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.MissingPath4

/-- If one bird is wholly unqueried and every bird has an unqueried cell,
two arbitrary parity answers and the chosen singleton answers leave a bad fiber. -/
theorem unqueried_without_full (S f g : Finset Var) (e : Fin 5)
    (absent : ∀ h,(e,h)∉S) (uncovered : ∀ b,∃ h,(b,h)∉S) : badFiber S f g := by
  classical
  by_contra good
  choose col free using uncovered
  let hcode (h : Fin 4) (b : Fin 5) := atCode f g h b
  let rel (b : Fin 5) := sumCode (hcode (col b) b) (hcode (col b) e)
  have zeroCode : ∀ a : Code,sumCode a a=(false,false) := by decide
  have zeroIff : ∀ a b : Code,sumCode a b=(false,false) → a=b := by decide
  have cancel : ∀ a b k : Code,sumCode a k=sumCode b k → a=b := by decide
  have cross : ∀ a b c d : Code,sumCode a b=sumCode c d → sumCode a c=sumCode b d := by decide
  have eZero : rel e=(false,false) := zeroCode _
  have nz (b : Fin 5) (ne : b≠e) : rel b≠(false,false) := by
    intro bz
    exact good (duplicate_at_hole S f g (col b) b e ne (free b) (absent _) (zeroIff _ _ bz))
  have inj : Function.Injective rel := by
    intro b c eq
    by_contra bc
    have be : b≠e := by
      intro r; subst b
      exact nz c (Ne.symm bc) (eq.symm.trans eZero)
    have ce : c≠e := by
      intro r; subst c
      exact nz b bc (eq.trans eZero)
    have hc : col b≠col c := by
      intro same
      have codeEq : hcode (col c) b=hcode (col c) c := by
        apply cancel _ _ (hcode (col c) e)
        simpa only [rel,same] using eq
      exact good (duplicate_at_hole S f g (col c) b c bc (same ▸ free b) (free c) codeEq)
    let z := sumCode (hcode (col b) e) (hcode (col c) e)
    apply good (two_hole_fiber S f g (col b) (col c) hc z e b c be.symm ce.symm bc ?_)
    intro v member
    have en (h : Fin 4) : e∈freeAt S h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent h⟩
    have live (x : Fin 5) : x∈freeAt S (col x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,free x⟩
    have xy : sumCode (hcode (col b) b) (hcode (col c) c)=z := cross _ _ _ _ eq
    rcases member with same | same | same
    · exact ⟨e,en _,e,en _,Or.inl same.symm,rfl⟩
    · exact ⟨_,live _,_,live _,Or.inl same.symm,xy⟩
    · exact ⟨_,live _,_,live _,Or.inr same.symm,xy⟩
  have impossible := Fintype.card_le_of_injective rel inj
  change 5≤4 at impossible
  omega

#print axioms unqueried_without_full
end PEqualNP.Outside.Astra178.MissingPath4

