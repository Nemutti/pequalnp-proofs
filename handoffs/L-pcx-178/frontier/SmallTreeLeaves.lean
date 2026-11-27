import SmallTreeCheck
-- 8793b5087ab381a3dd518fd53c2bb3da9a3659eb3a7b95704515734ce62dd2ad
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint LittleCell absent)

theorem leaf_fits (r : BitVec 64) (b : Fin 4) (done : ∀ p∈regionOf r,absent b p) :
    fitsLeaf r=true := by
  have fits : r &&& ~~~(leafTable b)=0 := by
    apply (subset_iff_word _ _).mp
    intro p m
    simp only [regionOf,Finset.mem_filter,Finset.mem_univ,true_and,leaf_table_spec,decide_eq_true_eq]
    exact done p m
  simp [fitsLeaf]
  fin_cases b
  · exact Or.inl (Or.inl (Or.inl fits))
  · exact Or.inl (Or.inl (Or.inr fits))
  · exact Or.inl (Or.inr fits)
  · exact Or.inr fits

theorem tree_and_bits (r w : BitVec 64) (p : LittlePoint) (a : Bool) :
    p∈regionOf (r &&& (if a then w else ~~~w)) ↔
      p∈regionOf r ∧ w.getLsbD (encodePoint p).val=a := by
  cases a <;> simp [regionOf,(encodePoint p).isLt]

theorem last_cell_complete (r : BitVec 64) (v : LittleCell) (b c : Fin 4)
    (yes : ∀ p∈regionOf r,p v.2=v.1 → absent b p)
    (no : ∀ p∈regionOf r,p v.2≠v.1 → absent c p) : lastOn treeCells r=true := by
  let w := cellTable v.2 v.1
  have found : w∈treeCells := List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨v.2,rfl⟩,List.mem_ofFn.mpr ⟨v.1,rfl⟩⟩
  apply List.any_eq_true.mpr
  refine ⟨w,found,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · apply leaf_fits _ b
    intro p m
    have cut := (tree_and_bits r w p true).mp m
    simp only [w,cell_table_spec,decide_eq_true_eq] at cut
    exact yes p cut.1 cut.2
  · apply leaf_fits _ c
    intro p m
    have cut := (tree_and_bits r w p false).mp m
    simp only [w,cell_table_spec,decide_eq_false_iff_not] at cut
    exact no p cut.1 cut.2

theorem last_packed_complete (r : BitVec 64) (m : Mask) (b c : Fin 4)
    (yes : ∀ p∈regionOf r,packedValue false m p=true → absent b p)
    (no : ∀ p∈regionOf r,packedValue false m p=false → absent c p) :
    lastOn unsignedTable r=true := by
  let w := tablePlane false m
  have found : w∈unsignedTable := List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨m.1,rfl⟩,
      List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨m.2.1,rfl⟩,List.mem_ofFn.mpr ⟨m.2.2,rfl⟩⟩⟩
  apply List.any_eq_true.mpr
  refine ⟨w,found,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · apply leaf_fits _ b
    intro p hit
    have cut := (tree_and_bits r w p true).mp hit
    rw [show w=tablePlane false m from rfl,table_plane_read] at cut
    exact yes p cut.1 cut.2
  · apply leaf_fits _ c
    intro p hit
    have cut := (tree_and_bits r w p false).mp hit
    rw [show w=tablePlane false m from rfl,table_plane_read] at cut
    exact no p cut.1 cut.2

#print axioms last_cell_complete
#print axioms last_packed_complete
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
