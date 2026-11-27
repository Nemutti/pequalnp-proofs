import SmallTreeSides
-- aa7313300c57d802d6a93236bc07297f555421bdf69a165caabedd56b4f2d191
import SmallPlanePerm
-- bd0755cf1474fac0e09a9a95d4be20f17117a36d6794b9eaf08cc6b460c4a543
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint absent)

theorem cellLast_rename (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4)
    {G : Region} (ok : cellLast G) : cellLast (fun p => G (boardPerm H B p)) := by
  obtain ⟨v,b,c,yes,no⟩ := ok
  refine ⟨(B.symm v.1,H v.2),B.symm b,B.symm c,?_,?_⟩
  · intro p mem hit
    apply (absent_permute b H B p).mp
    apply yes _ mem
    change B (p (H v.2))=v.1
    simpa using congrArg B hit
  · intro p mem hit
    apply (absent_permute c H B p).mp
    apply no _ mem
    intro eq
    apply hit
    change B (p (H v.2))=v.1 at eq
    simpa using congrArg B.symm eq

theorem lastQuestion_rename (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4)
    {G : Region} (ok : lastQuestion G) : lastQuestion (fun p => G (boardPerm H B p)) := by
  obtain ⟨q,f,ok⟩ := ok
  obtain ⟨r,e⟩ := packed_permute q H B
  refine ⟨r,(fun x => B.symm (f x)),?_⟩
  intro p mem
  rw [←e p]
  exact (absent_permute _ H B p).mp (ok _ mem)

theorem ordinarySide_rename (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4)
    {G : Region} (h : ordinarySide G) : ordinarySide (fun p => G (boardPerm H B p)) := by
  obtain ⟨q,ok⟩ := h
  obtain ⟨r,e⟩ := packed_permute q H B
  refine ⟨r,?_⟩
  intro a
  have go := cellLast_rename H B (ok a)
  simpa only [e] using go

theorem mixedSide_rename (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4)
    {G : Region} (h : mixedSide G) : mixedSide (fun p => G (boardPerm H B p)) := by
  obtain ⟨q,a,cell,any⟩ := h
  obtain ⟨r,e⟩ := packed_permute q H B
  refine ⟨r,a,?_,?_⟩
  · simpa only [e] using cellLast_rename H B cell
  · simpa only [e] using lastQuestion_rename H B any

theorem canonical_tree_block (m : Mask) (ok : blocksThreeCells m=true) (a : Bool) :
    ¬(ordinarySide (fun p => packedValue false m p=a) ∧
      mixedSide (fun p => packedValue false m p=(!a))) := by
  rintro ⟨both,one⟩
  have pos : (fun p => packedValue false m p=true) = (fun p => p∈regionOf (tablePlane false m)) := by
    funext p
    simp only [regionOf,Finset.mem_filter,Finset.mem_univ,true_and,table_plane_read]
  have neg : (fun p => packedValue false m p=false) = (fun p => p∈regionOf (~~~(tablePlane false m))) := by
    funext p
    simp only [regionOf,Finset.mem_filter,Finset.mem_univ,true_and,BitVec.getLsbD_not,
      (encodePoint p).isLt,decide_true,Bool.true_and,table_plane_read]
    simp
  cases a with
  | false =>
    change mixedSide (fun p => packedValue false m p=true) at one
    rw [neg] at both
    rw [pos] at one
    simp [blocksThreeCells,ordinary_side_word _ both,mixed_side_word _ one] at ok
  | true =>
    change mixedSide (fun p => packedValue false m p=false) at one
    rw [pos] at both
    rw [neg] at one
    simp [blocksThreeCells,ordinary_side_word _ both,mixed_side_word _ one] at ok

#print axioms canonical_tree_block
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
