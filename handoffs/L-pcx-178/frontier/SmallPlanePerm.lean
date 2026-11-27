import MinorPackedHull
-- 5f665d8111c85b478db3729dffba6696dd55977cb691cd1ff18ba3088ea1df6b
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint absent)

theorem table_as_packed (s : Bool) (a : Fin 3→Fin 4→Bool) :
    ∃ q : Bool×Mask, ∀ p,tableValue s a p=packedValue q.1 q.2 p := by
  let bits (h b : Fin 3) := xor (a h b.castSucc) (a h 3)
  obtain ⟨m,eq⟩ := encode_mask bits
  refine ⟨(xor s (xor (a 0 3) (xor (a 1 3) (a 2 3))),m),?_⟩
  have get (h : Fin 3) (b : Fin 4) : entry bits h b=xor (a h b) (a h 3) := by
    fin_cases b <;> simp [entry,bits]
  intro p
  simp only [packedValue,value,tableValue,eq,get]
  exact shift_valid ..

def boardPerm (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4) (p : LittlePoint) : LittlePoint :=
  fun i => B (p (H i))

private theorem reorder_xor : ∀ a b c : Fin 3,a≠b → b≠c → a≠c → ∀ f : Fin 3→Bool,
    xor (f a) (xor (f b) (f c))=xor (f 0) (xor (f 1) (f 2)) := by decide

theorem packed_permute (q : Bool×Mask) (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4) :
    ∃ r : Bool×Mask,∀ p,packedValue q.1 q.2 (boardPerm H B p)=packedValue r.1 r.2 p := by
  let a (h : Fin 3) (b : Fin 4) := entry (readMask q.2) (H.symm h) (B b)
  obtain ⟨r,e⟩ := table_as_packed q.1 a
  refine ⟨r,?_⟩
  intro p
  rw [←e]
  apply congrArg (xor q.1)
  have arrangement := reorder_xor (H 0) (H 1) (H 2)
    (H.injective.ne (by decide)) (H.injective.ne (by decide)) (H.injective.ne (by decide))
    (fun h => a h (p h))
  simpa [boardPerm,a] using arrangement

theorem absent_permute (b : Fin 4) (H : Fin 3 ≃ Fin 3) (B : Fin 4 ≃ Fin 4) (p : LittlePoint) :
    absent b (boardPerm H B p) ↔ absent (B.symm b) p := by
  constructor
  · intro old i hit
    apply old (H.symm i)
    simp [boardPerm,hit]
  · intro old i hit
    apply old (H i)
    exact B.injective (by simpa [boardPerm] using hit)

#print axioms packed_permute
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
