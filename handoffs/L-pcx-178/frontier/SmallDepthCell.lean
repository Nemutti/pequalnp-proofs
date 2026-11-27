import SmallPrefixColors
-- 7954bddbcb913c0fae7d63ca4a831bdf2e884d6161b0a0fc027e0eda5582f892
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint LittleCell absent)

theorem two_answers_keep_negative (a b : Bool×Mask) (p : LittlePoint) (v : LittleCell)
    (bird : Fin 4) (off : p v.2≠v.1) (different : bird≠v.1) :
    ∃ d : LittlePoint,packedValue a.1 a.2 d=packedValue a.1 a.2 p ∧
      packedValue b.1 b.2 d=packedValue b.1 b.2 p ∧ d v.2≠v.1 ∧ ∃ h,d h=bird := by
  obtain ⟨m,non,first,second⟩ := simultaneous_zero
    (delta a.2 p bird 0) (delta a.2 p bird 1) (delta a.2 p bird 2)
    (delta b.2 p bird 0) (delta b.2 p bird 1) (delta b.2 p bird 2)
  obtain ⟨h,on⟩ := has_toggle m non
  refine ⟨toggle m p bird,by rw [toggle_value,first];simp,
    by rw [toggle_value,second];simp,?_,h,by simp [toggle,on]⟩
  by_cases selected : m.val.testBit v.2.val=true
  · simpa [toggle,selected] using different
  · simpa [toggle,Bool.eq_false_iff.mpr selected] using off

theorem singleton_false_terminal (a b : Bool×Mask) (p : LittlePoint) (v : LittleCell)
    (off : p v.2≠v.1) (out : Fin 4)
    (leaf : ∀ d : LittlePoint,packedValue a.1 a.2 d=packedValue a.1 a.2 p →
      packedValue b.1 b.2 d=packedValue b.1 b.2 p → d v.2≠v.1 → absent out d) :
    out=v.1 := by
  by_contra other
  obtain ⟨d,first,second,cell,h,occurs⟩ := two_answers_keep_negative a b p v out off other
  exact (leaf d first second cell h) occurs

theorem three_questions_block (a b : Bool×Mask) (p : LittlePoint) (v : LittleCell)
    (off : p v.2≠v.1) (seen : ∃ h,p h=v.1) :
    ¬∃ out,∀ d : LittlePoint,packedValue a.1 a.2 d=packedValue a.1 a.2 p →
      packedValue b.1 b.2 d=packedValue b.1 b.2 p → d v.2≠v.1 → absent out d := by
  rintro ⟨out,leaf⟩
  obtain rfl := singleton_false_terminal a b p v off out leaf
  obtain ⟨h,occurs⟩ := seen
  exact (leaf p rfl rfl off h) occurs

#print axioms three_questions_block
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
