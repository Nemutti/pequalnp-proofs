import SmallDepthCell
-- 2baa0b6248aaaf8bb8923321606a038597b110f3797573bd5a7be0c4f7dfd4e9
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint LittleCell absent)

private theorem nonempty_kernel_off (h : Fin 3) (a b c : Bool) :
    ∃ m : Fin 8,m.val.testBit h.val=false ∧ changeBit m a b c=false ∧
      ∃ k : Fin 3,m.val.testBit k.val=true := by
  revert h a b c
  decide

theorem one_answer_bad_cell (q : Bool×Mask) (p : LittlePoint) (v : LittleCell) (off : p v.2≠v.1) :
    ∃ d : LittlePoint,packedValue q.1 q.2 d=packedValue q.1 q.2 p ∧
      d v.2≠v.1 ∧ ∃ k,d k=v.1 := by
  obtain ⟨m,keep,same,k,on⟩ := nonempty_kernel_off v.2
    (delta q.2 p v.1 0) (delta q.2 p v.1 1) (delta q.2 p v.1 2)
  exact ⟨toggle m p v.1,by rw [toggle_value,same];simp,
    by simpa [toggle,keep] using off,k,by simp [toggle,on]⟩

def lastQuestion (G : LittlePoint→Prop) : Prop :=
  ∃ (q : Bool×Mask) (out : Bool→Fin 4),∀ p,G p → absent (out (packedValue q.1 q.2 p)) p

theorem singleton_cannot_be_second (q : Bool×Mask) (p : LittlePoint) (v : LittleCell) :
    ¬(lastQuestion (fun d => packedValue q.1 q.2 d=packedValue q.1 q.2 p ∧ d v.2=v.1) ∧
      lastQuestion (fun d => packedValue q.1 q.2 d=packedValue q.1 q.2 p ∧ d v.2≠v.1)) := by
  rintro ⟨⟨x,a,yes⟩,⟨y,b,no⟩⟩
  by_cases neg : ∃ d : LittlePoint,packedValue q.1 q.2 d=packedValue q.1 q.2 p ∧ d v.2≠v.1
  · obtain ⟨d,root,off⟩ := neg
    obtain ⟨k,keep,nocell,seen⟩ := one_answer_bad_cell q d v off
    apply three_questions_block q y k v nocell seen
    refine ⟨b (packedValue y.1 y.2 k),?_⟩
    intro u h0 h1 cell
    simpa [h1] using no u ⟨h0.trans (keep.trans root),cell⟩
  · have force (d : LittlePoint) (same : packedValue q.1 q.2 d=packedValue q.1 q.2 p) :
        d v.2=v.1 := by
      by_contra other
      exact neg ⟨d,same,other⟩
    obtain ⟨d,root,eq,k,hit⟩ := two_answers_contain_bird q x p (a (packedValue x.1 x.2 p))
    have absentAt := yes d ⟨root,force d root⟩ k
    exact absentAt (by simpa [eq] using hit)

#print axioms singleton_cannot_be_second
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
