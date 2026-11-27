import SmallDepthSecond
-- 6ad0743e3d38bd1803fda90247b9466dd6682b489ff850b0d580cf6da6b899eb
import SmallTreeLeaves
-- e335258cbd472d0a79729418c740b28d423b02b84991e87cca85681828803473
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint LittleCell absent)

abbrev Region := LittlePoint → Prop

def cellLast (G : Region) : Prop := ∃ (v : LittleCell) (b c : Fin 4),
  (∀ p,G p → p v.2=v.1 → absent b p) ∧ (∀ p,G p → p v.2≠v.1 → absent c p)

def ordinarySide (G : Region) : Prop := ∃ q : Bool×Mask,
  ∀ a : Bool,cellLast (fun p => G p ∧ packedValue q.1 q.2 p=a)

def mixedSide (G : Region) : Prop := ∃ (q : Bool×Mask) (a : Bool),
  cellLast (fun p => G p ∧ packedValue q.1 q.2 p=a) ∧
  lastQuestion (fun p => G p ∧ packedValue q.1 q.2 p=(!a))

def wordBranch (r : BitVec 64) (m : Mask) (a : Bool) :=
  r &&& (if a then tablePlane false m else ~~~(tablePlane false m))

theorem word_branch_spec (r : BitVec 64) (m : Mask) (a : Bool) (p : LittlePoint) :
    p ∈ regionOf (wordBranch r m a) ↔ p ∈ regionOf r ∧ packedValue false m p=a := by
  rw [wordBranch,tree_and_bits,table_plane_read]

theorem packed_sign (s : Bool) (m : Mask) (p : LittlePoint) :
    packedValue s m p=xor s (packedValue false m p) := by
  simp [packedValue,value,tableValue]

private theorem twist_eq : ∀ s a b : Bool,(xor s b=a) ↔ b=xor s a := by decide
private theorem twist_not : ∀ s a : Bool,xor s (!a) = !(xor s a) := by decide

theorem cellLast_word (r : BitVec 64) (h : cellLast (fun p => p∈regionOf r)) :
    lastOn treeCells r=true := by
  obtain ⟨v,b,c,yes,no⟩ := h
  exact last_cell_complete r v b c yes no

theorem lastQuestion_word (r : BitVec 64) (h : lastQuestion (fun p => p∈regionOf r)) :
    lastOn unsignedTable r=true := by
  obtain ⟨⟨s,m⟩,out,ok⟩ := h
  apply last_packed_complete r m (out (xor s true)) (out (xor s false))
  · intro p mem bit
    simpa only [packed_sign s m p,bit] using ok p mem
  · intro p mem bit
    simpa only [packed_sign s m p,bit] using ok p mem

private theorem table_in_unsigned (m : Mask) : tablePlane false m∈unsignedTable :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨m.1,rfl⟩,
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨m.2.1,rfl⟩,List.mem_ofFn.mpr ⟨m.2.2,rfl⟩⟩⟩

private theorem branch_eq (r : BitVec 64) (s : Bool) (m : Mask) (a : Bool) :
    (fun p => p∈regionOf r ∧ packedValue s m p=a) =
    (fun p => p∈regionOf (wordBranch r m (xor s a))) := by
  funext p
  apply propext
  rw [word_branch_spec,packed_sign s m p,twist_eq]

theorem ordinary_side_word (r : BitVec 64) (h : ordinarySide (fun p => p∈regionOf r)) :
    sideTwo r=true := by
  obtain ⟨⟨s,m⟩,ok⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨_,table_in_unsigned m,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · have a := ok (xor s true)
    rw [branch_eq] at a
    cases s <;> exact cellLast_word _ a
  · have a := ok (xor s false)
    rw [branch_eq] at a
    cases s <;> exact cellLast_word _ a

theorem mixed_side_word (r : BitVec 64) (h : mixedSide (fun p => p∈regionOf r)) :
    sideOne r=true := by
  obtain ⟨⟨s,m⟩,a,cell,any⟩ := h
  rw [branch_eq] at cell any
  rw [twist_not] at any
  have yes := cellLast_word _ cell
  have no := lastQuestion_word _ any
  apply List.any_eq_true.mpr
  refine ⟨_,table_in_unsigned m,?_⟩
  cases bit : xor s a <;> simp [bit,wordBranch] at yes no <;> simp [yes,no]

#print axioms ordinary_side_word
#print axioms mixed_side_word
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
