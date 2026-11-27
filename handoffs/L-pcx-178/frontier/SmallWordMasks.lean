import MinorPackedHull
-- 5f665d8111c85b478db3729dffba6696dd55977cb691cd1ff18ba3088ea1df6b
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def decodePoint (i : Fin 64) (h : Fin 3) : Fin 4 :=
  ⟨(i.val/(4^h.val))%4,Nat.mod_lt _ (by decide)⟩

def encodePoint (p : LittlePoint) : Fin 64 :=
  ⟨(p 0).val+4*(p 1).val+16*(p 2).val, by
    have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega⟩

theorem decode_encode : ∀ p : LittlePoint,decodePoint (encodePoint p)=p := by decide
theorem encode_decode : ∀ i : Fin 64,encodePoint (decodePoint i)=i := by decide

def wordOf (f : LittlePoint→Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => f (decodePoint i))).cast (by simp)

private theorem read_fn {n : Nat} (f : Fin n→Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false=f i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem wordOf_read (f : LittlePoint→Bool) (i : Fin 64) :
    (wordOf f).getLsbD i.val=f (decodePoint i) := by
  rw [wordOf,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  exact read_fn _ i

def regionOf (w : BitVec 64) : Finset LittlePoint :=
  Finset.univ.filter fun d => w.getLsbD (encodePoint d).val=true

theorem regionOf_word (f : LittlePoint→Bool) (p : LittlePoint) :
    p∈regionOf (wordOf f) ↔ f p=true := by
  simp only [regionOf,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [wordOf_read,decode_encode]

def planeWord (s : Bool) (m : Mask) : BitVec 64 := wordOf (packedValue s m)

theorem all_zero_iff (a : BitVec 64) : a=0 ↔ ∀ i : Fin 64,a.getLsbD i.val=false := by
  constructor
  · rintro rfl; simp
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using all ⟨i,hi⟩

theorem subset_iff_word (a b : BitVec 64) :
    regionOf a⊆regionOf b ↔ a &&& ~~~b=0 := by
  have asBits : (∀ i : Fin 64,a.getLsbD i.val=true → b.getLsbD i.val=true) ↔
       a &&& ~~~b=0 := by
    rw [all_zero_iff]
    constructor
    · intro sub i
      have h := sub i
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
      cases x : a.getLsbD i.val <;> cases y : b.getLsbD i.val <;> simp_all
    · intro all i yes
      have h := all i
      simp [yes,i.isLt] at h
      exact h
  rw [←asBits]
  constructor
  · intro sub i yes
    have m : decodePoint i∈regionOf a := by simp [regionOf,encode_decode,yes]
    have next := sub m
    simpa [regionOf,encode_decode] using next
  · intro sub p mem
    simp only [regionOf,Finset.mem_filter,Finset.mem_univ,true_and] at mem ⊢
    exact sub _ mem

#print axioms regionOf_word
#print axioms subset_iff_word
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
