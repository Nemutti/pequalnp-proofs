import MinorPlanes
-- d6bb560714ff581262872a70413789786e0367d2e6033b78f3452ba71b8abecc
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity
open PEqualNP.Outside.RectangleSearch (embedPoint LittlePoint)

abbrev Mask := Fin 8 × Fin 8 × Fin 8
def readMask (m : Mask) (h r : Fin 3) : Bool :=
  (if h=0 then m.1 else if h=1 then m.2.1 else m.2.2).val.testBit r.val

private theorem encode_three (f : Fin 3 → Bool) : ∃ n : Fin 8, ∀ i : Fin 3, n.val.testBit i.val=f i := by
  have can : ∀ x y z : Bool,∃ k : Fin 8,k.val.testBit 0=x ∧ k.val.testBit 1=y ∧ k.val.testBit 2=z := by decide
  obtain ⟨n,h0,h1,h2⟩ := can (f 0) (f 1) (f 2)
  refine ⟨n,?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem encode_mask (bits : Fin 3→Fin 3→Bool) : ∃ m : Mask,readMask m=bits := by
  obtain ⟨a,aa⟩ := encode_three (bits 0)
  obtain ⟨b,bb⟩ := encode_three (bits 1)
  obtain ⟨c,cc⟩ := encode_three (bits 2)
  refine ⟨(a,b,c),?_⟩
  funext h r
  fin_cases h
  · exact aa _
  · exact bb _
  · exact cc _

def packedValue (s : Bool) (m : Mask) := value s (readMask m)

theorem packed_form (c : Var) (f : Finset Var) :
    ∃ (s : Bool) (m : Mask), ∀ p : LittlePoint,
      PortalAffine.ans f (assignment (embedPoint c p)) = packedValue s m p := by
  obtain ⟨s,bits,repr⟩ := represent_form c f
  obtain ⟨m,eq⟩ := encode_mask bits
  exact ⟨s,m,by simpa [packedValue,eq] using repr⟩

def packedHull (S : Finset LittlePoint) : Finset LittlePoint :=
  Finset.univ.filter fun p => ∀ (s : Bool) (m : Mask) (b : Bool),
    (∀ q∈S, packedValue s m q=b) → packedValue s m p=b

theorem packed_hull_correct (S : Finset LittlePoint) (p : LittlePoint) :
    p∈packedHull S ↔ inHull S p := by
  simp only [packedHull,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro valid s bits b eq
    obtain ⟨m,rfl⟩ := encode_mask bits
    exact valid s m b eq
  · intro all s m b
    exact all s (readMask m) b

theorem packed_guard (c : Var) (G : Guard) (S : Finset LittlePoint)
    (given : ∀ q∈S,bad G (embedPoint c q)) :
    ∀ q∈packedHull S,bad G (embedPoint c q) := by
  intro q inSet
  exact guard_contains_hull c G S given ((packed_hull_correct S q).mp inSet)

#print axioms packed_form
#print axioms packed_guard
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
