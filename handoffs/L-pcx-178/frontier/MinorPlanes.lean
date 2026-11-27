import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity
open PEqualNP.Outside.RectangleSearch (embedPoint LittlePoint deleteIndex)

def fixedColumn (c v : Var) := decide (v.2=c.2 ∧ c.1=v.1)
noncomputable def freeColumn (c : Var) (r : Fin 3) (b : Fin 4) (v : Var) :=
  decide (v.2≠c.2 ∧ deleteIndex c.2 v.2=r ∧ c.1.succAbove b=v.1)

private theorem four_columns (c : Var) (p : LittlePoint) :
    assignment (embedPoint c p) = fun v => xor (fixedColumn c v)
      (xor (freeColumn c 0 (p 0) v) (xor (freeColumn c 1 (p 1) v) (freeColumn c 2 (p 2) v))) := by
  funext v
  by_cases same : v.2=c.2
  · simp [assignment,embedPoint,fixedColumn,freeColumn,same]
  · have atIndex (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
    rcases atIndex (deleteIndex c.2 v.2) with j|j|j <;>
      simp [assignment,embedPoint,fixedColumn,freeColumn,same,j]

def tableValue (offset : Bool) (columns : Fin 3 → Fin 4 → Bool) (p : LittlePoint) :=
  xor offset (xor (columns 0 (p 0)) (xor (columns 1 (p 1)) (columns 2 (p 2))))

def entry (bits : Fin 3 → Fin 3 → Bool) (r : Fin 3) (b : Fin 4) :=
  if small : b.val<3 then bits r ⟨b.val,small⟩ else false

def value (offset : Bool) (bits : Fin 3 → Fin 3 → Bool) := tableValue offset (entry bits)

theorem shift_valid : ∀ s a b c x y z : Bool,
    xor s (xor a (xor b c)) =
    xor (xor s (xor x (xor y z))) (xor (xor a x) (xor (xor b y) (xor c z))) := by decide

theorem represent_form (c : Var) (f : Finset Var) :
    ∃ (offset : Bool) (bits : Fin 3→Fin 3→Bool), ∀ p : LittlePoint,
      PortalAffine.ans f (assignment (embedPoint c p)) = value offset bits p := by
  let s := PortalAffine.ans f (fixedColumn c)
  let a (r : Fin 3) (b : Fin 4) := PortalAffine.ans f (freeColumn c r b)
  let columns (r : Fin 3) (b : Fin 3) := xor (a r b.castSucc) (a r 3)
  refine ⟨xor s (xor (a 0 3) (xor (a 1 3) (a 2 3))),columns,?_⟩
  have e (r : Fin 3) (b : Fin 4) : entry columns r b = xor (a r b) (a r 3) := by
    fin_cases b <;> simp [entry,columns]
  intro p
  rw [four_columns,PortalAffine.ans_xor,PortalAffine.ans_xor,PortalAffine.ans_xor]
  unfold value tableValue
  rw [e,e,e]
  exact shift_valid ..

def inHull (S : Finset LittlePoint) (p : LittlePoint) : Prop :=
  ∀ (offset : Bool) (bits : Fin 3→Fin 3→Bool) (wanted : Bool),
    (∀ q∈S, value offset bits q = wanted) → value offset bits p = wanted

theorem guard_contains_hull (c : Var) (G : Guard) (S : Finset LittlePoint)
    (contains : ∀ q∈S,bad G (embedPoint c q)) {p : LittlePoint}
    (inSpan : inHull S p) : bad G (embedPoint c p) := by
  rintro ⟨⟨f,k⟩,mem,sat⟩
  obtain ⟨constant,coeffs,eval⟩ := represent_form c f
  have exclude (q) (belongs : q∈S) : PortalAffine.ans f (assignment (embedPoint c q)) ≠ k :=
    fun eq => contains q belongs ⟨(f,k),mem,(PortalAffine.literal_iff _ f k).mpr eq⟩
  have valueAt (q) (belongs : q∈S) : value constant coeffs q = !k := by
    rw [←eval]
    have different := exclude q belongs
    cases k <;> cases e : PortalAffine.ans f (assignment (embedPoint c q)) <;> simp_all
  have required := inSpan constant coeffs (!k) valueAt
  have atPoint := (PortalAffine.literal_iff _ f k).mp sat
  rw [eval,required] at atPoint
  cases k <;> contradiction

#print axioms represent_form
#print axioms guard_contains_hull
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
