import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.Missing.ThreeByTwo

abbrev X := Fin 3
abbrev Y := Fin 2

def misses (i x : X) (y : Y) : Prop := i≠x ∧ i.val≠y.val

instance (i x : X) (y : Y) : Decidable (misses i x y) := by unfold misses; infer_instance

def eligible (c : Fin 4) (u v x : X) (y : Y) : Prop :=
  if h : c.val<3 then misses ⟨c.val,h⟩ x y else misses u x y ∨ misses v x y

instance (c : Fin 4) (u v x : X) (y : Y) : Decidable (eligible c u v x y) := by
  unfold eligible; split <;> unfold misses <;> infer_instance

def choose (f g : Bool) (l r : Fin 4) := if xor f g then l else r

/-- In a three-by-two game both possible outputs of the second gate may be chosen
arbitrarily at each point. Even with that freedom the first cut is forced. -/
private theorem cut_table : ∀ (a : Fin 8) (b : Fin 4) (l r : Fin 4) (u v : X),
    (∀ x : X,∀ y : Y,eligible (choose (a.val.testBit x.val) (b.val.testBit y.val) l r) u v x y) →
    a.val.testBit 0=a.val.testBit 1 ∧ a.val.testBit 0≠a.val.testBit 2 ∧
    b.val.testBit 0=b.val.testBit 1 ∧
    choose (a.val.testBit 0) (b.val.testBit 0) l r=2 ∧ choose (a.val.testBit 2) (b.val.testBit 0) l r=3 := by
  decide +kernel

theorem forced_cut (A : X→Bool) (B : Y→Bool) (l r : Fin 4) (u v : X)
    (served : ∀ x y,eligible (choose (A x) (B y) l r) u v x y) :
    A 0=A 1 ∧ A 0≠A 2 ∧ B 0=B 1 ∧ choose (A 0) (B 0) l r=2 ∧ choose (A 2) (B 0) l r=3 := by
  obtain ⟨a,h0,h1,h2⟩ := (show ∀ e f g : Bool,∃ a : Fin 8,
    a.val.testBit 0=e ∧ a.val.testBit 1=f ∧ a.val.testBit 2=g by decide) (A 0) (A 1) (A 2)
  obtain ⟨b,k0,k1⟩ := (show ∀ e f : Bool,∃ b : Fin 4,
    b.val.testBit 0=e ∧ b.val.testBit 1=f by decide) (B 0) (B 1)
  have hx (x : X) : a.val.testBit x.val=A x := by fin_cases x <;> first | exact h0 | exact h1 | exact h2
  have hy (y : Y) : b.val.testBit y.val=B y := by fin_cases y <;> first | exact k0 | exact k1
  have data := cut_table a b l r u v (fun x y => by simpa only [hx,hy] using served x y)
  simpa only [h0,h1,h2,k0,k1] using data

#print axioms forced_cut
end PEqualNP.Outside.Astra178.Missing.ThreeByTwo
