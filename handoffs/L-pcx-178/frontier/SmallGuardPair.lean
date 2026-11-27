import CompileSmallGame
-- 5ecefe739c5937f01255c2319b251857e5816f647ff2146407875cfb4843260f
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def visits (a b : Fin 4) (p : LittlePoint) : Prop := (∃ h,p h=a) ∧ ∃ h,p h=b

private theorem cancel0 : ∀ s x y z : Bool,
    xor s (xor x (xor y z))=xor s (xor false (xor y z)) → x=false := by decide
private theorem cancel1 : ∀ s x y z : Bool,
    xor s (xor x (xor y z))=xor s (xor x (xor false z)) → y=false := by decide
private theorem cancel2 : ∀ s x y z : Bool,
    xor s (xor x (xor y z))=xor s (xor x (xor y false)) → z=false := by decide

theorem two_bird_span (a b : Fin 4) (s : Bool) (q : Mask) (desired : Bool)
    (onPair : ∀ p,visits a b p → packedValue s q p=desired) :
    ∀ p,packedValue s q p=desired := by
  let w := entry (readMask q)
  have zero (h : Fin 3) : w h 3=false := rfl
  have ab0 (v : Fin 4) : visits a b (![v,a,b] : LittlePoint) := ⟨⟨1,rfl⟩,2,rfl⟩
  have ab1 (v : Fin 4) : visits a b (![a,v,b] : LittlePoint) := ⟨⟨0,rfl⟩,2,rfl⟩
  have ab2 (v : Fin 4) : visits a b (![a,b,v] : LittlePoint) := ⟨⟨0,rfl⟩,1,rfl⟩
  have flat0 (v : Fin 4) : w 0 v=false := by
    have h := (onPair _ (ab0 v)).trans (onPair _ (ab0 3)).symm
    change xor s (xor (w 0 v) (xor (w 1 a) (w 2 b)))=xor s (xor (w 0 3) (xor (w 1 a) (w 2 b))) at h
    rw [zero] at h
    exact cancel0 _ _ _ _ h
  have flat1 (v : Fin 4) : w 1 v=false := by
    have h := (onPair _ (ab1 v)).trans (onPair _ (ab1 3)).symm
    change xor s (xor (w 0 a) (xor (w 1 v) (w 2 b)))=xor s (xor (w 0 a) (xor (w 1 3) (w 2 b))) at h
    rw [zero] at h
    exact cancel1 _ _ _ _ h
  have flat2 (v : Fin 4) : w 2 v=false := by
    have h := (onPair _ (ab2 v)).trans (onPair _ (ab2 3)).symm
    change xor s (xor (w 0 a) (xor (w 1 b) (w 2 v)))=xor s (xor (w 0 a) (xor (w 1 b) (w 2 3))) at h
    rw [zero] at h
    exact cancel2 _ _ _ _ h
  have flat (p : LittlePoint) : packedValue s q p=s := by
    change xor s (xor (w 0 _) (xor (w 1 _) (w 2 _)))=s
    simp [flat0,flat1,flat2]
  have pick := onPair _ (ab0 3)
  rw [flat] at pick
  exact fun p => (flat p).trans pick

theorem closed_pair_universal (a b : Fin 4) (G : LittlePoint→Prop) (shape : Closed G)
    (forced : ∀ p,visits a b p → G p) : ∀ p,G p := by
  classical
  let S := Finset.univ.filter (visits a b)
  intro p
  apply shape S (fun d m => forced d (Finset.mem_filter.mp m).2) p
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro s m z same
  exact two_bird_span a b s m z (fun q hit => same q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)) _

#print axioms closed_pair_universal
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
