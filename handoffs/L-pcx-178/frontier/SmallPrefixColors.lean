import SmallGuardPair
-- d231102b4adeb47601c0c54a38a564263d800f6eb4afc8e9469ab81f7fac03da
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def toggle (m : Fin 8) (p : LittlePoint) (b : Fin 4) : LittlePoint :=
  fun h => if m.val.testBit h.val then b else p h
def changeBit (m : Fin 8) (a b c : Bool) :=
  xor (m.val.testBit 0 && a) (xor (m.val.testBit 1 && b) (m.val.testBit 2 && c))

theorem simultaneous_zero : ∀ a b c x y z : Bool,
    ∃ m : Fin 8,m≠0 ∧ changeBit m a b c=false ∧ changeBit m x y z=false := by decide
theorem has_toggle : ∀ m : Fin 8,m≠0 → ∃ i : Fin 3,m.val.testBit i.val=true := by decide
private theorem regroup : ∀ s a b c x y z : Bool,
    xor s (xor (xor a x) (xor (xor b y) (xor c z))) =
      xor (xor s (xor a (xor b c))) (xor x (xor y z)) := by decide

def delta (m : Mask) (p : LittlePoint) (b : Fin 4) (r : Fin 3) :=
  xor (entry (readMask m) r (p r)) (entry (readMask m) r b)

theorem toggle_value (s : Bool) (q : Mask) (m : Fin 8) (p : LittlePoint) (b : Fin 4) :
    packedValue s q (toggle m p b) = xor (packedValue s q p)
      (changeBit m (delta q p b 0) (delta q p b 1) (delta q p b 2)) := by
  let w := entry (readMask q)
  have bit (r : Fin 3) : w r (toggle m p b r) = xor (w r (p r)) (m.val.testBit r.val && delta q p b r) := by
    by_cases flag : m.val.testBit r.val=true
    · simp [toggle,flag,delta,w,Bool.xor_assoc]
    · simp [toggle,Bool.eq_false_iff.mpr flag]
  change xor s (xor (w 0 _) (xor (w 1 _) (w 2 _)))=_
  rw [bit,bit,bit]
  exact regroup ..

theorem two_answers_contain_bird (a b : Bool × Mask) (p : LittlePoint) (bird : Fin 4) :
    ∃ d : LittlePoint,packedValue a.1 a.2 d=packedValue a.1 a.2 p ∧
      packedValue b.1 b.2 d=packedValue b.1 b.2 p ∧ ∃ h,d h=bird := by
  obtain ⟨m,non,first,second⟩ := simultaneous_zero
    (delta a.2 p bird 0) (delta a.2 p bird 1) (delta a.2 p bird 2)
    (delta b.2 p bird 0) (delta b.2 p bird 1) (delta b.2 p bird 2)
  obtain ⟨h,on⟩ := has_toggle m non
  exact ⟨toggle m p bird,by rw [toggle_value,first];simp,
    by rw [toggle_value,second];simp,h,by simp [toggle,on]⟩

theorem one_answer_contains_pair (q : Bool × Mask) (p : LittlePoint) (a b : Fin 4) :
    ∃ d,packedValue q.1 q.2 d=packedValue q.1 q.2 p ∧ visits a b d := by
  by_contra! no
  have other (d) (both : visits a b d) : packedValue q.1 q.2 d= !(packedValue q.1 q.2 p) := by
    have neq : packedValue q.1 q.2 d≠packedValue q.1 q.2 p := fun eq => no d eq both
    exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ neq
  have atP := two_bird_span a b q.1 q.2 _ other p
  exact (show ∀ v : Bool,v≠ !v by decide) _ atP

#print axioms one_answer_contains_pair
#print axioms two_answers_contain_bird
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
