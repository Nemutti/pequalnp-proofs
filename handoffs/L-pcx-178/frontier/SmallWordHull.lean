import SmallWordMasks
-- 06690916d7f2277247e06435e0f277d5b8e232f5bafa88eb5fce4c59aa91973b
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def columnCode (i : Fin 1024) (shift : Nat) : Fin 8 := ⟨(i.val/shift)%8,Nat.mod_lt _ (by decide)⟩
def unpackMask (i : Fin 1024) : Bool × Mask :=
  (decide (512≤i.val),columnCode i 1,columnCode i 8,columnCode i 64)
def packMask (s : Bool) (m : Mask) : Fin 1024 :=
  ⟨(if s then 512 else 0)+m.1.val+8*m.2.1.val+64*m.2.2.val,by
    have := m.1.isLt;have := m.2.1.isLt;have := m.2.2.isLt;cases s <;> simp <;> omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem mask_roundtrip : ∀ s m,unpackMask (packMask s m)=(s,m) := by decide

def planes : List (BitVec 64) := List.ofFn fun i : Fin 1024 =>
  let m := unpackMask i
  planeWord m.1 m.2

def intersectContaining (S : BitVec 64) : List (BitVec 64) → BitVec 64
  | [] => ~~~0
  | w::ws =>
    let rest := intersectContaining S ws
    if S &&& ~~~w=0 then rest &&& w else rest

private theorem mem_and (a b : BitVec 64) (p : LittlePoint) :
    p∈regionOf (a &&& b) ↔ p∈regionOf a ∧ p∈regionOf b := by simp [regionOf]

theorem intersect_spec (S : BitVec 64) (ws : List (BitVec 64)) (p : LittlePoint) :
    p∈regionOf (intersectContaining S ws) ↔
      ∀ w∈ws,regionOf S⊆regionOf w → p∈regionOf w := by
  induction ws with
  | nil =>
    simp only [intersectContaining,regionOf,Finset.mem_filter,Finset.mem_univ,true_and,
      BitVec.getLsbD_not,(encodePoint p).isLt,decide_true,Bool.true_and,BitVec.getLsbD_zero]
    simp
  | cons w ws ih =>
    by_cases used : S &&& ~~~w=0
    · rw [intersectContaining,if_pos used,mem_and,ih]
      simp [List.mem_cons,or_imp,forall_and, (subset_iff_word S w).mpr used,and_comm]
    · rw [intersectContaining,if_neg used,ih]
      have gap : ¬regionOf S⊆regionOf w := fun sub => used ((subset_iff_word S w).mp sub)
      simp [List.mem_cons,or_imp,forall_and,gap]

private theorem complemented (s : Bool) (m : Mask) (p : LittlePoint) :
    packedValue (!s) m p= !(packedValue s m p) := by
  unfold packedValue value tableValue
  cases s <;> simp

theorem packed_word_hull (S : BitVec 64) (p : LittlePoint) :
    p∈regionOf (intersectContaining S planes) ↔ p∈packedHull (regionOf S) := by
  rw [intersect_spec]
  simp only [packedHull,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro all s m b eq
    have holds (z : Bool) (same : ∀ q∈regionOf S, packedValue z m q=true) :
        packedValue z m p=true := by
      have w : planeWord z m∈planes := List.mem_ofFn.mpr ⟨packMask z m,by simp [mask_roundtrip]⟩
      exact (regionOf_word _ p).mp (all _ w (fun q mem => (regionOf_word _ q).mpr (same q mem)))
    cases b with
    | true => exact holds s eq
    | false =>
      have h := holds (!s) (fun q mem => by simp [complemented,eq q mem])
      simpa [complemented] using h
  · intro all w member sub
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    let m := unpackMask i
    change p∈regionOf (planeWord m.1 m.2)
    apply (regionOf_word _ _).mpr
    apply all m.1 m.2 true
    intro q mem
    exact (regionOf_word _ _).mp (sub mem)

#print axioms packed_word_hull
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
