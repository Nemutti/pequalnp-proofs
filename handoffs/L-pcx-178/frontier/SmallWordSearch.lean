import SmallIndexedWires
-- d9a3c5e0e3075dbadffbee33de3f4201cb669490fb79843bb2430e9ebc4f9f61
import SmallWordHull
-- 8b88334e117fd343007270d9c831a413ff438347a53d05e574b722ee5424c52b
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint LittleCell absent)

abbrev Word := BitVec 64
abbrev Needs := Nat → Word

def singletonWord (v : LittleCell) : Word := wordOf fun p => decide (p v.2=v.1)
def absentWord (b : Fin 4) : Word := wordOf fun p => decide (∀ h,p h≠b)
def probeWord : Probe → Word
  | .inl v => singletonWord v
  | .inr (s,m) => planeWord s m

def cellWords : List Word := (List.ofFn fun b : Fin 4 =>
  List.ofFn fun h : Fin 3 => singletonWord (b,h)).flatten
def choices : List (Nat × Word) :=
  (cellWords.map (fun w => (0,w))) ++ (planes.map (fun w => (1,w)))

theorem choice_mem (q : Probe) : (probeFee q,probeWord q)∈choices := by
  rcases q with ⟨b,h⟩|⟨s,m⟩
  · apply List.mem_append.mpr; left
    apply List.mem_map.mpr
    refine ⟨singletonWord (b,h),?_,rfl⟩
    apply List.mem_flatten.mpr
    exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,List.mem_ofFn.mpr ⟨h,rfl⟩⟩
  · apply List.mem_append.mpr; right
    apply List.mem_map.mpr
    refine ⟨planeWord s m,List.mem_ofFn.mpr ⟨packMask s m,?_⟩,rfl⟩
    simp [mask_roundtrip]

theorem probeWord_spec (q : Probe) (p : LittlePoint) : p∈regionOf (probeWord q) ↔ probeTest q p := by
  rcases q with v|⟨s,m⟩
  · simp only [probeWord,singletonWord,regionOf_word,probeTest,decide_eq_true_eq]
  · exact regionOf_word _ p

def splitNeeds (n : Needs) (a b : Nat) (q : Word) : Needs :=
  let r := intersectContaining (n 0) planes
  fun i => (n (i+1) ||| (if i=a then r &&& q else 0)) |||
    (if i=b then r &&& ~~~q else 0)

def holdsNeeds (n : Needs) (pool : List (LittlePoint→Prop)) :=
  ∀ (i : Nat) (hi : i<pool.length) (p : LittlePoint),p∈regionOf (n i) → pool[i] p

private theorem word_or (x y : Word) (p : LittlePoint) :
    p∈regionOf (x ||| y) ↔ p∈regionOf x ∨ p∈regionOf y := by simp [regionOf]
private theorem word_and (x y : Word) (p : LittlePoint) :
    p∈regionOf (x &&& y) ↔ p∈regionOf x ∧ p∈regionOf y := by simp [regionOf]
private theorem word_not (x : Word) (p : LittlePoint) :
    p∈regionOf (~~~x) ↔ p∉regionOf x := by simp [regionOf,(encodePoint p).isLt]

theorem splitNeeds_sound (n : Needs) (pool : List (LittlePoint→Prop))
    {G : LittlePoint→Prop} {w : Wire} (given : holdsNeeds n (G::pool)) (closed : Closed G)
    (a : w.left<pool.length) (b : w.right<pool.length)
    (yes : ∀ p,G p → probeTest w.q p → pool[w.left] p)
    (no : ∀ p,G p → ¬probeTest w.q p → pool[w.right] p) :
    holdsNeeds (splitNeeds n w.left w.right (probeWord w.q)) pool := by
  have root (p : LittlePoint) (m : p∈regionOf (intersectContaining (n 0) planes)) : G p :=
    closed _ (fun d mem => given 0 (by simp) d mem) p ((packed_word_hull _ p).mp m)
  intro i hi p h
  simp only [splitNeeds,word_or] at h
  rcases h with (old|on)|off
  · exact given (i+1) (by simp; omega) p old
  · by_cases eq : i=w.left
    · subst i
      rw [if_pos rfl,word_and,probeWord_spec] at on
      exact yes p (root p on.1) on.2
    · simp [eq,regionOf] at on
  · by_cases eq : i=w.right
    · subst i
      rw [if_pos rfl,word_and,word_not,probeWord_spec] at off
      exact no p (root p off.1) off.2
    · simp [eq,regionOf] at off

def scanGraph : List (Nat × Nat) → Needs → Nat → Bool
  | [],n,_ => (List.finRange 4).all fun b => n b.val &&& ~~~(absentWord b)=0
  | (a,b)::rest,n,credit => choices.any fun (cost,q) =>
      decide (cost≤credit) && scanGraph rest (splitNeeds n a b q) (credit-cost)

theorem scanGraph_complete {ws pool} (built : Wired ws pool) (n : Needs)
    (ok : holdsNeeds n (withLeaves pool)) (credit : Nat)
    (allowed : (ws.map (fun w => probeFee w.q)).sum≤credit) :
    scanGraph (ws.map (fun w => (w.left,w.right))) n credit=true := by
  induction built generalizing n credit with
  | nil =>
    simp only [List.map_nil,scanGraph,List.all_eq_true]
    intro b _
    apply decide_eq_true
    apply (subset_iff_word _ _).mp
    intro p m
    apply (regionOf_word _ p).mpr
    apply decide_eq_true (p:=∀ h,p h≠b)
    have hit := ok b.val (by simp [withLeaves]) p m
    fin_cases b <;> exact hit
  | @add ws pool G w prev a b closed yes no ih =>
    simp only [List.map_cons,List.sum_cons] at allowed
    simp only [List.map_cons,scanGraph,List.any_eq_true]
    refine ⟨(probeFee w.q,probeWord w.q),choice_mem w.q,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,ih _ (splitNeeds_sound n (withLeaves pool) ok closed a b yes no) _ (by omega)⟩

#print axioms scanGraph_complete
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
