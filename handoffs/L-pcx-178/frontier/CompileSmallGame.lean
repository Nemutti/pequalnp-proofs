import MinorPackedHull
-- 5f665d8111c85b478db3729dffba6696dd55977cb691cd1ff18ba3088ea1df6b
import ProjectedSchedule
-- 5dd29b290f9c565e5d03d1dafe8f9c6101a8b5b2ed7bc6908a84d32fbd2a282c
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity
open PEqualNP.Outside.RectangleSearch (embedPoint LittlePoint LittleCell deleteIndex absent)

abbrev Probe := Sum LittleCell (Bool × Mask)
def probeTest (q : Probe) (p : LittlePoint) : Prop :=
  match q with
  | .inl v => p v.2=v.1
  | .inr (s,m) => packedValue s m p=true

def probeFee : Probe→Nat
  | .inl _ => 0
  | .inr _ => 1

private theorem restore {n : Nat} [NeZero n] {v c : Fin (n+1)} (h : v≠c) :
    c.succAbove (deleteIndex c v)=v := by
  simpa [deleteIndex,h] using Classical.choose_spec (Fin.exists_succAbove_eq h)

private theorem remove_insert {n : Nat} [NeZero n] (c : Fin (n+1)) (r : Fin n) :
    deleteIndex c (c.succAbove r)=r :=
  Fin.succAbove_right_injective (restore (Fin.succAbove_ne c r))

theorem represent_probe (c : Var) (f : Finset Var) (kept : keepOnMinor c f=true) :
    ∃ q : Probe,probeFee q=(if f.card=1 then 0 else 1) ∧
      ∀ p,test f (embedPoint c p) ↔ probeTest q p := by
  by_cases one : f.card=1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
    have coords : v.1≠c.1 ∧ v.2≠c.2 := by simpa [keepOnMinor] using kept
    refine ⟨.inl (deleteIndex c.1 v.1,deleteIndex c.2 v.2),by simp [probeFee],?_⟩
    intro p
    rw [on_singleton]
    change decide (embedPoint c p v.2=v.1)=true ↔ _
    simp only [decide_eq_true_eq,embedPoint,if_neg coords.2,probeTest]
    conv_lhs => rhs; rw [←restore coords.1]
    exact Fin.succAbove_right_inj
  · obtain ⟨s,m,repr⟩ := packed_form c f
    refine ⟨.inr (s,m),by simp [probeFee,one],?_⟩
    intro p
    change test f (embedPoint c p) ↔ packedValue s m p=true
    rw [←repr]
    simp [test,PortalAffine.ans]

def Available (pool : List (LittlePoint→Prop)) (A : LittlePoint→Prop) : Prop :=
  A∈pool ∨ ∃ b : Fin 4,A=absent b

def Closed (G : LittlePoint→Prop) := ∀ S : Finset LittlePoint,
  (∀ d∈S,G d) → ∀ d∈packedHull S,G d

inductive Built : List Probe → List (LittlePoint→Prop) → Prop
  | nil : Built [] []
  | add {qs pool A B G} (q : Probe) (prev : Built qs pool)
    (left : Available pool A) (right : Available pool B) (shape : Closed G)
    (yes : ∀ p,G p → probeTest q p → A p)
    (no : ∀ p,G p → ¬probeTest q p → B p) : Built (q::qs) (G::pool)

private theorem row_replacement (c : Var) {C : Guard} (rawRow : C∈rows) :
    ∃ b : Fin 4,∀ p,bad C (embedPoint c p) → absent b p := by
  obtain ⟨i,absentOn⟩ := program_signature ProgramOn.nil (fun _ => 0) C (Or.inl rawRow)
  have missing (p) (deny : bad C (embedPoint c p)) : ∀ h,embedPoint c p h≠i :=
    absentOn _ (by simp) deny
  by_cases fixed : i=c.1
  · exact ⟨0,fun p m => ((missing p m c.2) (by simp [embedPoint,fixed])).elim⟩
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq fixed
    refine ⟨b,?_⟩
    intro p m h eq
    apply missing p m (c.2.succAbove h)
    simp [embedPoint,Fin.succAbove_ne,remove_insert,eq]

private theorem available_extend {pool A G} (a : Available pool A) : Available (G::pool) A :=
  a.elim (fun m => Or.inl (List.mem_cons_of_mem _ m)) Or.inr

theorem compile_minor (c : Var) {fs hs} (pg : DomainProgram (embedPoint c) fs hs)
    (remain : ∀ f∈fs,keepOnMinor c f=true) :
    ∃ qs pool,Built qs pool ∧ qs.length=fs.length ∧ (qs.map probeFee).sum=(otherForms fs).length ∧
      ∀ C,Reg hs C → ∃ G,Available pool G ∧ ∀ p,bad C (embedPoint c p) → G p := by
  induction pg with
  | nil =>
    refine ⟨[],[],.nil,rfl,rfl,?_⟩
    intro C reg
    obtain ⟨b,ok⟩ := row_replacement c (reg.resolve_right (by simp))
    exact ⟨absent b,Or.inr ⟨b,rfl⟩,ok⟩
  | @query fs hs A B G f prev left right yes no ih =>
    obtain ⟨qs,pool,small,size,fee,transfer⟩ := ih (fun q m => remain q (List.mem_cons_of_mem _ m))
    obtain ⟨a,la,ontoA⟩ := transfer A left
    obtain ⟨b,lb,ontoB⟩ := transfer B right
    obtain ⟨q,cost,rep⟩ := represent_probe c f (remain _ (List.mem_cons_self ..))
    let region := fun p => bad G (embedPoint c p)
    have closed : Closed region := fun S => packed_guard c G S
    have new : Built (q::qs) (region::pool) := .add q small la lb closed
      (fun p m bit => ontoA p (yes p m ((rep p).mpr bit)))
      (fun p m bit => ontoB p (no p m (fun hit => bit ((rep p).mp hit))))
    refine ⟨q::qs,region::pool,new,by simp [size],?_,?_⟩
    · by_cases one : f.card=1 <;> simp [otherForms,one] at fee cost ⊢ <;> omega
    · intro C reg
      rcases reg with raw|used
      · obtain ⟨b,ok⟩ := row_replacement c raw
        exact ⟨absent b,Or.inr ⟨b,rfl⟩,ok⟩
      · rcases List.mem_cons.mp used with rfl|old
        · exact ⟨region,Or.inl (List.mem_cons_self ..),fun _ m => m⟩
        · obtain ⟨P,m,subset⟩ := transfer C (Or.inr old)
          exact ⟨P,available_extend m,subset⟩

#print axioms compile_minor
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
