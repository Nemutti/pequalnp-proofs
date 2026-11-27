import ThreeCellRestriction
-- 4f4029911a9a1d80158ac55b8b8b3767af9153ea423e8f55a6699cfefc8f9ecd
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount
open PEqualNP.Outside.RectangleSearch (embedPoint LittlePoint)

noncomputable def cellIfSingle (f : Finset Var) : Option Var :=
  if one : f.card=1 then some (Classical.choose (Finset.card_eq_one.mp one)) else none
noncomputable def singletonSchedule (fs : List (Finset Var)) := fs.filterMap cellIfSingle

@[simp] theorem cellIfSingle_one (v : Var) : cellIfSingle {v} = some v := by
  have one : ({v} : Finset Var).card=1 := Finset.card_singleton v
  simp only [cellIfSingle,dif_pos one,Option.some.injEq]
  exact Finset.singleton_inj.mp (Classical.choose_spec (Finset.card_eq_one.mp one)).symm

theorem schedule_facts (fs : List (Finset Var)) :
    (singletonSchedule fs).length+(otherForms fs).length=fs.length ∧
    ∀ v∈singletonSchedule fs,v∈unitCells fs := by
  classical
  induction fs with
  | nil => simp [singletonSchedule,otherForms,unitCells]
  | cons f fs ih =>
    by_cases one : f.card=1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      have front : singletonSchedule ({v}::fs)=v::singletonSchedule fs := by simp [singletonSchedule]
      have back : otherForms ({v}::fs)=otherForms fs := by simp [otherForms]
      have big : unitCells ({v}::fs)=({v}:Finset Var)∪unitCells fs := by simp [unitCells,Finset.biUnion_insert]
      rw [front,back,big]
      constructor
      · simp only [List.length_cons]; omega
      · intro w m
        rcases List.mem_cons.mp m with rfl|old
        · simp
        · exact Finset.mem_union_right _ (ih.2 w old)
    · have front : singletonSchedule (f::fs)=singletonSchedule fs := by simp [singletonSchedule,cellIfSingle,one]
      have back : otherForms (f::fs)=f::otherForms fs := by simp [otherForms,one]
      have big : unitCells (f::fs)=unitCells fs := by simp [unitCells,one]
      rw [front,back,big]
      exact ⟨by simp only [List.length_cons]; omega,ih.2⟩

noncomputable def keepOnMinor (c : Var) (f : Finset Var) : Bool :=
  match cellIfSingle f with
  | none => true
  | some v => decide (v.1≠c.1 ∧ v.2≠c.2)

theorem minor_length (c : Var) (fs : List (Finset Var)) :
    (fs.filter (keepOnMinor c)).length =
      (dropCoordinate Prod.snd c.2 (dropCoordinate Prod.fst c.1 (singletonSchedule fs))).length+
      (otherForms fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases one : f.card=1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      by_cases bird : v.1=c.1 <;> by_cases hole : v.2=c.2 <;>
        simp [keepOnMinor,cellIfSingle_one,singletonSchedule,dropCoordinate,otherForms,bird,hole,List.filter_cons] at ih ⊢ <;> omega
    · simp [keepOnMinor,cellIfSingle,one,List.filter_cons,singletonSchedule,otherForms] at ih ⊢ <;> omega

theorem minor_other (c : Var) (fs : List (Finset Var)) :
    otherForms (fs.filter (keepOnMinor c))=otherForms fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases one : f.card=1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      by_cases both : v.1≠c.1 ∧ v.2≠c.2 <;>
        simpa [List.filter_cons,keepOnMinor,both,otherForms] using ih
    · simpa [List.filter_cons,keepOnMinor,cellIfSingle,otherForms,one] using ih

theorem minor_constant (c : Var) (f : Finset Var) (removed : keepOnMinor c f=false) :
    ¬varies (embedPoint c) f := by
  classical
  by_cases one : f.card=1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
    have intersects : ¬(v.1≠c.1 ∧ v.2≠c.2) := by simpa [keepOnMinor] using removed
    rintro ⟨⟨x,yes⟩,⟨y,no⟩⟩
    apply no
    rw [on_singleton] at yes ⊢
    change decide (embedPoint c y v.2=v.1)=true
    change decide (embedPoint c x v.2=v.1)=true at yes
    by_cases hole : v.2=c.2
    · simpa [embedPoint,hole] using yes
    · have bird : v.1=c.1 := by by_contra n; exact intersects ⟨n,hole⟩
      simp [embedPoint,hole,bird,Fin.succAbove_ne] at yes
  · simp [keepOnMinor,cellIfSingle,one] at removed

theorem minor_guarded_program {fs gs} (pg : ProgramOn fs gs) (c : Var)
    (wins : ∃ G,Reg gs G ∧ ∀ d,bad G d) :
    ∃ hs,DomainProgram (embedPoint c) (fs.filter (keepOnMinor c)) hs ∧
      ∃ G,Reg hs G ∧ ∀ d : LittlePoint,bad G (embedPoint c d) := by
  obtain ⟨hs,program,transfer⟩ := restrict_selected (embedPoint c) (keepOnMinor c) pg (fun f _ => minor_constant c f)
  obtain ⟨G,m,win⟩ := wins
  obtain ⟨K,km,more⟩ := transfer G m
  exact ⟨hs,program,K,km,fun d => more d (win _)⟩

#print axioms minor_guarded_program
end PEqualNP.Outside.Astra178.Missing
