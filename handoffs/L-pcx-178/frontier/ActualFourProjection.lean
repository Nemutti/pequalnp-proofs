import FourExposedGeometry
-- bebb52907d61aae5e8bc055503723b7e47f6d801d9a34a876738261376905a3a
import ProjectedSchedule
-- 5dd29b290f9c565e5d03d1dafe8f9c6101a8b5b2ed7bc6908a84d32fbd2a282c
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

theorem fourth_gate_precise_projection {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (k4 : (otherForms (retained t)).length=4) :
    ∃ (b : Fin 5) (h : Fin 4) (R : Finset (Fin 5)), R.card=2 ∧
      (dropCoordinate Prod.snd h (dropCoordinate Prod.fst b (singletonSchedule (retained t)))).length≤3 ∧
      ∀ v : Var, {v}∈(retained t).filter (keepOnMinor (b,h)) → v.1∈R := by
  obtain ⟨Q,size,inside⟩ := four_queries_use_three_birds ht empty nd short many k4
  have ⟨sum,mem⟩ := schedule_facts (retained t)
  have bound := (retained_size_facts ht empty).1
  have spec := spectrum_fourth_103 ht empty nd short many
  simp only [k4] at spec
  have weak : total t Action.weakCost=6 := by omega
  change 85+total t Action.weakCost+(retained t).length≤t.length at bound
  obtain ⟨b,bQ,h,lo⟩ := project_eight_to_three (singletonSchedule (retained t)) (by omega) Q size
    (fun v m => inside v (mem v m))
  refine ⟨b,h,Q.erase b,by rw [Finset.card_erase_of_mem bQ,size],lo,?_⟩
  intro v kept
  obtain ⟨survives,flag⟩ := List.mem_filter.mp kept
  have cell : v∈singletonSchedule (retained t) := List.mem_filterMap.mpr ⟨{v},survives,cellIfSingle_one _⟩
  have off : v.1≠b ∧ v.2≠h := by simpa [keepOnMinor] using flag
  exact Finset.mem_erase.mpr ⟨off.1,inside v (mem v cell)⟩

#print axioms fourth_gate_precise_projection

theorem fourth_gate_minor_game {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (k4 : (otherForms (retained t)).length=4) :
    ∃ (c : Var) (R : Finset (Fin 5)) (fs : List (Finset Var)) (hs : List Guard), R.card=2 ∧
      (∀ v : Var, {v}∈fs → v.1∈R) ∧ (∀ f∈fs,keepOnMinor c f=true) ∧ fs.length≤7 ∧
      (otherForms fs).length=4 ∧ DomainProgram (PEqualNP.Outside.RectangleSearch.embedPoint c) fs hs ∧
      ∃ G,Reg hs G ∧ ∀ d,bad G (PEqualNP.Outside.RectangleSearch.embedPoint c d) := by
  obtain ⟨b,h,R,two,cost,birds⟩ := fourth_gate_precise_projection ht empty nd short many k4
  obtain ⟨gs,pg,_,tr⟩ := compileTracked ht
  obtain ⟨G,reg,why⟩ := tr ∅ empty
  have full (d : Input) : bad G d := why d (by simp [bad,LinClauseSat])
  let c : Var := (b,h)
  obtain ⟨hs,program,win⟩ := minor_guarded_program pg c ⟨G,reg,full⟩
  refine ⟨c,R,_,hs,two,birds,(fun _ m => (List.mem_filter.mp m).2),?_,?_,program,win⟩
  · rw [minor_length,k4]
    change (dropCoordinate Prod.snd h (dropCoordinate Prod.fst b (singletonSchedule (retained t)))).length+4≤7
    omega
  · rw [minor_other,k4]

#print axioms fourth_gate_minor_game
end PEqualNP.Outside.Astra178.Missing

