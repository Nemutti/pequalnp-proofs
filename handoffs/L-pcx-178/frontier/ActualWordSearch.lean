import ActualIndexedGame
-- c737fdd3b42d7a9c3de4de18e1733aab5b1dde677eb640188a99ec66948233a7
import SmallWordSearch
-- f71374040d38322ef4baba7c60f3746c10353bd8d340630d95937c3542dffc39
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.ProofComplexity CollisionCount
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def rootNeeds : Needs := fun i => if i=0 then ~~~0 else 0

def legalShape : List (Nat×Nat) → Prop
  | [] => True
  | (a,b)::es => a<es.length+4 ∧ b<es.length+4 ∧ legalShape es

theorem wired_shape {ws pool} (graph : Wired ws pool) :
    ws.length=pool.length ∧ legalShape (ws.map (fun w => (w.left,w.right))) := by
  induction graph with
  | nil => exact ⟨rfl,trivial⟩
  | @add ws pool G w prev a b closed yes no ih =>
    obtain ⟨size,valid⟩ := ih
    refine ⟨by simp [size],?_⟩
    simp only [List.map_cons,legalShape,List.length_map,size]
    exact ⟨by simpa [withLeaves] using a,by simpa [withLeaves] using b,valid⟩

theorem fourth_case_scans {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (many : 3≤total t Action.weakCost)
    (four : (otherForms (retained t)).length=4) :
    ∃ es : List (Nat×Nat),es.length≤7 ∧ legalShape es ∧ scanGraph es rootNeeds 4=true := by
  obtain ⟨ws,G,prior,built,len,cost,full,_⟩ := fourth_case_indexed_circuit tr empty nd short many four
  refine ⟨_,by simpa using len,(wired_shape built).2,scanGraph_complete built rootNeeds ?_ 4 cost⟩
  intro i hi p mem
  cases i with
  | zero => exact full p
  | succ j => simp [rootNeeds,regionOf] at mem

#print axioms fourth_case_scans
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
