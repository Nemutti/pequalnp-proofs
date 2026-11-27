import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut ExactStar MultiCutTree.GrantFlow

abbrev Token := Option (LinClause Var) × Var

def receipts (g : Group) : List Token :=
  match g.users with
  | [] => [(none,g.center)]
  | u::us => (u::us).map (fun H => (some H,g.center))

theorem receipts_length (g : Group) : (receipts g).length≤g.charge := by
  cases l : g.users with
  | nil => simpa [receipts,l] using g.nonempty
  | cons a as => simpa [receipts,l] using g.capacity

theorem receipts_center (g : Group) : ∃ a,(a,g.center)∈receipts g := by
  cases l : g.users with
  | nil => exact ⟨none,by simp [receipts,l]⟩
  | cons a as => exact ⟨some a,by simp [receipts,l]⟩

theorem receipts_user (g : Group) (H : LinClause Var) (m : H∈g.users) : (some H,g.center)∈receipts g := by
  cases l : g.users with
  | nil => simp [l] at m
  | cons a as =>
    rw [receipts,l]
    exact List.mem_map.mpr ⟨H,l ▸ m,rfl⟩

noncomputable def grants (ts : List Token) (H : LinClause Var) : Finset Var := by
  classical exact Finset.univ.filter (fun x => (some H,x)∈ts)

theorem ledger_length (gs : List Group) : (gs.flatMap receipts).length≤(gs.map Group.charge).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have lo := receipts_length g
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    omega

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

/-- The issuer/cell pairs record the two coordinates needed in guard counting without
assuming uniqueness of a grant cell across distinct issuers. -/
theorem trace_ledger (nd : (t.map Action.output).Nodup) :
    ∃ ts : List Token,178+2*total t Action.weakCost+ts.length+OwnerInventory.slack D≤2*t.length+noDirect t ∧
      (∀ w : Crit,∃ a x,(a,x)∈ts ∧ x∈critEdge w) ∧
      ∀ H j,j∈cuts D → residual H (grants ts H) (markedAt D Astra178.edges j)≤targetWaste H (markedAt D Astra178.edges j) := by
  classical
  let trees := (cuts D).toList.map (markedAt D Astra178.edges)
  have good : ∀ p∈trees,legal raw Astra178.edges p ∧ forced raw p := by
    intro p pm
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp pm
    exact full_good D _ nd j (starCuts_active D (Finset.mem_toList.mp jm))
  obtain ⟨gs,budget,cover,control⟩ := forest_plan trees good
  let ts := gs.flatMap receipts
  have le := ledger_length gs
  have base := length_with_cost D nd
  simp only [trees,List.map_map,Function.comp_def,sum_list_nodes] at budget
  change (gs.map Group.charge).sum+_≤forestCost D at budget
  refine ⟨ts,by unfold OwnerInventory.slack; dsimp only [ts]; omega,?_,?_⟩
  · intro w
    have occ := every_raw_axiom_active D essential
    have eocc (E : Finset Var) (m : E∈Astra178.edges) := occ (edgeClause E) (edges_sub_raw (Finset.mem_image.mpr ⟨E,m,rfl⟩))
    obtain ⟨j,jm,em⟩ := all_edges_somewhere D Astra178.edges nd eocc _ (crit_edge_mem_edges w)
    obtain ⟨g,gm,hit⟩ := cover _ (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr jm,rfl⟩) _ em
    obtain ⟨a,receipt⟩ := receipts_center g
    exact ⟨a,g.center,List.mem_flatMap.mpr ⟨g,gm,receipt⟩,hit⟩
  · intro H j jm
    apply control H _ _ _ (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr jm,rfl⟩)
    intro g gm user
    have receipt : (some H,g.center)∈ts := List.mem_flatMap.mpr ⟨g,gm,receipts_user _ _ user⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,receipt⟩

#print axioms trace_ledger
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

