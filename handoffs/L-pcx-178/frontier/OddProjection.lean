import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def oddColumns (a : Var→Bool) :=
  ∀ h : Fin 4,Odd ((Finset.univ : Finset (Fin 5)).filter fun b => a (b,h)=true).card

theorem odd_column_zero (a : Var→Bool) (v : Var) (legal : oddColumns a)
    (others : Odd ((Finset.univ.erase v.1).filter fun b => a (b,v.2)=true).card) : a v=false := by
  classical
  cases av : a v with
  | false => rfl
  | true =>
    let R := (Finset.univ.erase v.1).filter fun b => a (b,v.2)=true
    have whole := legal v.2
    have notIn : v.1∉R := by simp [R]
    have partition : (Finset.univ.filter fun b => a (b,v.2)=true)=insert v.1 R := by
      ext x
      by_cases same : x=v.1
      · subst x; simp [av]
      · simp [R,same,Ne.symm same]
    rw [partition,Finset.card_insert_of_notMem notIn] at whole
    obtain ⟨k,kp⟩ := whole
    obtain ⟨l,lp⟩ := others
    change R.card=2*l+1 at lp
    omega

theorem skipped_singleton_on_odd {s j i left : Fin t.length} (v : Var)
    (nd : (t.map Action.output).Nodup)
    (sat : ∀ n∈D.nodes,boardZ (line (t:=t) n) →
      D.outdegree n≤1 ∧ ∀ C∈t[n.val].inputs,boardZ C)
    (row : t[s.val]=.ax (rowClause v.1)) (route : FalsePath.Forced (validSlotUse D) s i)
    (active : D.active left) (z : boardZ (line (t:=t) left))
    (rule : t[i.val]=.res (line (t:=t) left) (line (t:=t) j) {v})
    (a : Var→Bool) (legal : oddColumns a) (bad : ¬LinClauseSat a (line (t:=t) i)) :
    ¬LinClauseSat a (line (t:=t) j) := by
  have zero := odd_column_zero a v legal (deletion_enforces_odd D nd sat v row route active z rule a bad)
  rintro ⟨q,qm,on⟩
  by_cases eq : q=(({v} : Finset Var),true)
  · subst q
    simpa [LinEqSat,Finset.filter_singleton,zero] using on
  · apply bad ⟨q,?_,on⟩
    change _∈t[i.val].output
    rw [rule]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,qm⟩)

#print axioms skipped_singleton_on_odd
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
