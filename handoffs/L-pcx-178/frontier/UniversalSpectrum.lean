import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

theorem program_price {fs gs} (pg : ProgramOn fs gs) (start : ∃ C,Reg gs C ∧ ∀ d : Input,bad C d) :
    ((otherForms fs).length≤2 → 13≤fs.length) ∧ ((otherForms fs).length≤3 → 12≤fs.length) := by
  have cost := split_forms_cost fs
  obtain ⟨C,reg,full⟩ := start
  have two (lim : (otherForms fs).length≤2) : 13≤fs.length := by
    by_contra! short
    have sig (d : Input) : ∃ i : Fin 5,∀ x : Input,(∀ f∈fs,test f x ↔ test f d) → ∀ h,x h≠i := by
      obtain ⟨i,serve⟩ := program_signature pg d C reg
      exact ⟨i,fun x agree => serve x agree (full x)⟩
    exact few_parity_list_impossible fs sig lim (by omega) (by omega) (by omega)
  refine ⟨two,?_⟩
  intro three
  by_cases small : (otherForms fs).length≤2
  · have := two small; omega
  obtain ⟨f,g,h,only⟩ := three_items (otherForms fs) (by omega)
  by_contra! short
  exact no_three_retained_board pg ⟨C,reg,full⟩ f g h only (by omega)

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem flow_spectrum :
    let k := (otherForms (retained t)).length
    let W := total t Action.weakCost
    let U := universalReuse D+universalBirths D
    (k≤2 → 98+W+U≤t.length) ∧ (k≤3 → 97+W+U≤t.length) := by
  obtain ⟨gs,pg,len,avail⟩ := compileTracked ht
  have empty : (∅ : Guard)∈t.map Action.output := by
    rw [←D.rootEmpty]
    exact List.mem_map_of_mem (f:=Action.output) (List.getElem_mem _)
  obtain ⟨C,reg,cover⟩ := avail ∅ empty
  have price := program_price pg ⟨C,reg,fun d => cover d (by simp [bad,LinClauseSat])⟩
  have bound := retained_with_universal_flow D
  dsimp only
  constructor <;> intro lim
  · have := price.1 lim; omega
  · have := price.2 lim; omega

private theorem universal_from_parents (e : Action Var) (out : universal e.output) (zero : universalBirth e=0) :
    ∀ C∈e.inputs,universal C := by
  classical
  cases e with
  | ax C => simp [Action.inputs]
  | weak C B =>
    change universal B at out
    by_cases c : universal C
    · simpa [Action.inputs] using c
    · simp [universalBirth,paid,weight,universalAxiom,Action.inputs,Action.output,c,out] at zero
  | res C B f =>
    change universal (C.erase (f,false) ∪ B.erase (f,true)) at out
    by_cases c : universal C <;> by_cases b : universal B <;>
      simp_all [universalBirth,paid,weight,universalAxiom,Action.inputs,Action.output]

theorem saturated_universal_nodes (short : t.length≤103)
    (sat : ((otherForms (retained t)).length≤2 ∧ 5≤total t Action.weakCost) ∨
           ((otherForms (retained t)).length≤3 ∧ 6≤total t Action.weakCost)) :
    ∀ i∈D.nodes,universal t[i.val].output →
      D.outdegree i≤1 ∧ ∀ C∈t[i.val].inputs,universal C := by
  classical
  have spec := flow_spectrum D
  have fee : universalReuse D+universalBirths D=0 := by
    rcases sat with ⟨k,w⟩|⟨k,w⟩
    · have := spec.1 k; omega
    · have := spec.2 k; omega
  intro i hi yes
  have u := Finset.single_le_sum (f:=fun j : Fin t.length => (D.outdegree j-1)*weight t[j.val].output)
    (fun _ _ => Nat.zero_le _) hi
  have b := Finset.single_le_sum (f:=fun j : Fin t.length => universalBirth t[j.val]) (fun _ _ => Nat.zero_le _) hi
  change (D.outdegree i-1)*weight t[i.val].output≤universalReuse D at u
  change universalBirth t[i.val]≤universalBirths D at b
  simp [weight,yes] at u
  exact ⟨by omega,universal_from_parents _ yes (by omega)⟩

#print axioms saturated_universal_nodes
end PEqualNP.Outside.Astra178.Missing
