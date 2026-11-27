import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

def dropCoordinate {α β : Type} [DecidableEq β] (f : α→β) (i : β) (xs : List α) :=
  xs.filter fun a => decide (f a ≠ i)

theorem drop_coordinate_sum {α β : Type} [DecidableEq β] (f : α→β)
    (S : Finset β) (xs : List α) (covered : ∀ a∈xs,f a∈S) :
    (∑ i∈S,(dropCoordinate f i xs).length)=(S.card-1)*xs.length := by
  classical
  induction xs with
  | nil => simp [dropCoordinate]
  | cons a xs ih =>
    have fa := covered a (List.mem_cons_self ..)
    have old := ih (fun v m => covered v (List.mem_cons_of_mem _ m))
    have add (i : β) : (dropCoordinate f i (a::xs)).length =
        (if i≠f a then 1 else 0)+(dropCoordinate f i xs).length := by
      by_cases same : f a=i
      · subst i; simp [dropCoordinate]
      · simp [dropCoordinate,List.filter_cons,same,Ne.symm same,Nat.add_comm]
    have first : (∑ i∈S,if i≠f a then 1 else 0)=S.card-1 := by
      rw [←Finset.card_filter]
      have eq : (S.filter fun i => i≠f a)=S.erase (f a) := by ext i; simp [and_comm]
      rw [eq,Finset.card_erase_of_mem fa]
    simp only [add,Finset.sum_add_distrib,first,old,List.length_cons,Nat.mul_succ]
    omega

theorem project_eight_to_three (xs : List Var) (size : xs.length≤8) (Q : Finset (Fin 5))
    (three : Q.card=3) (only : ∀ v∈xs,v.1∈Q) :
    ∃ b∈Q,∃ h : Fin 4,(dropCoordinate Prod.snd h (dropCoordinate Prod.fst b xs)).length≤3 := by
  classical
  have sum := drop_coordinate_sum Prod.fst Q xs only
  have pick : ∃ b∈Q,(dropCoordinate Prod.fst b xs).length≤5 := by
    by_contra! many
    have big := Finset.sum_le_sum (s:=Q) (f:=fun _ => 6) (g:=fun b => (dropCoordinate Prod.fst b xs).length)
      (fun i m => many i m)
    rw [sum] at big
    simp [three] at big
    omega
  obtain ⟨b,mem,small⟩ := pick
  let rest := dropCoordinate Prod.fst b xs
  have total := drop_coordinate_sum Prod.snd (Finset.univ : Finset (Fin 4)) rest (fun _ _ => Finset.mem_univ _)
  refine ⟨b,mem,?_⟩
  change ∃ h : Fin 4,(dropCoordinate Prod.snd h rest).length≤3
  by_contra! all
  have large := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin 4 => 4)
    (g:=fun h => (dropCoordinate Prod.snd h rest).length) (fun i _ => all i)
  rw [total] at large
  simp at large
  change rest.length≤5 at small
  omega

#print axioms project_eight_to_three
end PEqualNP.Outside.Astra178.Missing
