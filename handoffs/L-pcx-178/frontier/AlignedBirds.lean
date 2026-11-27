import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity

private def nonrawInput (K : Finset (LinClause Var)) : Action Var → Option (LinClause Var)
  | .weak C _ => if C∈K then none else some C
  | _ => none

private theorem find_two_nonraw (K : Finset (LinClause Var)) (t : List (Action Var))
    (two : total t Action.weakCost=total t (rawWeak K)+2) :
    ∃ A B : LinClause Var, ∀ C D, Action.weak C D∈t → C∉K → C=A ∨ C=B := by
  have costs (l : List (Action Var)) : (l.filterMap (nonrawInput K)).length+total l (rawWeak K)=total l Action.weakCost := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases e with
      | ax C => simpa [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost] using ih
      | res C D f => simpa [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost] using ih
      | weak C D =>
        by_cases key : C∈K <;> simp [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost,key] at ih ⊢ <;> omega
  let ls := t.filterMap (nonrawInput K)
  have len : ls.length=2 := by have h := costs t; change ls.length+_= _ at h; omega
  obtain ⟨A,B,eq⟩ : ∃ A B, ls=[A,B] := by
    cases e : ls with
    | nil => simp [e] at len
    | cons a more =>
      cases more with
      | nil => simp [e] at len
      | cons b rest =>
        have re : rest=[] := by apply List.length_eq_zero_iff.mp; simpa [e] using len
        exact ⟨a,b,by simp [re]⟩
  refine ⟨A,B,?_⟩
  intro C D he key
  have ins : C∈ls := List.mem_filterMap.mpr ⟨_,he,by simp [nonrawInput,key]⟩
  simpa [eq] using ins


def exposed (t : List (Action Var)) (w : Crit) : Prop :=
  Disjoint (critEdge w) (collect (star (edges.image encode)) t) ∧
    encode (critEdge w)∉collect (resUse (edges.image encode)) t

private theorem other_bird_seen : ∀ w : Crit, ∀ b : Fin 5, ∀ h : Fin 4,
    h≠w.1 → (b,w.1)∉critEdge w → ∃ i : Fin 6, variant w i (b,h)=true := by
  decide +kernel

private theorem removal_witness {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var)∈t.map Action.output) (A B : LinClause Var)
    (only : ∀ C D,Action.weak C D∈t → C∉edges.image encode → C=A ∨ C=B)
    {w : Crit} (free : exposed t w) {x : Var} (on : x∈critEdge w) (i : Fin 6) :
    (pos x∈A ∧ ¬LinClauseSat (removeBird (variant w i) x) A) ∨
    (pos x∈B ∧ ¬LinClauseSat (removeBird (variant w i) x) B) := by
  classical
  have key : encode (critEdge w)∈edges.image encode := Finset.mem_image.mpr ⟨_,crit_edge_mem_edges w,rfl⟩
  obtain ⟨e,mem,act⟩ := positive_trace edges edges_sub_raw (critEdge w) x on (variant w i)
    (variant_on w i x on) raw_no_nonsingleton (variant_sole w i) ht empty
  cases e with
  | ax C => exact act.elim
  | res C D f =>
    obtain ⟨rfl,out|rfl⟩ := act
    · exact (Finset.disjoint_left.mp free.1 on (mem_collect.mpr ⟨_,mem,by simp [star,out]⟩)).elim
    · exact (free.2 (mem_collect.mpr ⟨_,mem,by simp [resUse,use,key]⟩)).elim
  | weak C D =>
    have outside : C∉edges.image encode := by
      rintro c
      obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp c
      exact no_positive act.1
    rcases only C D mem outside with rfl|rfl
    · exact Or.inl act
    · exact Or.inr act

private theorem misses_other_pos {a : Var→Bool} {v z : Var} (ne : z≠v) (on : a z=true)
    {C : LinClause Var} (bad : ¬LinClauseSat (removeBird a v) C) : pos z∉C := by
  intro p
  exact bad ⟨_,p,(singleton_sat _ _ _).mpr (by simpa [removeBird,ne] using on)⟩

theorem exposed_birds_align {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var)∈t.map Action.output)
    (two : total t Action.weakCost=total t (rawWeak (edges.image encode))+2)
    {w v : Crit} (wFree : exposed t w) (vFree : exposed t v) (diff : v.1≠w.1)
    (z : Var) (vz : z∈critEdge v) : (z.1,w.1)∈critEdge w := by
  classical
  obtain ⟨A,B,only⟩ := find_two_nonraw _ _ two
  have otherHole : z.2=v.1 := by
    rcases (show z=((pairAt v.2).1,v.1) ∨ z=((pairAt v.2).2,v.1) by
      simpa [critEdge,edgeOf] using vz) with rfl|rfl <;> rfl
  by_contra outside
  obtain ⟨i,hit⟩ := other_bird_seen w z.1 z.2 (fun eq => diff (otherHole.symm.trans eq)) outside
  have hitZ : variant w i z=true := hit
  have notIn : z∉critEdge w := by
    intro zw
    have wh : z.2=w.1 := by
      rcases (show z=((pairAt w.2).1,w.1) ∨ z=((pairAt w.2).2,w.1) by
        simpa [critEdge,edgeOf] using zw) with rfl|rfl <;> rfl
    exact diff (otherHole.symm.trans wh)
  obtain ⟨x,y,ne,xy⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have xw : x∈critEdge w := xy ▸ Finset.mem_insert_self _ _
  have yw : y∈critEdge w := xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have zx : z≠x := by rintro rfl; exact notIn xw
  have zy : z≠y := by rintro rfl; exact notIn yw
  have hx := removal_witness ht empty A B only wFree xw i
  have hy := removal_witness ht empty A B only wFree yw i
  have hz := removal_witness ht empty A B only vFree vz 0
  rcases hx with ⟨px,bx⟩|⟨px,bx⟩ <;> rcases hy with ⟨py,by'⟩|⟨py,by'⟩
  · exact misses_other_pos ne.symm (variant_on w i y yw) bx py
  · exact hz.elim (fun h => misses_other_pos zx hitZ bx h.1) (fun h => misses_other_pos zy hitZ by' h.1)
  · exact hz.elim (fun h => misses_other_pos zy hitZ by' h.1) (fun h => misses_other_pos zx hitZ bx h.1)
  · exact misses_other_pos ne.symm (variant_on w i y yw) bx py

#print axioms exposed_birds_align
end PEqualNP.Outside.Astra178.CollisionCount
