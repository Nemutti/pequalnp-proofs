import PinLedger
-- ff15aa9c2eb7760e47a683fe75bf6eaeed1a3678b322bb9cb7f114762dafc329
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants

noncomputable instance tokenDecEq : DecidableEq Token := Classical.decEq _

def covers (ts : List Token) : Prop := ∀ w : Crit,∃ a x,(a,x)∈ts ∧ x∈critEdge w

theorem substitute_centers (R : Finset Token) (X : Finset Var)
    (small : X.card≤4) 
    (cover : ∀ w : Crit,∃ x∈X∪R.image Prod.snd,x∈critEdge w) : 12≤R.card := by
  classical
  have lower := Grants.at_least_sixteen _ cover
  have upper := Finset.card_union_le X (R.image Prod.snd)
  have sizes := Finset.card_image_le (s:=R) (f:=Prod.snd)
  omega

theorem row_capacity (ts : List Token) (all_ : covers ts) (b : Fin 5) :
    (ts.toFinset.filter (fun z => z.2.1=b)).card+12≤ts.length := by
  classical
  let A := ts.toFinset
  let R := A.filter (fun z => z.2.1≠b)
  let X := (Finset.univ : Finset (Fin 4)).image (fun h => (b,h))
  have small : X.card≤4 := Finset.card_image_le.trans (by decide)
  have low : 12≤R.card := by
    apply substitute_centers R X small
    intro w
    obtain ⟨a,x,mem,hit⟩ := all_ w
    refine ⟨x,?_,hit⟩
    by_cases same : x.1=b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.2,Finset.mem_univ _,Prod.ext same.symm rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,x),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,same⟩,rfl⟩)
  have sum := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun z => z.2.1=b)
  have high := List.toFinset_card_le ts
  change (A.filter (fun z => z.2.1=b)).card+R.card=A.card at sum
  change (A.filter (fun z => z.2.1=b)).card+12≤ts.length
  change A.card≤ts.length at high
  omega

theorem column_capacity (ts : List Token) (all_ : covers ts) (h : Fin 4) :
    (ts.toFinset.filter (fun z => z.2.2=h)).card+12≤ts.length := by
  classical
  let A := ts.toFinset
  let R := A.filter (fun z => z.2.2≠h)
  let X := ((Finset.univ : Finset (Fin 5)).erase 0).image (fun b => (b,h))
  have small : X.card≤4 := Finset.card_image_le.trans (by decide)
  have low : 12≤R.card := by
    apply substitute_centers R X small
    intro w
    by_cases home : w.1=h
    · obtain ⟨p,q,ne,edge⟩ := Finset.card_eq_two.mp (crit_edge_card w)
      have choose : ∃ x∈critEdge w,x.1≠0 := by
        have here (x : Var) (xm : x∈critEdge w) : x.2=h := by
          change x∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at xm
          rcases Finset.mem_insert.mp xm with rfl|m
          · exact home
          · exact (congrArg Prod.snd (Finset.mem_singleton.mp m)).trans home
        have pm : p∈critEdge w := edge ▸ Finset.mem_insert_self .. 
        have qm : q∈critEdge w := edge ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        by_cases po : p.1=0
        · exact ⟨q,qm,fun qo => ne (Prod.ext (po.trans qo.symm) ((here p pm).trans (here q qm).symm))⟩
        · exact ⟨p,pm,po⟩
      obtain ⟨x,xm,nz⟩ := choose
      have loc : x.2=h := by
        change x∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at xm
        rcases Finset.mem_insert.mp xm with rfl|m
        · exact home
        · exact (congrArg Prod.snd (Finset.mem_singleton.mp m)).trans home
      exact ⟨x,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1,Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩,Prod.ext rfl loc.symm⟩),xm⟩
    · obtain ⟨a,x,mem,hit⟩ := all_ w
      have other : x.2≠h := by
        change x∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at hit
        rcases Finset.mem_insert.mp hit with rfl|m
        · exact home
        · exact fun e => home ((congrArg Prod.snd (Finset.mem_singleton.mp m)).symm.trans e)
      exact ⟨x,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,x),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,other⟩,rfl⟩),hit⟩
  have sum := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun z => z.2.2=h)
  have high := List.toFinset_card_le ts
  change (A.filter (fun z => z.2.2=h)).card+R.card=A.card at sum
  change (A.filter (fun z => z.2.2=h)).card+12≤ts.length
  change A.card≤ts.length at high
  omega

end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger


