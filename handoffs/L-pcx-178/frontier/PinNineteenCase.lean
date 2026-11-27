import PinReceiptPattern
-- ced910d61d5fc28e6488db0d0fb523a16441bb39a5ab4889dfac721ee68631a8
import PinSevenIssuer
-- 5f28096a45367d5b2c385bbe7c6ca83147e5445618f87501e8f00c2a62e15e2b
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.FourGuards RowOwners GadgetTree

theorem other_receipt_pattern (ts : List Token) (short : ts.length≤19) (cov : covers ts)
    (a f : Fin 3→Option (LinClause Var)) (distinct : Function.Injective a)
    (out : ∀ i j,f i≠a j) (p : Fin 3→Var) (pins : ∀ i,(a i,p i)∈ts)
    (G : Fin 3→Finset Var) (sameSet : ∀ i j,f i=f j → G i=G j)
    (cap : ∀ i,(G i).card≤2) (grants : ∀ i x,x∈G i → (f i,x)∈ts)
    (k : Fin 3→Fin 5) (block : ∀ i,¬∃ w,privateAt raw (rowClause (k i)) w ∧ ∀ v∈combined p G i,w v=false)
    (different : ¬∀ i,f i=f 0) :
    ∃ A B : Fin 3,∃ d : Var,f A≠f B ∧ (∀ i,(p i).2=d.2 ∧ (p i).1≠d.1) ∧
      (∀ j v,v∈G j → v.2=d.2) ∧
      ∀ z∈ts,z.2.2=d.2 → (∃ i,z.1=a i) ∨ z.1=f A ∨ z.1=f B := by
  classical
  push_neg at different
  obtain ⟨A,ne⟩ := different
  have facts (i : Fin 3) := pair_line (x:=p (first i)) (y:=p (second i)) (cap i) (k i) (block i)
  have di (i) := (facts i).1
  have four (i) := (facts i).2.2.2.1
  obtain ⟨axis,pp,gg⟩ := common_axis p G di (fun i => (facts i).2.2.2.2)
  let T := ts.toFinset.filter (fun z => inLine axis (p 0) z.2)
  have size : T.card≤7 := by
    cases e : axis with
    | false =>
      have h := column_capacity ts cov (p 0).2
      change (ts.toFinset.filter (fun z => inLine axis (p 0) z.2)).card≤7
      simp only [e,inLine,Bool.false_eq_true,ite_false]; omega
    | true =>
      have h := row_capacity ts cov (p 0).1
      change (ts.toFinset.filter (fun z => inLine axis (p 0) z.2)).card≤7
      simp only [e,inLine,ite_true]; omega
  have pin (i) : (a i,p i)∈T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (pins i),pp i⟩
  have all (i x) (m : x∈G i) : (f i,x)∈T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (grants i x m),gg i x m⟩
  have excl (z) (zm : z∈T) := seven_issuers T size a distinct p pin (f A) (f 0) ne (out A) (out 0) _ _
    (four A) (four 0) (all A) (all 0) z zm
  have two (i) : f i=f A ∨ f i=f 0 := by
    obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<(G i).card by rw [four]; decide)
    rcases excl _ (all i x xm) with ⟨j,e⟩|⟨e,_⟩|⟨e,_⟩
    · exact (out i j (congrArg Prod.fst e)).elim
    · exact Or.inl e
    · exact Or.inr e
  have rep : ∃ i j : Fin 3,i≠j ∧ f i=f j := by
    by_contra! inj
    have fi : Function.Injective f := fun i j e => by by_contra n; exact inj i j n e
    have sub : Finset.univ.image f⊆{f A,f 0} := fun v vm => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp vm; simpa using two i
    have b := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ fi] at b
    have small := Finset.card_insert_le (f A) {f 0}
    simp only [Finset.card_singleton,Fintype.card_fin,Finset.card_univ] at small b
    omega
  obtain ⟨I,J,IJ,same⟩ := rep
  have ag := sameSet I J same
  have skips (j i : Fin 3) (ne : i≠j) : p i∉G j := by
    have alt := (show ∀ i j : Fin 3,i≠j → i=first j ∨ i=second j by decide) i j ne
    rcases alt with rfl|rfl
    · exact (facts _).2.1
    · exact (facts _).2.2.1
  have avoid (i) : p i∉G I := by
    by_cases ii : i=I
    · rw [ag]; exact skips J i (fun e => IJ (ii.symm.trans e))
    · exact skips I i ii
  have pi : Function.Injective p := by
    intro i j eq; by_contra ne
    obtain ⟨l,⟨a,b⟩|⟨a,b⟩⟩ := other_pair i j ne
    · exact di l (by simpa [a,b] using eq)
    · exact di l (by simpa [a,b] using eq.symm)
  have neg : axis=false := by
    cases d : axis with
    | false => rfl
    | true =>
      let P := Finset.univ.image p
      let U := (Finset.univ : Finset (Fin 4)).image (fun h => ((p 0).1,h))
      have less : P∪G I⊆U := by
        intro v vm
        have eq : v.1=(p 0).1 := by
          rcases Finset.mem_union.mp vm with pm|gm
          · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp pm; simpa [d,inLine] using pp i
          · simpa [d,inLine] using gg I v gm
        exact Finset.mem_image.mpr ⟨v.2,Finset.mem_univ _,Prod.ext eq.symm rfl⟩
      have sep : Disjoint P (G I) := by
        apply Finset.disjoint_left.mpr; intro v vm
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp vm; exact avoid i
      have count := Finset.card_le_card less
      have pc : P.card=3 := by rw [Finset.card_image_of_injective _ pi]; decide
      have uc : U.card≤4 := Finset.card_image_le.trans (by decide)
      rw [Finset.card_union_of_disjoint sep,pc,four] at count
      omega
  have ph (i) : (p i).2=(p 0).2 := by simpa [neg,inLine] using pp i
  have gh (i v) (m : v∈G i) : v.2=(p 0).2 := by simpa [neg,inLine] using gg i v m
  obtain ⟨d,dm⟩ := Finset.card_pos.mp (show 0<(G I).card by rw [four]; decide)
  have dh := gh I d dm
  refine ⟨A,0,d,ne,?_,fun j v m => (gh j v m).trans dh.symm,?_⟩
  · intro i
    have loc := (ph i).trans dh.symm
    exact ⟨loc,fun e => avoid i (by simpa only [show p i=d from Prod.ext e loc] using dm)⟩
  · intro z zm col
    have tmem : z∈T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr zm,by simpa [neg,inLine] using col.trans dh⟩
    rcases excl _ tmem with ⟨i,e⟩|⟨e,_⟩|⟨e,_⟩
    · exact Or.inl ⟨i,congrArg Prod.fst e⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

#print axioms other_receipt_pattern
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
