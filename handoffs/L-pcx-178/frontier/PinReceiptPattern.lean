import PinCapacity
-- a0d4c935cd67d13a568c440af9fe518d998883b368889ccd8a1abed9beb77d9b
import PinPairFork
-- 748014d63689df0369deded23cd5db7205dec847f82f80a74d308de13fc408e6
import PinLineCount
-- 00ac38eafb548c4fa8167c0468c8af0b401beac33ea61f92581f867554ccdd21
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.FourGuards RowOwners GadgetTree

theorem receipt_pattern (ts : List Token) (short : ts.length≤18) (cov : covers ts)
    (a f : Fin 3→Option (LinClause Var)) (distinct : Function.Injective a)
    (out : ∀ i j,f i≠a j) (p : Fin 3→Var) (pins : ∀ i,(a i,p i)∈ts)
    (G : Fin 3→Finset Var) (sameSet : ∀ i j,f i=f j → G i=G j)
    (cap : ∀ i,(G i).card≤2) (grants : ∀ i x,x∈G i → (f i,x)∈ts)
    (k : Fin 3→Fin 5) (block : ∀ i,¬∃ w,privateAt raw (rowClause (k i)) w ∧ ∀ v∈combined p G i,w v=false) :
    ∃ h : Fin 4,(∀ i,(p i).2=h ∧ f i=f 0 ∧ k i=(p i).1) ∧ Function.Injective k := by
  classical
  have facts (i : Fin 3) := pair_line (x:=p (first i)) (y:=p (second i)) (cap i) (k i) (block i)
  have di (i) := (facts i).1
  have four (i) := (facts i).2.2.2.1
  obtain ⟨axis,pp,gg⟩ := common_axis p G di (fun i => (facts i).2.2.2.2)
  let T := ts.toFinset.filter (fun z => inLine axis (p 0) z.2)
  have size : T.card≤6 := by
    cases e : axis with
    | false =>
      have h := column_capacity ts cov (p 0).2
      change (ts.toFinset.filter (fun z => inLine axis (p 0) z.2)).card≤6
      simp only [e,inLine,Bool.false_eq_true,if_false]
      omega
    | true =>
      have h := row_capacity ts cov (p 0).1
      change (ts.toFinset.filter (fun z => inLine axis (p 0) z.2)).card≤6
      simp only [e,inLine,if_true]
      omega
  have pin (i) : (a i,p i)∈T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (pins i),pp i⟩
  have all (i x) (m : x∈G i) : (f i,x)∈T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (grants i x m),gg i x m⟩
  have same (i : Fin 3) : f i=f 0 := same_issuer T size a distinct p pin (f i) (f 0)
    (out i) (out 0) _ _ (four i) (four 0) (all i) (all 0)
  have allG (i) := sameSet i 0 (same i)
  have away (i j : Fin 3) : p i∉G j := by
    obtain ⟨l,fl⟩ := (show ∀ x : Fin 3,∃ y,first y=x by decide) i
    have none := (facts l).2.1
    rw [fl,allG l] at none
    simpa only [allG j] using none
  have pi : Function.Injective p := by
    intro i j eq
    by_contra ne
    obtain ⟨l,⟨a,b⟩|⟨a,b⟩⟩ := other_pair i j ne
    · exact di l (by simpa [a,b] using eq)
    · exact di l (by simpa [a,b] using eq.symm)
  have neg : axis=false := by
    cases d : axis with
    | false => rfl
    | true =>
      let P := Finset.univ.image p
      let U := (Finset.univ : Finset (Fin 4)).image (fun h => ((p 0).1,h))
      have less : P∪G 0⊆U := by
        intro v vm
        have eq : v.1=(p 0).1 := by
          rcases Finset.mem_union.mp vm with pm|gm
          · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp pm
            simpa only [d,inLine,if_true] using pp i
          · simpa only [d,inLine,if_true] using gg 0 v gm
        exact Finset.mem_image.mpr ⟨v.2,Finset.mem_univ _,Prod.ext eq.symm rfl⟩
      have sep : Disjoint P (G 0) := by
        apply Finset.disjoint_left.mpr
        intro v vm
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp vm
        exact away i 0
      have count := Finset.card_le_card less
      have pc : P.card=3 := by rw [Finset.card_image_of_injective _ pi]; decide
      have uc : U.card≤4 := Finset.card_image_le.trans (by decide)
      rw [Finset.card_union_of_disjoint sep,pc,four] at count
      omega
  have ph (i) : (p i).2=(p 0).2 := by simpa only [neg,inLine,Bool.false_eq_true,if_false] using pp i
  have gh (i v) (m : v∈G i) : v.2=(p 0).2 := by simpa only [neg,inLine,Bool.false_eq_true,if_false] using gg i v m
  have named (i) : k i=(p i).1 := by
    by_contra diff
    obtain ⟨w,priv,off,wcol⟩ := private_column_units (k i,(p 0).2) (p i).1 (Ne.symm diff)
    apply block i ⟨w,priv,?_⟩
    intro v vm
    have other : p i∉combined p G i := by
      have different := (show ∀ j : Fin 3,j≠first j ∧ j≠second j by decide) i
      have nl : p i≠p (first i) := fun z => different.1 (pi z)
      have nr : p i≠p (second i) := fun z => different.2 (pi z)
      simpa only [combined,Finset.mem_insert,nl,nr,false_or] using away i i
    have location : v.2=(p 0).2 := by
      rcases Finset.mem_insert.mp vm with rfl|mm
      · exact ph _
      rcases Finset.mem_insert.mp mm with rfl|mm
      · exact ph _
      · exact gh _ _ mm
    have distinct : v.1≠(p i).1 := fun e => other ((Prod.ext e (location.trans (ph i).symm)) ▸ vm)
    by_cases kv : v.1=k i
    · have eq : v=(k i,(p 0).2) := Prod.ext kv location
      rw [eq]; exact off
    · have eval := wcol v.1 kv
      simpa [←location,distinct] using eval
  refine ⟨(p 0).2,fun i => ⟨ph i,same i,named i⟩,?_⟩
  intro i j eq
  exact pi (Prod.ext ((named i).symm.trans (eq.trans (named j))) ((ph i).trans (ph j).symm))

#print axioms receipt_pattern
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

