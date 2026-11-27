import PinLedger
-- ff15aa9c2eb7760e47a683fe75bf6eaeed1a3678b322bb9cb7f114762dafc329
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.FourGuards

def first (i : Fin 3) : Fin 3 := i+1
def second (i : Fin 3) : Fin 3 := i+2
def combined (pin : Fin 3→Var) (g : Fin 3→Finset Var) (i : Fin 3) :=
  insert (pin (first i)) (insert (pin (second i)) (g i))

theorem other_pair : ∀ i j : Fin 3,i≠j → ∃ k,first k=i ∧ second k=j ∨ first k=j ∧ second k=i := by decide
theorem other_distinct (i : Fin 3) : first i≠second i := (show ∀ i,first i≠second i by decide) i

def inLine (useRow : Bool) (v x : Var) : Prop :=
  if useRow then x.1=v.1 else x.2=v.2

instance (f : Bool) (v x : Var) : Decidable (inLine f v x) := by unfold inLine; split <;> infer_instance

theorem common_axis (pin : Fin 3→Var) (g : Fin 3→Finset Var)
    (di : ∀ i,pin (first i)≠pin (second i))
    (align : ∀ i,((∀ x∈combined pin g i,x.1=(pin (first i)).1) ∨ (∀ x∈combined pin g i,x.2=(pin (first i)).2))) :
    ∃ row : Bool,(∀ k,inLine row (pin 0) (pin k)) ∧ ∀ i,∀ v∈g i,inLine row (pin 0) v := by
  classical
  let X := Finset.univ.image pin
  have all (i) : pin i∈X := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have secondIn (i) : pin (second i)∈combined pin g i := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have notSkew (i j : Fin 3) : ¬skewCells (pin i) (pin j) := by
    intro sk
    have ij : i≠j := fun eq => sk.1 (congrArg (fun k => (pin k).1) eq)
    obtain ⟨k,⟨a,b⟩|⟨a,b⟩⟩ := other_pair i j ij
    · rcases align k with r|h
      · exact sk.1 (by simpa [a,b] using (r _ (secondIn k)).symm)
      · exact sk.2 (by simpa [a,b] using (h _ (secondIn k)).symm)
    · rcases align k with r|h
      · exact sk.1 (by simpa [a,b] using r _ (secondIn k))
      · exact sk.2 (by simpa [a,b] using h _ (secondIn k))
  have no : ∀ x∈X,∀ y∈X,¬skewCells x y := by
    intro x xm y ym
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp xm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ym
    exact notSkew i j
  rcases rook_clique X (pin 0) (all 0) no with r|h
  · refine ⟨true,fun k => r _ (all k),?_⟩
    intro i v vm
    rcases align i with same|bad
    · exact (same _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem vm))).trans (r _ (all _))
    · exact (di i (Prod.ext ((r _ (all _)).trans (r _ (all _)).symm) (bad _ (secondIn i)).symm)).elim
  · refine ⟨false,fun k => h _ (all k),?_⟩
    intro i v vm
    rcases align i with bad|same
    · exact (di i (Prod.ext (bad _ (secondIn i)).symm ((h _ (all _)).trans (h _ (all _)).symm))).elim
    · exact (same _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem vm))).trans (h _ (all _))

theorem same_issuer {α : Type} [DecidableEq α] (ledger : Finset (α×Var)) (cap : ledger.card≤6)
    (a : Fin 3→α) (distinct : Function.Injective a) (p : Fin 3→Var) (pins : ∀ i,(a i,p i)∈ledger)
    (H J : α) (hOut : ∀ i,H≠a i) (jOut : ∀ i,J≠a i) (G K : Finset Var)
    (two : G.card=2) (two' : K.card=2)
    (grant : ∀ x∈G,(H,x)∈ledger) (grant' : ∀ x∈K,(J,x)∈ledger) : H=J := by
  classical
  by_contra ne
  let P := Finset.univ.image (fun i : Fin 3 => (a i,p i))
  let Q := G.image (fun x => (H,x))
  let R := K.image (fun x => (J,x))
  have pc : P.card=3 := by
    rw [Finset.card_image_of_injective _ (fun i j eq => distinct (congrArg Prod.fst eq))]
    decide
  have qc : Q.card=2 := (Finset.card_image_of_injective _ (fun i j eq => congrArg Prod.snd eq)).trans two
  have rc : R.card=2 := (Finset.card_image_of_injective _ (fun i j eq => congrArg Prod.snd eq)).trans two'
  have sep (L : Finset Var) (g : α) (avoids : ∀ i,g≠a i) : Disjoint P (L.image (fun x => (g,x))) := by
    apply Finset.disjoint_left.mpr
    intro x xm ym
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp xm
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ym
    exact avoids i (congrArg Prod.fst eq)
  have both : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro x qm rm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp qm
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp rm
    exact ne (congrArg Prod.fst eq).symm
  have incl : P∪Q∪R⊆ledger := by
    intro x xm
    rcases Finset.mem_union.mp xm with m|m
    · rcases Finset.mem_union.mp m with m|m
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m; exact pins i
      · obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp m; exact grant i im
    · obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp m; exact grant' i im
  have count := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sep K J jOut,both⟩),
    Finset.card_union_of_disjoint (sep G H hOut),pc,qc,rc] at count
  omega

#print axioms common_axis
#print axioms same_issuer
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
