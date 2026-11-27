import PinLineCount
-- 00ac38eafb548c4fa8167c0468c8af0b401beac33ea61f92581f867554ccdd21
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

theorem seven_issuers {α : Type} [DecidableEq α] (ledger : Finset (α×Var)) (cap : ledger.card≤7)
    (a : Fin 3→α) (distinct : Function.Injective a) (p : Fin 3→Var) (pins : ∀ i,(a i,p i)∈ledger)
    (H J : α) (different : H≠J) (hOut : ∀ i,H≠a i) (jOut : ∀ i,J≠a i) (G K : Finset Var)
    (two : G.card=2) (two' : K.card=2)
    (grant : ∀ x∈G,(H,x)∈ledger) (grant' : ∀ x∈K,(J,x)∈ledger) (z : α×Var) (zm : z∈ledger) :
    (∃ i,z=(a i,p i)) ∨ (z.1=H ∧ z.2∈G) ∨ (z.1=J ∧ z.2∈K) := by
  classical
  by_contra extra
  have sz : (ledger.erase z).card≤6 := by rw [Finset.card_erase_of_mem zm]; omega
  apply different (same_issuer (ledger.erase z) sz a distinct p (fun i => Finset.mem_erase.mpr ⟨?_,pins i⟩)
    H J hOut jOut G K two two' (fun x m => Finset.mem_erase.mpr ⟨?_,grant x m⟩)
    (fun x m => Finset.mem_erase.mpr ⟨?_,grant' x m⟩))
  · intro eq; exact extra (Or.inl ⟨i,eq.symm⟩)
  · rintro rfl; exact extra (Or.inr (Or.inl ⟨rfl,m⟩))
  · rintro rfl; exact extra (Or.inr (Or.inr ⟨rfl,m⟩))

#print axioms seven_issuers
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
