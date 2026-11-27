import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit MultiCut ExactStar OwnerInventory GrantFlow
open RowOwners SecondSlots OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem owner_members (nd : (t.map Action.output).Nodup) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b)) :
    ∀ i∈otherOwners D o,i∈sharedNodes D ∧ 1≤paid D i := by
  intro i m
  obtain ⟨nr,mem⟩ := Finset.mem_erase.mp m
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
  have sh := (Finset.mem_insert.mp (owns b).end_is_cut).resolve_left nr
  exact ⟨sh,row_owner_fee D nd (rows b) (owns b) sh⟩

theorem owner_le_slack (nd : (t.map Action.output).Nodup) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b)) :
    (otherOwners D o).card≤slack D := by
  classical
  let Q := otherOwners D o
  have fact := owner_members D nd s o rows owns
  have inD : Q⊆D.nodes := fun i im => (Finset.mem_erase.mp (Finset.mem_filter.mp (fact i im).1).1).2
  have lo := Finset.sum_le_sum (s:=Q) (f:=fun _ => 1) (fun i im => (fact i im).2)
  exact (by simpa using lo : Q.card≤∑ i∈Q,paid D i) |>.trans (inventory D nd Q inD)

theorem exact_owners (nd : (t.map Action.output).Nodup) (s o : Fin 5→Fin t.length)
    (rows : ∀ b,t[(s b).val]=.ax (rowClause b)) (owns : ∀ b,ToCut D (s b) (o b))
    (tight : (otherOwners D o).card=slack D) :
    (∀ i∈otherOwners D o,paid D i=1 ∧ D.outdegree i=2) ∧
    ∀ j∈sharedNodes D,j∉otherOwners D o → paid D j=0 ∧ D.outdegree j=2 := by
  classical
  let Q := otherOwners D o
  have fact := owner_members D nd s o rows owns
  have inD : Q⊆D.nodes := fun i im => (Finset.mem_erase.mp (Finset.mem_filter.mp (fact i im).1).1).2
  have lo (T : Finset (Fin t.length)) (sub : T⊆Q) : T.card≤∑ i∈T,paid D i := by
    simpa using Finset.sum_le_sum (s:=T) (f:=fun _ => 1) (fun i im => (fact i (sub im)).2)
  have cap := inventory D nd Q inD
  change Q.card=slack D at tight
  constructor
  · intro i im
    have imQ : i∈Q := im
    have sub := lo (Q.erase i) (Finset.erase_subset ..)
    have eq := Finset.sum_erase_add Q (paid D) imQ
    rw [Finset.card_erase_of_mem imQ] at sub
    have lower := (fact i imQ).2
    have one : paid D i=1 := by omega
    refine ⟨one,?_⟩
    have sh := (fact i imQ).1
    have above := (Finset.mem_filter.mp sh).2
    by_contra no
    obtain ⟨b,_,be⟩ := Finset.mem_image.mp (Finset.mem_erase.mp im).2
    apply free_owner_impossible D nd (s b) i b (rows b) sh (validSlotUse D)
      (fun {_ _} e => e) (be ▸ (owns b).forced) ∅ (by simp)
      (by unfold paid at one; simp; omega) (fun _ _ {_ _} e _ => e)
    intro c cm
    have bound := Finset.single_le_sum (f:=fun j => targetWaste (line (t:=t) i) (markedAt D Astra178.edges j))
      (fun _ _ => Nat.zero_le _) cm
    unfold paid at one
    omega
  · intro j sh jm
    have outside : j∉Q := jm
    have active := (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2
    have more := inventory D nd (insert j Q) (Finset.insert_subset active inD)
    rw [Finset.sum_insert outside] at more
    have all := lo Q (Finset.Subset.refl _)
    have none : paid D j=0 := by omega
    have above := (Finset.mem_filter.mp sh).2
    exact ⟨none,by unfold paid at none; omega⟩

#print axioms exact_owners
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
