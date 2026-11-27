import PinColumnFork
-- 653b820853894f0c6911dc4f5a12902ebee4ea73b553070e26f6c73a37bd11a9
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut ExactStar OwnerInventory GrantFlow
open OwnerFork.Pinned Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem fixed_boards (d : Var) : ∃ g : GridRows,∃ perm : Equiv.Perm (Fin 4),
    (∀ p,fixedColumn d (board g perm p)) ∧ ∀ i,g.row i≠d.1 := by
  classical
  let ρ := Equiv.swap (3 : Fin 5) d.1
  let r (i : Fin 3) := ρ (Fin.castLE (by decide : 3≤5) i)
  have three : ρ 3=d.1 := Equiv.swap_apply_left ..
  have inside : Function.Injective r := fun i j e => Fin.ext (congrArg (fun a : Fin 5 => a.val) (ρ.injective e))
  let g : GridRows := ⟨r,ρ 3,ρ 4,inside,by
    intro b
    obtain ⟨z,rfl⟩ := ρ.surjective b
    have opts := (show ∀ u : Fin 5,(∃ i : Fin 3,u=Fin.castLE (by decide : 3≤5) i) ∨ u=3 ∨ u=4 by decide) z
    rcases opts with ⟨i,rfl⟩|rfl|rfl
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)⟩
  let perm := Equiv.swap d.2 (2 : Fin 4)
  refine ⟨g,perm,?_,?_⟩
  · intro p
    constructor
    · simp [board,assignment,perm,g,three]
    · intro b ne; simp [board,assignment,perm,g,three,ne]
  · intro i eq
    have wrong := ρ.injective ((show r i=d.1 from eq).trans three.symm)
    have v := congrArg Fin.val wrong
    have it := i.isLt
    change i.val=3 at v
    omega

theorem off_column_pair (d : Var) (g : Finset Var) (card : g.card≤2) (away : ∀ v∈g,v.2≠d.2) :
    ∃ x y : Var,x.2≠d.2 ∧ y.2≠d.2 ∧ g⊆{x,y} := by
  classical
  obtain ⟨h,hh⟩ := (show ∀ j : Fin 4,∃ q,q≠j by decide) d.2
  let pad : Var := (d.1,h)
  by_cases zero : g.card=0
  · have none := Finset.card_eq_zero.mp zero
    exact ⟨pad,pad,hh,hh,none ▸ Finset.empty_subset _⟩
  by_cases one : g.card=1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨x,pad,away _ (Finset.mem_singleton_self _),hh,by simp⟩
  obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (by omega : g.card=2)
  exact ⟨x,y,away _ (by simp),away _ (by simp),Finset.Subset.refl _⟩

theorem pinned_column_obstruction {α : Type} {G : Fin t.length→Finset Var} (d : Var)
    (s : Fin 5→Fin t.length) (rows : ∀ k,t[(s k).val]=.ax (rowClause k)) (nd : (t.map Action.output).Nodup)
    (h : α→Fin t.length) (pin : ∀ i,PinExit D G (h i))
    (atCol : ∀ i,(pin i).cell.2=d.2 ∧ (pin i).cell.1≠d.1)
    (free : ∀ c∈sharedNodes D,(∀ i,c≠h i) → ∃ g : Finset Var,g.card≤2 ∧ guardsAll D g c ∧ ∀ v∈g,v.2≠d.2) : False := by
  classical
  let R (u v : Fin t.length) := validSlotUse D u v ∧ ∀ i,allowed D (h i) (pin i).node u v
  have sub {u v} (e : R u v) := e.1
  have keep (a : Var→Bool) (ad : fixedColumn d a) {c} (cc : c∈cuts D) {u v} (e : validSlotUse D u v)
      (w : FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) v c) : R u v := by
    refine ⟨e,fun i => ⟨e,?_⟩⟩
    rintro ⟨_,rfl⟩
    have eq : (pin i).cell=((pin i).cell.1,d.2) := Prod.ext rfl (atCol i).1
    have off := ad.2 _ (atCol i).2
    exact (pin i).blocks a (by simpa only [←eq] using off) c cc w
  obtain ⟨grid,perm,on,away⟩ := fixed_boards d
  obtain ⟨k,c,l,r,_,_,el,er,ne,ban⟩ := pinned_column_fork D nd s rows d R sub keep grid perm on away
  have sh := fork_shared D (sub el) (sub er) ne
  have outside (i) := fork_ne_blocked D (pin i).degree (pin i).use (el.2 i) (er.2 i) ne
  obtain ⟨g,small,guards,off⟩ := free c sh outside
  obtain ⟨x,y,hx,hy,inc⟩ := off_column_pair d g small off
  apply ban x y hx hy
  intro j jm
  obtain ⟨m,v,vm,path,neg⟩ := guards j jm
  exact ⟨m,v,inc vm,path,neg⟩

#print axioms pinned_column_obstruction
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
