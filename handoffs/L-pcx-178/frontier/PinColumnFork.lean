import PinColumnTools
-- 1a0da1ebe72bdaaf4d3d86f84e3409c44eef2dbae27dd1678abc50ad67c33e6c
import PinPairFork
-- 748014d63689df0369deded23cd5db7205dec847f82f80a74d308de13fc408e6
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut ExactStar OwnerInventory GrantFlow
open OwnerFork.Pinned Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def fixedColumn (d : Var) (a : Var→Bool) : Prop := a d=true ∧ ∀ b : Fin 5,b≠d.1 → a (b,d.2)=false

theorem pinned_column_fork (nd : (t.map Action.output).Nodup)
    (s : Fin 5→Fin t.length) (rows : ∀ k,t[(s k).val]=.ax (rowClause k))
    (d : Var) (R : Fin t.length→Fin t.length→Prop) (sub : ∀ {i j},R i j → validSlotUse D i j)
    (keep : ∀ a,fixedColumn d a → ∀ {c},c∈cuts D → ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j c → R i j)
    (g : GridRows) (perm : Equiv.Perm (Fin 4)) (on : ∀ p,fixedColumn d (board g perm p))
    (away : ∀ i,g.row i≠d.1) :
    ∃ k c l r,k≠d.1 ∧ FalsePath.Forced R (s k) c ∧ R c l ∧ R c r ∧ l≠r ∧
      ∀ x y : Var,x.2≠d.2 → y.2≠d.2 → ¬guardsAll D {x,y} c := by
  classical
  have rootCut : D.root∈cuts D := Finset.mem_insert_self ..
  by_contra absent
  apply three_on_board D nd g perm (fixedColumn d) on (fun i => s (g.row i)) (fun i => rows _) D.root rootCut R sub keep
  intro i
  let k := g.row i
  obtain ⟨c,path,sink|fork⟩ := domain_boundary D R sub (s k)
  · obtain ⟨h,hh⟩ := (show ∀ j : Fin 4,∃ q,q≠j by decide) d.2
    obtain ⟨a,priv,pin,_,_,col⟩ := pinned_avoid_two d k (away i) (k,h) (k,h) hh hh
    have w := actual_private_walk D (s k) (rowClause k)
      (fun v _ => unique_axiom_occurrence nd (s k) _ (rows k) v) a priv
    have wp : FalsePath.Walk R (fun j => ¬LinClauseSat a (line (t:=t) j)) (s k) D.root :=
      lift_bad D a w (fun {_ _} e p => keep a ⟨pin,col⟩ rootCut e p)
    have tail := guarded_suffix (b:=fun j => ¬LinClauseSat a (line (t:=t) j)) path wp
      (fun v e => root_sink D v (sub e))
    cases tail with
    | nil => exact path
    | cons _ e _ => exact (sink _ e).elim
  · obtain ⟨l,r,el,er,lr⟩ := fork
    apply False.elim (absent ⟨k,c,l,r,away i,path,el,er,lr,?_⟩)
    intro x y hx hy guard
    have sh := fork_shared D (sub el) (sub er) lr
    apply guarded_owner_colored D nd (s k) c k (rows k) sh R sub path (fixedColumn d) {x,y} _
      (fun a dom => keep a dom rootCut) guard
    intro T subset _
    obtain ⟨a,priv,pin,ox,oy,col⟩ := pinned_avoid_two d k (away i) x y hx hy
    refine ⟨a,priv,⟨pin,col⟩,?_⟩
    intro v vm
    rcases Finset.mem_insert.mp (subset vm) with rfl|m
    · exact ox
    · exact (Finset.mem_singleton.mp m) ▸ oy

#print axioms pinned_column_fork
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
