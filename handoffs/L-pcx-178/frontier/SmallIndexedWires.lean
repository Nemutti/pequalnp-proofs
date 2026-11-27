import CompileSmallGame
-- 5ecefe739c5937f01255c2319b251857e5816f647ff2146407875cfb4843260f
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint absent)

def winning (pool : List (LittlePoint→Prop)) := ∃ G,Available pool G ∧ ∀ p,G p

private theorem full_in_pool {pool : List (LittlePoint→Prop)} {G : LittlePoint→Prop}
    (a : Available pool G) (full : ∀ p,G p) : G∈pool := by
  rcases a with old|⟨b,rfl⟩
  · exact old
  · exact ((full (fun _ => b) 0) rfl).elim

theorem proper_prefix {qs pool} (prog : Built qs pool) (win : winning pool) :
    ∃ q rs G prior,Built (q::rs) (G::prior) ∧ (∀ p,G p) ∧
      (∀ A∈prior,∃ p,¬A p) ∧ (q::rs).length≤qs.length ∧
      ((q::rs).map probeFee).sum≤(qs.map probeFee).sum := by
  classical
  induction prog with
  | nil =>
    obtain ⟨G,mem,full⟩ := win
    have := full_in_pool mem full
    simp at this
  | @add qs pool A B G q prev left right shape one zero ih =>
    by_cases before : winning pool
    · obtain ⟨v,rs,H,prior,build,full,proper,len,cost⟩ := ih before
      exact ⟨v,rs,H,prior,build,full,proper,by simp only [List.length_cons] at len ⊢;omega,
        by simp only [List.map_cons,List.sum_cons] at cost ⊢;omega⟩
    · obtain ⟨K,reg,full⟩ := win
      have m := full_in_pool reg full
      rcases List.mem_cons.mp m with head|old
      · refine ⟨q,qs,G,pool,.add q prev left right shape one zero,head ▸ full,?_,le_rfl,le_rfl⟩
        intro H m
        by_contra! all
        exact before ⟨H,Or.inl m,all⟩
      · exact (before ⟨K,Or.inl old,full⟩).elim

structure Wire where
  q : Probe
  left : Nat
  right : Nat

def withLeaves (pool : List (LittlePoint→Prop)) :=
  pool++List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))

private theorem lookup {G pool} (m : Available pool G) :
    ∃ i,∃ h : i<(withLeaves pool).length,(withLeaves pool)[i]=G := by
  apply List.mem_iff_getElem.mp
  apply List.mem_append.mpr
  rcases m with old|⟨b,rfl⟩
  · exact Or.inl old
  · exact Or.inr (List.mem_ofFn.mpr ⟨b,rfl⟩)

inductive Wired : List Wire → List (LittlePoint→Prop) → Prop
  | nil : Wired [] []
  | add {ws pool G} (w : Wire) (prev : Wired ws pool)
    (left : w.left<(withLeaves pool).length) (right : w.right<(withLeaves pool).length)
    (closed : Closed G)
    (yes : ∀ p,G p → probeTest w.q p → (withLeaves pool)[w.left] p)
    (no : ∀ p,G p → ¬probeTest w.q p → (withLeaves pool)[w.right] p) :
    Wired (w::ws) (G::pool)

theorem index_wires {qs pool} (program : Built qs pool) :
    ∃ ws,Wired ws pool ∧ ws.map Wire.q=qs := by
  induction program with
  | nil => exact ⟨[],.nil,rfl⟩
  | @add qs pool A B G q prev left right shape yes no ih =>
    obtain ⟨ws,old,forms⟩ := ih
    obtain ⟨a,am,ae⟩ := lookup left
    obtain ⟨b,bm,be⟩ := lookup right
    let w : Wire := ⟨q,a,b⟩
    refine ⟨w::ws,.add w old am bm shape ?_ ?_,by simp [w,forms]⟩
    · change ∀ p,G p → probeTest q p → (withLeaves pool)[a] p
      rwa [ae]
    · change ∀ p,G p → ¬probeTest q p → (withLeaves pool)[b] p
      rwa [be]

#print axioms proper_prefix
#print axioms index_wires
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
