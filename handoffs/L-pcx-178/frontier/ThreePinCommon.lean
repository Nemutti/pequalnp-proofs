import SecondSlotIntegration
-- d27db6c17b30ca8be8b0440faa3a16dc84ebb44d3d1de6d595af1e30da69e553
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned

open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree

/-- A deterministic prefix persists after edge erasures if some surviving route reaches a sink. -/
theorem restrict_forced_by_walk {α : Type} {R S : α→α→Prop} {source mark sink : α} {live : α→Prop}
    (sub : ∀ {i j},S i j → R i j) (terminal : ∀ j,¬R sink j)
    (p : FalsePath.Forced R source mark) (w : FalsePath.Walk S live source sink) :
    FalsePath.Forced S source mark := by
  induction p with
  | done => exact .done _
  | step edge only tail ih =>
    cases w with
    | nil => exact (terminal _ edge).elim
    | cons alive step rest =>
      cases only _ (sub step)
      exact .step step (fun j use => only j (sub use)) (ih rest)

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

/-- Three different edge cuts may certify the three source paths. It suffices that all their
edges admit every actual bad walk on this same 3 by 3 board. -/
theorem no_three_separate_cuts (nd : (t.map Action.output).Nodup)
    (g : GridRows) (perm : Equiv.Perm (Fin 4)) (source : Fin 3→Fin t.length)
    (ax : ∀ k,t[(source k).val]=.ax (rowClause (g.row k))) (c : Fin t.length) (cc : c∈cuts D)
    (R : Fin 3→Fin t.length→Fin t.length→Prop)
    (sub : ∀ k {i j},R k i j → validSlotUse D i j)
    (keep : ∀ k p {v},v∈cuts D → ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat (board g perm p) (line (t:=t) n)) j v → R k i j)
    (chain : ∀ k,FalsePath.Forced (R k) (source k) c) : False := by
  classical
  let a := board g perm
  let Q (i j : Fin t.length) := ∀ k,R k i j
  have agreed (p) {v} (cut : v∈cuts D) {i j} (use : validSlotUse D i j)
      (w : FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat (a p) (line (t:=t) n)) j v) :
      Q i j := fun k => keep k _ cut use w
  have subQ {i j} (e : Q i j) : validSlotUse D i j := sub 0 (e 0)
  have rootCut : D.root∈cuts D := Finset.mem_insert_self ..
  have absentAt (p : Restriction.Grid) (k : Fin 3) (uniq : ∀ l : Fin 3,l≠p.1 → l≠p.2 → l=k) :
      privateAt raw (rowClause (g.row k)) (a p) := by
    intro C m ne
    by_contra fail
    obtain ⟨l,eq,lx,ly⟩ := Pinned.raw_bad g perm p C m fail
    exact ne ((uniq l lx ly) ▸ eq)
  have privateWalk (p : Restriction.Grid) (k : Fin 3) (uniq : ∀ l : Fin 3,l≠p.1 → l≠p.2 → l=k) :
      FalsePath.Walk Q (fun j => ¬LinClauseSat (a p) (line (t:=t) j)) (source k) D.root := by
    have w := actual_private_walk D (source k) (rowClause (g.row k))
      (fun i _ => unique_axiom_occurrence nd (source k) _ (ax k) i) (a p) (absentAt p k uniq)
    exact lift_bad D (a p) w (fun {_ _} e tail => agreed p rootCut e tail)
  have common (k : Fin 3) : FalsePath.Forced Q (source k) c := by
    obtain ⟨x,y,h⟩ := (show ∀ k : Fin 3,∃ x y : Fin 3,∀ l : Fin 3,l≠x → l≠y → l=k by decide) k
    exact restrict_forced_by_walk (fun {_ _} e => e k) (fun j e => root_sink D j (sub k e))
      (chain k) (privateWalk (x,y) k h)
  have neg : ∀ p,¬LinClauseSat (a p) (line (t:=t) c) := by
    apply full_board g perm
    intro x y xy
    obtain ⟨k,unique⟩ := (show ∀ x y : Fin 3,x≠y → ∃ k,∀ l : Fin 3,l≠x → l≠y → l=k by decide) x y xy
    exact FalsePath.forced_mark_is_bad (R:=Q) (bad:=fun j => ¬LinClauseSat (a (x,y)) (line (t:=t) j)) (common k) (privateWalk (x,y) k unique) (fun j e => root_sink D j (subQ e))
  have ac := (Finset.mem_filter.mp (starCuts_active D cc)).2
  apply impossible_common D nd c a g.row source ax (Pinned.raw_bad g perm) (appears g perm)
    (packed g perm) Q (fun e => RowOwners.edge_lt (subQ e)) common
    (fun p {_ _} e w => agreed p cc e w) c ac
  exact fun p => .nil (neg p)

#print axioms no_three_separate_cuts
end PEqualNP.Outside.Astra178.OwnerFork.Pinned

