import PinReceiptPattern
-- ced910d61d5fc28e6488db0d0fb523a16441bb39a5ab4889dfac721ee68631a8
import ThreePinCommon
-- 78e10d0817882fa31c5df77268ca6811a0bb8b064db1a041eb1a53d729649f16
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut GrantFlow OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem three_pins_force_nineteen (nd : (t.map Action.output).Nodup) (ts : List Token) (cov : covers ts)
    (src : Fin 5→Fin t.length) (ax : ∀ b,t[(src b).val]=.ax (rowClause b))
    (owner : Fin 3→Fin t.length) (distinct : Function.Injective owner) (cuts_ : ∀ i,owner i∈cuts D)
    (pin : ∀ i,PinExit D (issuerGrants (t:=t) ts) (owner i))
    (g : Fin t.length→Finset Var) (fits : ∀ c∈sharedNodes D,(∀ i,c≠owner i) →
      (g c).card≤2 ∧ g c⊆issuerGrants (t:=t) ts c ∧ guardsAll D (g c) c) :
    19≤ts.length := by
  classical
  by_contra! small
  have avoid (i : Fin 3) {n : Fin t.length} (l : n≠owner (first i)) (r : n≠owner (second i)) (v : n≠owner i) :
      ∀ z,n≠owner z := by
    intro z
    rcases (show ∀ i j : Fin 3,j=i ∨ j=first i ∨ j=second i by decide) i z with e|e|e
    · exact e ▸ v
    · exact e ▸ l
    · exact e ▸ r
  have fork (i : Fin 3) := pair_fork D nd src ax (pin (first i)) (pin (second i)) (cuts_ i) g (by
    intro c sh a b d
    have data := fits c sh (avoid i a b d)
    exact ⟨data.1,data.2.2⟩)
  choose k f shared left_ right_ third_ past blocked using fork
  have other (i) := avoid i (left_ i) (right_ i) (third_ i)
  let issuer (n : Fin t.length) : Option (LinClause Var) := some (line (t:=t) n)
  have idInj : Function.Injective issuer := by
    intro u v eq
    apply Fin.ext
    have same := Option.some.inj eq
    apply (nd.getElem_inj_iff (hi:=by simpa using u.isLt) (hj:=by simpa using v.isLt)).mp
    simpa only [line,List.getElem_map] using same
  let p (i : Fin 3) := (pin i).cell
  have receipt (i) : (issuer (owner i),p i)∈ts := (Finset.mem_filter.mp (pin i).member).2
  have grant (i x) (m : x∈g (f i)) : (issuer (f i),x)∈ts := by
    exact (Finset.mem_filter.mp ((fits _ (shared i) (other i)).2.1 m)).2
  obtain ⟨h,pattern,ki⟩ := receipt_pattern ts (by omega) cov (fun i => issuer (owner i)) (fun i => issuer (f i))
    (idInj.comp distinct) (fun i j eq => other i j (idInj eq)) p receipt (fun i => g (f i))
    (fun _ _ eq => congrArg g (idInj eq)) (fun i => (fits _ (shared i) (other i)).1) grant k blocked
  let N := (Finset.univ : Finset (Fin 5)) \ Finset.univ.image k
  have size : N.card=2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injective _ ki]
    decide
  obtain ⟨d,e,de,set⟩ := Finset.card_eq_two.mp size
  have freeD (i : Fin 3) : k i≠d := by
    have dm : d∈N := set ▸ Finset.mem_insert_self ..
    exact fun eq => (Finset.mem_sdiff.mp dm).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let grid : GridRows := ⟨k,d,e,ki,by
    intro x
    by_cases used : x∈Finset.univ.image k
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp used
      exact Or.inl ⟨i,eq.symm⟩
    · have m : x∈N := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,used⟩
      rw [set] at m
      rcases Finset.mem_insert.mp m with eq|last
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp last))⟩
  let perm : Equiv.Perm (Fin 4) := Equiv.swap h 2
  have off (i : Fin 3) (z : Restriction.Grid) : board grid perm z (p i)=false := by
    have ph := (pattern i).1
    have ne : (p i).1≠d := (pattern i).2.2 ▸ freeD i
    simp [board,Restriction.assignment,ph,perm,grid,ne]
  let R (i : Fin 3) := maskTwo D (owner (first i)) (pin (first i)).node (owner (second i)) (pin (second i)).node
  apply no_three_separate_cuts D nd grid perm (fun j => src (k j)) (fun j => ax _) (f 0)
    (Finset.mem_insert_of_mem (shared 0)) R (fun _ {_ _} use => use.1.1)
    (fun i z {_} cut {_ _} use w => pair_blocks D (pin (first i)) (pin (second i)) _ (off _ z) (off _ z) cut use w)
  intro j
  exact (idInj (pattern j).2.1) ▸ past j

#print axioms three_pins_force_nineteen
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

