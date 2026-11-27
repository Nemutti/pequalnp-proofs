import PinColumnObstruct
-- ac11c316871fa466d39bf80171911557b4f071b33a01ab01c31b084c309748ed
import PinNineteenCase
-- f1321799645a2063a0634bb3a443991472f104d1e723c6b0fb6df7092ca225f8
import PinCommonCase
-- 57e395c9a3700605a0d140b775bb019621e06a0fab075127806652b7f2069cb2
import PinBoardClose
-- ea59d327e875670fd25881a8f0877ee47fe23d954834c9f3f0936d37cae266b5
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut GrantFlow OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem three_pins_force_twenty (nd : (t.map Action.output).Nodup) (ts : List Token) (cov : covers ts)
    (src : Fin 5→Fin t.length) (ax : ∀ b,t[(src b).val]=.ax (rowClause b))
    (owner : Fin 3→Fin t.length) (distinct : Function.Injective owner) (cuts_ : ∀ i,owner i∈cuts D)
    (pin : ∀ i,PinExit D (issuerGrants (t:=t) ts) (owner i))
    (g : Fin t.length→Finset Var) (fits : ∀ c∈sharedNodes D,(∀ i,c≠owner i) →
      (g c).card≤2 ∧ g c⊆issuerGrants (t:=t) ts c ∧ guardsAll D (g c) c)
    (each : ∀ c∈sharedNodes D,(∀ i,c≠owner i) → ∀ v∈g c,∃ q : PinExit D (issuerGrants (t:=t) ts) c,q.cell=v) :
    20≤ts.length := by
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
  by_cases allEq : ∀ i,issuer (f i)=issuer (f 0)
  · obtain ⟨h,pattern,ki⟩ := common_receipt_pattern ts (fun i => issuer (owner i)) (fun i => issuer (f i))
      (idInj.comp distinct) (fun i j eq => other i j (idInj eq)) p receipt (fun i => g (f i))
      (fun _ _ eq => congrArg g (idInj eq)) (fun i => (fits _ (shared i) (other i)).1) grant allEq k blocked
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
  · obtain ⟨A,B,d,ab,whereP,whereG,excl⟩ := other_receipt_pattern ts (by omega) cov (fun i => issuer (owner i)) (fun i => issuer (f i))
      (idInj.comp distinct) (fun i j eq => other i j (idInj eq)) p receipt (fun i => g (f i))
      (fun _ _ eq => congrArg g (idInj eq)) (fun i => (fits _ (shared i) (other i)).1) grant k blocked allEq
    have extra (j : Fin 3) : ∃ q : PinExit D (issuerGrants (t:=t) ts) (f j),q.cell.2=d.2 ∧ q.cell.1≠d.1 := by
      have Gtwo := (pair_line (x:=p (first j)) (y:=p (second j)) (fits _ (shared j) (other j)).1 (k j) (blocked j)).2.2.2.1
      obtain ⟨v,vm,ne⟩ : ∃ v∈g (f j),v≠d := by
        by_contra! none
        have m := Finset.card_le_card (show g (f j)⊆{d} from fun x xm => Finset.mem_singleton.mpr (none x xm))
        rw [Gtwo,Finset.card_singleton] at m
        omega
      obtain ⟨q,hq⟩ := each _ (shared _) (other _) v vm
      have col := whereG j v vm
      exact ⟨q,(congrArg Prod.snd hq).trans col,
        fun e => ne (Prod.ext ((congrArg Prod.fst hq).symm.trans e) col)⟩
    obtain ⟨qa,ca⟩ := extra A
    obtain ⟨qb,cb⟩ := extra B
    let h : Sum (Fin 3) Bool→Fin t.length := fun u => match u with
      | .inl i => owner i
      | .inr false => f A
      | .inr true => f B
    let key (u : Sum (Fin 3) Bool) : PinExit D (issuerGrants (t:=t) ts) (h u) :=
      match u with
      | .inl i => pin i
      | .inr false => qa
      | .inr true => qb
    apply pinned_column_obstruction D d src ax nd h key
    · intro u; cases u with
      | inl i => exact whereP i
      | inr b => cases b with
        | false => exact ca
        | true => exact cb
    · intro c sh fresh
      have notOwner (i : Fin 3) := fresh (.inl i)
      obtain ⟨cg,sub,guards⟩ := fits c sh notOwner
      refine ⟨g c,cg,guards,?_⟩
      intro v vm eq
      have zin : (issuer c,v)∈ts := (Finset.mem_filter.mp (sub vm)).2
      rcases excl _ zin eq with ⟨i,claimed⟩|claimed|claimed
      · exact fresh (.inl i) (idInj claimed)
      · exact fresh (.inr false) (idInj claimed)
      · exact fresh (.inr true) (idInj claimed)

#print axioms three_pins_force_twenty
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
