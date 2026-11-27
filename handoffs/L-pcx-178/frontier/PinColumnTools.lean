import PinPairFork
-- 748014d63689df0369deded23cd5db7205dec847f82f80a74d308de13fc408e6
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut
variable {F : Finset (LinClause Var)} {t : List (Action Var)} {ht : Traced F t} {D : TraceDAG ht}

theorem GuardBeforeSet.mark_blocks {G : Finset Var} {i : Fin t.length}
    (p : GuardBeforeSet D G i) (ai : i∈D.nodes) :
    ∃ m x,x∈G ∧ FalsePath.Forced (validSlotUse D) i m ∧
      (({x} : Finset Var),false)∈line (t:=t) m ∧
      ∀ a : Var→Bool,a x=false → ∀ j∈cuts D,
        ¬FalsePath.Walk (validSlotUse D) (fun z => ¬LinClauseSat a (line (t:=t) z)) i j := by
  induction p with
  | @hit i neg =>
    obtain ⟨x,allowed,mem⟩ := neg
    refine ⟨i,x,allowed,.done _,mem,?_⟩
    intro a off j cut walk
    exact walk.first ⟨_,mem,by simp [LinEqSat,Finset.filter_singleton,off]⟩
  | @next i j outside edge tail ih =>
    have edge' := edge
    obtain ⟨s,sm,_⟩ := edge
    have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using sm
    obtain ⟨m,x,xm,path,neg,block⟩ := ih info.1
    have one := consumer_unique (starCuts_unit D i ai outside) edge'
    refine ⟨m,x,xm,.step edge' one path,neg,?_⟩
    intro a off c cut walk
    cases walk with
    | nil => exact outside cut
    | cons _ e rest =>
      cases one _ e
      exact block a off c cut rest

end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow

namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut ExactStar OwnerInventory GrantFlow
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem choose_joint_cells (G : Fin t.length→Finset Var) (c : Fin t.length) (deg : D.outdegree c=2)
    (all : ∀ j,validSlotUse D c j → GuardBeforeSet D (G c) j) :
    ∃ B : Finset Var,B.card≤2 ∧ B⊆G c ∧ guardsAll D B c ∧
      ∀ x∈B,∃ p : PinExit D G c,p.cell=x := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=c)
  have use (p : {p // p∈slots}) : validSlotUse D c p.val.1 :=
    ⟨p.val.2,(Finset.mem_filter.mp p.property).1,(Finset.mem_filter.mp p.property).2⟩
  have active (p : {p // p∈slots}) : p.val.1∈D.nodes := by
    have mem (i : Fin t.length) (s : InputSlot) (sm : (i,s)∈D.slotSet) : i∈D.nodes ∧ s∈t[i.val].validSlots := by
      simpa [TraceDAG.slotSet] using sm
    have eq := mem p.val.1 p.val.2 (Finset.mem_filter.mp p.property).1
    exact eq.1
  choose m v members paths neg blocked using fun p => (all _ (use p)).mark_blocks (active p)
  let B := slots.attach.image v
  have bound : B.card≤D.outdegree c := by
    simpa [B,slots,TraceDAG.outdegree] using Finset.card_image_le (f:=v) (s:=slots.attach)
  refine ⟨B,bound.trans deg.le,?_,?_,?_⟩
  · intro x xm
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp xm
    exact members p
  · rintro i ⟨s,sm,eq⟩
    let p : {p // p∈slots} := ⟨(i,s),Finset.mem_filter.mpr ⟨sm,eq⟩⟩
    exact ⟨m p,v p,Finset.mem_image.mpr ⟨p,Finset.mem_attach ..,rfl⟩,paths p,neg p⟩
  · intro x xm
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp xm
    exact ⟨⟨_,v p,members p,use p,deg,blocked p⟩,rfl⟩

#print axioms choose_joint_cells
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MultiCutTree.RowOwners GadgetTree PortalAffine

theorem pinned_avoid_two (d : Var) (k : Fin 5) (kd : k≠d.1) (x y : Var)
    (hx : x.2≠d.2) (hy : y.2≠d.2) :
    ∃ a : Var→Bool,privateAt raw (rowClause k) a ∧ a d=true ∧ a x=false ∧ a y=false ∧
      ∀ b : Fin 5,b≠d.1 → a (b,d.2)=false := by
  classical
  let z : Var := (k,d.2)
  obtain ⟨w,hw⟩ := named_pair z d.1 (Ne.symm kd)
  have edge : critEdge w={z,d} := by simpa [z] using hw
  have zm : z∈critEdge w := edge ▸ Finset.mem_insert_self ..
  have dm : d∈critEdge w := by simp [edge]
  have outside (v : Var) (h : v.2≠d.2) : v∉critEdge w := by
    rw [edge]; intro vm
    rcases Finset.mem_insert.mp vm with e|e
    · exact h (show v.2=z.2 from congrArg Prod.snd e)
    · exact h (congrArg Prod.snd (Finset.mem_singleton.mp e))
  let S (v : Var) := Finset.univ.filter (fun i : Fin 6 => variant w i v=true)
  have size := Finset.card_union_le (S x) (S y)
  have sx : (S x).card≤2 := variant_outside w x (outside _ hx)
  have sy : (S y).card≤2 := variant_outside w y (outside _ hy)
  obtain ⟨i,ii⟩ : ∃ i : Fin 6,i∉S x∪S y := by
    by_contra! cover
    have all := Finset.card_le_card (show (Finset.univ : Finset (Fin 6))⊆S x∪S y from fun i _ => cover i)
    change 6≤_ at all
    omega
  have off (v : Var) (out : v∉critEdge w) (absent : i∉S v) : muteCell z (variant w i) v=false := by
    have vz : v≠z := fun e => out (e ▸ zm)
    have never : variant w i v≠true := fun on => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩)
    cases hv : variant w i v <;> simp_all [muteCell]
  have dz : d≠z := fun e => kd (congrArg Prod.fst e).symm
  have priv := muted_private w i z zm
  refine ⟨_,priv,by simp [muteCell,dz,variant_on w i _ dm],off x (outside _ hx) (fun m => ii (Finset.mem_union_left _ m)),
    off y (outside _ hy) (fun m => ii (Finset.mem_union_right _ m)),?_⟩
  intro b bd
  by_cases bk : b=k
  · subst b; simp [muteCell,z]
  have bz : (b,d.2)≠z := fun e => bk (congrArg Prod.fst e)
  have no : variant w i (b,d.2)≠true := by
    intro on
    obtain ⟨u,eu⟩ := named_pair d b bd
    have same := variant_only_full_edge w i u (by
      intro v vm; rw [eu] at vm
      rcases Finset.mem_insert.mp vm with e|e
      · exact e ▸ variant_on w i _ dm
      · exact (Finset.mem_singleton.mp e) ▸ on)
    have here : (b,d.2)∈critEdge w := same ▸ (by simp [eu] : (b,d.2)∈critEdge u)
    rw [edge] at here
    rcases Finset.mem_insert.mp here with e|e
    · exact bz e
    · exact bd (congrArg Prod.fst (Finset.mem_singleton.mp e))
  rw [muteCell,if_neg bz]
  cases val : variant w i (b,d.2) with
  | false => rfl
  | true => exact (no val).elim

#print axioms pinned_avoid_two
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
