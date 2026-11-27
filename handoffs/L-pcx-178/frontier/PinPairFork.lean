import PinLedger
-- ff15aa9c2eb7760e47a683fe75bf6eaeed1a3678b322bb9cb7f114762dafc329
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut ExactStar OwnerInventory GrantFlow
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def issuerGrants (ts : List Token) (i : Fin t.length) := grants ts (line (t:=t) i)

theorem enables (nd : (t.map Action.output).Nodup) (ts : List Token)
    (control : ∀ H j,j∈cuts D → residual H (grants ts H) (markedAt D Astra178.edges j)≤targetWaste H (markedAt D Astra178.edges j)) :
    (∀ c∈sharedNodes D,line (t:=t) c∉Astra178.edges.image edgeClause →
      paid D c=1 → D.outdegree c=2 → Nonempty (PinExit D (issuerGrants (t:=t) ts) c)) ∧
    ∀ c∈sharedNodes D,line (t:=t) c∉Astra178.edges.image edgeClause →
      paid D c=D.outdegree c-2 → certified D (issuerGrants (t:=t) ts) c := by
  classical
  let G := issuerGrants (t:=t) ts
  have two (E : Finset Var) (m : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    exact crit_edge_card w
  have act {c j} (e : validSlotUse D c j) : j∈D.nodes := by
    obtain ⟨s,sm,_⟩ := e
    exact (show j∈D.nodes ∧ s∈t[j.val].validSlots by simpa [TraceDAG.slotSet] using sm).1
  constructor
  · intro c shared nonraw fee degree
    have total := Finset.sum_le_sum (fun j (m : j∈cuts D) => control (line (t:=t) c) j m)
    unfold paid at fee
    obtain ⟨j,uj,p⟩ := some_guarded D Astra178.edges (G c) nd two c
      (Finset.mem_insert_of_mem shared) nonraw (by dsimp only [G,issuerGrants]; omega)
    obtain ⟨x,xm,b⟩ := p.blocks (act uj)
    exact ⟨⟨j,x,xm,uj,degree,b⟩⟩
  · intro c shared nonraw fee j use
    have zero (v) (hv : v∈cuts D) :
        residual (line (t:=t) c) (G c) (markedAt D Astra178.edges v)=0 := by
      have l := control (line (t:=t) c) v hv
      have b := Finset.single_le_sum
        (f:=fun i => targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)) (fun _ _ => Nat.zero_le _) hv
      unfold paid at fee
      dsimp only [G,issuerGrants]
      omega
    exact (all_guarded D Astra178.edges (G c) nd two c (Finset.mem_insert_of_mem shared) nonraw zero j use).mark (act use)

theorem choose_cells {G} {j : Fin t.length} (all : certified D G j) :
    ∃ B : Finset Var,B⊆G j ∧ B.card≤D.outdegree j ∧
      ∀ i,validSlotUse D j i → ∃ m v,v∈B ∧ FalsePath.Forced (validSlotUse D) i m ∧
        (({v} : Finset Var),false)∈line (t:=t) m := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=j)
  have use (p : {p // p∈slots}) : validSlotUse D j p.val.1 :=
    ⟨p.val.2,(Finset.mem_filter.mp p.property).1,(Finset.mem_filter.mp p.property).2⟩
  choose m v members paths guards using fun p => all _ (use p)
  let B := slots.attach.image v
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
    exact members q
  · simpa [B,slots,TraceDAG.outdegree] using (Finset.card_image_le (f:=v) (s:=slots.attach))
  · rintro i ⟨s,sm,eq⟩
    let p : {p // p∈slots} := ⟨(i,s),Finset.mem_filter.mpr ⟨sm,eq⟩⟩
    exact ⟨m p,v p,Finset.mem_image.mpr ⟨p,Finset.mem_attach ..,rfl⟩,paths p,guards p⟩

end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger


namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger

open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit MarkedCover.FourGuards
open MultiCut OwnerInventory GrantFlow OwnerFork.Pinned Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def guardsAll (g : Finset Var) (c : Fin t.length) : Prop :=
  ∀ j, validSlotUse D c j → ∃ m x,x∈g ∧ FalsePath.Forced (validSlotUse D) j m ∧
    (({x} : Finset Var),false)∈line (t:=t) m

def maskTwo (h₁ z₁ h₂ z₂ i j : Fin t.length) := allowed D h₁ z₁ i j ∧ allowed D h₂ z₂ i j

theorem pair_blocks {G} {h₁ h₂ : Fin t.length} (p : PinExit D G h₁) (q : PinExit D G h₂)
    (a : Var→Bool) (x : a p.cell=false) (y : a q.cell=false) {c} (cc : c∈cuts D) {i j}
    (use : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j c) :
    maskTwo D h₁ p.node h₂ q.node i j := by
  refine ⟨⟨use,?_⟩,⟨use,?_⟩⟩
  · rintro ⟨_,rfl⟩
    exact p.blocks a x c cc w
  · rintro ⟨_,rfl⟩
    exact q.blocks a y c cc w

theorem pair_fork (nd : (t.map Action.output).Nodup) (src : Fin 5→Fin t.length)
    (ax : ∀ k,t[(src k).val]=.ax (rowClause k)) {G} {h₁ h₂ c₃ : Fin t.length}
    (p : PinExit D G h₁) (q : PinExit D G h₂) (cut : c₃∈cuts D)
    (g : Fin t.length→Finset Var) (exits : ∀ c∈sharedNodes D,c≠h₁ → c≠h₂ → c≠c₃ →
      (g c).card≤2 ∧ guardsAll D (g c) c) :
    ∃ k c,c∈sharedNodes D ∧ c≠h₁ ∧ c≠h₂ ∧ c≠c₃ ∧
      FalsePath.Forced (maskTwo D h₁ p.node h₂ q.node) (src k) c ∧
      ¬∃ a,privateAt raw (rowClause k) a ∧ ∀ v∈insert p.cell (insert q.cell (g c)),a v=false := by
  classical
  let R := maskTwo D h₁ p.node h₂ q.node
  let P (a : Var→Bool) := a p.cell=false ∧ a q.cell=false
  have privateAll (k : Fin 5) : ∃ a,privateAt raw (rowClause k) a ∧ P a := row_avoids_two k _ _
  have sub {i j} (e : R i j) := e.1.1
  have keep (a : Var→Bool) (yes : P a) {c} (cc : c∈cuts D) {i j} (e : validSlotUse D i j)
      (w : FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j c) :
      R i j := pair_blocks D p q a yes.1 yes.2 cc e w
  obtain ⟨k,c,l,r,notLast,path,el,er,ne⟩ := needs_second_fork D nd src ax c₃ cut P privateAll
    (fun b diff => board_avoids_any_pair b diff p.cell q.cell) R sub keep
  have sh := fork_shared D (sub el) (sub er) ne
  have hn₁ := fork_ne_blocked D p.degree p.use el.1 er.1 ne
  have hn₂ := fork_ne_blocked D q.degree q.use el.2 er.2 ne
  obtain ⟨small,guards⟩ := exits c sh hn₁ hn₂ notLast
  refine ⟨k,c,sh,hn₁,hn₂,notLast,path,?_⟩
  rintro ⟨a,priv,avoids⟩
  apply guarded_owner_colored D nd (src k) c k (ax k) sh R sub path P (g c) _
    (fun a off => keep a off (Finset.mem_insert_self ..)) guards
  intro T ts _
  exact ⟨a,priv,⟨avoids _ (Finset.mem_insert_self ..),avoids _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩,
    fun v vm => avoids _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ts vm)))⟩

theorem pair_line {x y : Var} {G : Finset Var} (cap : G.card≤2) (k : Fin 5)
    (block : ¬∃ a,privateAt raw (rowClause k) a ∧ ∀ v∈insert x (insert y G),a v=false) :
    x≠y ∧ x∉G ∧ y∉G ∧ G.card=2 ∧
      ((∀ a∈insert x (insert y G),a.1=x.1) ∨ (∀ a∈insert x (insert y G),a.2=x.2)) := by
  classical
  have gr := Finset.card_insert_le x (insert y G)
  have gs := Finset.card_insert_le y G
  obtain ⟨sz,aligned⟩ := four_blocker_is_full_line k _ (by omega) x (Finset.mem_insert_self ..) block
  have out : x∉insert y G := by intro hm; rw [Finset.insert_eq_of_mem hm] at sz; omega
  have noY : y∉G := by intro hm; rw [Finset.insert_eq_of_mem hm] at sz gr; omega
  exact ⟨fun eq => out (Finset.mem_insert.mpr (Or.inl eq)),fun xm => out (Finset.mem_insert_of_mem xm),noY,by omega,aligned⟩

#print axioms pair_fork
#print axioms pair_line
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
