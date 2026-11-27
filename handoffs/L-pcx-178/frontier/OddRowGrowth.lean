import OddProjection
-- fda5bda445fd241b486b13a4091eac6cdc8478df8f02331f26816508f4eaae3c
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity PortalAffine

def rowOf (b : Fin 5) (a : Var→Bool) : Fin 4→Bool := fun h => a (b,h)

noncomputable def rowPatterns (b : Fin 5) (frame C : LinClause Var) : Finset (Fin 4→Bool) := by
  classical
  exact Finset.univ.filter (fun r => ∃ a,¬LinClauseSat a frame ∧ ¬LinClauseSat a C ∧ rowOf b a=r)

theorem pattern_mem (b : Fin 5) (frame C : LinClause Var) (r : Fin 4→Bool) :
    r∈rowPatterns b frame C ↔ ∃ a,¬LinClauseSat a frame ∧ ¬LinClauseSat a C ∧ rowOf b a=r := by simp [rowPatterns]

theorem pattern_mono (b : Fin 5) (frame C Q : LinClause Var)
    (restrict : ∀ a,¬LinClauseSat a frame → ¬LinClauseSat a Q → ¬LinClauseSat a C) :
    rowPatterns b frame Q⊆rowPatterns b frame C := by
  intro r rm
  obtain ⟨a,d,bad,eq⟩ := (pattern_mem ..).mp rm
  exact (pattern_mem ..).mpr ⟨a,d,restrict a d bad,eq⟩

theorem sliced_pattern_cap (b : Fin 5) (frame C Q : LinClause Var) (f : Finset Var) (bit : Bool)
    (remains : C.erase (f,bit)⊆Q)
    (witness : ∃ a,¬LinClauseSat a frame ∧ ¬LinClauseSat a Q ∧ ans f a≠bit) :
    (rowPatterns b frame Q).card≤2*(rowPatterns b frame C).card := by
  classical
  let U := rowPatterns b frame Q
  let Y := rowPatterns b frame C
  have chosen (a : Var→Bool) (off : ¬LinClauseSat a Q) (side : ans f a≠bit) : ¬LinClauseSat a C := by
    rintro ⟨l,m,on⟩
    by_cases eq : l=(f,bit)
    · subst l; exact side ((literal_iff ..).mp on)
    · exact off ⟨l,remains (Finset.mem_erase.mpr ⟨eq,m⟩),on⟩
  obtain ⟨base,fd,qd,pol⟩ := witness
  by_cases second : ∃ a,¬LinClauseSat a frame ∧ ¬LinClauseSat a Q ∧ ans f a=bit
  · obtain ⟨other,fu,qu,pu⟩ := second
    let shift (r : Fin 4→Bool) (h : Fin 4) := xor (xor (r h) (base (b,h))) (other (b,h))
    have incl : U⊆Y∪Y.image shift := by
      intro r rm
      obtain ⟨a,fa,qa,rfl⟩ := (pattern_mem ..).mp rm
      by_cases s : ans f a=bit
      · let flip (z : Var) := xor (xor (a z) (base z)) (other z)
        have ff := false_ternary frame a base other fa fd fu
        have qf := false_ternary Q a base other qa qd qu
        have side : ans f flip≠bit := by
          change ans f (fun z => xor (xor (a z) (base z)) (other z))≠bit
          rw [ans_xor,ans_xor,s,pu]
          cases bit <;> cases h : ans f base <;> simp_all
        apply Finset.mem_union_right _
        apply Finset.mem_image.mpr
        refine ⟨rowOf b flip,(pattern_mem ..).mpr ⟨flip,ff,chosen flip qf side,rfl⟩,?_⟩
        funext h
        simp only [shift,rowOf,flip]
        cases a (b,h) <;> cases base (b,h) <;> cases other (b,h) <;> rfl
      · exact Finset.mem_union_left _ ((pattern_mem ..).mpr ⟨a,fa,chosen a qa s,rfl⟩)
    have size := Finset.card_le_card incl
    have cup := Finset.card_union_le Y (Y.image shift)
    have img : (Y.image shift).card≤Y.card := Finset.card_image_le
    change U.card≤2*Y.card
    omega
  · have incl := pattern_mono b frame C Q (fun a fa qa => chosen a qa (fun p => second ⟨a,fa,qa,p⟩))
    have size := Finset.card_le_card incl
    omega

#print axioms sliced_pattern_cap
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity PortalAffine

theorem rowPatterns_ternary (b : Fin 5) (frame C : LinClause Var) {x y z : Fin 4→Bool}
    (px : x∈rowPatterns b frame C) (py : y∈rowPatterns b frame C) (pz : z∈rowPatterns b frame C) :
    (fun h => xor (xor (x h) (y h)) (z h))∈rowPatterns b frame C := by
  obtain ⟨a,ac,af,rfl⟩ := (pattern_mem ..).mp px
  obtain ⟨d,dc,df,rfl⟩ := (pattern_mem ..).mp py
  obtain ⟨e,ec,ef,rfl⟩ := (pattern_mem ..).mp pz
  exact (pattern_mem ..).mpr ⟨_,false_ternary frame a d e ac dc ec,false_ternary C a d e af df ef,rfl⟩

theorem full_patterns_of_units (b : Fin 5) (frame C : LinClause Var)
    (zero : (fun _ : Fin 4 => false)∈rowPatterns b frame C)
    (units : ∀ h : Fin 4,(fun k => decide (k=h))∈rowPatterns b frame C) :
    (rowPatterns b frame C).card=16 := by
  classical
  have span (S : Finset (Fin 4)) : (fun k => decide (k∈S))∈rowPatterns b frame C := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | insert h S hm ih =>
      have total := rowPatterns_ternary b frame C ih (units h) zero
      convert total using 1
      funext k
      by_cases kh : k=h
      · subst k; simp [hm]
      · simp [kh]
  have all : rowPatterns b frame C=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    let cells := Finset.univ.filter (fun k : Fin 4 => r k=true)
    have eq : (fun k => decide (k∈cells))=r := by
      funext k; cases e : r k <;> simp [cells,e]
    exact eq ▸ span cells
  rw [all]
  decide

theorem initial_pattern_cap (b : Fin 5) (frame : LinClause Var) :
    (rowPatterns b frame (GadgetTree.rowClause b)).card≤1 := by
  classical
  have sub : rowPatterns b frame (GadgetTree.rowClause b) ⊆ {(fun _ : Fin 4 => false)} := by
    intro r m
    obtain ⟨a,_,bad,rfl⟩ := (pattern_mem ..).mp m
    apply Finset.mem_singleton.mpr
    funext h
    change a (b,h)=false
    cases e : a (b,h) with
    | false => rfl
    | true =>
      apply False.elim (bad ⟨(({(b,h)} : Finset Var),true),?_,?_⟩)
      · exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,rfl⟩
      · simp [LinEqSat,Finset.filter_singleton,e]
  simpa using Finset.card_le_card sub

#print axioms full_patterns_of_units
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity PortalAffine MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups GadgetTree

def columnForm (h : Fin 4) : Finset Var := Finset.univ.image (fun b : Fin 5 => (b,h))
def columnFrame : LinClause Var := Finset.univ.image (fun h => (columnForm h,false))

theorem column_card (a : Var→Bool) (h : Fin 4) : ((columnForm h).filter (fun v => a v=true)).card=
    (Finset.univ.filter (fun b : Fin 5 => a (b,h)=true)).card := by
  classical
  let S := Finset.univ.filter (fun b : Fin 5 => a (b,h)=true)
  have eq : (columnForm h).filter (fun v => a v=true)=S.image (fun b => (b,h)) := by
    ext v
    obtain ⟨b,k⟩ := v
    by_cases same : h=k
    · subst k; simp [columnForm,S]
    · simp [columnForm,S,same]
  rw [eq,Finset.card_image_of_injective _ (fun x y e => congrArg Prod.fst e)]

theorem column_frame_iff (a : Var→Bool) : ¬LinClauseSat a columnFrame ↔ oddColumns a := by
  classical
  constructor
  · intro bad h
    by_contra no
    apply bad ⟨(columnForm h,false),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,?_⟩
    exact (literal_iff ..).mpr (by simp [ans,column_card,no])
  · rintro legal ⟨l,lm,sat⟩
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp lm
    have same := (literal_iff ..).mp sat
    simpa [ans,column_card,legal h] using same

theorem one_per_column (d : Fin 4→Fin 5) : ¬LinClauseSat (domainAt d) columnFrame := by
  apply (column_frame_iff _).2
  intro h
  have eq : (Finset.univ.filter (fun b : Fin 5 => domainAt d (b,h)=true))={d h} := by
    ext b; simp [domainAt,eq_comm]
  rw [eq,Finset.card_singleton]; decide

private def rotate (b : Fin 5) (s h : Fin 4) : Fin 5 :=
  ⟨(b.val+1+((h.val+s.val)%4))%5,Nat.mod_lt _ (by decide)⟩

private theorem rot_row : ∀ b s d,d≠b → ∃ h,rotate b s h=d := by decide

private theorem rot_private (b : Fin 5) (s : Fin 4) :
    privateAt raw (rowClause b) (domainAt (rotate b s)) := by
  intro C cm diff
  rcases source_kind C cm with ⟨c,rfl⟩|⟨w,rfl⟩
  · obtain ⟨h,yes⟩ := rot_row b s c (fun eq => diff (eq ▸ rfl))
    refine ⟨(({(c,h)} : Finset Var),true),Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,rfl⟩,?_⟩
    simp [LinEqSat,Finset.filter_singleton,domainAt,yes]
  · exact same_column_edge w (rotate b s) _ (fun _ => rfl)

theorem private_odd_witness (b : Fin 5) : ∃ a,¬LinClauseSat a columnFrame ∧ privateAt raw (rowClause b) a :=
  ⟨domainAt (rotate b 0),one_per_column _,rot_private b 0⟩

theorem double_owner_16 {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (nd : (t.map Action.output).Nodup) (b c : Fin 5) (bc : b≠c) {s u j : Fin t.length}
    (rb : t[s.val]=.ax (rowClause b)) (rc : t[u.val]=.ax (rowClause c))
    (pb : FalsePath.Forced (validSlotUse D) s j) (pc : FalsePath.Forced (validSlotUse D) u j) :
    (rowPatterns b columnFrame (line (t:=t) j)).card=16 := by
  classical
  have witness (k : Fin 5) (root : Fin t.length) (ax : t[root.val]=.ax (rowClause k))
      (path : FalsePath.Forced (validSlotUse D) root j) (shift : Fin 4) :
      rowOf b (domainAt (rotate k shift))∈rowPatterns b columnFrame (line (t:=t) j) :=
    (pattern_mem ..).mpr ⟨_,one_per_column _,actual_mark_false D root j (rowClause k)
      (fun q _ => unique_axiom_occurrence nd root _ ax q) path _ (rot_private k shift),rfl⟩
  apply full_patterns_of_units
  · have zero := (show ∀ b : Fin 5, rowOf b (domainAt (rotate b 0))=(fun _ => false) by decide) b
    exact zero ▸ witness b s rb pb 0
  · intro h
    have lifted := (show ∀ b c : Fin 5,b≠c → ∀ h : Fin 4, ∃ s : Fin 4,
      rowOf b (domainAt (rotate c s))=(fun k => decide (k=h)) by decide) b c bc h
    obtain ⟨shift,eq⟩ := lifted
    exact eq ▸ witness c u rc pc shift

#print axioms double_owner_16
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners



namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.UniversalGroups GadgetTree PortalAffine
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def oddStep : Action Var→Nat
  | .res A B f => by classical exact if f.card=1 ∧ (boardZ A ∨ boardZ B) then 0 else 1
  | _ => 0

theorem fresh_pattern_step (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (b : Fin 5) {src j i : Fin t.length} (row : t[src.val]=.ax (rowClause b))
    (past : FalsePath.Forced (validSlotUse D) src j) (deg : D.outdegree j=1) (use : validSlotUse D j i) :
    (rowPatterns b columnFrame (line (t:=t) i)).card≤(oddStep t[i.val]+1)*(rowPatterns b columnFrame (line (t:=t) j)).card := by
  classical
  let C := line (t:=t) j
  let Q := line (t:=t) i
  have path := forced_append D past (.step use (consumer_unique deg use) (.done _))
  obtain ⟨s,input⟩ := slot_input_eq D use
  have raw := rawRule ht t[i.val] (List.getElem_mem _)
  have nz : ¬boardZ C := by
    intro z
    have z0 := SecondSlots.forced_Z D sat past z
    exact raw_row_not_Z b (by simpa [line,row,Action.output] using z0)
  have live : D.active i := by
    obtain ⟨ss,sm,_⟩ := use
    have hm : i∈D.nodes ∧ ss∈t[i.val].validSlots := by simpa [TraceDAG.slotSet] using sm
    exact (Finset.mem_filter.mp hm.1).2
  have capped (f : Finset Var) (bit : Bool) (piv : (f,bit)∈C) (inc : C.erase (f,bit)⊆Q) :
      (rowPatterns b columnFrame Q).card≤2*(rowPatterns b columnFrame C).card := by
    obtain ⟨a,legal,priv⟩ := private_odd_witness b
    have cf := actual_mark_false D src j (rowClause b) (fun k _ => unique_axiom_occurrence nd src _ row k) past a priv
    have qf := actual_mark_false D src i (rowClause b) (fun k _ => unique_axiom_occurrence nd src _ row k) path a priv
    exact sliced_pattern_cap b columnFrame C Q f bit inc ⟨a,legal,qf,fun same => cf ⟨_,piv,(literal_iff ..).mpr same⟩⟩
  change (rowPatterns b columnFrame Q).card≤(oddStep t[i.val]+1)*(rowPatterns b columnFrame C).card
  cases act : t[i.val] with
  | ax A => rw [act] at input; cases s <;> contradiction
  | weak A B =>
    rw [act] at input raw
    have eq : A=C := by cases s <;> simp_all [Action.slotInput,C]
    change (rowPatterns b columnFrame Q).card≤(0+1)*(rowPatterns b columnFrame C).card
    rw [Nat.zero_add,Nat.one_mul]
    exact Finset.card_le_card (pattern_mono b _ _ _ (fun a _ qbad ca => qbad (by
      change LinClauseSat a t[i.val].output
      rw [act]
      exact raw a (eq.symm ▸ ca))))
  | res A B f =>
    rw [act] at input raw
    have form : Q=A.erase (f,false)∪B.erase (f,true) := by change t[i.val].output=_; rw [act]; rfl
    by_cases cheap : f.card=1 ∧ (boardZ A ∨ boardZ B)
    · rw [oddStep,if_pos cheap,Nat.zero_add,Nat.one_mul]
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp cheap.1
      have parent : B=C := by
        cases s with
        | left =>
          have eq := Option.some.inj input
          exact (prefix_no_negative D nd b row past v (eq ▸ raw.1)).elim
        | right => exact Option.some.inj input
        | weak => contradiction
      have bird : v.1=b := prefix_unit_bird D nd b row past v (by change _∈C; rw [←parent]; exact raw.2)
      have za := cheap.2.resolve_right (fun z => nz (by change boardZ C; rw [←parent]; exact z))
      have li : t[i.val].slotInput .left=some A := by rw [act]; rfl
      let left := chosenParent ht i .left
      have leq : line (t:=t) left=A := (chosenParent_later ht i .left li).2
      have anchor := skipped_singleton_on_odd D v nd sat (bird.symm ▸ row) path (D.parentActive i live .left A li)
        (leq.symm ▸ za) (j:=j) (by change t[i.val]=.res (line (t:=t) left) C {v}; rw [leq,←parent,act])
      exact Finset.card_le_card (pattern_mono b columnFrame C Q (fun a af bad => anchor a ((column_frame_iff a).mp af) bad))
    · rw [oddStep,if_neg cheap]
      cases s with
      | left =>
        have eq : A=C := Option.some.inj input
        apply capped f false (eq ▸ raw.1)
        rw [←eq,form]; exact Finset.subset_union_left
      | right =>
        have eq : B=C := Option.some.inj input
        apply capped f true (eq ▸ raw.2)
        rw [←eq,form]; exact Finset.subset_union_right
      | weak => contradiction

#print axioms fresh_pattern_step
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners


namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover MarkedCover.UniversalGroups GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def rowSize (b : Fin 5) (i : Fin t.length) : Nat :=
  (rowPatterns b columnFrame (line (t:=t) i)).card

def Grows (b : Fin 5) (source i : Fin t.length) : Prop :=
  ∃ j, FalsePath.Forced (validSlotUse D) source j ∧ D.outdegree j=1 ∧ validSlotUse D j i ∧
    rowSize (t:=t) b j < rowSize (t:=t) b i

theorem distinct_growths (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (b : Fin 5) {src j end_ : Fin t.length} (row : t[src.val]=.ax (rowClause b))
    (walk : ToCut D j end_) (past : FalsePath.Forced (validSlotUse D) src j) :
    ∃ S : Finset (Fin t.length), (∀ i∈S, Grows D b src i ∧ i.val < j.val) ∧
      rowSize (t:=t) b end_ ≤ 2^S.card * rowSize (t:=t) b j := by
  classical
  induction walk with
  | stop x =>
    exact ⟨∅,by simp,by simp⟩
  | @next i k c out deg use tail ih =>
    have rest := forced_append D past (.step use (consumer_unique deg use) (.done _))
    obtain ⟨S,mem,cap⟩ := ih rest
    have ki := edge_lt use
    have old (v) (m : v∈S) := (mem v m).2.trans ki
    by_cases growth : rowSize (t:=t) b i < rowSize (t:=t) b k
    · have outside : k∉S := fun m => (Nat.lt_irrefl _) (mem k m).2
      have max_ : oddStep t[k.val]≤1 := by cases eq : t[k.val] <;> simp [oddStep] <;> split <;> omega
      have step := fresh_pattern_step D nd sat b row past deg use
      change rowSize (t:=t) b k≤(oddStep t[k.val]+1)*rowSize (t:=t) b i at step
      have two : rowSize (t:=t) b k≤2*rowSize (t:=t) b i :=
        step.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨insert k S,?_,?_⟩
      · intro v m
        rcases Finset.mem_insert.mp m with rfl|m
        · exact ⟨⟨i,past,deg,use,growth⟩,ki⟩
        · exact ⟨(mem v m).1,old v m⟩
      · rw [Finset.card_insert_of_notMem outside,pow_succ,Nat.mul_assoc]
        exact cap.trans (Nat.mul_le_mul_left _ two)
    · exact ⟨S,fun v m => ⟨(mem v m).1,old v m⟩,cap.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt growth))⟩

theorem four_growths (nd : (t.map Action.output).Nodup) (sat : SecondSlots.Saturated D)
    (b : Fin 5) {src c : Fin t.length} (row : t[src.val]=.ax (rowClause b))
    (walk : ToCut D src c) (full : rowSize (t:=t) b c=16) :
    ∃ S : Finset (Fin t.length), 4≤S.card ∧ ∀ i∈S, Grows D b src i := by
  obtain ⟨S,mem,bound⟩ := distinct_growths D nd sat b row walk (.done _)
  have initial : rowSize (t:=t) b src≤1 := by
    simpa [rowSize,line,row,Action.output] using initial_pattern_cap b columnFrame
  refine ⟨S,?_,fun i m => (mem i m).1⟩
  by_contra! small
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show S.card≤3 by omega)
  rw [full] at bound
  have mul := Nat.mul_le_mul_left (2^S.card) initial
  change 2^S.card≤8 at p
  rw [Nat.mul_one] at mul
  omega

#print axioms four_growths
end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners


namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners

open PEqualNP.ProofComplexity MarkedCover GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem forward_order {i j : Fin t.length} (p : FalsePath.Forced (validSlotUse D) i j) :
    j.val≤i.val := by
  induction p with
  | done => exact Nat.le_refl _
  | step used _ _ ih => exact ih.trans (edge_lt used).le

/-- A forced route to a strict earlier meeting cannot jump over a later charged slot. -/
theorem forced_to_preceding {s j v i : Fin t.length}
    (route : FalsePath.Forced (validSlotUse D) s v) (meet : FalsePath.Forced (validSlotUse D) s j)
    (final_ : validSlotUse D v i) (order : i.val < j.val) : FalsePath.Forced (validSlotUse D) j v := by
  induction route with
  | done n =>
    cases meet with
    | done => exact .done _
    | step first only tail =>
      have eq := only _ final_
      subst_vars
      exact (Nat.not_lt_of_ge (forward_order D tail) order).elim
  | @step a d v ed only tail ih =>
    cases meet with
    | done => exact .step ed only tail
    | step used _ rest =>
      cases only _ used
      exact ih rest final_

theorem grows_reached {b : Fin 5} {s i : Fin t.length} (h : Grows D b s i) :
    FalsePath.Forced (validSlotUse D) s i := by
  obtain ⟨j,p,deg,use,_⟩ := h
  exact forced_append D p (.step use (consumer_unique deg use) (.done _))

/-- Once another private row has joined, later genuine row growth is impossible. -/
theorem no_growth_after_join (nd : (t.map Action.output).Nodup) (b c : Fin 5) (ne : b≠c)
    {s u j i : Fin t.length} (rb : t[s.val]=.ax (rowClause b)) (rc : t[u.val]=.ax (rowClause c))
    (bAt : FalsePath.Forced (validSlotUse D) s j) (cAt : FalsePath.Forced (validSlotUse D) u j)
    (grow : Grows D b s i) : j.val≤i.val := by
  by_contra! lt
  obtain ⟨v,route,deg,use,increase⟩ := grow
  have after := forced_to_preceding D route bAt use lt
  have full := double_owner_16 D nd b c ne rb rc route (forced_append D cAt after)
  change rowSize (t:=t) b v=16 at full
  have max_ := Finset.card_le_univ (rowPatterns b columnFrame (line (t:=t) i))
  change rowSize (t:=t) b i≤Fintype.card (Fin 4→Bool) at max_
  have count : Fintype.card (Fin 4→Bool)=16 := by decide
  omega

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
