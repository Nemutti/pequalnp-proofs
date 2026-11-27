import SevenMaskCover
-- 16a296c7bf87c814d88a869c6fb626185513853d02d68fe5be0ac9df1740bec2
namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] [Fintype V]
private theorem mem_negVars {C : LinClause V} {x : V} : x ∈ negVars C ↔ neg x ∈ C := by simp [negVars]
private theorem preferred_full (K : Finset (LinClause V)) (t : List (Action V))
    (full : K ⊆ collect (use K) t) : K ⊆ collect (preferRes K (collect (resUse K) t)) t := by
  intro C key
  obtain ⟨e,he,mem⟩ := mem_collect.mp (full key)
  by_cases used : C ∈ collect (resUse K) t
  · obtain ⟨a,ha,raw⟩ := mem_collect.mp used
    cases a with
    | ax _ => simp [resUse] at raw
    | weak _ _ => simp [resUse] at raw
    | res A B f => exact mem_collect.mpr ⟨_,ha,raw⟩
  · cases e with
    | ax A => simp [use] at mem
    | res A B f => exact mem_collect.mpr ⟨_,he,mem⟩
    | weak A B =>
      by_cases k : A ∈ K
      · have eq : C = A := by simpa [use,k] using mem
        subst A
        exact mem_collect.mpr ⟨_,he,by simpa [preferRes,used] using mem⟩
      · simp [use,k] at mem

private theorem rulesOf {t : List (Action Var)} (ht : Traced raw t) : ∀ e∈t, e.sound raw := by
  induction ht with
  | nil => simp
  | cons _ rule _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact rule
    · exact ih e h

private theorem mask_caps {t : List (Action Var)} (K : Finset (LinClause Var))
    (T : Finset Var) (hK : K=edges.image encode) :
    let B := collect (maskSet K T) t
    (∀ N∈B, 2≤N.card) ∧
      (B.filter edgeFree).card + total t (rawWeak K) ≤ total t Action.weakCost := by
  classical
  constructor
  · intro N hN
    obtain ⟨e,_,mem⟩ := mem_collect.mp hN
    cases e with
    | ax _ => simp [maskSet] at mem
    | res _ _ _ => simp [maskSet] at mem
    | weak C D =>
      simp only [maskSet] at mem
      split at mem
      next yes => simpa [Finset.mem_singleton.mp mem] using yes.1
      next => simp at mem
  · let sel (e : Action Var) := (maskSet K T e).filter edgeFree
    have sub : (collect (maskSet K T) t).filter edgeFree ⊆ collect sel t := by
      intro N hN
      obtain ⟨m,f⟩ := Finset.mem_filter.mp hN
      obtain ⟨e,he,inEvent⟩ := mem_collect.mp m
      exact mem_collect.mpr ⟨e,he,Finset.mem_filter.mpr ⟨inEvent,f⟩⟩
    have cap (e : Action Var) : (sel e).card+rawWeak K e≤e.weakCost := by
      cases e with
      | ax _ => simp [sel,maskSet,rawWeak,Action.weakCost]
      | res _ _ _ => simp [sel,maskSet,rawWeak,Action.weakCost]
      | weak C D =>
        by_cases key : C∈K
        · obtain ⟨E,he,eq⟩ := Finset.mem_image.mp (hK ▸ key)
          have nvars : negVars C=E := by
            ext x
            rw [←eq]
            exact mem_negVars.trans neg_in
          have actual : ∃ w, critEdge w=E := by
            rw [edges] at he
            obtain ⟨w,_,hw⟩ := Finset.mem_image.mp he
            exact ⟨w,by simpa [critEdge] using hw⟩
          obtain ⟨w,hw⟩ := actual
          have nf : ¬edgeFree (negVars C) := fun free => free w (by rw [nvars,hw])
          have noSel : sel (.weak C D)=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hx
            simp only [maskSet] at mem
            split at mem
            · exact nf (Finset.mem_singleton.mp mem ▸ yes)
            · exact Finset.notMem_empty _ mem
          simp [noSel,rawWeak,Action.weakCost,key]
        · have bound := Finset.card_le_card (Finset.filter_subset edgeFree (maskSet K T (.weak C D)))
          by_cases big : 2≤(negVars C).card <;>
            simpa [sel,maskSet,rawWeak,Action.weakCost,key,big] using bound
    have sums (l : List (Action Var)) : total l (fun e => (sel e).card)+total l (rawWeak K)≤total l Action.weakCost := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        have lim := cap e
        simp only [total,List.map_cons,List.sum_cons] at ih ⊢
        omega
    have card := (Finset.card_le_card sub).trans (collect_card_le sel t)
    have cnt := sums t
    omega


set_option maxHeartbeats 3000000 in
theorem trace_seven_mask_charge {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (few : total t Action.weakCost≤total t (rawWeak (edges.image encode))+7) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    98+total t nonUnitStep+total t (noNegWeak K) ≤ t.length + total t (overlap K R T) := by
  classical
  intro K T R
  let B := collect (maskSet K T) t
  obtain ⟨sizes,multis⟩ := mask_caps (t:=t) K T rfl
  have low := mask_cover_normalize_seven T B (by change (B.filter edgeFree).card+total t (rawWeak K)≤total t Action.weakCost at multis; change total t Action.weakCost≤total t (rawWeak K)+7 at few; omega) sizes
    (trace_mask_coverage ht zero)
  have allAx := (Finset.card_le_card (all_ax ht zero essential)).trans (collect_card_le axSet t)
  rw [raw_card] at allAx
  have full := all_use edges edges_sub_raw ht zero nonempty_edge essential
  have allRaw := (Finset.card_le_card (preferred_full K t full)).trans (collect_card_le (preferRes K R) t)
  have nk : K.card=40 := (Finset.card_image_of_injective edges encode_inj).trans edges_card
  change K.card≤_ at allRaw
  have allStars := collect_card_le (star K) t
  have allMasks := collect_card_le (maskSet K T) t
  change T.card≤_ at allStars
  change B.card≤_ at allMasks
  have event (e : Action Var) (he : e∈t) :
      (axSet e).card+(preferRes K R e).card+(star K e).card+(maskSet K T e).card+
      nonUnitStep e+noNegWeak K e≤1+overlap K R T e := by
    cases e with
    | ax C => simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap]
    | res C D f =>
      by_cases key : C∈K
      · have rule := rulesOf ht (.res C D f) he
        have unit := raw_no_nonsingleton C (edges_sub_raw key) (f,false) rule.1
        simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,unit]
      · by_cases u : f.card=1 <;>
          simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,u]
    | weak C D =>
      by_cases key : C∈K
      · by_cases was : C∈R <;> by_cases un : unseenEdge T C <;> by_cases big : 2≤(negVars C).card <;>
          simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,was,un,big]
      · by_cases none : negVars C=∅
        · simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,none]
        · by_cases one : (negVars C).card=1
          · simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,one,none]
          · by_cases big : 2≤(negVars C).card <;>
              simp [axSet,preferRes,use,star,maskSet,nonUnitStep,noNegWeak,overlap,key,one,none,big]
  have sum (l : List (Action Var)) (inside : ∀ e∈l, e∈t) :
      total l (fun e => (axSet e).card)+total l (fun e => (preferRes K R e).card)+
      total l (fun e => (star K e).card)+total l (fun e => (maskSet K T e).card)+
      total l nonUnitStep+total l (noNegWeak K)≤l.length+total l (overlap K R T) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have add := event e (inside e (by simp))
      have tail := ih (fun v hv => inside v (List.mem_cons_of_mem _ hv))
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
      omega
  have joined := sum t (fun _ h => h)
  omega


#print axioms trace_seven_mask_charge
end PEqualNP.Outside.Astra178.CollisionCount
