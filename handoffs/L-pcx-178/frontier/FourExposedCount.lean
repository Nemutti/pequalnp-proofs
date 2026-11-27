import SpectrumBase
-- 57fd11f8da5f5dee8c91dec4bfe8239c0bb16c639d7af75169c7e18a16aebab1
namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity
theorem four_edge_injective : Function.Injective edgeOf := by decide
private theorem rulesOf {t : List (Action Var)} (ht : Traced raw t) : ∀ e∈t, e.sound raw := by
  induction ht with
  | nil => simp
  | cons _ rule _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact rule
    · exact ih e h
private theorem mem_negVars {C : LinClause Var} {x : Var} : x ∈ negVars C ↔ neg x ∈ C := by simp [negVars]
def fourRemainingWeak (K : Finset (LinClause Var)) : Action Var → Nat
  | .weak C _ => if C∉K ∧ negVars C≠∅ then 1 else 0
  | _ => 0

theorem four_weak_partition (K : Finset (LinClause Var)) (t : List (Action Var)) :
    total t (rawWeak K)+total t (noNegWeak K)+total t (fourRemainingWeak K)=total t Action.weakCost := by
  have per (e : Action Var) : rawWeak K e+noNegWeak K e+fourRemainingWeak K e=e.weakCost := by
    cases e with
    | ax C => rfl
    | res C D f => rfl
    | weak C D =>
      by_cases hc : C∈K <;> by_cases n : negVars C=∅ <;>
        simp [rawWeak,noNegWeak,fourRemainingWeak,Action.weakCost,hc,n]
  induction t with
  | nil => rfl
  | cons e t ih =>
    have p := per e
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem preferred_full {V : Type} [DecidableEq V] (K : Finset (LinClause V)) (t : List (Action V))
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

private def nonrawInput (K : Finset (LinClause Var)) : Action Var → Option (LinClause Var)
  | .weak C _ => if C∈K then none else some C
  | _ => none

private theorem find_two_nonraw (K : Finset (LinClause Var)) (t : List (Action Var))
    (two : total t Action.weakCost=total t (rawWeak K)+2) :
    ∃ A B : LinClause Var, ∀ C D, Action.weak C D∈t → C∉K → C=A ∨ C=B := by
  have costs (l : List (Action Var)) : (l.filterMap (nonrawInput K)).length+total l (rawWeak K)=total l Action.weakCost := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases e with
      | ax C => simpa [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost] using ih
      | res C D f => simpa [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost] using ih
      | weak C D =>
        by_cases key : C∈K <;> simp [List.filterMap_cons,nonrawInput,total,rawWeak,Action.weakCost,key] at ih ⊢ <;> omega
  let ls := t.filterMap (nonrawInput K)
  have len : ls.length=2 := by have h := costs t; change ls.length+_= _ at h; omega
  obtain ⟨A,B,eq⟩ : ∃ A B, ls=[A,B] := by
    cases e : ls with
    | nil => simp [e] at len
    | cons a more =>
      cases more with
      | nil => simp [e] at len
      | cons b rest =>
        have re : rest=[] := by apply List.length_eq_zero_iff.mp; simpa [e] using len
        exact ⟨a,b,by simp [re]⟩
  refine ⟨A,B,?_⟩
  intro C D he key
  have ins : C∈ls := List.mem_filterMap.mpr ⟨_,he,by simp [nonrawInput,key]⟩
  simpa [eq] using ins

private theorem two_weak_cross {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (A B : LinClause Var) (only : ∀ C D, Action.weak C D∈t → C∉edges.image encode → C=A ∨ C=B) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    let X := Finset.univ.filter fun v => pos v∈A
    ∀ w, Disjoint (critEdge w) T → encode (critEdge w)∉R →
      ¬Disjoint (critEdge w) X ∧ ¬Disjoint (critEdge w) Xᶜ := by
  classical
  intro K T R X w dis never
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have key : encode (critEdge w)∈K := Finset.mem_image.mpr ⟨_,crit_edge_mem_edges w,rfl⟩
  have split (v u : Var) (hv : v∈critEdge w) (hu : u∈critEdge w) (diff : v≠u) :
      (pos v∈A ∧ pos u∉A) ∨ (pos v∈B ∧ pos u∉B) := by
    obtain ⟨e,he,how⟩ := positive_trace edges edges_sub_raw (critEdge w) v hv (variant w 0)
      (variant_on w 0 v hv) raw_no_nonsingleton (variant_sole w 0) ht zero
    cases e with
    | ax C => exact how.elim
    | res C D f =>
      obtain ⟨rfl,non|rfl⟩ := how
      · exact (Finset.disjoint_left.mp dis hv (mem_collect.mpr ⟨_,he,by simp [star,K,non]⟩)).elim
      · exact (never (mem_collect.mpr ⟨_,he,by simp [resUse,use,key]⟩)).elim
    | weak C D =>
      have notRaw : C∉K := by
        intro hC
        obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hC
        exact no_positive how.1
      have misses : pos u∉C := fun m => how.2 ⟨_,m,(singleton_sat _ _ _).mpr
        (by simpa [removeBird,Ne.symm diff] using variant_on w 0 u hu)⟩
      rcases only C D he notRaw with rfl|rfl
      · exact Or.inl ⟨how.1,misses⟩
      · exact Or.inr ⟨how.1,misses⟩
  have xe : x∈critEdge w := pair ▸ by simp
  have ye : y∈critEdge w := pair ▸ by simp
  have sx := split x y xe ye ne
  have sy := split y x ye xe ne.symm
  have side : (pos x∈A ∧ pos y∉A) ∨ (pos y∈A ∧ pos x∉A) := by tauto
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Finset.not_disjoint_iff.mpr ⟨x,xe,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩,
      Finset.not_disjoint_iff.mpr ⟨y,ye,Finset.mem_compl.mpr (fun h => b (Finset.mem_filter.mp h).2)⟩⟩
  · exact ⟨Finset.not_disjoint_iff.mpr ⟨y,ye,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩,
      Finset.not_disjoint_iff.mpr ⟨x,xe,Finset.mem_compl.mpr (fun h => b (Finset.mem_filter.mp h).2)⟩⟩

private def extraUse (K R : Finset (LinClause Var)) : Action Var → Finset (LinClause Var)
  | .weak C _ => if C∈K ∧ C∈R then {C} else ∅
  | _ => ∅

set_option maxHeartbeats 2000000 in

theorem two_empty_stats {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (two : total t Action.weakCost=total t (rawWeak (edges.image encode))+2)
    (zTwo : total t (noNegWeak (edges.image encode))=2) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    let H := Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T ∧ encode (critEdge w)∈R
    12 ≤ T.card+H.card ∧ 87+total t nonUnitStep+T.card+H.card≤t.length ∧
    H.card+total t (overlap K R T)≤total t (rawWeak K) := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  let H := Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T ∧ encode (critEdge w)∈R
  change total t Action.weakCost=total t (rawWeak K)+2 at two
  change total t (noNegWeak K)=2 at zTwo
  have part := four_weak_partition K t
  have none : total t (fourRemainingWeak K)=0 := by omega
  have emptyNeg (C D) (key : C∉K) (he : Action.weak C D∈t) : negVars C=∅ := by
    by_contra nw
    have bound := List.le_sum_of_mem (List.mem_map_of_mem (f:=fourRemainingWeak K) he)
    change fourRemainingWeak K (.weak C D)≤total t (fourRemainingWeak K) at bound
    simp [fourRemainingWeak,key,nw,none] at bound
  obtain ⟨A,B,only⟩ := find_two_nonraw K t two
  let X := Finset.univ.filter fun v => pos v∈A
  have vertex := two_color_inventory T X H (by
    intro w dis notin
    apply two_weak_cross ht zero A B only w dis
    intro seen
    exact notin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,dis,seen⟩))
  let label (w : Crit) := encode (critEdge w)
  have inject : Function.Injective label := by
    intro a b eq
    apply four_edge_injective
    have rawEq : critEdge a=critEdge b := encode_inj eq
    simpa only [critEdge] using rawEq
  have labels : H.image label ⊆ collect (extraUse K R) t := by
    intro C hc
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨dis,seen⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
    obtain ⟨e,he,how⟩ := negative_trace edges_sub_raw x y ne (variant w 0)
      (by intro Q hQ hb; rw [←pair]; exact variant_sole w 0 Q hQ hb) ht zero
    cases e with
    | ax C => exact how.elim
    | res C D f =>
      obtain ⟨no,p|p⟩ := how
      · subst f; exact (Finset.disjoint_left.mp dis (pair ▸ Finset.mem_insert_self _ _)
          (mem_collect.mpr ⟨_,he,by simp [star,K,no]⟩)).elim
      · subst f; exact (Finset.disjoint_left.mp dis (pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (mem_collect.mpr ⟨_,he,by simp [star,K,no]⟩)).elim
    | weak C D =>
      by_cases key : C∈K
      · have id := variant_sole w 0 C (edges_sub_raw key) how.2
        have seenC : C∈R := id ▸ seen
        exact mem_collect.mpr ⟨_,he,by simp only [extraUse,if_pos (And.intro key seenC),Finset.mem_singleton]; exact id.symm⟩
      · have emp := emptyNeg C D key he
        rcases how.1 with pos|pos
        · exact (Finset.notMem_empty x (emp ▸ mem_negVars.mpr pos)).elim
        · exact (Finset.notMem_empty y (emp ▸ mem_negVars.mpr pos)).elim
  have hcost := (Finset.card_le_card labels).trans (collect_card_le (extraUse K R) t)
  rw [Finset.card_image_of_injective H inject] at hcost
  have ax := (Finset.card_le_card (all_ax ht zero essential)).trans (collect_card_le axSet t)
  rw [raw_card] at ax
  have full := all_use edges edges_sub_raw ht zero nonempty_edge essential
  have base := (Finset.card_le_card (preferred_full K t full)).trans (collect_card_le (preferRes K R) t)
  change K.card≤_ at base
  have size : K.card=40 := (Finset.card_image_of_injective edges encode_inj).trans edges_card
  have starCost := collect_card_le (star K) t
  change T.card≤_ at starCost
  have step (e : Action Var) (he : e∈t) :
      (axSet e).card+(preferRes K R e).card+(star K e).card+(extraUse K R e).card+
      noNegWeak K e+nonUnitStep e≤1 := by
    cases e with
    | ax C => simp [axSet,preferRes,use,star,extraUse,noNegWeak,nonUnitStep]
    | res C D f =>
      by_cases key : C∈K
      · have rule := rulesOf ht (.res C D f) he
        have unit := raw_no_nonsingleton C (edges_sub_raw key) (f,false) rule.1
        simp [axSet,preferRes,use,star,extraUse,noNegWeak,nonUnitStep,key,unit]
      · by_cases one : f.card=1 <;> simp [axSet,preferRes,use,star,extraUse,noNegWeak,nonUnitStep,key,one]
    | weak C D =>
      by_cases key : C∈K
      · by_cases seen : C∈R <;> simp [axSet,preferRes,use,star,extraUse,noNegWeak,nonUnitStep,key,seen]
      · have emp := emptyNeg C D key he
        simp [axSet,preferRes,use,star,extraUse,noNegWeak,nonUnitStep,key,emp]
  have sum (l : List (Action Var)) (inside : ∀ e∈l,e∈t) :
      total l (fun e => (axSet e).card)+total l (fun e => (preferRes K R e).card)+
      total l (fun e => (star K e).card)+total l (fun e => (extraUse K R e).card)+
      total l (noNegWeak K)+total l nonUnitStep≤l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have ex := step e (inside e (by simp))
      have rest := ih (fun v h => inside v (List.mem_cons_of_mem _ h))
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at rest ⊢
      omega
  have all := sum t (fun _ h => h)
  have disjointCosts (l : List (Action Var)) :
      total l (fun e => (extraUse K R e).card)+total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have step : (extraUse K R e).card+overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => rfl
        | res _ _ _ => rfl
        | weak C D =>
          by_cases raw : C∈K <;> by_cases old : C∈R <;> by_cases unseen : unseenEdge T C <;>
            simp [extraUse,overlap,rawWeak,raw,old,unseen]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have together := disjointCosts t
  change 12≤T.card+H.card ∧ 87+total t nonUnitStep+T.card+H.card≤t.length ∧
      H.card+total t (overlap K R T)≤total t (rawWeak K)
  exact ⟨vertex,by omega,by omega⟩

end PEqualNP.Outside.Astra178.CollisionCount
