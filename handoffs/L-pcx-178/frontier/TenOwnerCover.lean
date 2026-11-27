import PinCapacity
-- a0d4c935cd67d13a568c440af9fe518d998883b368889ccd8a1abed9beb77d9b
namespace PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants

private theorem cover_omits_bird (X : Finset Var) (card : X.card=16)
    (all : ∀ w : Crit,∃ z∈X,z∈critEdge w) (h : Fin 4) : ∃ b : Fin 5,(b,h)∉X := by
  classical
  by_contra! present
  let v : Var := (0,h)
  have after : ∀ w : Crit,∃ z∈X.erase v,z∈critEdge w := by
    intro w
    obtain ⟨z,zx,ze⟩ := all w
    by_cases eq : z=v
    · have vm : v∈critEdge w := eq ▸ ze
      have cardTwo := crit_edge_card w
      obtain ⟨u,k,ne,pair⟩ := Finset.card_eq_two.mp cardTwo
      have other : ∃ y∈critEdge w,y≠v := by
        by_cases uv : u=v
        · exact ⟨k,pair ▸ by simp,fun e => ne (uv.trans e.symm)⟩
        · exact ⟨u,pair ▸ by simp,uv⟩
      obtain ⟨y,ym,yv⟩ := other
      have same (p : Var) (m : p∈critEdge w) : p.2=w.1 := by
        change p∈{((pairAt w.2).1,w.1),((pairAt w.2).2,w.1)} at m
        rcases Finset.mem_insert.mp m with rfl|e
        · rfl
        · exact congrArg Prod.snd (Finset.mem_singleton.mp e)
      have hole : y.2=h := (same y ym).trans (same v vm).symm
      exact ⟨y,Finset.mem_erase.mpr ⟨yv,by simpa [←hole] using present y.1⟩,ym⟩
    · exact ⟨z,Finset.mem_erase.mpr ⟨eq,zx⟩,ze⟩
  have rem := at_least_sixteen (X.erase v) after
  rw [Finset.card_erase_of_mem (present 0),card] at rem
  omega

private theorem receipt_dup_short {α : Type} [DecidableEq α] (xs : List α) (bad : ¬xs.Nodup) :
    xs.toFinset.card < xs.length := by
  induction xs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases m : x∈xs
    · have c := List.toFinset_card_le xs
      simpa [List.toFinset_cons,m] using Nat.lt_succ_of_le c
    · have n : ¬xs.Nodup := fun h => bad (List.nodup_cons.mpr ⟨m,h⟩)
      simpa [List.toFinset_cons,m] using Nat.succ_lt_succ (ih n)

private theorem any_pair : ∀ a b : Fin 5, a≠b →
    ∃ k : Fin 10,pairAt k=(a,b) ∨ pairAt k=(b,a) := by decide

theorem exact_cover_omission (ts : List Token) (cov : covers ts)
    (card : (ts.map Prod.snd).toFinset.card=16) :
    ∃ d : Fin 4 → Fin 5,∀ x : Var,
      (x∈(ts.map Prod.snd).toFinset ↔ x.1≠d x.2) := by
  classical
  let X := (ts.map Prod.snd).toFinset
  have hit (w : Crit) : ∃ x∈X,x∈critEdge w := by
    obtain ⟨a,x,h,e⟩ := cov w
    exact ⟨x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,x),h,rfl⟩),e⟩
  choose d missing using fun h => cover_omits_bird X card hit h
  refine ⟨d,?_⟩
  rintro ⟨b,h⟩
  change (b,h)∈X ↔ b≠d h
  constructor
  · rintro present rfl
    exact missing h present
  · intro ne
    obtain ⟨q,order⟩ := any_pair b (d h) ne
    obtain ⟨x,mem,edge⟩ := hit (h,q)
    change x∈{((pairAt q).1,h),((pairAt q).2,h)} at edge
    rcases order with e|e <;> simp only [e,Finset.mem_insert,Finset.mem_singleton] at edge <;>
      rcases edge with rfl|rfl <;> first | exact mem | exact (missing h mem).elim

theorem receipt_names_unique (ts : List Token) (nd : (ts.map Prod.snd).Nodup)
    {a b : Option (LinClause Var)} {v : Var} (m : (a,v)∈ts) (n : (b,v)∈ts) : a=b := by
  induction ts with
  | nil => simp at m
  | cons p ts ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|u <;> rcases List.mem_cons.mp n with f|w
    · exact congrArg Prod.fst (e.trans f.symm)
    · have last : v=p.2 := congrArg Prod.snd e
      exact (out (List.mem_map.mpr ⟨(b,v),w,last⟩)).elim
    · have last : v=p.2 := congrArg Prod.snd f
      exact (out (List.mem_map.mpr ⟨(a,v),u,last⟩)).elim
    · exact ih tail u w

theorem tight_grants_geometry (ts : List Token) (cov : covers ts)
    (small : ts.length=16) (card : (ts.map Prod.snd).toFinset.card=16) :
    (∃ d : Fin 4 → Fin 5,∀ H,∀ v∈grants ts H,v.1≠d v.2) ∧
      ∀ A B,A≠B → Disjoint (grants ts A) (grants ts B) := by
  classical
  obtain ⟨d,spec⟩ := exact_cover_omission ts cov card
  have nd : (ts.map Prod.snd).Nodup := by
    by_contra dup
    have fewer := receipt_dup_short _ dup
    simp only [List.length_map,small,card] at fewer
    omega
  constructor
  · refine ⟨d,?_⟩
    intro H v mem
    apply (spec v).mp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(some H,v),(Finset.mem_filter.mp mem).2,rfl⟩)
  · intro A B diff
    apply Finset.disjoint_left.mpr
    intro v a b
    exact diff (Option.some.inj (receipt_names_unique ts nd (Finset.mem_filter.mp a).2
      (Finset.mem_filter.mp b).2))

#print axioms tight_grants_geometry
end PEqualNP.Outside.Astra178.MultiCutTree.PinLedger
