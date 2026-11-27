import TenAndSmall
-- 4cc8e9b42f05a8dc179f98ac10db03278411c9bc80fdd9b68e6b70cd3f96db68
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import PEqualNP.Defs.ProofComplexityLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexityLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.RectRigid

abbrev Bird := Fin 5
abbrev Hole := Fin 4
abbrev Point := Hole → Bird
abbrev Cell := Bird × Hole
abbrev Guard := Point → Prop

def group (o : Hole → Bird) (v : Cell) (b : Bird) : Prop := b=v.1 ∨ b=o v.2

def aligned (o : Hole → Bird) (v : Cell) (d : Point) : Prop :=
  ∀ j, j≠v.2 → ¬group o v (d j)

def mandatory (o : Hole → Bird) (v : Cell) (d : Point) : Prop :=
  group o v (d v.2) ∧ aligned o v d

def rectangle (G : Guard) : Prop :=
  ∀ a b, G a → G b → ∀ h, G (Function.update a h (b h))

def leaf (i : Bird) (d : Point) : Prop := ∀ h, d h ≠ i

private theorem outside : ∀ a b : Bird, ∃ c : Bird, c≠a ∧ c≠b := by decide
private theorem spare : ∀ a b : Hole, ∃ c : Hole, c≠a ∧ c≠b := by decide

private theorem split_pair : ∀ a b c d : Bird, a≠b → c≠d →
    (∃ z, (z=c ∨ z=d) ∧ z≠a ∧ z≠b) ∨
      ((c=a ∨ c=b) ∧ (d=a ∨ d=b) ∧ (a=c ∨ a=d) ∧ (b=c ∨ b=d)) := by decide

private def samplePoint (h : Hole) (b z : Bird) : Point := Function.update (fun _ => z) h b

private theorem samplePoint_mandatory (o : Hole → Bird) (v : Cell) {b z : Bird}
    (hb : group o v b) (hz : ¬group o v z) :
    mandatory o v (samplePoint v.2 b z) := by
  constructor
  · simpa [samplePoint] using hb
  · intro j hj
    simpa [samplePoint,Function.update_of_ne hj] using hz

theorem other_gate_excluded (o : Hole → Bird) (v w : Cell) (b : Bird)
    (hv : v.1≠o v.2) (hw : w.1≠o w.2) (ne : w≠v) (hb : group o v b) :
    ∃ d, mandatory o v d ∧ d v.2=b ∧ ¬aligned o w d := by
  rcases split_pair v.1 (o v.2) w.1 (o w.2) hv hw with ⟨z,hz,zv,zo⟩| ⟨c1,_,a1,b1⟩
  · obtain ⟨j,jv,jw⟩ := spare v.2 w.2
    have h : ¬group o v z := fun eq => eq.elim zv zo
    refine ⟨samplePoint v.2 b z,samplePoint_mandatory o v hb h,by simp [samplePoint],?_⟩
    intro allowed
    apply allowed j jw
    simpa [group,samplePoint,Function.update_of_ne jv] using hz
  · obtain ⟨z,zv,zo⟩ := outside v.1 (o v.2)
    have h : ¬group o v z := fun eq => eq.elim zv zo
    have diff : v.2≠w.2 := by
      intro eq
      apply ne
      apply Prod.ext _ eq.symm
      exact c1.resolve_right (by simpa [eq] using hw)
    refine ⟨samplePoint v.2 b z,samplePoint_mandatory o v hb h,by simp [samplePoint],?_⟩
    intro allowed
    apply allowed v.2 diff
    have hit : b=w.1 ∨ b=o w.2 := hb.elim (fun e => e ▸ a1) (fun e => e ▸ b1)
    simpa [group,samplePoint] using hit

theorem only_other_leaf (o : Hole → Bird) (v : Cell) (b i : Bird)
    (hb : group o v b)
    (admits : ∀ d, mandatory o v d → d v.2=b → leaf i d) :
    group o v i ∧ i≠b := by
  obtain ⟨z,zv,zo⟩ := outside v.1 (o v.2)
  have hz : ¬group o v z := fun e => e.elim zv zo
  constructor
  · by_contra no
    obtain ⟨j,jv,_⟩ := spare v.2 v.2
    have contra := admits (samplePoint v.2 b i) (samplePoint_mandatory o v hb no) (by simp [samplePoint]) j
    simpa [samplePoint,Function.update_of_ne jv] using contra
  · intro eq
    have contra := admits (samplePoint v.2 b z) (samplePoint_mandatory o v hb hz) (by simp [samplePoint]) v.2
    simpa [samplePoint,eq] using contra

def targets (o : Hole → Bird) (v : Cell) (A : Guard) : Prop :=
  (∃ i, ∀ d, A d → leaf i d) ∨
    ∃ w : Cell, w≠v ∧ w.1≠o w.2 ∧ ∀ d, A d → aligned o w d

private theorem forced_side (o : Hole → Bird) (v : Cell) (b : Bird) (A : Guard)
    (hv : v.1≠o v.2) (hb : group o v b)
    (must : ∀ d, mandatory o v d → d v.2=b → A d) (target : targets o v A) :
    ∃ i, group o v i ∧ i≠b ∧ ∀ d, A d → leaf i d := by
  rcases target with ⟨i,hi⟩|⟨w,ne,hw,hwg⟩
  · obtain ⟨one,two⟩ := only_other_leaf o v b i hb (fun d hd eq => hi d (must d hd eq))
    exact ⟨i,one,two,hi⟩
  · obtain ⟨d,md,eq,no⟩ := other_gate_excluded o v w b hv hw ne hb
    exact (no (hwg d (must d md eq))).elim

theorem rigid_gate (o : Hole → Bird) (v : Cell) (G A B : Guard)
    (hv : v.1≠o v.2) (rect : rectangle G) (must : ∀ d, mandatory o v d → G d)
    (yes : ∀ d, G d → d v.2=v.1 → A d) (no : ∀ d, G d → d v.2≠v.1 → B d)
    (ta : targets o v A) (tb : targets o v B) :
    ∀ d, G d → aligned o v d := by
  have leftBit : group o v v.1 := Or.inl rfl
  have rightBit : group o v (o v.2) := Or.inr rfl
  obtain ⟨i,hi,ic,left⟩ := forced_side o v v.1 A hv leftBit
    (fun d hd eq => yes d (must d hd) eq) ta
  obtain ⟨j,hj,jo,right⟩ := forced_side o v (o v.2) B hv rightBit
    (fun d hd eq => no d (must d hd) (eq ▸ Ne.symm hv)) tb
  have io : i=o v.2 := hi.resolve_left ic
  have jc : j=v.1 := hj.resolve_right jo
  obtain ⟨z,zv,zo⟩ := outside v.1 (o v.2)
  have hz : ¬group o v z := fun e => e.elim zv zo
  have g0 := must _ (samplePoint_mandatory o v leftBit hz)
  have g1 := must _ (samplePoint_mandatory o v rightBit hz)
  intro d hd k kv
  have u := rect d _ hd g0 v.2
  have w := rect d _ hd g1 v.2
  have n0 := left _ (yes _ u (by simp [samplePoint])) k
  have n1 := right _ (no _ w (by simpa [samplePoint] using Ne.symm hv)) k
  simp only [Function.update_of_ne kv] at n0 n1
  exact fun l => l.elim (fun eq => n1 (eq.trans jc.symm)) (fun eq => n0 (eq.trans io.symm))

#print axioms rigid_gate
end PEqualNP.Outside.RectRigid

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

abbrev Var := Fin 5 × Fin 4

def pigeon (i : Fin 5) : Clause Var := Finset.univ.image fun j : Fin 4 => ((i,j),true)

def collision (i k : Fin 5) (j : Fin 4) : Clause Var := {((i,j),false),((k,j),false)}

def pairSet : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1.val < p.2.val

def raw : Finset (LinClause Var) :=
  (Finset.univ.image fun i : Fin 5 => linOfClause (pigeon i)) ∪
    ((pairSet.product (Finset.univ : Finset (Fin 4))).image fun p =>
      linOfClause (collision p.1.1 p.1.2 p.2))

theorem raw_card : raw.card = 45 := by
  decide

def positiveUnits (C : LinClause Var) : Finset Var :=
  Finset.univ.filter fun v => (({v} : Finset Var), true) ∈ C

theorem raw_positive_sum : ∑ C ∈ raw, (positiveUnits C).card = 20 := by
  decide

theorem raw_no_nonsingleton : ∀ C ∈ raw, ∀ q ∈ C, q.1.card = 1 := by
  intro C hc q hq
  rcases Finset.mem_union.mp hc with row | edge
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
    simp
  · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp edge
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
    simp

private theorem literalMap_injective : Function.Injective
    (fun l : Literal Var => (({l.1} : Finset Var), l.2)) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  simp only [Prod.mk.injEq, Finset.singleton_inj] at h
  exact Prod.ext h.1 h.2

private theorem linOfClause_injective : Function.Injective (linOfClause : Clause Var → LinClause Var) := by
  intro C D h
  change C.image (fun l : Literal Var => (({l.1} : Finset Var), l.2)) =
    D.image (fun l : Literal Var => (({l.1} : Finset Var), l.2)) at h
  apply Finset.ext
  intro l
  constructor
  · intro hl
    have hm : (({l.1} : Finset Var), l.2) ∈ C.image (fun l : Literal Var => (({l.1} : Finset Var), l.2)) := Finset.mem_image.mpr ⟨l,hl,rfl⟩
    rw [h] at hm
    rcases Finset.mem_image.mp hm with ⟨l',hl',eq⟩
    have : l' = l := literalMap_injective eq
    simpa [this] using hl'
  · intro hl
    have hm : (({l.1} : Finset Var), l.2) ∈ D.image (fun l : Literal Var => (({l.1} : Finset Var), l.2)) := Finset.mem_image.mpr ⟨l,hl,rfl⟩
    rw [← h] at hm
    rcases Finset.mem_image.mp hm with ⟨l',hl',eq⟩
    have : l' = l := literalMap_injective eq
    simpa [this] using hl'

theorem raw_eq : (↑raw : Set (LinClause Var)) = linOfClause '' PHP 5 4 := by
  classical
  ext C
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hrow | hcol
    · rcases Finset.mem_image.mp hrow with ⟨i,_,rfl⟩
      change ∃ D, D ∈ PHP 5 4 ∧ linOfClause D = linOfClause (pigeon i)
      refine ⟨pigeon i, ?_, rfl⟩
      exact Or.inl ⟨i,rfl⟩
    · rcases Finset.mem_image.mp hcol with ⟨p, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp, hj⟩
      have hp' : p.1.1.val < p.1.2.val := (Finset.mem_filter.mp hp).2
      change ∃ D, D ∈ PHP 5 4 ∧ linOfClause D = linOfClause (collision p.1.1 p.1.2 p.2)
      refine ⟨collision p.1.1 p.1.2 p.2, ?_, rfl⟩
      exact Or.inr ⟨p.1.1,p.1.2,p.2,by omega,rfl⟩
  · intro h
    change ∃ D, D ∈ PHP 5 4 ∧ linOfClause D = C at h
    rcases h with ⟨D,hD,rfl⟩
    change D ∈ PHP 5 4 at hD
    change (∃ i : Fin 5, D = pigeon i) ∨
      (∃ i k : Fin 5, ∃ j : Fin 4, i ≠ k ∧ D = collision i k j) at hD
    rcases hD with ⟨i,eq⟩ | ⟨i,k,j,neq,eq⟩
    · subst D
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · subst D
      by_cases less : i.val < k.val
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((i,k),j),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,less⟩,Finset.mem_univ _⟩,rfl⟩)
      · have greater : k.val < i.val := by omega
        have swap : collision i k j = collision k i j := by
          ext q
          simp [collision, or_comm]
        rw [swap]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((k,i),j),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,greater⟩,Finset.mem_univ _⟩,rfl⟩)

theorem lin_clause_sat' (a : Var → Bool) (C : Clause Var) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  have singleton (v : Var) (s : Bool) : LinEqSat a (({v} : Finset Var),s) ↔ a v = s := by
    unfold LinEqSat
    rw [Finset.filter_singleton]
    cases h : a v <;> cases s <;> simp
  constructor
  · rintro ⟨q,hq,sat⟩
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨l,hl,(singleton _ _).mp sat⟩
  · rintro ⟨l,hl,sat⟩
    exact ⟨_,Finset.mem_image.mpr ⟨l,hl,rfl⟩,(singleton _ _).mpr sat⟩


private instance decidableClause (a : Var → Bool) (C : Clause Var) : Decidable (ClauseSat a C) := by
  unfold ClauseSat
  infer_instance

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

abbrev Crit := Fin 4 × Fin 10

def pairList : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pairAt (q : Fin 10) : Fin 5 × Fin 5 := pairList.getD q.val (0,1)

def edgeOf (e : Fin 4 × Fin 10) : Finset Var := {((pairAt e.2).1,e.1),((pairAt e.2).2,e.1)}

def critEdge (w : Crit) : Finset Var := edgeOf w

def edges : Finset (Finset Var) := Finset.univ.image edgeOf

def edgeRaw (E : Finset Var) : LinClause Var :=
  E.image fun x => (({x} : Finset Var), false)

private def critAssignments : Array ℕ := #[541201,532801,268321,99361,270616,136216,98836,135556,82306,71746,295202,266882,533522,149522,528932,75812,147752,74312,164417,140417,137284,164884,82564,270724,99394,540994,272449,541729,267304,279064,74888,84008,164168,528968,149633,295553,529538,296978,534548,557348]

def critIndex (w : Crit) : Nat := 10*w.1.val + w.2.val

def critPoint (w : Crit) (x : Var) : Bool :=
  (critAssignments.getD (critIndex w) 0).testBit (4*x.1.val+x.2.val)

private instance linEqSatDec (a : Var → Bool) (q : LinEq Var) : Decidable (LinEqSat a q) := by
  unfold LinEqSat
  infer_instance

private instance linClauseSatDec (a : Var → Bool) (C : LinClause Var) : Decidable (LinClauseSat a C) := by
  unfold LinClauseSat
  infer_instance

set_option maxRecDepth 10000 in
theorem edges_card : edges.card = 40 := by decide

theorem crit_edge_mem_edges (w : Crit) : critEdge w ∈ edges := by
  apply Finset.mem_image.mpr
  exact ⟨w,Finset.mem_univ _,rfl⟩

set_option maxRecDepth 10000 in
theorem crit_edge_card : ∀ w : Crit, (critEdge w).card = 2 := by decide

set_option maxRecDepth 10000 in
theorem crit_point_on_edge : ∀ (w : Crit) (x : Var), x ∈ critEdge w → critPoint w x = true := by decide

set_option maxRecDepth 10000 in
theorem crit_edge_raw_mem : ∀ w : Crit, edgeRaw (critEdge w) ∈ raw := by decide

set_option maxRecDepth 10000 in
private theorem crit_point_pigeon_clause : ∀ (w : Crit) (i : Fin 5),
    ClauseSat (critPoint w) (pigeon i) := by decide

private theorem crit_point_satisfies_pigeons (w : Crit) (i : Fin 5) :
    LinClauseSat (critPoint w) (linOfClause (pigeon i)) :=
  (lin_clause_sat' _ _).mpr (crit_point_pigeon_clause w i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem crit_point_collision_exact :
    ∀ (w : Crit) (i k : Fin 5) (j : Fin 4), i.val < k.val →
      ¬ ClauseSat (critPoint w) (collision i k j) →
      linOfClause (collision i k j) = edgeRaw (critEdge w) := by decide

theorem crit_point_only_raw_collision : ∀ (w : Crit) (C : LinClause Var), C ∈ raw →
    ¬ LinClauseSat (critPoint w) C → C = edgeRaw (critEdge w) := by
  intro w C hC hbad
  rcases Finset.mem_union.mp hC with hrow | hcol
  · rcases Finset.mem_image.mp hrow with ⟨i,_,rfl⟩
    exact False.elim (hbad (crit_point_satisfies_pigeons w i))
  · rcases Finset.mem_image.mp hcol with ⟨p,hp,rfl⟩
    have hpPair := (Finset.mem_product.mp hp).1
    have hlt := (Finset.mem_filter.mp hpPair).2
    have hbad' : ¬ ClauseSat (critPoint w) (collision p.1.1 p.1.2 p.2) := by
      intro hs
      exact hbad ((lin_clause_sat' _ _).mpr hs)
    exact crit_point_collision_exact w p.1.1 p.1.2 p.2 hlt hbad'

private theorem edgeOf_injective : Function.Injective edgeOf := by decide

set_option maxRecDepth 10000 in
theorem crit_fiber_cap (E : Finset Var) :
    (Finset.univ.filter fun w : Crit => critEdge w = E).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact edgeOf_injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem crit_pair_cap : ∀ x y : Var, x ≠ y →
    (Finset.univ.filter fun w : Crit => critPoint w x = true ∧ critPoint w y = true).card ≤ 3 := by decide

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

private def rowPoint (i : Fin 5) (x : Var) : Bool :=
  (#[541200,541185,540705,525345,33825].getD i.val 0).testBit (4*x.1.val+x.2.val)

set_option maxRecDepth 10000 in
private theorem row_cases : ∀ (i : Fin 5), ¬ ClauseSat (rowPoint i) (pigeon i) ∧
    (∀ j : Fin 5, j ≠ i → ClauseSat (rowPoint i) (pigeon j)) ∧
    (∀ j k : Fin 5, ∀ h : Fin 4, j.val < k.val → ClauseSat (rowPoint i) (collision j k h)) := by decide

set_option maxRecDepth 10000 in
private theorem pairAt_surj : ∀ i k : Fin 5, i.val < k.val → ∃ q : Fin 10, pairAt q = (i,k) := by decide

set_option maxRecDepth 10000 in
private theorem edge_fails : ∀ w : Crit, ¬ LinClauseSat (critPoint w) (edgeRaw (critEdge w)) := by decide

theorem essential (C : LinClause Var) (hc : C ∈ raw) :
    ∃ a : Var → Bool, ¬ LinClauseSat a C ∧ ∀ D ∈ raw, D ≠ C → LinClauseSat a D := by
  rcases Finset.mem_union.mp hc with row | pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
    obtain ⟨bad,rows,others⟩ := row_cases i
    refine ⟨rowPoint i, fun s => bad ((lin_clause_sat' _ _).mp s), ?_⟩
    intro D hD ne
    rcases Finset.mem_union.mp hD with r | e
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp r
      exact (lin_clause_sat' _ _).mpr (rows j (by rintro rfl; exact ne rfl))
    · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp e
      exact (lin_clause_sat' _ _).mpr (others j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))
  · obtain ⟨⟨⟨i,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp pair
    obtain ⟨q,hq⟩ := pairAt_surj i k ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2)
    have eq : linOfClause (collision i k h) = edgeRaw (critEdge (h,q)) := by
      simp [linOfClause,collision,edgeRaw,critEdge,edgeOf,hq]
    rw [eq]
    refine ⟨critPoint (h,q),edge_fails (h,q),?_⟩
    intro D hD ne
    by_contra bad
    exact ne (crit_point_only_raw_collision (h,q) D hD bad)

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178
def bitIndex (x : Var) := 4*x.1.val+x.2.val
def occMask (x : Var) : Nat := #[51741720591,206208777984,824649498816,16911630384,412855840881,552306066444,13003784706,121345935744,554092791186,43491149889,70215274536,431712412164,77578914468,276027838482,20036264193,725868610632,3242361672,21478842528,172679498772,902110924803].getD (bitIndex x) 0
def edgeMask (x : Var) : Nat := #[15,15360,15728640,16106127360,113,115712,118489088,121332826112,402,411648,421527552,431644213248,676,692224,708837376,725849473024,840,860160,880803840,901943132160].getD (bitIndex x) 0

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem occMask_ok : ∀ (w : Crit) (x : Var), (occMask x).testBit (critIndex w) = critPoint w x := by decide
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem edgeMask_ok : ∀ (w : Crit) (x : Var), (edgeMask x).testBit (critIndex w) = true ↔ x ∈ critEdge w := by decide
end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => countBits n z + (z.testBit n).toNat

theorem countBits_correct (n z : Nat) :
    ((Finset.range n).filter fun i => z.testBit i = true).card = countBits n z := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases top : z.testBit n = true
    · simp [top,countBits,ih]
    · simp [top,countBits,ih, Bool.eq_false_iff.mpr top]

theorem critIndex_injective : Function.Injective critIndex := by
  rintro ⟨h,i⟩ ⟨g,j⟩ e
  simp only [critIndex] at e
  have hh : h.val=g.val := by omega
  have ii : i.val=j.val := by omega
  exact Prod.ext (Fin.ext hh) (Fin.ext ii)

theorem encoded_cap (S : Finset Crit) (z : Nat) (incl : ∀ w ∈ S, z.testBit (critIndex w) = true) :
    S.card ≤ countBits 40 z := by
  have sub : S.image critIndex ⊆ (Finset.range 40).filter fun i => z.testBit i = true := by
    rintro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,incl w hw⟩
    rcases w with ⟨h,i⟩
    simp only [critIndex]
    omega
  simpa only [Finset.card_image_of_injective _ critIndex_injective,countBits_correct] using Finset.card_le_card sub

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_00 : ∀ y z : Var, (0,0) ≠ y → (0,0) ≠ z → y ≠ z →
    countBits 40 ((occMask (0,0) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_01 : ∀ y z : Var, (0,1) ≠ y → (0,1) ≠ z → y ≠ z →
    countBits 40 ((occMask (0,1) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_02 : ∀ y z : Var, (0,2) ≠ y → (0,2) ≠ z → y ≠ z →
    countBits 40 ((occMask (0,2) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_03 : ∀ y z : Var, (0,3) ≠ y → (0,3) ≠ z → y ≠ z →
    countBits 40 ((occMask (0,3) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_10 : ∀ y z : Var, (1,0) ≠ y → (1,0) ≠ z → y ≠ z →
    countBits 40 ((occMask (1,0) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_11 : ∀ y z : Var, (1,1) ≠ y → (1,1) ≠ z → y ≠ z →
    countBits 40 ((occMask (1,1) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_12 : ∀ y z : Var, (1,2) ≠ y → (1,2) ≠ z → y ≠ z →
    countBits 40 ((occMask (1,2) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_13 : ∀ y z : Var, (1,3) ≠ y → (1,3) ≠ z → y ≠ z →
    countBits 40 ((occMask (1,3) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_20 : ∀ y z : Var, (2,0) ≠ y → (2,0) ≠ z → y ≠ z →
    countBits 40 ((occMask (2,0) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_21 : ∀ y z : Var, (2,1) ≠ y → (2,1) ≠ z → y ≠ z →
    countBits 40 ((occMask (2,1) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_22 : ∀ y z : Var, (2,2) ≠ y → (2,2) ≠ z → y ≠ z →
    countBits 40 ((occMask (2,2) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_23 : ∀ y z : Var, (2,3) ≠ y → (2,3) ≠ z → y ≠ z →
    countBits 40 ((occMask (2,3) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_30 : ∀ y z : Var, (3,0) ≠ y → (3,0) ≠ z → y ≠ z →
    countBits 40 ((occMask (3,0) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_31 : ∀ y z : Var, (3,1) ≠ y → (3,1) ≠ z → y ≠ z →
    countBits 40 ((occMask (3,1) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_32 : ∀ y z : Var, (3,2) ≠ y → (3,2) ≠ z → y ≠ z →
    countBits 40 ((occMask (3,2) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_33 : ∀ y z : Var, (3,3) ≠ y → (3,3) ≠ z → y ≠ z →
    countBits 40 ((occMask (3,3) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_40 : ∀ y z : Var, (4,0) ≠ y → (4,0) ≠ z → y ≠ z →
    countBits 40 ((occMask (4,0) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_41 : ∀ y z : Var, (4,1) ≠ y → (4,1) ≠ z → y ≠ z →
    countBits 40 ((occMask (4,1) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_42 : ∀ y z : Var, (4,2) ≠ y → (4,2) ≠ z → y ≠ z →
    countBits 40 ((occMask (4,2) &&& occMask y) &&& occMask z) ≤ 2 := by decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem tri_table_43 : ∀ y z : Var, (4,3) ≠ y → (4,3) ≠ z → y ≠ z →
    countBits 40 ((occMask (4,3) &&& occMask y) &&& occMask z) ≤ 2 := by decide

private theorem tri_table : ∀ x y z : Var, x ≠ y → x ≠ z → y ≠ z →
    countBits 40 ((occMask x &&& occMask y) &&& occMask z) ≤ 2 := by
  rintro ⟨i,h⟩
  fin_cases i <;> fin_cases h <;> first
    | exact tri_table_00
    | exact tri_table_01
    | exact tri_table_02
    | exact tri_table_03
    | exact tri_table_10
    | exact tri_table_11
    | exact tri_table_12
    | exact tri_table_13
    | exact tri_table_20
    | exact tri_table_21
    | exact tri_table_22
    | exact tri_table_23
    | exact tri_table_30
    | exact tri_table_31
    | exact tri_table_32
    | exact tri_table_33
    | exact tri_table_40
    | exact tri_table_41
    | exact tri_table_42
    | exact tri_table_43

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem double_table : ∀ x y : Var, x ≠ y →
    countBits 40 ((occMask x &&& occMask y) &&& (edgeMask x ||| edgeMask y)) ≤ 2 := by decide

theorem crit_cap12 (M : Finset Var) (hm : 2 ≤ M.card) :
    (Finset.univ.filter fun w : Crit => (∀ z ∈ M, critPoint w z = true) ∧ (∃ z ∈ critEdge w, z ∈ M)).card ≤ 2 := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hm
  by_cases small : M ⊆ {x,y}
  · apply le_trans (encoded_cap _ ((occMask x &&& occMask y) &&& (edgeMask x ||| edgeMask y)) ?_) (double_table x y ne)
    intro w hw
    obtain ⟨h, z, hz, zm⟩ := (Finset.mem_filter.mp hw).2
    have bm : (edgeMask x).testBit (critIndex w) = true ∨ (edgeMask y).testBit (critIndex w) = true := by
      rcases (show z = x ∨ z = y by simpa using small zm) with rfl | rfl
      · exact Or.inl ((edgeMask_ok _ _).mpr hz)
      · exact Or.inr ((edgeMask_ok _ _).mpr hz)
    simp only [Nat.testBit_and,Nat.testBit_or,occMask_ok,h _ hx,h _ hy,Bool.true_and,Bool.or_eq_true]
    exact bm
  · obtain ⟨z,hz,zout⟩ := Finset.not_subset.mp small
    have zx : x ≠ z := fun eq => zout (eq ▸ Finset.mem_insert_self _ _)
    have zy : y ≠ z := fun eq => zout (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    apply le_trans (encoded_cap _ ((occMask x &&& occMask y) &&& occMask z) ?_) (tri_table x y z ne zx zy)
    intro w hw
    have h := (Finset.mem_filter.mp hw).2.1
    simp [Nat.testBit_and,occMask_ok,h _ hx,h _ hy,h _ hz]

end PEqualNP.Outside.Astra178


namespace PEqualNP.Outside.Astra178

set_option maxHeartbeats 2500000 in
theorem sum_inventory (pair : Fin 10 → Fin 5 × Fin 5)
    (localBound : ∀ S : Finset (Fin 5), 7 ≤ 2*S.card +
      (Finset.univ.filter fun i : Fin 10 => (pair i).1 ∉ S ∧ (pair i).2 ∉ S).card)
    (edge : (Fin 4 × Fin 10) → Finset (Fin 5 × Fin 4))
    (edgeForm : ∀ h i, edge (h,i) = {((pair i).1,h), ((pair i).2,h)})
    (T : Finset (Fin 5 × Fin 4)) : 28 ≤ 2*T.card +
      (Finset.univ.filter fun w => Disjoint (edge w) T).card := by
  let S (h : Fin 4) := Finset.univ.filter fun i : Fin 5 => (i,h) ∈ T
  let u (h : Fin 4) := (Finset.univ.filter fun i : Fin 10 => (pair i).1 ∉ S h ∧ (pair i).2 ∉ S h).card
  have tcount : ∑ h, (S h).card = T.card := by
    calc
      _ = ∑ h : Fin 4, ∑ i : Fin 5, (if (i,h) ∈ T then 1 else 0) := by simp only [S,Finset.card_filter]
      _ = ∑ i : Fin 5, ∑ h : Fin 4, (if (i,h) ∈ T then 1 else 0) := Finset.sum_comm
      _ = ∑ v : Fin 5 × Fin 4, (if v ∈ T then 1 else 0) :=
        (Fintype.sum_prod_type (fun v : Fin 5 × Fin 4 => if v ∈ T then (1:Nat) else 0)).symm
      _ = _ := by rw [← Finset.card_filter]; simp
  have ecount : (Finset.univ.filter fun w => Disjoint (edge w) T).card = ∑ h, u h := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [show u h = ∑ i : Fin 10, (if (pair i).1 ∉ S h ∧ (pair i).2 ∉ S h then 1 else 0) from Finset.card_filter _ _]
    apply Finset.sum_congr rfl
    intro i _
    simp [edgeForm,S,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => localBound (S i))
  change (∑ _i : Fin 4, (7:Nat)) ≤ ∑ i : Fin 4, (2*(S i).card + u i) at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,tcount] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  change 28 ≤ 2*T.card + ∑ i, u i at h
  rw [ecount]
  omega

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

set_option maxHeartbeats 1000000 in
theorem crit_inventory (T : Finset Var) : 28 ≤ 2*T.card +
    (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T).card := by
  apply sum_inventory pairAt _ critEdge (fun _ _ => rfl) T
  decide

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

private theorem resolution_sound {V : Type} [DecidableEq V] {a : V → Bool}
    {C D R : LinClause V} (step : IsLinResolvent C D R)
    (hc : LinClauseSat a C) (hd : LinClauseSat a D) : LinClauseSat a R := by
  obtain ⟨f, _, _, rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨p,hp,sp⟩ := hd
  by_cases eq : q = (f,false)
  · have ne : p ≠ (f,true) := by
      rintro rfl
      subst q
      exact Bool.false_ne_true (sq.mp (sp.mpr rfl))
    exact ⟨p,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hp⟩),sp⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩),sq⟩

private theorem sum_insert_at_most {X : Type} [DecidableEq X]
    (v : X → Nat) (T : Finset X) (x : X) :
    (insert x T).sum v ≤ T.sum v + v x := by
  by_cases h : x ∈ T
  · simp [Finset.insert_eq_of_mem h]
  · simp [Finset.sum_insert h, Nat.add_comm]

theorem extract_budget {V : Type} [DecidableEq V] (F : Finset (LinClause V))
    (v : LinClause V → Nat) (k : Nat)
    (binary : ∀ {C D R}, IsLinResolvent C D R → v C + v D ≤ v R + k)
    (unary : ∀ C D, v C ≤ v D + k)
    {π : List (LinClause V)} (proof : IsLinDerivation (↑F) π) :
    ∀ T : Finset (LinClause V), (∀ x ∈ T, x ∈ π) →
      ∃ S : Finset (LinClause V), S ⊆ F ∧
        (∀ a : V → Bool, (∀ x ∈ S, LinClauseSat a x) → ∀ x ∈ T, LinClauseSat a x) ∧
        S.sum (fun x => k + v x) ≤ k * π.length + T.sum v := by
  classical
  induction proof with
  | nil =>
    intro T hT
    have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro x hx; simpa using hT x hx)
    subst T
    exact ⟨∅,by simp,by simp,by simp⟩
  | @ax π C _ ax ih =>
    intro T hT
    by_cases hit : C ∈ T
    · let U := T.erase C
      have hu : ∀ x ∈ U, x ∈ π := by
        intro x hx
        exact (List.mem_cons.mp (hT x (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
      obtain ⟨S,hF,hs,hb⟩ := ih U hu
      refine ⟨insert C S,Finset.insert_subset ax hF,?_,?_⟩
      · intro a good x hx
        by_cases e : x = C
        · simpa [e] using good C (Finset.mem_insert_self _ _)
        · exact hs a (fun y hy => good y (Finset.mem_insert_of_mem hy)) x (Finset.mem_erase.mpr ⟨e,hx⟩)
      · have hi := sum_insert_at_most (fun x => k + v x) S C
        have he : U.sum v + v C = T.sum v := Finset.sum_erase_add _ _ hit
        simp only [List.length_cons,Nat.mul_succ]
        omega
    · obtain ⟨S,hF,hs,hb⟩ := ih T (fun x hx => (List.mem_cons.mp (hT x hx)).resolve_left (fun e => hit (e ▸ hx)))
      refine ⟨S,hF,hs,?_⟩
      simp only [List.length_cons,Nat.mul_succ]
      omega
  | @res π C D R _ hc hd step ih =>
    intro T hT
    by_cases hit : R ∈ T
    · let U := T.erase R
      let P := insert C (insert D U)
      have hp : ∀ x ∈ P, x ∈ π := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hc
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hd
        exact (List.mem_cons.mp (hT x (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
      obtain ⟨S,hF,hs,hb⟩ := ih P hp
      refine ⟨S,hF,?_,?_⟩
      · intro a good x hx
        by_cases e : x = R
        · subst x
          exact resolution_sound step (hs a good C (Finset.mem_insert_self _ _))
            (hs a good D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · exact hs a good x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx⟩)))
      · have hC : P.sum v ≤ (insert D U).sum v + v C := sum_insert_at_most v _ _
        have hD := sum_insert_at_most v U D
        have he : U.sum v + v R = T.sum v := Finset.sum_erase_add _ _ hit
        have rule := binary step
        simp only [List.length_cons,Nat.mul_succ]
        omega
    · obtain ⟨S,hF,hs,hb⟩ := ih T (fun x hx => (List.mem_cons.mp (hT x hx)).resolve_left (fun e => hit (e ▸ hx)))
      refine ⟨S,hF,hs,?_⟩
      simp only [List.length_cons,Nat.mul_succ]
      omega
  | @weak π C D _ hc step ih =>
    intro T hT
    by_cases hit : D ∈ T
    · let U := T.erase D
      let P := insert C U
      have hp : ∀ x ∈ P, x ∈ π := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hc
        exact (List.mem_cons.mp (hT x (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
      obtain ⟨S,hF,hs,hb⟩ := ih P hp
      refine ⟨S,hF,?_,?_⟩
      · intro a good x hx
        by_cases e : x = D
        · subst x
          exact step a (hs a good C (Finset.mem_insert_self _ _))
        · exact hs a good x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx⟩))
      · have hC : P.sum v ≤ U.sum v + v C := sum_insert_at_most v _ _
        have he : U.sum v + v D = T.sum v := Finset.sum_erase_add _ _ hit
        have rule := unary C D
        simp only [List.length_cons,Nat.mul_succ]
        omega
    · obtain ⟨S,hF,hs,hb⟩ := ih T (fun x hx => (List.mem_cons.mp (hT x hx)).resolve_left (fun e => hit (e ▸ hx)))
      refine ⟨S,hF,hs,?_⟩
      simp only [List.length_cons,Nat.mul_succ]
      omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

inductive Action (V : Type) where
  | ax (C : LinClause V)
  | res (C D : LinClause V) (f : Finset V)
  | weak (C D : LinClause V)

namespace Action

variable {V : Type} [DecidableEq V]

def output : Action V → LinClause V
  | .ax C => C
  | .res C D f => C.erase (f,false) ∪ D.erase (f,true)
  | .weak _ D => D

def inputs : Action V → List (LinClause V)
  | .ax _ => []
  | .res C D _ => [C,D]
  | .weak C _ => [C]

def sound (F : Finset (LinClause V)) : Action V → Prop
  | .ax C => C ∈ F
  | .res C D f => (f,false) ∈ C ∧ (f,true) ∈ D
  | .weak C D => ∀ a, LinClauseSat a C → LinClauseSat a D

def axCost : Action V → Nat
  | .ax _ => 1
  | _ => 0

def weakCost : Action V → Nat
  | .weak _ _ => 1
  | _ => 0

end Action

inductive Traced {V : Type} [DecidableEq V] (F : Finset (LinClause V)) : List (Action V) → Prop
  | nil : Traced F []
  | cons {e t} : Traced F t → e.sound F → (∀ C ∈ e.inputs, C ∈ t.map Action.output) → Traced F (e::t)

theorem trace_exists {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {π : List (LinClause V)} (h : IsLinDerivation (↑F) π) :
    ∃ t : List (Action V), Traced F t ∧ t.map Action.output = π := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @ax π C _ h ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨.ax C :: t,.cons ht h (by simp [Action.inputs]),rfl⟩
  | @res π C D R _ hc hd rule ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨f,l,r,rfl⟩ := rule
    refine ⟨.res C D f :: t,.cons ht ⟨l,r⟩ ?_,rfl⟩
    intro x hx
    rcases (show x = C ∨ x = D by simpa [Action.inputs] using hx) with rfl | rfl
    · exact hc
    · exact hd
  | @weak π C D _ hc step ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨.weak C D :: t,.cons ht step (by simpa [Action.inputs] using hc),rfl⟩

theorem trace_invariant {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) (P : LinClause V → Prop)
    (preserve : ∀ e ∈ t, e.sound F → (∀ C ∈ e.inputs, P C) → P e.output) :
    ∀ x ∈ t.map Action.output, P x := by
  induction ht with
  | nil => simp
  | @cons e t _ sound inputs ih =>
    have h := ih (fun act mem => preserve act (List.mem_cons_of_mem _ mem))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact preserve e List.mem_cons_self sound (fun C hc => h C (inputs C hc))
    · exact h x later

def total {E : Type} (t : List E) (cost : E → Nat) : Nat := (t.map cost).sum

def collect {E X : Type} [DecidableEq X] (sel : E → Finset X) : List E → Finset X
  | [] => ∅
  | e :: t => sel e ∪ collect sel t

theorem mem_collect {E X : Type} [DecidableEq X] {sel : E → Finset X} {t : List E} {x : X} :
    x ∈ collect sel t ↔ ∃ e ∈ t, x ∈ sel e := by
  induction t with
  | nil => simp [collect]
  | cons e t ih => simp [collect,ih]

theorem collect_card_le {E X : Type} [DecidableEq X] (sel : E → Finset X) (t : List E) :
    (collect sel t).card ≤ total t (fun e => (sel e).card) := by
  induction t with
  | nil => simp [collect,total]
  | cons e t ih =>
    have h := Finset.card_union_le (sel e) (collect sel t)
    simp only [collect,total,List.map_cons,List.sum_cons] at *
    omega

theorem baseline_trace {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
    (ht : Traced F t) (sep : ∀ C ∈ F, ∃ a, ¬ LinClauseSat a C ∧ ∀ D ∈ F, D ≠ C → LinClauseSat a D)
    (hempty : (∅ : LinClause V) ∈ t.map Action.output) :
    2*F.card + total t Action.weakCost ≤ t.length + 1 := by
  classical
  have bound : ∀ (T : Finset (LinClause V)), (∀ x ∈ T, x ∈ t.map Action.output) →
      ∃ S : Finset (LinClause V), S ⊆ F ∧
        (∀ a : V → Bool, (∀ x ∈ S, LinClauseSat a x) → ∀ x ∈ T, LinClauseSat a x) ∧
        2*S.card + total t Action.weakCost ≤ t.length + T.card := by
    clear hempty
    induction ht with
    | nil =>
      intro T h
      have e : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro x hx; simpa using h x hx)
      subst T
      exact ⟨∅,by simp,by simp,by simp [total]⟩
    | @cons e t _ hcorrect hinput ih =>
      intro T hT
      by_cases hit : e.output ∈ T
      · let U := T.erase e.output
        let P := e.inputs.toFinset ∪ U
        have hp : ∀ x ∈ P, x ∈ t.map Action.output := by
          intro x hx
          rcases Finset.mem_union.mp hx with a | b
          · exact hinput x (List.mem_toFinset.mp a)
          · exact (List.mem_cons.mp (hT x (Finset.mem_of_mem_erase b))).resolve_left (Finset.mem_erase.mp b).1
        obtain ⟨S,hF,hs,hb⟩ := ih P hp
        have onInputs (a) (good : ∀ x ∈ S, LinClauseSat a x) : ∀ x ∈ e.inputs, LinClauseSat a x := by
          intro x hx
          exact hs a good x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
        have keep (a) (good : ∀ x ∈ S, LinClauseSat a x) (x) (hx : x ∈ T) (ne : x ≠ e.output) : LinClauseSat a x :=
          hs a good x (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hx⟩))
        have cardP := Finset.card_union_le e.inputs.toFinset U
        have cardE : U.card + 1 = T.card := Finset.card_erase_add_one hit
        cases e with
        | ax C =>
          refine ⟨insert C S,Finset.insert_subset hcorrect hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = C
            · simpa [eq] using good C (Finset.mem_insert_self _ _)
            · exact keep a (fun y hy => good y (Finset.mem_insert_of_mem hy)) x hx eq
          · have z := Finset.card_insert_le C S
            change 2 * (insert C S).card + (0 + total t Action.weakCost) ≤ (t.length + 1) + T.card
            change 2 * S.card + total t Action.weakCost ≤ t.length + (List.toFinset ([] : List (LinClause V)) ∪ U).card at hb
            simp only [List.toFinset_nil,Finset.empty_union,Nat.zero_add] at *
            omega
        | res C D f =>
          refine ⟨S,hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = (Action.res C D f).output
            · subst x
              exact resolution_sound ⟨f,hcorrect.1,hcorrect.2,rfl⟩
                (onInputs a good C (by simp [Action.inputs])) (onInputs a good D (by simp [Action.inputs]))
            · exact keep a good x hx eq
          · have c : (Action.res C D f).inputs.toFinset.card ≤ 2 := List.toFinset_card_le _
            change 2*S.card + (0 + total t Action.weakCost) ≤ (t.length+1)+T.card
            change 2*S.card + total t Action.weakCost ≤ t.length + ((Action.res C D f).inputs.toFinset ∪ U).card at hb
            omega
        | weak C D =>
          refine ⟨S,hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = D
            · subst x
              exact hcorrect a (onInputs a good C (by simp [Action.inputs]))
            · exact keep a good x hx eq
          · have c : (Action.weak C D).inputs.toFinset.card ≤ 1 := List.toFinset_card_le _
            change 2*S.card + (1 + total t Action.weakCost) ≤ (t.length+1)+T.card
            change 2*S.card + total t Action.weakCost ≤ t.length + ((Action.weak C D).inputs.toFinset ∪ U).card at hb
            omega
      · obtain ⟨S,hF,hs,hb⟩ := ih T (by intro x hx; exact (List.mem_cons.mp (hT x hx)).resolve_left (fun e => hit (e ▸ hx)))
        refine ⟨S,hF,hs,?_⟩
        have h : e.weakCost ≤ 1 := by cases e <;> simp [Action.weakCost]
        change 2*S.card + (e.weakCost + total t Action.weakCost) ≤ (t.length+1)+T.card
        omega
  obtain ⟨S,hS,hs,b⟩ := bound {∅} (by simpa using hempty)
  have back : F ⊆ S := by
    intro C hc
    by_contra absent
    obtain ⟨a,_,good⟩ := sep C hc
    have f := hs a (fun D hd => good D (hS hd) (fun e => absent (e ▸ hd))) ∅ (by simp)
    simp [LinClauseSat] at f
  simpa [Finset.Subset.antisymm hS back] using b

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]
variable {W : Type} [DecidableEq W] [Fintype W]

def neg (x : V) : LinEq V := ({x},false)
def encode (E : Finset V) : LinClause V := E.image neg

theorem neg_inj : Function.Injective (neg : V → LinEq V) := by
  intro x y h
  exact Finset.singleton_inj.mp (congrArg Prod.fst h)

theorem neg_in {E : Finset V} {x : V} : neg x ∈ encode E ↔ x ∈ E := by
  simp [encode, Finset.mem_image, neg_inj.eq_iff]

theorem encode_inj : Function.Injective (encode : Finset V → LinClause V) := by
  intro E D h
  ext x
  simp only [← neg_in, h]

theorem no_positive {E f : Finset V} : (f,true) ∉ encode E := by
  intro h
  obtain ⟨x,_,e⟩ := Finset.mem_image.mp h
  cases congrArg Prod.snd e

def negVars (C : LinClause V) : Finset V := Finset.univ.filter fun x => neg x ∈ C

private theorem mem_negVars {C : LinClause V} {x : V} : x ∈ negVars C ↔ neg x ∈ C := by simp [negVars]

private theorem neg_true {a : V → Bool} {C : LinClause V} (fals : ¬ LinClauseSat a C)
    {x : V} (hx : neg x ∈ C) : a x = true := by
  cases e : a x
  · exfalso
    apply fals
    exact ⟨neg x,hx,by simp [neg, LinEqSat, Finset.filter_singleton,e]⟩
  · rfl

def axSet : Action V → Finset (LinClause V)
  | .ax C => {C}
  | _ => ∅

def use (K : Finset (LinClause V)) : Action V → Finset (LinClause V)
  | .res C _ _ | .weak C _ => if C ∈ K then {C} else ∅
  | _ => ∅

def star (K : Finset (LinClause V)) : Action V → Finset V
  | .res C _ f => if C ∈ K then ∅ else if f.card = 1 then f else ∅
  | .weak C _ => if C ∈ K then ∅ else if (negVars C).card = 1 then negVars C else ∅
  | _ => ∅

def blocked (K : Finset (LinClause V)) (edge : W → Finset V) (point : W → V → Bool) :
    Action V → Finset W
  | .weak C _ => if C ∈ K then Finset.univ.filter fun w => C = encode (edge w)
      else if 2 ≤ (negVars C).card then Finset.univ.filter fun w => ∀ x ∈ negVars C, point w x = true
      else ∅
  | _ => ∅

theorem all_ax {F : Finset (LinClause V)} {t : List (Action V)} (ht : Traced F t)
    (zero : (∅ : LinClause V) ∈ t.map Action.output)
    (sep : ∀ C ∈ F, ∃ a, ¬ LinClauseSat a C ∧ ∀ D ∈ F, D ≠ C → LinClauseSat a D) :
    F ⊆ collect axSet t := by
  intro C hc
  by_contra missing
  obtain ⟨a,_,good⟩ := sep C hc
  have g := trace_invariant ht (LinClauseSat a) (by
    intro e he valid prev
    cases e with
    | ax D =>
      exact good D valid (by rintro rfl; exact missing (mem_collect.mpr ⟨.ax D,he,by simp [axSet]⟩))
    | res L R f =>
      exact resolution_sound ⟨f,valid.1,valid.2,rfl⟩
        (prev L (by simp [Action.inputs])) (prev R (by simp [Action.inputs]))
    | weak L D => exact valid a (prev L (by simp [Action.inputs]))) ∅ zero
  simpa [LinClauseSat] using g

theorem all_use {F : Finset (LinClause V)} (edges : Finset (Finset V))
    (sub : edges.image encode ⊆ F) {t : List (Action V)} (ht : Traced F t)
    (zero : (∅ : LinClause V) ∈ t.map Action.output)
    (nonempty : ∀ E ∈ edges, E.Nonempty)
    (sep : ∀ C ∈ F, ∃ a, ¬ LinClauseSat a C ∧ ∀ D ∈ F, D ≠ C → LinClauseSat a D) :
    edges.image encode ⊆ collect (use (edges.image encode)) t := by
  let K := edges.image encode
  intro C hc
  obtain ⟨E,inE,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨a,_,good⟩ := sep (encode E) (sub hc)
  by_contra missing
  have g := trace_invariant ht (fun L => L = encode E ∨ LinClauseSat a L) (by
    intro e he valid prev
    cases e with
    | ax D => exact (eq_or_ne D (encode E)).imp_right (good D valid)
    | res L R f =>
      apply Or.inr
      apply resolution_sound ⟨f,valid.1,valid.2,rfl⟩
      · exact (prev L (by simp [Action.inputs])).resolve_left (by
          rintro rfl
          exact missing (mem_collect.mpr ⟨.res (encode E) R f,he,by simp only [use,if_pos hc,Finset.mem_singleton]⟩))
      · exact (prev R (by simp [Action.inputs])).resolve_left (by rintro rfl; exact no_positive valid.2)
    | weak L D =>
      apply Or.inr
      apply valid a
      exact (prev L (by simp [Action.inputs])).resolve_left (by
        rintro rfl
        exact missing (mem_collect.mpr ⟨.weak (encode E) D,he,by simp only [use,if_pos hc,Finset.mem_singleton]⟩))) ∅ zero
  rcases g with empty | sat
  · obtain ⟨x,hx⟩ := nonempty E inE
    have h := neg_in.mpr hx
    rw [← empty] at h
    exact Finset.notMem_empty _ h
  · simpa [LinClauseSat] using sat

theorem uncovered_blocked {F K : Finset (LinClause V)} (sub : K ⊆ F)
    (edge : W → Finset V) (point : W → V → Bool)
    (two : ∀ w, (edge w).card = 2)
    (sole : ∀ w C, C ∈ F → ¬ LinClauseSat (point w) C → C = encode (edge w))
    {t : List (Action V)} (ht : Traced F t) (zero : (∅ : LinClause V) ∈ t.map Action.output) :
    (Finset.univ.filter fun w => Disjoint (edge w) (collect (star K) t)) ⊆
      collect (blocked K edge point) t := by
  intro w hw
  have dis := Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2
  by_contra absent
  have notstar (e : Action V) (he : e ∈ t) {x} (hx : x ∈ edge w) : x ∉ star K e :=
    fun h => dis hx (mem_collect.mpr ⟨e,he,h⟩)
  have notblock (e : Action V) (he : e ∈ t) : w ∉ blocked K edge point e :=
    fun h => absent (mem_collect.mpr ⟨e,he,h⟩)
  let a := point w
  let P (L : LinClause V) := LinClauseSat a L ∨ ∃ x ∈ edge w, neg x ∈ L
  have inv := trace_invariant ht P (by
    intro e he valid prev
    cases e with
    | ax C =>
      by_cases sat : LinClauseSat a C
      · exact Or.inl sat
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (edge w).card by rw [two]; decide)
        exact Or.inr ⟨x,hx,(sole w C valid sat) ▸ neg_in.mpr hx⟩
    | res C D f =>
      by_cases ds : LinClauseSat a D
      · by_cases cs : LinClauseSat a C
        · exact Or.inl (resolution_sound ⟨f,valid.1,valid.2,rfl⟩ cs ds)
        obtain ⟨x,hx,xC⟩ := (prev C (by simp [Action.inputs])).resolve_left cs
        by_cases pivot : neg x = (f,false)
        · have fx : f = {x} := (congrArg Prod.fst pivot).symm
          by_cases raw : C ∈ K
          · have eq := sole w C (sub raw) cs
            obtain ⟨y,hy,ne⟩ : ∃ y ∈ edge w, y ≠ x := by
              by_contra h
              push_neg at h
              have inc : edge w ⊆ {x} := by intro z hz; simpa using h z hz
              have count := Finset.card_le_card inc
              rw [two,Finset.card_singleton] at count
              omega
            have yC : neg y ∈ C := eq ▸ neg_in.mpr hy
            have neq : neg y ≠ (f,false) := fun h => ne (neg_inj (h.trans pivot.symm))
            exact Or.inr ⟨y,hy,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨neq,yC⟩)⟩
          · exact False.elim (notstar (.res C D f) he hx (by simp [star,raw,fx]))
        · exact Or.inr ⟨x,hx,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨pivot,xC⟩)⟩
      · obtain ⟨x,hx,xD⟩ := (prev D (by simp [Action.inputs])).resolve_left ds
        have neq : neg x ≠ (f,true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
        exact Or.inr ⟨x,hx,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨neq,xD⟩)⟩
    | weak C D =>
      by_cases cs : LinClauseSat a C
      · exact Or.inl (valid a cs)
      obtain ⟨x,hx,xC⟩ := (prev C (by simp [Action.inputs])).resolve_left cs
      by_cases raw : C ∈ K
      · exact False.elim (notblock (.weak C D) he (by
          simp only [blocked,if_pos raw,Finset.mem_filter,Finset.mem_univ,true_and]
          exact sole w C (sub raw) cs))
      have xm := mem_negVars.mpr xC
      by_cases singleton : (negVars C).card = 1
      · exact False.elim (notstar (.weak C D) he hx (by simpa [star,raw,singleton] using xm))
      have pos := Finset.card_pos.mpr ⟨x,xm⟩
      have large : 2 ≤ (negVars C).card := by omega
      exact False.elim (notblock (.weak C D) he (by
        simp only [blocked,if_neg raw,if_pos large,Finset.mem_filter,Finset.mem_univ,true_and]
        exact fun y hy => neg_true cs (mem_negVars.mp hy)))) ∅ zero
  rcases inv with sat | ⟨x,_,hx⟩
  · simpa [LinClauseSat] using sat
  · exact Finset.notMem_empty _ hx

end CollisionCount
end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]
variable {W : Type} [DecidableEq W] [Fintype W]

private theorem event_charge (edges : Finset (Finset V)) (edge : W → Finset V) (point : W → V → Bool)
    (fiber : ∀ E, (Finset.univ.filter fun w : W => edge w = E).card ≤ 1)
    (pairCap : ∀ x y : V, x ≠ y →
       (Finset.univ.filter fun w : W => point w x = true ∧ point w y = true).card ≤ 3)
    (e : Action V) :
    let K := edges.image encode
    2*(axSet e).card + 2*(use K e).card + 2*(star K e).card + (blocked K edge point e).card ≤
      2 + 1*e.weakCost := by
  let K := edges.image encode
  change 2*(axSet e).card + 2*(use K e).card + 2*(star K e).card + (blocked K edge point e).card ≤ _
  cases e with
  | ax C => simp [axSet,use,star,blocked,Action.weakCost]
  | res C D f =>
    by_cases raw : C ∈ K
    · simp [axSet,use,star,blocked,Action.weakCost,raw]
    · by_cases single : f.card = 1 <;> simp [axSet,use,star,blocked,Action.weakCost,raw,single]
  | weak C D =>
    by_cases raw : C ∈ K
    · obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp raw
      have cap : (Finset.univ.filter fun w : W => encode E = encode (edge w)).card ≤ 1 := by
        simpa only [encode_inj.eq_iff,eq_comm] using fiber E
      simp only [axSet,use,star,blocked,if_pos raw,Action.weakCost,Finset.card_empty,Finset.card_singleton]
      omega
    · by_cases single : (negVars C).card = 1
      · have small : ¬ 2 ≤ (negVars C).card := by omega
        simp [axSet,use,star,blocked,Action.weakCost,raw,single,small]
      · by_cases large : 2 ≤ (negVars C).card
        · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
          have sub : (Finset.univ.filter fun w : W => ∀ z ∈ negVars C, point w z = true) ⊆
              Finset.univ.filter fun w : W => point w x = true ∧ point w y = true := by
            intro w hw
            have h := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x hx,h y hy⟩
          have cap := (Finset.card_le_card sub).trans (pairCap x y ne)
          simp only [axSet,use,star,blocked,if_neg raw,if_neg single,if_pos large,Action.weakCost,Finset.card_empty]
          omega
        · simp [axSet,use,star,blocked,Action.weakCost,raw,single,large]

theorem lower96 {F : Finset (LinClause V)} (edges : Finset (Finset V))
    (edge : W → Finset V) (point : W → V → Bool)
    (nF : F.card = 45) (nE : edges.card = 40)
    (sub : edges.image encode ⊆ F) (nonempty : ∀ E ∈ edges, E.Nonempty)
    (two : ∀ w, (edge w).card = 2)
    (sep : ∀ C ∈ F, ∃ a, ¬ LinClauseSat a C ∧ ∀ D ∈ F, D ≠ C → LinClauseSat a D)
    (sole : ∀ w C, C ∈ F → ¬ LinClauseSat (point w) C → C = encode (edge w))
    (fiber : ∀ E, (Finset.univ.filter fun w : W => edge w = E).card ≤ 1)
    (pairCap : ∀ x y : V, x ≠ y → (Finset.univ.filter fun w : W => point w x = true ∧ point w y = true).card ≤ 3)
    (inventory : ∀ T : Finset V, 28 ≤ 2*T.card + (Finset.univ.filter fun w : W => Disjoint (edge w) T).card)
    {π : List (LinClause V)} (deriv : IsLinDerivation (↑F) π) (empty : (∅ : LinClause V) ∈ π) :
    96 ≤ π.length := by
  obtain ⟨t,ht,rfl⟩ := trace_exists deriv
  let K := edges.image encode
  let b := blocked K edge point
  let s := star K
  let u := use K
  have first := (Finset.card_le_card (all_ax ht empty sep)).trans (collect_card_le axSet t)
  have rawUse := (Finset.card_le_card (all_use edges sub ht empty nonempty sep)).trans (collect_card_le u t)
  have nK : (edges.image encode).card = 40 := (Finset.card_image_of_injective edges encode_inj).trans nE
  have target := inventory (collect s t)
  have blocked_bound := (Finset.card_le_card (uncovered_blocked sub edge point two sole ht empty)).trans (collect_card_le b t)
  have star_bound := collect_card_le s t
  have base := baseline_trace ht sep empty
  have charge : ∀ z : List (Action V),
       2*total z (fun e => (axSet e).card) + 2*total z (fun e => (u e).card) +
       2*total z (fun e => (s e).card) + total z (fun e => (b e).card) ≤
       2*z.length + 1*total z Action.weakCost := by
    intro z
    induction z with
    | nil => simp [total]
    | cons e z ih =>
      have one : 2*(axSet e).card + 2*(u e).card + 2*(s e).card + (b e).card ≤ 2+1*e.weakCost :=
        event_charge edges edge point fiber pairCap e
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have cost := charge t
  rw [nF] at first base
  rw [nK] at rawUse
  change (Finset.univ.filter fun w : W => Disjoint (edge w) (collect s t)).card ≤ total t (fun e => (b e).card) at blocked_bound
  simp only [List.length_map]
  omega

end CollisionCount
end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem edges_sub_raw : edges.image CollisionCount.encode ⊆ raw := by
  intro C hm
  obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨⟨h,i⟩,_,rfl⟩ := Finset.mem_image.mp he
  exact crit_edge_raw_mem (h,i)

theorem nonempty_edge : ∀ E ∈ edges, E.Nonempty := by
  intro E hm
  obtain ⟨⟨h,i⟩,_,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨_,Finset.mem_insert_self _ _⟩

theorem php54_at_least_96 (π : List (LinClause Var)) (href : IsLinRefutation (PHP 5 4) π) : 96 ≤ π.length := by
  exact CollisionCount.lower96 edges critEdge critPoint raw_card edges_card edges_sub_raw
    nonempty_edge crit_edge_card essential crit_point_only_raw_collision crit_fiber_cap crit_pair_cap
    crit_inventory (raw_eq.symm ▸ href.1) href.2


end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

set_option maxHeartbeats 2500000 in
theorem sum_inventory_sharp (pair : Fin 10 → Fin 5 × Fin 5)
    (localBound : ∀ S : Finset (Fin 5), 4 ≤ 1*S.card +
      (Finset.univ.filter fun i : Fin 10 => (pair i).1 ∉ S ∧ (pair i).2 ∉ S).card)
    (edge : (Fin 4 × Fin 10) → Finset (Fin 5 × Fin 4))
    (edgeForm : ∀ h i, edge (h,i) = {((pair i).1,h), ((pair i).2,h)})
    (T : Finset (Fin 5 × Fin 4)) : 16 ≤ 1*T.card +
      (Finset.univ.filter fun w => Disjoint (edge w) T).card := by
  let S (h : Fin 4) := Finset.univ.filter fun i : Fin 5 => (i,h) ∈ T
  let u (h : Fin 4) := (Finset.univ.filter fun i : Fin 10 => (pair i).1 ∉ S h ∧ (pair i).2 ∉ S h).card
  have tcount : ∑ h, (S h).card = T.card := by
    calc
      _ = ∑ h : Fin 4, ∑ i : Fin 5, (if (i,h) ∈ T then 1 else 0) := by simp only [S,Finset.card_filter]
      _ = ∑ i : Fin 5, ∑ h : Fin 4, (if (i,h) ∈ T then 1 else 0) := Finset.sum_comm
      _ = ∑ v : Fin 5 × Fin 4, (if v ∈ T then 1 else 0) :=
        (Fintype.sum_prod_type (fun v : Fin 5 × Fin 4 => if v ∈ T then (1:Nat) else 0)).symm
      _ = _ := by rw [← Finset.card_filter]; simp
  have ecount : (Finset.univ.filter fun w => Disjoint (edge w) T).card = ∑ h, u h := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [show u h = ∑ i : Fin 10, (if (pair i).1 ∉ S h ∧ (pair i).2 ∉ S h then 1 else 0) from Finset.card_filter _ _]
    apply Finset.sum_congr rfl
    intro i _
    simp [edgeForm,S,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => localBound (S i))
  change (∑ _i : Fin 4, (4:Nat)) ≤ ∑ i : Fin 4, (1*(S i).card + u i) at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,tcount] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  change 16 ≤ 1*T.card + ∑ i, u i at h
  rw [ecount]
  omega

end PEqualNP.Outside.Astra178
namespace PEqualNP.Outside.Astra178

set_option maxHeartbeats 1000000 in
theorem crit_inventory_sharp (T : Finset Var) : 16 ≤ 1*T.card +
    (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T).card := by
  apply sum_inventory_sharp pairAt _ critEdge (fun _ _ => rfl) T
  decide

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

abbrev Input := Fin 4 → Fin 5
abbrev Guard := LinClause Var
def assignment (d : Input) (v : Var) : Bool := decide (d v.2 = v.1)
def bad (C : Guard) (d : Input) : Prop := ¬LinClauseSat (assignment d) C
def test (f : Finset Var) (d : Input) : Prop := Odd (f.filter (fun v => assignment d v = true)).card
def rows : Finset Guard := Finset.univ.image fun i => linOfClause (pigeon i)
def collisions : Finset Guard := edges.image encode

theorem raw_types : ∀ C ∈ raw, C ∈ rows ∨ C ∈ collisions := by decide
private theorem coll_data : ∀ C ∈ collisions, ∃ i j : Fin 5, ∃ h : Fin 4,
    i ≠ j ∧ C = linOfClause (collision i j h) := by decide
theorem coll_true {C : Guard} (hc : C ∈ collisions) (d : Input) :
    LinClauseSat (assignment d) C := by
  obtain ⟨i,j,h,ne,rfl⟩ := coll_data C hc
  rw [lin_clause_sat']
  by_cases e : d h = i
  · exact ⟨((j,h),false),by simp [collision],by simp [assignment,e,ne]⟩
  · exact ⟨((i,h),false),by simp [collision],by simp [assignment,e]⟩

def Reg (gs : List Guard) (C : Guard) : Prop := C ∈ rows ∨ C ∈ gs
def Avail (gs : List Guard) (C : Guard) : Prop :=
  ∃ A, Reg gs A ∧ ∀ d, bad C d → bad A d

def simple : Action Var → Prop
  | .res _ _ f => ∃ v, f={v}
  | _ => True

inductive Program : List Guard → List Var → Prop
  | nil : Program [] []
  | query {gs : List Guard} {A B G : Guard} {vs : List Var} (v : Var) (prev : Program gs vs)
      (left : Reg gs A) (right : Reg gs B)
      (one : ∀ d, bad G d → test {v} d → bad A d)
      (zero : ∀ d, bad G d → ¬test {v} d → bad B d) : Program (G :: gs) (v :: vs)

def universal (C : Guard) : Prop := ∀ d, LinClauseSat (assignment d) C

noncomputable def weight (C : Guard) : Nat := by
  classical
  exact if universal C then 1 else 0

noncomputable def paid (e : Action Var) : Nat := by
  classical
  exact match e with
  | .res C D _ => if universal C ∨ universal D then 1 else 0
  | _ => 0

noncomputable def cost (e : Action Var) : Nat := by
  classical
  exact match e with
  | .res C D _ => if universal C ∨ universal D then 0 else 1
  | _ => 0

private theorem weight_weak {C D : Guard} (rule : (Action.weak C D).sound raw) : weight C ≤ weight D := by
  classical
  by_cases h : universal C
  · have u : universal D := fun d => rule _ (h d)
    simp [weight,h,u]
  · simp [weight,h]

private theorem weight_res {C D : Guard} {f} (rule : (Action.res C D f).sound raw) :
    weight C + weight D ≤ weight (Action.res C D f).output + paid (.res C D f) := by
  classical
  by_cases c : universal C <;> by_cases d : universal D
  · have u : universal (Action.res C D f).output := fun x =>
      resolution_sound ⟨f,rule.1,rule.2,rfl⟩ (c x) (d x)
    simp [weight,paid,c,d,u]
  · simp [weight,paid,c,d]
  · simp [weight,paid,c,d]
  · simp [weight,paid,c,d]

theorem lift_avail {gs G C} (h : Avail gs C) : Avail (G :: gs) C := by
  obtain ⟨A,ha,r⟩ := h
  exact ⟨A,ha.elim Or.inl (fun mem => Or.inr (List.mem_cons_of_mem _ mem)),r⟩

private theorem compile {t : List (Action Var)} (ht : Traced raw t) :
    (∀ e ∈ t, simple e) → ∃ gs vs, Program gs vs ∧ vs.length = total t cost ∧ ∀ C ∈ t.map Action.output, Avail gs C := by
  classical
  induction ht with
  | nil => exact fun _ => ⟨[],[],.nil,rfl,by simp⟩
  | @cons e t _ rule input ih =>
    intro hypoth
    obtain ⟨gs,vs,pg,ln,old⟩ := ih (fun e he => hypoth e (List.mem_cons_of_mem _ he))
    have reuse (g : Guard) (avail : Avail gs g) : ∀ L ∈ g :: t.map Action.output, Avail gs L := by
      intro L h
      rcases List.mem_cons.mp h with rfl|h
      · exact avail
      · exact old L h
    cases e with
    | ax C =>
      refine ⟨gs,vs,pg,by simpa [total,cost] using ln,reuse C ?_⟩
      rcases raw_types C rule with row|coll
      · exact ⟨C,Or.inl row,fun _ h => h⟩
      · refine ⟨linOfClause (pigeon 0),Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
        exact fun d hc => (hc (coll_true coll d)).elim
    | weak C D =>
      obtain ⟨A,reg,covered⟩ := old C (input C (by simp [Action.inputs]))
      refine ⟨gs,vs,pg,by simpa [total,cost] using ln,reuse D ⟨A,reg,?_⟩⟩
      exact fun d hd => covered d (fun hc => hd (rule (assignment d) hc))
    | res C D f =>
      obtain ⟨A,ra,ca⟩ := old C (input C (by simp [Action.inputs]))
      obtain ⟨B,rb,cb⟩ := old D (input D (by simp [Action.inputs]))
      obtain ⟨v,hv⟩ := hypoth (.res C D f) (List.mem_cons_self ..)
      let G := C.erase (f,false) ∪ D.erase (f,true)
      by_cases zs : universal C ∨ universal D
      · refine ⟨gs,vs,pg,by simpa [total,cost,zs] using ln,reuse G ?_⟩
        rcases zs with z|z
        · exact ⟨B,rb,fun d h => cb d (fun sat => h (resolution_sound ⟨f,rule.1,rule.2,rfl⟩ (z d) sat))⟩
        · exact ⟨A,ra,fun d h => ca d (fun sat => h (resolution_sound ⟨f,rule.1,rule.2,rfl⟩ sat (z d)))⟩
      · have lft (d : Input) (h : bad G d) (bit : test f d) : bad A d := by
          apply ca d
          rintro ⟨q,m,v⟩
          have ne : q ≠ (f,false) := by
            rintro rfl
            exact Bool.false_ne_true (v.mp bit)
          exact h ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩),v⟩
        have rgt (d : Input) (h : bad G d) (bit : ¬test f d) : bad B d := by
          apply cb d
          rintro ⟨q,m,v⟩
          have ne : q ≠ (f,true) := by
            rintro rfl
            exact bit (v.mpr rfl)
          exact h ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,m⟩),v⟩
        refine ⟨G::gs,v::vs,.query v pg ra rb (hv ▸ lft) (hv ▸ rgt),by simpa [total,cost,zs,Nat.add_comm] using congrArg Nat.succ ln,?_⟩
        intro L h
        rcases List.mem_cons.mp h with eq|mem
        · exact ⟨G,Or.inr (List.mem_cons_self ..),by cases eq; exact fun _ h => h⟩
        · exact lift_avail (old _ mem)

theorem pay_for_collision_axioms {t : List (Action Var)}
    (ht : Traced raw t) (hempty : (∅ : Guard) ∈ t.map Action.output) :
    40 ≤ total t paid := by
  classical
  have bound : ∀ (T : Finset Guard), (∀ x ∈ T, x ∈ t.map Action.output) →
      ∃ S : Finset Guard, S ⊆ raw ∧
        (∀ a : Var → Bool, (∀ x ∈ S, LinClauseSat a x) → ∀ x ∈ T, LinClauseSat a x) ∧
        S.sum weight ≤ total t paid + T.sum weight := by
    clear hempty
    induction ht with
    | nil =>
      intro T h
      have e : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro x hx; simpa using h x hx)
      subst T
      exact ⟨∅,by simp,by simp,by simp [total]⟩
    | @cons e t _ hcorrect hinput ih =>
      intro T hT
      by_cases hit : e.output ∈ T
      · let U := T.erase e.output
        let P := e.inputs.toFinset ∪ U
        have hp : ∀ x ∈ P, x ∈ t.map Action.output := by
          intro x hx
          rcases Finset.mem_union.mp hx with a | b
          · exact hinput x (List.mem_toFinset.mp a)
          · exact (List.mem_cons.mp (hT x (Finset.mem_of_mem_erase b))).resolve_left (Finset.mem_erase.mp b).1
        obtain ⟨S,hF,hs,hb⟩ := ih P hp
        have onInputs (a) (good : ∀ x ∈ S, LinClauseSat a x) : ∀ x ∈ e.inputs, LinClauseSat a x := by
          intro x hx
          exact hs a good x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
        have keep (a) (good : ∀ x ∈ S, LinClauseSat a x) (x) (hx : x ∈ T) (ne : x ≠ e.output) : LinClauseSat a x :=
          hs a good x (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hx⟩))
        have er : U.sum weight + weight e.output = T.sum weight := Finset.sum_erase_add _ _ hit
        cases e with
        | ax C =>
          refine ⟨insert C S,Finset.insert_subset hcorrect hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = C
            · simpa [eq] using good C (Finset.mem_insert_self _ _)
            · exact keep a (fun y hy => good y (Finset.mem_insert_of_mem hy)) x hx eq
          · have z := sum_insert_at_most weight S C
            change S.sum weight ≤ total t paid + (([] : List Guard).toFinset ∪ U).sum weight at hb
            simp only [List.toFinset_nil,Finset.empty_union] at hb
            change U.sum weight + weight C = T.sum weight at er
            change (insert C S).sum weight ≤ 0 + total t paid + T.sum weight
            omega
        | res C D f =>
          refine ⟨S,hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = (Action.res C D f).output
            · subst x
              exact resolution_sound ⟨f,hcorrect.1,hcorrect.2,rfl⟩
                (onInputs a good C (by simp [Action.inputs])) (onInputs a good D (by simp [Action.inputs]))
            · exact keep a good x hx eq
          · have hP : P = insert C (insert D U) := by simp [P,Action.inputs]
            rw [hP] at hb
            have q := sum_insert_at_most weight (insert D U) C
            have p := sum_insert_at_most weight U D
            have r := weight_res hcorrect
            change S.sum weight ≤ paid (.res C D f) + total t paid + T.sum weight
            omega
        | weak C D =>
          refine ⟨S,hF,?_,?_⟩
          · intro a good x hx
            by_cases eq : x = D
            · subst x
              exact hcorrect a (onInputs a good C (by simp [Action.inputs]))
            · exact keep a good x hx eq
          · have hP : P = insert C U := by simp [P,Action.inputs]
            rw [hP] at hb
            have q := sum_insert_at_most weight U C
            have r := weight_weak hcorrect
            change U.sum weight + weight D = T.sum weight at er
            change S.sum weight ≤ 0 + total t paid + T.sum weight
            omega
      · obtain ⟨S,hF,hs,hb⟩ := ih T (by intro x hx; exact (List.mem_cons.mp (hT x hx)).resolve_left (fun e => hit (e ▸ hx)))
        refine ⟨S,hF,hs,?_⟩
        change S.sum weight ≤ paid e + total t paid + T.sum weight
        omega
  obtain ⟨S,hS,hs,b⟩ := bound {∅} (by simpa using hempty)
  have back : raw ⊆ S := by
    intro C hc
    by_contra absent
    obtain ⟨a,_,good⟩ := essential C hc
    have f := hs a (fun D hd => good D (hS hd) (fun e => absent (e ▸ hd))) ∅ (by simp)
    simp [LinClauseSat] at f
  have empt : ¬universal ∅ := by
    intro rest
    simpa [LinClauseSat] using rest (fun _ => 0)
  have boundRaw : raw.sum weight ≤ total t paid := by
    simpa [Finset.Subset.antisymm hS back,weight,empt] using b
  have sub : collisions.sum weight ≤ raw.sum weight := Finset.sum_le_sum_of_subset_of_nonneg
    edges_sub_raw (fun _ _ _ => Nat.zero_le _)
  have ones : collisions.sum weight = collisions.card := by
    have eq : collisions.sum weight = collisions.sum (fun _ => 1) := Finset.sum_congr rfl (fun c hc => by
      have u : universal c := coll_true hc
      simp [weight,u])
    simpa using eq
  have nc : collisions.card = 40 := (Finset.card_image_of_injective edges encode_inj).trans edges_card
  omega

theorem charge (t : List (Action Var)) :
    total t cost + total t (fun e => (axSet e).card) + total t paid + total t Action.weakCost = t.length := by
  classical
  induction t with
  | nil => simp [total]
  | cons e t ih =>
    have step : cost e + (axSet e).card + paid e + e.weakCost = 1 := by
      cases e with
      | ax C => simp [cost,axSet,paid,Action.weakCost]
      | weak C D => simp [cost,axSet,paid,Action.weakCost]
      | res C D f => by_cases h : universal C ∨ universal D <;> simp [cost,axSet,paid,Action.weakCost,h]
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem terminal_pair {gs vs} (pg : Program gs vs) (d e : Input)
    (same : ∀ v∈vs, test {v} d ↔ test {v} e) :
    ∀ C, Reg gs C → bad C d → bad C e → ∃ A ∈ rows, bad A d ∧ bad A e := by
  induction pg with
  | nil =>
    intro C hc hd he
    exact ⟨C,hc.resolve_right (by simp),hd,he⟩
  | @query gs A B G vs v pg l r one zero ih =>
    have old := ih (fun w hw => same w (List.mem_cons_of_mem _ hw))
    intro C hc hd he
    rcases hc with row|mem
    · exact ⟨C,row,hd,he⟩
    · rcases List.mem_cons.mp mem with eq|mem
      · subst C
        by_cases b : test {v} d
        · exact old A l (one _ hd b) (one _ he ((same v (List.mem_cons_self ..)).mp b))
        · exact old B r (zero _ hd b) (zero _ he (fun bit => b ((same v (List.mem_cons_self ..)).mpr bit)))
      · exact old C (Or.inr mem) hd he

def pairLeft (w : Crit) (h : Fin 4) : Fin 5 :=
  ([0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 1, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 2, 0, 1, 4, 2, 0, 1, 3, 3, 0, 1, 2, 2, 0, 3, 4, 1, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 0, 2, 1, 4, 0, 2, 1, 3, 0, 3, 1, 2, 2, 3, 0, 4, 1, 3, 0, 4, 1, 2, 0, 4, 1, 2, 0, 3, 0, 3, 1, 4, 0, 2, 1, 4, 0, 2, 1, 3, 0, 1, 2, 4, 0, 1, 2, 3, 0, 1, 3, 2, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 0, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 1, 0, 1, 4, 2, 0, 1, 3, 2, 0, 1, 2, 3] : List (Fin 5)).getD (40*w.1.val+4*w.2.val+h.val) 0

def pairRight (w : Crit) (h : Fin 4) : Fin 5 :=
  ([1, 2, 3, 4, 2, 1, 3, 4, 3, 1, 2, 4, 4, 1, 2, 3, 2, 0, 3, 4, 3, 0, 2, 4, 4, 0, 2, 3, 3, 0, 1, 4, 4, 0, 1, 3, 4, 0, 1, 2, 2, 1, 3, 4, 1, 2, 3, 4, 1, 3, 2, 4, 1, 4, 2, 3, 0, 2, 3, 4, 0, 3, 2, 4, 0, 4, 2, 3, 0, 3, 1, 4, 0, 4, 1, 3, 0, 4, 1, 2, 2, 3, 1, 4, 1, 3, 2, 4, 1, 2, 3, 4, 1, 2, 4, 3, 0, 3, 2, 4, 0, 2, 3, 4, 0, 2, 4, 3, 0, 1, 3, 4, 0, 1, 4, 3, 0, 1, 4, 2, 2, 3, 4, 1, 1, 3, 4, 2, 1, 2, 4, 3, 1, 2, 3, 4, 0, 3, 4, 2, 0, 2, 4, 3, 0, 2, 3, 4, 0, 1, 4, 3, 0, 1, 3, 4, 0, 1, 2, 4] : List (Fin 5)).getD (40*w.1.val+4*w.2.val+h.val) 0

set_option maxRecDepth 10000 in
theorem pair_cells : ∀ w : Crit, ∀ v : Var, v ∉ critEdge w →
    assignment (pairLeft w) v = assignment (pairRight w) v := by decide

set_option maxRecDepth 10000 in
theorem pair_rows : ∀ w : Crit, ∀ i : Fin 5,
    ClauseSat (assignment (pairLeft w)) (pigeon i) ∨ ClauseSat (assignment (pairRight w)) (pigeon i) := by decide

theorem unit_bit (d : Input) (v : Var) : test {v} d ↔ assignment d v = true := by
  cases h : assignment d v <;> simp [test,Finset.filter_singleton,h]

private theorem sixteen_queries {gs vs} (pg : Program gs vs) (start : Avail gs ∅) : 16 ≤ vs.length := by
  classical
  obtain ⟨C,reg,admit⟩ := start
  have allbad (d : Input) : bad C d := admit d (by simp [bad,LinClauseSat])
  have no (w : Crit) : ¬Disjoint (critEdge w) vs.toFinset := by
    intro dis
    have agree (v) (hv : v∈vs) : test {v} (pairLeft w) ↔ test {v} (pairRight w) := by
      rw [unit_bit,unit_bit,pair_cells w v (fun mem => Finset.disjoint_left.mp dis mem (List.mem_toFinset.mpr hv))]
    obtain ⟨A,ha,hl,hr⟩ := terminal_pair pg _ _ agree C reg (allbad _) (allbad _)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rcases pair_rows w i with l|r
    · exact hl ((lin_clause_sat' _ _).mpr l)
    · exact hr ((lin_clause_sat' _ _).mpr r)
  have inv := crit_inventory_sharp vs.toFinset
  have card := List.toFinset_card_le vs
  simpa [no] using (show 16≤1*vs.length+(Finset.univ.filter (fun w : Crit => Disjoint (critEdge w) vs.toFinset)).card by omega)

theorem simple_pivot_budget {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard) ∈ t.map Action.output) (standard : ∀ e ∈ t, simple e) :
    101 + total t Action.weakCost ≤ t.length := by
  obtain ⟨gs,vs,pg,hn,reg⟩ := compile ht standard
  have ax := (Finset.card_le_card (all_ax ht zero essential)).trans (collect_card_le axSet t)
  rw [raw_card] at ax
  have pay := pay_for_collision_axioms ht zero
  have hlen := charge t
  have cap := sixteen_queries pg (reg _ zero)
  omega

#print axioms simple_pivot_budget
end PEqualNP.Outside.Astra178.Missing


namespace PEqualNP.Outside.Astra178.PortalAffine
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def ans (f : Finset V) (a : V → Bool) : Bool := decide (Odd ((f.filter fun v => a v=true).card))

private theorem even_odd (n : Nat) : decide (Even n) = !decide (Odd n) := by
  by_cases h : Odd n
  · have e := Nat.not_even_iff_odd.mpr h
    simp [h,e]
  · have e := Nat.not_odd_iff_even.mp h
    simp [h,e]

private theorem ans_insert {f : Finset V} {z : V} (hz : z∉f) (a : V → Bool) :
    ans (insert z f) a = xor (a z) (ans f a) := by
  cases h : a z with
  | false => simp [ans,Finset.filter_insert,h]
  | true =>
    have hf : z ∉ f.filter (fun v => a v=true) := fun k => hz (Finset.mem_filter.mp k).1
    simp [ans,Finset.filter_insert,h,hf,Nat.odd_add_one,even_odd]

theorem ans_xor (f : Finset V) (a b : V → Bool) :
    ans f (fun x => xor (a x) (b x))=xor (ans f a) (ans f b) := by
  induction f using Finset.induction_on with
  | empty => simp [ans]
  | insert z S hz ih =>
    rw [ans_insert hz,ans_insert hz,ans_insert hz,ih]
    cases a z <;> cases b z <;> cases ans S a <;> cases ans S b <;> rfl

theorem literal_iff (a : V → Bool) (f : Finset V) (bit : Bool) :
    LinEqSat a (f,bit) ↔ ans f a=bit := by
  unfold LinEqSat ans
  cases bit <;> simp

theorem false_ternary (C : LinClause V) (a b c : V → Bool) (ha : ¬LinClauseSat a C)
    (hb : ¬LinClauseSat b C) (hc : ¬LinClauseSat c C) :
    ¬LinClauseSat (fun x => xor (xor (a x) (b x)) (c x)) C := by
  rintro ⟨⟨f,k⟩,m,h⟩
  have notA : ans f a≠k := fun t => ha ⟨_,m,(literal_iff a f k).mpr t⟩
  have notB : ans f b≠k := fun t => hb ⟨_,m,(literal_iff b f k).mpr t⟩
  have notC : ans f c≠k := fun t => hc ⟨_,m,(literal_iff c f k).mpr t⟩
  have eq := (literal_iff _ f k).mp h
  rw [ans_xor,ans_xor] at eq
  cases k <;> cases ans f a <;> cases ans f b <;> cases ans f c <;> simp_all

#print axioms false_ternary
end PEqualNP.Outside.Astra178.PortalAffine

namespace PEqualNP.Outside.Astra178.PortalAffine
variable {V : Type} [DecidableEq V]

structure WeakRegion (V : Type) where
  base : V → Bool → Prop
  accept : V → Bool → Prop
  automatic : Prop

def WeakRegion.mem (U : WeakRegion V) (a : V→Bool) : Prop :=
  (∀v,U.base v (a v)) ∧ (U.automatic ∨ ∃v,U.accept v (a v))

private theorem parity_congr {f : Finset V} {a b : V→Bool} (agree : ∀v∈f,a v=b v) :
    ans f a=ans f b := by
  have same : f.filter (fun v => a v=true)=f.filter (fun v => b v=true) := by
    ext v
    by_cases m : v∈f
    · simp [m,agree v m]
    · simp [m]
  simp only [ans,same]

theorem parity_edge {f : Finset V} {v : V} (m : v∈f) {a b : V→Bool}
    (flip : a v≠b v) (same : ∀u,u≠v → a u=b u) : ans f a≠ans f b := by
  have e := parity_congr (f:=f.erase v) (fun u h => same u (Finset.mem_erase.mp h).1)
  have left := ans_insert (f:=f.erase v) (Finset.notMem_erase v f) a
  have right := ans_insert (f:=f.erase v) (Finset.notMem_erase v f) b
  rw [Finset.insert_erase m] at left right
  rw [left,right,e]
  cases ca : a v <;> cases cb : b v <;> cases ans (f.erase v) b <;> simp_all

private theorem region_edge (U : WeakRegion V) {a b : V→Bool} (ha : U.mem a) (hb : U.mem b)
    (v : V) (diff : a v≠b v) :
    ∃ x y : V→Bool, U.mem x ∧ U.mem y ∧ x v≠y v ∧ ∀u,u≠v → x u=y u := by
  have baseAB (u : V) : U.base u (Function.update a v (b v) u) := by
    by_cases h : u=v
    · simpa [h] using hb.1 v
    · simpa [Function.update_of_ne h] using ha.1 u
  have baseBA (u : V) : U.base u (Function.update b v (a v) u) := by
    by_cases h : u=v
    · simpa [h] using ha.1 v
    · simpa [Function.update_of_ne h] using hb.1 u
  have fromA (step : U.automatic ∨ ∃u,U.accept u (Function.update a v (b v) u)) :
      ∃ x y : V→Bool, U.mem x ∧ U.mem y ∧ x v≠y v ∧ ∀u,u≠v → x u=y u :=
    ⟨a,Function.update a v (b v),ha,⟨baseAB,step⟩,by simpa using diff,
     fun u ne => by simp [Function.update_of_ne ne]⟩
  rcases ha.2 with auto|⟨u,h⟩
  · exact fromA (Or.inl auto)
  by_cases ne : u≠v
  · exact fromA (Or.inr ⟨u,by simpa [Function.update_of_ne ne] using h⟩)
  have eq : u=v := not_ne_iff.mp ne
  subst u
  rcases hb.2 with auto|⟨w,hw⟩
  · exact fromA (Or.inl auto)
  by_cases same : w=v
  · subst w; exact fromA (Or.inr ⟨v,by simpa using hw⟩)
  · exact ⟨b,Function.update b v (a v),hb,⟨baseBA,Or.inr ⟨w,by simpa [Function.update_of_ne same] using hw⟩⟩,
      by simpa using Ne.symm diff,fun u ne => by simp [Function.update_of_ne ne]⟩

theorem weak_region_fixed (U : WeakRegion V) (f : Finset V) {s : Bool}
    (fixed : ∀a,U.mem a → ans f a=s) {v : V} (m : v∈f) {a b : V→Bool}
    (ha : U.mem a) (hb : U.mem b) : a v=b v := by
  by_contra diff
  obtain ⟨x,y,hx,hy,flip,same⟩ := region_edge U ha hb v diff
  exact parity_edge m flip same ((fixed x hx).trans (fixed y hy).symm)

theorem signed_separator (P N : WeakRegion V) (f : Finset V)
    (pos : ∀a,P.mem a → ans f a=true) (neg : ∀a,N.mem a → ans f a=false)
    (liveP : ∃a,P.mem a) (liveN : ∃a,N.mem a) :
    ∃v∈f,∃b : Bool, (∀a,P.mem a → a v=b) ∧ (∀a,N.mem a → a v=!b) := by
  obtain ⟨x,hx⟩ := liveP
  obtain ⟨y,hy⟩ := liveN
  obtain ⟨v,m,diff⟩ : ∃v∈f,x v≠y v := by
    by_contra! agree
    have eq := parity_congr agree
    rw [pos x hx,neg y hy] at eq
    contradiction
  refine ⟨v,m,x v,fun a ha => weak_region_fixed P f pos m ha hx,?_⟩
  intro a ha
  rw [weak_region_fixed N f neg m ha hy]
  cases h : x v <;> cases k : y v <;> simp_all

#print axioms signed_separator
end PEqualNP.Outside.Astra178.PortalAffine

namespace PEqualNP.Outside.Astra178.PortalAffine
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def requiredBy (C D : LinClause V) (f : Finset V) (s : Bool) : WeakRegion V where
  base v b := (({v} : Finset V),b)∉D
  accept v b := (({v} : Finset V),b)∈C
  automatic := (f,!s)∈C

private theorem ans_one (v : V) (a : V→Bool) : ans {v} a=a v := by
  cases h : a v <;> simp [ans,Finset.filter_singleton,h]

def interpreted (f : Finset V) (z : Bool) (a : V→Bool) (C : LinClause V) : Prop :=
  ∃q∈C,(if q.1=f then z else ans q.1 a)=q.2

private theorem opposite_of_ne {a b : Bool} (h : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

theorem required_by_weak {C D : LinClause V} {f : Finset V} {s : Bool}
    (sound : ∀a : V→Bool, LinClauseSat a C → LinClauseSat a D)
    (target : ∀q∈D, q.1.card≠1 → q=(f,s)) :
    ∀a,(requiredBy C D f s).mem a → ans f a=s := by
  intro a need
  by_contra opposite
  have source : LinClauseSat a C := by
    rcases need.2 with force|⟨v,m⟩
    · exact ⟨(f,!s),force,(literal_iff _ _ _).mpr (opposite_of_ne opposite)⟩
    · exact ⟨({v},a v),m,(literal_iff _ _ _).mpr (ans_one v a)⟩
  obtain ⟨⟨g,b⟩,m,sat⟩ := sound a source
  by_cases one : g.card=1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
    have eq := (literal_iff a {v} b).mp sat
    rw [ans_one] at eq
    exact need.1 v (eq.symm ▸ m)
  · have eq := target (g,b) m one
    have e : LinEqSat a (f,s) := eq ▸ sat
    exact opposite ((literal_iff _ _ _).mp e)

theorem weak_with_replacement {C D : LinClause V} {f : Finset V} {s : Bool}
    (non : f.card≠1) (pivot : (f,s)∈D)
    (source : ∀q∈C, q.1.card≠1 → q.1=f)
    (a : V→Bool) (z : Bool) (respects : (requiredBy C D f s).mem a → z=s) :
    interpreted f z a C → interpreted f z a D := by
  intro satisfied
  by_contra out
  have diff : z≠s := fun eq => out ⟨(f,s),pivot,by simpa using eq⟩
  have avoid (v : V) : ({v} : Finset V)≠f := fun eq => non (eq ▸ Finset.card_singleton v)
  apply diff (respects ⟨?_,?_⟩)
  · exact fun v m => out ⟨({v},a v),m,by simp [avoid v,ans_one]⟩
  · obtain ⟨⟨g,b⟩,m,sat⟩ := satisfied
    by_cases one : g.card=1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      have eq : a v=b := by simpa [avoid v,ans_one] using sat
      exact Or.inr ⟨v,eq.symm ▸ m⟩
    · obtain rfl : g=f := source (g,b) m one
      have eq : z=b := by simpa using sat
      have side : b= !s := eq ▸ opposite_of_ne diff
      exact Or.inl (show (g,!s)∈C by simpa [side] using m)

inductive SimpleBit (V : Type)
  | fixed (b : Bool)
  | coordinate (v : V) (b : Bool)

def SimpleBit.eval : SimpleBit V → (V→Bool) → Bool
  | .fixed b,_ => b
  | .coordinate v b,a => decide (a v=b)

theorem replace_two_weaks {C₁ D₁ C₀ D₀ : LinClause V} {f : Finset V} (non : f.card≠1)
    (one : ∀a,LinClauseSat a C₁ → LinClauseSat a D₁)
    (zero : ∀a,LinClauseSat a C₀ → LinClauseSat a D₀)
    (src₁ : ∀q∈C₁,q.1.card≠1 → q.1=f) (src₀ : ∀q∈C₀,q.1.card≠1 → q.1=f)
    (tgt₁ : ∀q∈D₁,q.1.card≠1 → q=(f,true)) (tgt₀ : ∀q∈D₀,q.1.card≠1 → q=(f,false))
    (in₁ : (f,true)∈D₁) (in₀ : (f,false)∈D₀) :
    ∃ z : SimpleBit V, ∀a,
      (interpreted f (z.eval a) a C₁ → interpreted f (z.eval a) a D₁) ∧
      (interpreted f (z.eval a) a C₀ → interpreted f (z.eval a) a D₀) := by
  let P := requiredBy C₁ D₁ f true
  let N := requiredBy C₀ D₀ f false
  have pick : ∃z : SimpleBit V, (∀a,P.mem a → z.eval a=true) ∧ (∀a,N.mem a → z.eval a=false) := by
    by_cases p : ∃a,P.mem a
    · by_cases n : ∃a,N.mem a
      · obtain ⟨v,_,b,high,low⟩ := signed_separator P N f (required_by_weak one tgt₁)
          (required_by_weak zero tgt₀) p n
        refine ⟨.coordinate v b,fun a m => by simp [SimpleBit.eval,high a m],?_⟩
        intro a m
        cases eq : b <;> simp [SimpleBit.eval,low a m,eq]
      · exact ⟨.fixed true,fun _ _ => rfl,fun a m => (n ⟨a,m⟩).elim⟩
    · exact ⟨.fixed false,fun a m => (p ⟨a,m⟩).elim,fun _ _ => rfl⟩
  obtain ⟨z,high,low⟩ := pick
  exact ⟨z,fun a => ⟨weak_with_replacement non in₁ src₁ a _ (high a),
    weak_with_replacement non in₀ src₀ a _ (low a)⟩⟩

#print axioms replace_two_weaks

theorem weak_coordinate_if_nonempty {C₁ D₁ C₀ D₀ : LinClause V} {f : Finset V}
    (has : f.Nonempty) (non : f.card≠1)
    (one : ∀a,LinClauseSat a C₁ → LinClauseSat a D₁)
    (zero : ∀a,LinClauseSat a C₀ → LinClauseSat a D₀)
    (src₁ : ∀q∈C₁,q.1.card≠1 → q.1=f) (src₀ : ∀q∈C₀,q.1.card≠1 → q.1=f)
    (tgt₁ : ∀q∈D₁,q.1.card≠1 → q=(f,true)) (tgt₀ : ∀q∈D₀,q.1.card≠1 → q=(f,false))
    (in₁ : (f,true)∈D₁) (in₀ : (f,false)∈D₀) :
    ∃v∈f,∃b : Bool, ∀a,
      (interpreted f (decide (a v=b)) a C₁ → interpreted f (decide (a v=b)) a D₁) ∧
      (interpreted f (decide (a v=b)) a C₀ → interpreted f (decide (a v=b)) a D₀) := by
  let P := requiredBy C₁ D₁ f true
  let N := requiredBy C₀ D₀ f false
  have pos : ∀a,P.mem a → ans f a=true := required_by_weak one tgt₁
  have neg : ∀a,N.mem a → ans f a=false := required_by_weak zero tgt₀
  obtain ⟨w,mw⟩ := has
  have pick : ∃v∈f,∃b : Bool,(∀a,P.mem a → a v=b) ∧ (∀a,N.mem a → a v= !b) := by
    by_cases lp : ∃a,P.mem a
    · by_cases ln : ∃a,N.mem a
      · exact signed_separator P N f pos neg lp ln
      · obtain ⟨x,hx⟩ := lp
        exact ⟨w,mw,x w,fun a ha => weak_region_fixed P f pos mw ha hx,fun a h => (ln ⟨a,h⟩).elim⟩
    · by_cases ln : ∃a,N.mem a
      · obtain ⟨x,hx⟩ := ln
        exact ⟨w,mw,!x w,fun a h => (lp ⟨a,h⟩).elim,fun a ha => by
            simpa using weak_region_fixed N f neg mw ha hx⟩
      · exact ⟨w,mw,true,fun a h => (lp ⟨a,h⟩).elim,fun a h => (ln ⟨a,h⟩).elim⟩
  obtain ⟨v,m,b,hp,hn⟩ := pick
  refine ⟨v,m,b,fun a => ⟨weak_with_replacement non in₁ src₁ a _ (fun h => by simp [hp a h]),
    weak_with_replacement non in₀ src₀ a _ (fun h => ?_)⟩⟩
  cases eq : b <;> simp [hn a h,eq]

#print axioms weak_coordinate_if_nonempty
end PEqualNP.Outside.Astra178.PortalAffine


namespace PEqualNP.Outside.Astra178.HeavyComplement

open PEqualNP.ProofComplexity

def heavy {V : Type} [DecidableEq V] (C : LinClause V) : Finset (LinEq V) :=
  C.filter fun q => q.1.card ≠ 1

def light {V : Type} [DecidableEq V] (C : LinClause V) : Finset (LinEq V) :=
  C.filter fun q => q.1.card = 1

def tau {V : Type} [DecidableEq V] (C D : LinClause V) : LinClause V :=
  light C ∪ D

def tautological {V : Type} (C : LinClause V) : Prop :=
  ∀ a : V → Bool, LinClauseSat a C

def has_complement {V : Type} (Q : LinClause V) : Prop :=
  ∃ q ∈ Q, (q.1, !q.2) ∈ Q

theorem complementary_heavy_tautological {V : Type} [DecidableEq V]
    (C Q : LinClause V) (hQ : heavy C = Q)
    (q : LinEq V) (hq : q ∈ Q) (hopp : (q.1, !q.2) ∈ Q) :
    tautological C := by
  rcases q with ⟨support, bit⟩
  intro a
  have hqC : (support, bit) ∈ C := by
    rw [← hQ] at hq
    exact (Finset.mem_filter.mp hq).1
  have hoppC : (support, !bit) ∈ C := by
    rw [← hQ] at hopp
    exact (Finset.mem_filter.mp hopp).1
  have parity : LinEqSat a (support, bit) ∨ LinEqSat a (support, !bit) := by
    have odd_or_even : Odd {v ∈ support | a v = true}.card ∨
        ¬ Odd {v ∈ support | a v = true}.card := Classical.em _
    rcases odd_or_even with odd|even
    · cases bit <;> simp [LinEqSat, odd]
    · cases bit <;> simp [LinEqSat, even]
  rcases parity with sat|sat
  · exact ⟨(support, bit), hqC, sat⟩
  · exact ⟨(support, !bit), hoppC, sat⟩

theorem weak_from_complementary_heavy_tautological {V : Type} [DecidableEq V]
    (C D Q : LinClause V) (hQ : heavy C = Q)
    (q : LinEq V) (hq : q ∈ Q) (hopp : (q.1, !q.2) ∈ Q)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) :
    tautological D := by
  intro a
  exact weak a (complementary_heavy_tautological C Q hQ q hq hopp a)

theorem non_taut_weak_target_forces_complement_free
    {V : Type} [DecidableEq V] (C D Q : LinClause V)
    (hQ : heavy C = Q)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    (notTaut : ¬ tautological D) : ¬ has_complement Q := by
  rintro ⟨q, hq, hopp⟩
  exact notTaut (weak_from_complementary_heavy_tautological C D Q hQ q hq hopp weak)

theorem tau_sound_from_original
    {V : Type} [DecidableEq V] (C D Q : LinClause V) (hQ : heavy C = Q)
    (heavy_implies_D : ∀ q ∈ Q, ∀ a : V → Bool,
      LinEqSat a q → LinClauseSat a D) :
    ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a (tau C D) := by
  intro a hc
  obtain ⟨q, hq, sat⟩ := hc
  by_cases unit : q.1.card = 1
  · exact ⟨q, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, unit⟩), sat⟩
  · have hqQ : q ∈ Q := by
      rw [← hQ]
      exact Finset.mem_filter.mpr ⟨hq, unit⟩
    obtain ⟨p, hp, sp⟩ := heavy_implies_D q hqQ a sat
    exact ⟨p, Finset.mem_union_right _ hp, sp⟩

theorem weak_target_follows_each_heavy_literal
    {V : Type} [DecidableEq V] (C D Q : LinClause V) (hQ : heavy C = Q)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) :
    ∀ q ∈ Q, ∀ a : V → Bool, LinEqSat a q → LinClauseSat a D := by
  intro q hq a sat
  have hqC : q ∈ C := by
    rw [← hQ] at hq
    exact (Finset.mem_filter.mp hq).1
  exact weak a ⟨q, hqC, sat⟩

theorem tau_false_implies_original_false
    {V : Type} [DecidableEq V] (C D Q : LinClause V) (hQ : heavy C = Q)
    (heavy_implies_D : ∀ q ∈ Q, ∀ a : V → Bool,
      LinEqSat a q → LinClauseSat a D) :
    ∀ a : V → Bool, ¬ LinClauseSat a (tau C D) → ¬ LinClauseSat a C := by
  intro a ht hc
  obtain ⟨q, hq, sat⟩ := hc
  by_cases unit : q.1.card = 1
  · exact ht ⟨q, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, unit⟩), sat⟩
  · have hqQ : q ∈ Q := by
      rw [← hQ]
      exact Finset.mem_filter.mpr ⟨hq, unit⟩
    obtain ⟨p, hp, sp⟩ := heavy_implies_D q hqQ a sat
    exact ht ⟨p, Finset.mem_union_right _ hp, sp⟩

theorem original_false_and_D_false_implies_tau_false
    {V : Type} [DecidableEq V] (C D : LinClause V) :
    ∀ a : V → Bool, ¬ LinClauseSat a C → ¬ LinClauseSat a D →
      ¬ LinClauseSat a (tau C D) := by
  intro a hc hd ht
  rcases ht with ⟨q, hq, sat⟩
  rcases Finset.mem_union.mp hq with lightq|dq
  · exact hc ⟨q, (Finset.mem_filter.mp lightq).1, sat⟩
  · exact hd ⟨q, dq, sat⟩

theorem exceptional_weak_bad_tau
    {V : Type} [DecidableEq V] (C D : LinClause V)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) :
    ∀ a : V → Bool, ¬ LinClauseSat a D →
      ¬ LinClauseSat a (tau C D) := by
  intro a hd ht
  rcases ht with ⟨q, hq, sat⟩
  rcases Finset.mem_union.mp hq with lightq|dq
  · exact hd (weak a ⟨q, (Finset.mem_filter.mp lightq).1, sat⟩)
  · exact hd ⟨q, dq, sat⟩

theorem nonunit_resolution_forces_complementary_heavy
    {V : Type} [DecidableEq V]
    (C D Q : LinClause V) (f : Finset V)
    (hc : heavy C = ∅ ∨ heavy C = Q)
    (hd : heavy D = ∅ ∨ heavy D = Q)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (hn : f.card ≠ 1) :
    ∃ q ∈ Q, (q.1, !q.2) ∈ Q := by
  have hl : (f, false) ∈ heavy C := Finset.mem_filter.mpr ⟨left, hn⟩
  have hr : (f, true) ∈ heavy D := Finset.mem_filter.mpr ⟨right, hn⟩
  have hcQ : heavy C = Q := hc.resolve_left (by
    intro he
    rw [he] at hl
    simp at hl)
  have hdQ : heavy D = Q := hd.resolve_left (by
    intro he
    rw [he] at hr
    simp at hr)
  refine ⟨(f, false), ?_, ?_⟩
  · exact hcQ ▸ hl
  · exact hdQ ▸ hr

theorem complementary_free_tagged_resolution_is_unit
    {V : Type} [DecidableEq V]
    (C D Q : LinClause V) (f : Finset V)
    (hc : heavy C = ∅ ∨ heavy C = Q)
    (hd : heavy D = ∅ ∨ heavy D = Q)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (free : ¬ has_complement Q) : f.card = 1 := by
  by_contra hn
  exact free (nonunit_resolution_forces_complementary_heavy C D Q f hc hd left right hn)

theorem resolution_sound {V : Type} [DecidableEq V] {a : V → Bool}
    (C D : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (hc : LinClauseSat a C) (hd : LinClauseSat a D) :
    LinClauseSat a (C.erase (f, false) ∪ D.erase (f, true)) := by
  obtain ⟨q, hq, sq⟩ := hc
  obtain ⟨p, hp, sp⟩ := hd
  by_cases eq : q = (f, false)
  · have ne : p ≠ (f, true) := by
      rintro rfl
      subst q
      exact Bool.false_ne_true (sq.mp (sp.mpr rfl))
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne, hp⟩), sp⟩
  · exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq, hq⟩), sq⟩

theorem resolution_from_tautological_left_is_weakening
    {V : Type} [DecidableEq V] (C D : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (hc : tautological C) :
    ∀ a : V → Bool,
      LinClauseSat a D →
      LinClauseSat a (C.erase (f, false) ∪ D.erase (f, true)) := by
  intro a hd
  exact resolution_sound C D f left right (hc a) hd

theorem resolution_from_tautological_right_is_weakening
    {V : Type} [DecidableEq V] (C D : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (hd : tautological D) :
    ∀ a : V → Bool,
      LinClauseSat a C →
      LinClauseSat a (C.erase (f, false) ∪ D.erase (f, true)) := by
  intro a hc
  exact resolution_sound C D f left right hc (hd a)

def has_unit_complement {V : Type} [DecidableEq V] (C : LinClause V) : Prop :=
  ∃ f : Finset V, (f, false) ∈ C ∧ (f, true) ∈ C

theorem subsumption_implies_satisfaction
    {V : Type} [DecidableEq V] {C D : LinClause V} (h : C ⊆ D)
    (a : V → Bool) (hc : LinClauseSat a C) : LinClauseSat a D := by
  obtain ⟨q, hq, hs⟩ := hc
  exact ⟨q, h hq, hs⟩

theorem bad_region_subsumption
    {V : Type} [DecidableEq V] {C D : LinClause V} (h : C ⊆ D)
    (a : V → Bool) (hd : ¬ LinClauseSat a D) : ¬ LinClauseSat a C := by
  intro hc
  exact hd (subsumption_implies_satisfaction h a hc)

theorem complementary_units_make_clause_tautological
    {V : Type} [DecidableEq V] {C : LinClause V}
    (hc : has_unit_complement C) : tautological C := by
  obtain ⟨f, hf0, hf1⟩ := hc
  intro a
  by_cases odd : Odd {v ∈ f | a v = true}.card
  · exact ⟨(f, true), hf1, by simp [LinEqSat, odd]⟩
  · exact ⟨(f, false), hf0, by simp [LinEqSat, odd]⟩

theorem resolution_from_unit_tautology_left
    {V : Type} [DecidableEq V] (C D : LinClause V) (f g : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (g0 : (g, false) ∈ C) (g1 : (g, true) ∈ C) :
    tautological (C.erase (f, false) ∪ D.erase (f, true)) ∨
      D ⊆ C.erase (f, false) ∪ D.erase (f, true) := by
  by_cases fg : f = g
  · subst g
    right
    intro q hq
    by_cases eq : q = (f, true)
    · subst q
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, g1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq, hq⟩)
  · left
    apply complementary_units_make_clause_tautological
    refine ⟨g, ?_, ?_⟩
    · apply Finset.mem_union_left
      apply Finset.mem_erase.mpr
      refine ⟨?_, g0⟩
      intro eq
      apply fg
      exact (congrArg Prod.fst eq).symm
    · apply Finset.mem_union_left
      apply Finset.mem_erase.mpr
      refine ⟨?_, g1⟩
      intro eq
      apply fg
      exact (congrArg Prod.fst eq).symm

theorem resolution_from_unit_tautology_right
    {V : Type} [DecidableEq V] (C D : LinClause V) (f g : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (g0 : (g, false) ∈ D) (g1 : (g, true) ∈ D) :
    tautological (C.erase (f, false) ∪ D.erase (f, true)) ∨
      C ⊆ C.erase (f, false) ∪ D.erase (f, true) := by
  by_cases fg : f = g
  · subst g
    right
    intro q hq
    by_cases eq : q = (f, false)
    · subst q
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp, g0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq, hq⟩)
  · left
    apply complementary_units_make_clause_tautological
    refine ⟨g, ?_, ?_⟩
    · apply Finset.mem_union_right
      apply Finset.mem_erase.mpr
      refine ⟨?_, g0⟩
      intro eq
      apply fg
      exact (congrArg Prod.fst eq).symm
    · apply Finset.mem_union_right
      apply Finset.mem_erase.mpr
      refine ⟨?_, g1⟩
      intro eq
      apply fg
      exact (congrArg Prod.fst eq).symm

theorem resolution_false_left
    {V : Type} [DecidableEq V] (C D : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (a : V → Bool) (bad : ¬ LinClauseSat a (C.erase (f, false) ∪ D.erase (f, true)))
    (pivot_false : ¬ LinEqSat a (f, false)) : ¬ LinClauseSat a C := by
  intro hc
  obtain ⟨q, hq, sat⟩ := hc
  by_cases eq : q = (f, false)
  · exact pivot_false (eq ▸ sat)
  · exact bad ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq, hq⟩), sat⟩

theorem resolution_false_right
    {V : Type} [DecidableEq V] (C D : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (a : V → Bool) (bad : ¬ LinClauseSat a (C.erase (f, false) ∪ D.erase (f, true)))
    (pivot_true : ¬ LinEqSat a (f, true)) : ¬ LinClauseSat a D := by
  intro hd
  obtain ⟨q, hq, sat⟩ := hd
  by_cases eq : q = (f, true)
  · exact pivot_true (eq ▸ sat)
  · exact bad ⟨q, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq, hq⟩), sat⟩

theorem tau_resolution_false_left
    {V : Type} [DecidableEq V]
    (C B R T Q : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ B)
    (hR : R = C.erase (f, false) ∪ B.erase (f, true))
    (hQ : heavy R = Q)
    (heavy_implies_T : ∀ q ∈ Q, ∀ a : V → Bool,
      LinEqSat a q → LinClauseSat a T)
    (a : V → Bool) (bad : ¬ LinClauseSat a (tau R T))
    (pivot_false : ¬ LinEqSat a (f, false)) :
    ¬ LinClauseSat a (tau C T) := by
  have badT : ¬ LinClauseSat a T := by
    intro ht
    obtain ⟨p, hp, sp⟩ := ht
    exact bad ⟨p, Finset.mem_union_right _ hp, sp⟩
  have badR := tau_false_implies_original_false R T Q hQ heavy_implies_T a bad
  have badC : ¬ LinClauseSat a C := by
    rw [hR] at badR
    exact resolution_false_left C B f left right a badR pivot_false
  exact original_false_and_D_false_implies_tau_false C T a badC badT

theorem tau_resolution_false_right
    {V : Type} [DecidableEq V]
    (C B R T Q : LinClause V) (f : Finset V)
    (left : (f, false) ∈ C) (right : (f, true) ∈ B)
    (hR : R = C.erase (f, false) ∪ B.erase (f, true))
    (hQ : heavy R = Q)
    (heavy_implies_T : ∀ q ∈ Q, ∀ a : V → Bool,
      LinEqSat a q → LinClauseSat a T)
    (a : V → Bool) (bad : ¬ LinClauseSat a (tau R T))
    (pivot_true : ¬ LinEqSat a (f, true)) :
    ¬ LinClauseSat a (tau B T) := by
  have badT : ¬ LinClauseSat a T := by
    intro ht
    obtain ⟨p, hp, sp⟩ := ht
    exact bad ⟨p, Finset.mem_union_right _ hp, sp⟩
  have badR := tau_false_implies_original_false R T Q hQ heavy_implies_T a bad
  have badParent : ¬ LinClauseSat a B := by
    rw [hR] at badR
    exact resolution_false_right C B f left right a badR pivot_true
  exact original_false_and_D_false_implies_tau_false B T a badParent badT

end PEqualNP.Outside.Astra178.HeavyComplement
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount
open PEqualNP.Outside

private theorem compile_retained_rect {t : List (Action Var)} (ht : Traced raw t) :
    (∀ C D f, Action.res C D f ∈ t → ¬(universal C ∨ universal D) → ∃v,f={v}) → (∀ C∈t.map Action.output, RectRigid.rectangle (bad C)) → ∃ gs vs, Program gs vs ∧ vs.length = total t cost ∧ (∀ G∈gs, RectRigid.rectangle (bad G)) ∧ ∀ C ∈ t.map Action.output, Avail gs C := by
  classical
  induction ht with
  | nil => exact fun _ _ => ⟨[],[],.nil,rfl,by simp,by simp⟩
  | @cons e t _ rule input ih =>
    intro hypoth rectangles
    obtain ⟨gs,vs,pg,ln,oldRect,old⟩ := ih (fun C D f he => hypoth C D f (List.mem_cons_of_mem _ he)) (fun C h => rectangles C (List.mem_cons_of_mem _ h))
    have reuse (g : Guard) (avail : Avail gs g) : ∀ L ∈ g :: t.map Action.output, Avail gs L := by
      intro L h
      rcases List.mem_cons.mp h with rfl|h
      · exact avail
      · exact old L h
    cases e with
    | ax C =>
      refine ⟨gs,vs,pg,by simpa [total,cost] using ln,oldRect,reuse C ?_⟩
      rcases raw_types C rule with row|coll
      · exact ⟨C,Or.inl row,fun _ h => h⟩
      · refine ⟨linOfClause (pigeon 0),Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
        exact fun d hc => (hc (coll_true coll d)).elim
    | weak C D =>
      obtain ⟨A,reg,covered⟩ := old C (input C (by simp [Action.inputs]))
      refine ⟨gs,vs,pg,by simpa [total,cost] using ln,oldRect,reuse D ⟨A,reg,?_⟩⟩
      exact fun d hd => covered d (fun hc => hd (rule (assignment d) hc))
    | res C D f =>
      obtain ⟨A,ra,ca⟩ := old C (input C (by simp [Action.inputs]))
      obtain ⟨B,rb,cb⟩ := old D (input D (by simp [Action.inputs]))
      let G := C.erase (f,false) ∪ D.erase (f,true)
      by_cases zs : universal C ∨ universal D
      · refine ⟨gs,vs,pg,by simpa [total,cost,zs] using ln,oldRect,reuse G ?_⟩
        rcases zs with z|z
        · exact ⟨B,rb,fun d h => cb d (fun sat => h (resolution_sound ⟨f,rule.1,rule.2,rfl⟩ (z d) sat))⟩
        · exact ⟨A,ra,fun d h => ca d (fun sat => h (resolution_sound ⟨f,rule.1,rule.2,rfl⟩ sat (z d)))⟩
      · obtain ⟨v,hv⟩ := hypoth C D f (List.mem_cons_self ..) zs
        have lft (d : Input) (h : bad G d) (bit : test f d) : bad A d := by
          apply ca d
          rintro ⟨q,m,v⟩
          have ne : q ≠ (f,false) := by
            rintro rfl
            exact Bool.false_ne_true (v.mp bit)
          exact h ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩),v⟩
        have rgt (d : Input) (h : bad G d) (bit : ¬test f d) : bad B d := by
          apply cb d
          rintro ⟨q,m,v⟩
          have ne : q ≠ (f,true) := by
            rintro rfl
            exact bit (v.mpr rfl)
          exact h ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,m⟩),v⟩
        refine ⟨G::gs,v::vs,.query v pg ra rb (hv ▸ lft) (hv ▸ rgt),by simpa [total,cost,zs,Nat.add_comm] using congrArg Nat.succ ln,?_,?_⟩
        · intro U hu
          rcases List.mem_cons.mp hu with rfl|old
          · exact rectangles _ (List.mem_cons_self ..)
          · exact oldRect _ old
        · intro L h
          rcases List.mem_cons.mp h with eq|mem
          · exact ⟨G,Or.inr (List.mem_cons_self ..),by cases eq; exact fun _ h => h⟩
          · exact lift_avail (old _ mem)


private theorem compile_rect {t : List (Action Var)} (ht : Traced raw t)
    (sim : ∀e∈t,simple e) (shapes : ∀C∈t.map Action.output,RectRigid.rectangle (bad C)) :
    ∃gs vs,Program gs vs ∧ vs.length=total t cost ∧ (∀G∈gs,RectRigid.rectangle (bad G)) ∧
      ∀C∈t.map Action.output,Avail gs C :=
  compile_retained_rect ht (fun C D f m _ => sim (.res C D f) m) shapes

private def ordinary (C : Guard) : Prop := ∀ q∈C, q.1.card=1

private theorem no_weak_ordinary {t : List (Action Var)} (ht : Traced raw t) :
    total t Action.weakCost = 0 →
    (∀ e∈t, simple e) ∧ ∀ C∈t.map Action.output, ordinary C := by
  induction ht with
  | nil => simp
  | @cons e tail _ rule prev ih =>
    intro zero
    change e.weakCost + total tail Action.weakCost = 0 at zero
    obtain ⟨sim,reg⟩ := ih (by omega)
    have each : simple e ∧ ordinary e.output := by
      cases e with
      | ax C => exact ⟨trivial, raw_no_nonsingleton C rule⟩
      | weak C D => simp [Action.weakCost] at zero
      | res C D f =>
        have left := reg C (prev C (by simp [Action.inputs]))
        have right := reg D (prev D (by simp [Action.inputs]))
        have size := left (f,false) rule.1
        obtain ⟨v,eq⟩ := Finset.card_eq_one.mp size
        refine ⟨⟨v,eq⟩,?_⟩
        intro lit mem
        rcases Finset.mem_union.mp mem with m|m
        · exact left lit (Finset.mem_of_mem_erase m)
        · exact right lit (Finset.mem_of_mem_erase m)
    constructor
    · intro a h
      rcases List.mem_cons.mp h with rfl|m
      · exact each.1
      · exact sim a m
    · intro C h
      rcases List.mem_cons.mp h with rfl|m
      · exact each.2
      · exact reg C m

private theorem singleton_eq (a : Var → Bool) (x : Var) (b : Bool) :
    LinEqSat a (({x} : Finset Var),b) ↔ a x=b := by
  unfold LinEqSat
  cases h : a x <;> cases b <;> simp [Finset.filter_singleton,h]

private theorem bad_rectangle (C : Guard) (ord : ordinary C) : RectRigid.rectangle (bad C) := by
  intro a b na nb h sat
  obtain ⟨⟨f,side⟩,m,eq⟩ := sat
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (ord (f,side) m)
  have bit := (singleton_eq _ _ _).mp eq
  by_cases same : x.2=h
  · apply nb
    refine ⟨_,m,(singleton_eq _ _ _).mpr ?_⟩
    simpa [assignment,same] using bit
  · apply na
    refine ⟨_,m,(singleton_eq _ _ _).mpr ?_⟩
    simpa [assignment,Function.update_of_ne same] using bit

private theorem missing_row {C : Guard} (row : C∈rows) :
    ∃ i, ∀ d, bad C d → RectRigid.leaf i d := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
  refine ⟨i,?_⟩
  intro d no h eq
  apply no
  apply (lin_clause_sat' _ _).mpr
  refine ⟨((i,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,?_⟩
  simp [assignment,eq]

private theorem paired_guard {gs vs} (pg : Program gs vs) :
    ∀ G∈gs, ∃ w, (w,G)∈vs.zip gs := by
  induction pg with
  | nil => simp
  | @query gs A B G vs v pg left right one zero ih =>
    intro C mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨v,List.mem_cons_self ..⟩
    · obtain ⟨w,hw⟩ := ih C old
      exact ⟨w,List.mem_cons_of_mem _ hw⟩

private theorem zip_cell {vs : List Var} {gs : List Guard} {v : Var} {C : Guard}
    (m : (v,C)∈vs.zip gs) : v∈vs := by
  induction vs generalizing gs with
  | nil => simp at m
  | cons w vs ih =>
    cases gs with
    | nil => simp at m
    | cons D gs =>
      rcases List.mem_cons.mp m with eq|m
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq))
      · exact List.mem_cons_of_mem _ (ih m)

private theorem tight_guards {gs vs} (pg : Program gs vs) (o : Fin 4 → Fin 5) :
    vs.Nodup → (∀ w∈vs, w.1≠o w.2) →
    (∀ C∈gs, RectRigid.rectangle (bad C)) →
    (∀ w C, (w,C)∈vs.zip gs → ∀ d, RectRigid.mandatory o w d → bad C d) →
    ∀ w C, (w,C)∈vs.zip gs → ∀ d, bad C d → RectRigid.aligned o w d := by
  induction pg with
  | nil => simp
  | @query gs A B G vs v pg left right one zero ih =>
    intro nd excluded rect required
    have tail := ih nd.tail (fun w h => excluded w (List.mem_cons_of_mem _ h))
      (fun C h => rect C (List.mem_cons_of_mem _ h))
      (fun w C h => required w C (List.mem_cons_of_mem _ h))
    have target (C : Guard) (h : Reg gs C) : RectRigid.targets o v (bad C) := by
      rcases h with row|m
      · exact Or.inl (missing_row row)
      · obtain ⟨w,hw⟩ := paired_guard pg C m
        have mem := zip_cell hw
        exact Or.inr ⟨w,fun eq => nd.notMem (eq ▸ mem),excluded w (List.mem_cons_of_mem _ mem),tail w C hw⟩
    intro w C m
    rcases List.mem_cons.mp m with eq|m
    · cases eq
      refine RectRigid.rigid_gate o v (bad G) (bad A) (bad B) (excluded _ (List.mem_cons_self ..))
        (rect _ (List.mem_cons_self ..)) (required _ _ (List.mem_cons_self ..)) ?_ ?_ (target A left) (target B right)
      · intro d hd bit
        exact one d hd ((unit_bit d v).mpr (by simp [assignment,bit]))
      · intro d hd bit
        exact zero d hd (fun h => bit (by simpa [assignment] using (unit_bit d v).mp h))
    · exact tail w C m

private theorem dup_short (vs : List Var) (bad : ¬vs.Nodup) : vs.toFinset.card<vs.length := by
  induction vs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases m : x∈xs
    · have c := List.toFinset_card_le xs
      simpa [List.toFinset_cons,m] using Nat.lt_succ_of_le c
    · have n : ¬xs.Nodup := fun h => bad (List.nodup_cons.mpr ⟨m,h⟩)
      simpa [List.toFinset_cons,m] using Nat.succ_lt_succ (ih n)

private theorem hitsQueries {gs vs} (pg : Program gs vs) (start : Avail gs ∅) :
    ∀ w : Crit, ¬Disjoint (critEdge w) vs.toFinset := by
  classical
  obtain ⟨C,reg,admit⟩ := start
  have allbad (d : Input) : bad C d := admit d (by simp [bad,LinClauseSat])
  have no (w : Crit) : ¬Disjoint (critEdge w) vs.toFinset := by
    intro dis
    have agree (v) (hv : v∈vs) : test {v} (pairLeft w) ↔ test {v} (pairRight w) := by
      rw [unit_bit,unit_bit,pair_cells w v (fun mem => Finset.disjoint_left.mp dis mem (List.mem_toFinset.mpr hv))]
    obtain ⟨A,ha,hl,hr⟩ := terminal_pair pg _ _ agree C reg (allbad _) (allbad _)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rcases pair_rows w i with l|r
    · exact hl ((lin_clause_sat' _ _).mpr l)
    · exact hr ((lin_clause_sat' _ _).mpr r)
  exact no

private theorem tight_inventory (vs : List Var) (short : vs.length≤16)
    (hit : ∀ w : Crit, ¬Disjoint (critEdge w) vs.toFinset) :
    vs.Nodup ∧ ∃ o : Fin 4 → Fin 5, ∀ h b, (b,h)∈vs ↔ b≠o h := by
  classical
  let T := vs.toFinset
  let M := (Finset.univ : Finset Var) \ T
  have pair_coverage : ∀ (h : Fin 4) (a b : Fin 5), a≠b → ∃ w : Crit, critEdge w={(a,h),(b,h)} := by decide
  have unique (x y : Var) (hx : x∈M) (hy : y∈M) (eq : x.2=y.2) : x=y := by
    obtain ⟨a,h⟩ := x
    obtain ⟨b,k⟩ := y
    change h=k at eq
    subst k
    by_contra different
    have ne : a≠b := fun e => different (e ▸ rfl)
    obtain ⟨w,ew⟩ := pair_coverage h a b ne
    apply hit w
    rw [ew]
    refine Finset.disjoint_left.mpr ?_
    intro z hz mem
    rcases Finset.mem_insert.mp hz with eq|sing
    · exact (Finset.mem_sdiff.mp hx).2 (eq ▸ mem)
    · have eq := Finset.mem_singleton.mp sing
      exact (Finset.mem_sdiff.mp hy).2 (eq ▸ mem)
  have inj : Set.InjOn Prod.snd (↑M : Set Var) := fun x hx y hy eq => unique x y hx hy eq
  have same : (M.image Prod.snd).card=M.card := Finset.card_image_of_injOn inj
  have maxFour : (M.image Prod.snd).card≤4 := (Finset.card_le_univ _)
  have totalM : M.card+T.card=20 := by
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    simpa [M] using eq
  have tc : T.card≤vs.length := List.toFinset_card_le vs
  have cardM : (M.image Prod.snd).card=4 := by omega
  have all : M.image Prod.snd=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [cardM])
  have exists' (h : Fin 4) : ∃ b : Fin 5, (b,h)∈M := by
    have mem : h∈M.image Prod.snd := all ▸ Finset.mem_univ _
    obtain ⟨⟨b,k⟩,inside,eq⟩ := Finset.mem_image.mp mem
    exact ⟨b,eq ▸ inside⟩
  choose o ho using exists'
  have nd : vs.Nodup := by
    by_contra duplicate
    have strict := dup_short vs duplicate
    change T.card<vs.length at strict
    omega
  refine ⟨nd,o,?_⟩
  intro h b
  constructor
  · intro m eq
    subst b
    exact (Finset.mem_sdiff.mp (ho h)).2 (List.mem_toFinset.mpr m)
  · intro ne
    by_contra missing
    have mem : (b,h)∈M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun a => missing (List.mem_toFinset.mp a)⟩
    exact ne (congrArg Prod.fst (unique _ _ mem (ho h) rfl))

def MandatoryBridge : Prop := ∀ {gs : List Guard} {vs : List Var}, Program gs vs → vs.Nodup →
  ∀ o : Fin 4 → Fin 5, (∀ h b, (b,h)∈vs ↔ b≠o h) → Avail gs ∅ →
  (∀ G∈gs, RectRigid.rectangle (bad G)) →
  ∀ v G, (v,G)∈vs.zip gs → ∀ d, RectRigid.mandatory o v d → bad G d

theorem rectangular_budget_of_bridge (bridge : MandatoryBridge) {t : List (Action Var)}
    (ht : Traced raw t) (empty : (∅ : Guard)∈t.map Action.output)
    (sim : ∀ e∈t, simple e) (rects : ∀ C∈t.map Action.output, RectRigid.rectangle (bad C)) :
    102+total t Action.weakCost≤t.length := by
  classical
  by_contra! short
  obtain ⟨gs,vs,pg,len,rect,avail⟩ := compile_rect ht sim rects
  have start := avail ∅ empty
  have ax := (Finset.card_le_card (all_ax ht empty essential)).trans (collect_card_le axSet t)
  rw [raw_card] at ax
  have paidFor := pay_for_collision_axioms ht empty
  have charges := charge t
  have cap : vs.length≤16 := by omega
  obtain ⟨nd,o,absent⟩ := tight_inventory vs cap (hitsQueries pg start)
  have must := bridge pg nd o absent start rect
  have aligned := tight_guards pg o nd (fun v m => (absent v.2 v.1).mp m) rect must
  obtain ⟨G,whereG,whole⟩ := start
  have covers (d : Input) : bad G d := whole d (by simp [bad,LinClauseSat])
  rcases whereG with row|mem
  · obtain ⟨i,l⟩ := missing_row row
    exact l (fun _ => i) (covers _) 0 rfl
  · obtain ⟨v,hv⟩ := paired_guard pg G mem
    have other : ∀ h : Fin 4, ∃ k : Fin 4, k≠h := by decide
    obtain ⟨k,ne⟩ := other v.2
    exact aligned v G hv (fun _ => v.1) (covers _) k ne (Or.inl rfl)

theorem ordinary_at_least_102_of_bridge (bridge : MandatoryBridge) {t : List (Action Var)}
    (ht : Traced raw t) (empty : (∅ : Guard)∈t.map Action.output)
    (weak : total t Action.weakCost=0) : 102≤t.length := by
  obtain ⟨sim,reg⟩ := no_weak_ordinary ht weak
  simpa [weak] using rectangular_budget_of_bridge bridge ht empty sim
    (fun C hc => bad_rectangle C (reg C hc))

#print axioms ordinary_at_least_102_of_bridge

private def heavy (C : Guard) : Guard := C.filter fun q => q.1.card≠1

private theorem heavy_clear (C : Guard) : heavy C=∅ ↔ ordinary C := by
  classical
  constructor
  · intro clear q m
    by_contra n
    have h : q∈heavy C := Finset.mem_filter.mpr ⟨m,n⟩
    simp [clear] at h
  · intro o
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q m
    obtain ⟨m,n⟩ := Finset.mem_filter.mp m
    exact n (o q m)

private theorem heavy_resolution (C D Q : Guard) (f : Finset Var)
    (rule : (Action.res C D f).sound raw)
    (hc : heavy C=∅ ∨ heavy C=Q) (hd : heavy D=∅ ∨ heavy D=Q) :
    heavy (Action.res C D f).output=heavy C ∪ heavy D := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨m,n⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_union.mp m with l|r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase l,n⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase r,n⟩)
  · intro h
    rcases Finset.mem_union.mp h with l|r
    · obtain ⟨m,n⟩ := Finset.mem_filter.mp l
      apply Finset.mem_filter.mpr
      refine ⟨?_,n⟩
      by_cases eq : q=(f,false)
      · subst q
        have r : (f,true)∈heavy D := Finset.mem_filter.mpr ⟨rule.2,n⟩
        have cQ : heavy C=Q := hc.resolve_left (fun e => by simpa [e] using l)
        have dQ : heavy D=Q := hd.resolve_left (fun e => by simpa [e] using r)
        have d : (f,false)∈heavy D := (dQ.trans cQ.symm) ▸ l
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp,(Finset.mem_filter.mp d).1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,m⟩)
    · obtain ⟨m,n⟩ := Finset.mem_filter.mp r
      apply Finset.mem_filter.mpr
      refine ⟨?_,n⟩
      by_cases eq : q=(f,true)
      · subst q
        have l : (f,false)∈heavy C := Finset.mem_filter.mpr ⟨rule.1,n⟩
        have cQ : heavy C=Q := hc.resolve_left (fun e => by simpa [e] using l)
        have dQ : heavy D=Q := hd.resolve_left (fun e => by simpa [e] using r)
        have c : (f,true)∈heavy C := (cQ.trans dQ.symm) ▸ r
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,(Finset.mem_filter.mp c).1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,m⟩)

private theorem one_weak_subtrace {t : List (Action Var)} (ht : Traced raw t)
    (small : total t Action.weakCost≤1) :
    ∃ (Q : Guard) (u : List (Action Var)), Traced raw u ∧
      (∀ C∈t.map Action.output, heavy C=∅ ∨ heavy C=Q) ∧
      (∀ C∈t.map Action.output, ordinary C → C∈u.map Action.output) ∧
      (∀ e∈u, simple e ∧ ordinary e.output) ∧
      u.length+total t Action.weakCost≤t.length+total u Action.weakCost := by
  classical
  induction ht with
  | nil => exact ⟨∅,[],.nil,by simp,by simp,by simp,by simp [total]⟩
  | @cons e t old rule uses ih =>
    change e.weakCost+total t Action.weakCost≤1 at small
    obtain ⟨Q,u,ut,tags,kept,regular,budget⟩ := ih (by omega)
    have push (P : Guard) (oldTag : ∀ C∈t.map Action.output, heavy C=∅ ∨ heavy C=P)
        (headTag : heavy e.output=∅ ∨ heavy e.output=P)
        (parents : ordinary e.output → ∀ C∈e.inputs, ordinary C)
        (unit : ordinary e.output → simple e) :
        ∃ (T : Guard) (v : List (Action Var)), Traced raw v ∧
        (∀ C∈(e::t).map Action.output, heavy C=∅ ∨ heavy C=T) ∧
        (∀ C∈(e::t).map Action.output, ordinary C → C∈v.map Action.output) ∧
        (∀ a∈v, simple a ∧ ordinary a.output) ∧
        v.length+total (e::t) Action.weakCost≤(e::t).length+total v Action.weakCost := by
      have tagged (C) (m : C∈(e::t).map Action.output) : heavy C=∅ ∨ heavy C=P := by
        rcases List.mem_cons.mp m with rfl|h
        · exact headTag
        · exact oldTag _ h
      by_cases o : ordinary e.output
      · refine ⟨P,e::u,.cons ut rule (fun C m => kept C (uses C m) (parents o C m)),tagged,?_,?_,?_⟩
        · intro C m co
          rcases List.mem_cons.mp m with rfl|h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (kept C h co)
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|m
          · exact ⟨unit o,o⟩
          · exact regular _ m
        · change u.length+1+(e.weakCost+total t Action.weakCost)≤t.length+1+(e.weakCost+total u Action.weakCost)
          omega
      · refine ⟨P,u,ut,tagged,?_,regular,?_⟩
        · intro C m co
          rcases List.mem_cons.mp m with rfl|h
          · exact (o co).elim
          · exact kept C h co
        · have ec : e.weakCost≤1 := by cases e <;> simp [Action.weakCost]
          change u.length+(e.weakCost+total t Action.weakCost)≤t.length+1+total u Action.weakCost
          omega
    cases e with
    | ax C =>
      exact push Q tags (Or.inl ((heavy_clear _).mpr (raw_no_nonsingleton C rule)))
        (by simp [Action.inputs]) (fun _ => trivial)
    | weak C D =>
      have zero : total t Action.weakCost=0 := by change 1+total t Action.weakCost≤1 at small; omega
      obtain ⟨_,all⟩ := no_weak_ordinary old zero
      exact push (heavy D) (fun A h => Or.inl ((heavy_clear _).mpr (all A h))) (Or.inr rfl)
        (fun _ A m => all A (uses A m)) (fun _ => trivial)
    | res C D f =>
      have cm := uses C (by simp [Action.inputs])
      have dm := uses D (by simp [Action.inputs])
      have tc := tags C cm
      have td := tags D dm
      have union := heavy_resolution C D Q f rule tc td
      have parents (o : ordinary (Action.res C D f).output) :
          ordinary C ∧ ordinary D := by
        have e := (heavy_clear _).mpr o
        rw [union] at e
        obtain ⟨l,r⟩ := Finset.union_eq_empty.mp e
        exact ⟨(heavy_clear _).mp l,(heavy_clear _).mp r⟩
      apply push Q tags
      · rw [union]
        rcases tc with l|l <;> rcases td with r|r <;> simp [l,r]
      · intro o A m
        rcases (show A=C ∨ A=D by simpa [Action.inputs] using m) with rfl|rfl
        · exact (parents o).1
        · exact (parents o).2
      · intro o
        exact Finset.card_eq_one.mp ((parents o).1 (f,false) rule.1)

theorem one_weak_102_of_bridge (bridge : MandatoryBridge) {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤1) :
    102 + total t Action.weakCost ≤ t.length := by
  obtain ⟨_,u,hu,_,keep,regular,budget⟩ := one_weak_subtrace ht few
  have zero := keep ∅ empty (by simp [ordinary])
  have lower := rectangular_budget_of_bridge bridge hu zero (fun e he => (regular e he).1)
    (fun C m => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      exact bad_rectangle _ (regular a ha).2)
  omega

#print axioms one_weak_102_of_bridge

open PEqualNP.Outside.RectangleSearch

private def initialLeaves : List (Input→Prop) := List.ofFn fun i : Fin 5 => absent i
private def remainingPool (gs : List Guard) : List (Input→Prop) := gs.map bad ++ initialLeaves

private theorem inPool {gs : List Guard} {C : Guard} (reg : Reg gs C) :
    ∃ G∈remainingPool gs, ∀ d, bad C d → G d := by
  rcases reg with row|old
  · obtain ⟨i,miss⟩ := missing_row row
    exact ⟨absent i,List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)),miss⟩
  · exact ⟨bad C,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨C,old,rfl⟩)),fun _ h => h⟩

private theorem program_schedule {gs vs} (pg : Program gs vs)
    (shapes : ∀ G∈gs, rect (bad G)) :
    ∀ ks, Solves rect asks (remainingPool gs) ks →
          Solves rect asks initialLeaves (vs.reverse ++ ks) := by
  induction pg with
  | nil => intro ks ok; exact ok
  | @query gs A B G vs v p left right yes no ih =>
    intro ks smaller
    obtain ⟨U,oldU,coverU⟩ := inPool left
    obtain ⟨V,oldV,coverV⟩ := inPool right
    have current : Solves rect asks (remainingPool gs) (v::ks) :=
      Solves.use v oldU oldV (shapes G (List.mem_cons_self ..))
        (fun d hd bit => coverU d (yes d hd ((unit_bit d v).mpr (by simpa [assignment,asks] using bit))))
        (fun d hd nbit => coverV d (no d hd (fun h => nbit (by simpa [assignment,asks] using (unit_bit d v).mp h))))
        smaller
    simpa using ih (fun C m => shapes C (List.mem_cons_of_mem _ m)) (v::ks) current

theorem retained_rectangular_restriction_game {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output)
    (sim : ∀ C D f,Action.res C D f∈t → ¬(universal C ∨ universal D) → ∃v,f={v})
    (shape : ∀ C∈t.map Action.output, RectRigid.rectangle (bad C)) :
    ∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨gs,vs,pg,len,rects,available⟩ := compile_retained_rect trace sim shape
  obtain ⟨C,reg,all⟩ := available ∅ empty
  obtain ⟨G,m,covered⟩ := inPool reg
  have solved : Solves rect asks (remainingPool gs) [] :=
    .done m (fun d => covered d (all d (by simp [bad,LinClauseSat])))
  have count := (Finset.card_le_card (all_ax trace empty essential)).trans (collect_card_le axSet t)
  rw [raw_card] at count
  have paid := pay_for_collision_axioms trace empty
  have budget := charge t
  refine ⟨vs.reverse,by rw [List.length_reverse]; omega,?_⟩
  simpa [initialLeaves] using program_schedule pg rects [] solved

theorem rectangular_restriction_game {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output)
    (sim : ∀e∈t,simple e) (shape : ∀C∈t.map Action.output,RectRigid.rectangle (bad C)) :
    ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs :=
  retained_rectangular_restriction_game trace empty (fun C D f m _ => sim (.res C D f) m) shape

theorem one_weak_restriction_game {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤1) :
    ∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨_,u,hu,_,keep,regular,budget⟩ := one_weak_subtrace trace few
  have zero := keep ∅ empty (by simp [ordinary])
  have rects (C) (m : C∈u.map Action.output) : RectRigid.rectangle (bad C) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact bad_rectangle _ (regular a ha).2
  obtain ⟨vs,len,game⟩ := rectangular_restriction_game hu zero (fun e h => (regular e h).1) rects
  exact ⟨vs,by omega,game⟩

theorem ordinary_restriction_game {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (weak : total t Action.weakCost=0) :
    ∃ vs : List Var, 85+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  simpa [weak] using one_weak_restriction_game trace empty (by omega)

#print axioms ordinary_restriction_game
#print axioms one_weak_restriction_game

theorem one_weak_from_three_holes
    (small : ∀ v : List LittleCell, Solves rect asks
      (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) v → 10≤v.length)
    {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤1) :
    103+total t Action.weakCost≤t.length := by
  obtain ⟨vs,len,ok⟩ := one_weak_restriction_game trace empty few
  have bycut (c : BigCell) : 10≤RestrictionBudgets.kept vs c := by
    have h := small _ (restrict_missing c vs ok)
    rw [project_length] at h
    exact h
  have bound := RestrictionBudgets.eighteen_queries vs bycut
  omega

#print axioms one_weak_from_three_holes

private def hasColour (a : Finset Var→Bool) (C : Guard) : Prop :=
  ∃ q∈C, q.1.card≠1 ∧ a q.1=q.2

private theorem colour_not_ordinary {a : Finset Var→Bool} {C : Guard} (tag : hasColour a C) : ¬ordinary C := by
  obtain ⟨q,m,n,_⟩ := tag
  exact fun reg => n (reg q m)

private theorem colour_resolution (a : Finset Var→Bool) (C D : Guard) (f : Finset Var)
    (rule : (Action.res C D f).sound raw) (lc : ordinary C ∨ hasColour a C)
    (rd : ordinary D ∨ hasColour a D) :
    (ordinary C ∧ ordinary D ∧ simple (Action.res C D f) ∧ ordinary (Action.res C D f).output) ∨
      hasColour a (Action.res C D f).output := by
  classical
  have fromL (tag : hasColour a C) (keep : ∀q, q.1.card≠1 → a q.1=q.2 → q≠(f,false)) :
      hasColour a (Action.res C D f).output := by
    obtain ⟨q,m,n,s⟩ := tag
    exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨keep q n s,m⟩),n,s⟩
  have fromR (tag : hasColour a D) (keep : ∀q, q.1.card≠1 → a q.1=q.2 → q≠(f,true)) :
      hasColour a (Action.res C D f).output := by
    obtain ⟨q,m,n,s⟩ := tag
    exact ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep q n s,m⟩),n,s⟩
  by_cases one : f.card=1
  · rcases lc with c|l
    · rcases rd with d|r
      · refine Or.inl ⟨c,d,Finset.card_eq_one.mp one,?_⟩
        intro q qm
        rcases Finset.mem_union.mp qm with l|r
        · exact c q (Finset.mem_of_mem_erase l)
        · exact d q (Finset.mem_of_mem_erase r)
      · exact Or.inr (fromR r (by rintro q n s rfl; exact n one))
    · exact Or.inr (fromL l (by rintro q n s rfl; exact n one))
  · have cl := lc.resolve_left (fun reg => one (reg _ rule.1))
    have dr := rd.resolve_left (fun reg => one (reg _ rule.2))
    cases b : a f with
    | false => exact Or.inr (fromR dr (by rintro q n s rfl; simp [b] at s))
    | true => exact Or.inr (fromL cl (by rintro q n s rfl; simp [b] at s))

private def permittedWeak (a : Finset Var→Bool) : Action Var → Prop
  | .weak C D => (ordinary D → ordinary C) ∧ (ordinary D ∨ hasColour a D)
  | _ => True

private theorem colour_trim (a : Finset Var→Bool) {t : List (Action Var)} (ht : Traced raw t)
    (weak : ∀e∈t,permittedWeak a e) :
    ∃ u : List (Action Var), Traced raw u ∧ (∀C∈t.map Action.output, ordinary C ∨ hasColour a C) ∧
      (∀C∈t.map Action.output, ordinary C → C∈u.map Action.output) ∧
      (∀e∈u, simple e ∧ ordinary e.output) ∧
      u.length+total t Action.weakCost≤t.length+total u Action.weakCost := by
  classical
  induction ht with
  | nil => exact ⟨[],.nil,by simp,by simp,by simp,by simp [total]⟩
  | @cons e t old rule uses ih =>
    obtain ⟨u,ut,tags,kept,regular,budget⟩ := ih (fun x m => weak x (List.mem_cons_of_mem _ m))
    have localStep : (ordinary e.output ∧ simple e ∧ ∀ C∈e.inputs,ordinary C) ∨ hasColour a e.output := by
      cases e with
      | ax C => exact Or.inl ⟨raw_no_nonsingleton C rule,trivial,by simp [Action.inputs]⟩
      | weak C D =>
        obtain ⟨source,reg|colored⟩ := weak (.weak C D) (List.mem_cons_self ..)
        · exact Or.inl ⟨reg,trivial,by simpa [Action.inputs] using source reg⟩
        · exact Or.inr colored
      | res C D f =>
        rcases colour_resolution a C D f rule (tags C (uses C (by simp [Action.inputs])))
          (tags D (uses D (by simp [Action.inputs]))) with ⟨c,d,unit,out⟩|tag
        · exact Or.inl ⟨out,unit,by simpa [Action.inputs] using And.intro c d⟩
        · exact Or.inr tag
    rcases localStep with ⟨ord,unit,parents⟩|tag
    · refine ⟨e::u,.cons ut rule (fun C m => kept C (uses C m) (parents C m)),?_,?_,?_,?_⟩
      · intro C m
        rcases List.mem_cons.mp m with rfl|m
        · exact Or.inl ord
        · exact tags C m
      · intro C m reg
        rcases List.mem_cons.mp m with rfl|m
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (kept C m reg)
      · intro x xm
        rcases List.mem_cons.mp xm with rfl|xm
        · exact ⟨unit,ord⟩
        · exact regular x xm
      · change u.length+1+(e.weakCost+total t Action.weakCost)≤t.length+1+(e.weakCost+total u Action.weakCost)
        omega
    · refine ⟨u,ut,?_,?_,regular,?_⟩
      · intro C m
        rcases List.mem_cons.mp m with rfl|m
        · exact Or.inr tag
        · exact tags C m
      · intro C m reg
        rcases List.mem_cons.mp m with rfl|m
        · exact (colour_not_ordinary tag reg).elim
        · exact kept C m reg
      · have ec : e.weakCost≤1 := by cases e <;> simp [Action.weakCost]
        change u.length+(e.weakCost+total t Action.weakCost)≤t.length+1+total u Action.weakCost
        omega

theorem heavy_colour_restriction_game (alpha : Finset Var→Bool)
    {t : List (Action Var)} (trace : Traced raw t) (empty : (∅ : Guard)∈t.map Action.output)
    (weak : ∀e∈t,permittedWeak alpha e) :
    ∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨u,hu,_,keep,regular,budget⟩ := colour_trim alpha trace weak
  have zero := keep ∅ empty (by simp [ordinary])
  have rects (C) (m : C∈u.map Action.output) : RectRigid.rectangle (bad C) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact bad_rectangle _ (regular a ha).2
  obtain ⟨vs,len,game⟩ := rectangular_restriction_game hu zero (fun a m => (regular a m).1) rects
  exact ⟨vs,by omega,game⟩

theorem only_opposite_pair (Q R : Guard) (q : Q.Nonempty) (r : R.Nonempty)
    (clash : ¬∃ a : Finset Var→Bool, (∃l∈Q,a l.1=l.2) ∧ (∃m∈R,a m.1=m.2)) :
    ∃ f b, Q={(f,b)} ∧ R={(f,!b)} := by
  classical
  obtain ⟨l,hl⟩ := q
  obtain ⟨m,hm⟩ := r
  have conflict (x) (hx : x∈Q) (y) (hy : y∈R) : x.1=y.1 ∧ x.2≠y.2 := by
    have same : x.1=y.1 := by
      by_contra ne
      apply clash
      exact ⟨fun f => if f=x.1 then x.2 else y.2,⟨x,hx,by simp⟩,⟨y,hy,by simp [Ne.symm ne]⟩⟩
    exact ⟨same,fun eq => clash ⟨fun _ => x.2,⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩⟩
  have unique (x y z : Bool) (u : x≠z) (v : y≠z) : x=y := by cases x <;> cases y <;> cases z <;> simp_all
  have flip (x y : Bool) (h : x≠y) : y= !x := by cases x <;> cases y <;> simp_all
  have opposite := conflict l hl m hm
  refine ⟨l.1,l.2,?_,?_⟩
  · ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      have h := conflict x hx m hm
      exact Prod.ext (h.1.trans opposite.1.symm) (unique _ _ _ h.2 opposite.2)
    · rintro rfl
      exact hl
  · ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      have h := conflict l hl x hx
      exact Prod.ext h.1.symm (flip _ _ h.2)
    · intro eq
      have me : m=(l.1,!l.2) := Prod.ext opposite.1.symm (flip _ _ opposite.2)
      exact (eq.trans me.symm) ▸ hm

#print axioms heavy_colour_restriction_game
#print axioms only_opposite_pair

private theorem single_form_trace (f : Finset Var) {t : List (Action Var)} (trace : Traced raw t)
    (targets : ∀ C D, Action.weak C D∈t → ∀q∈D, q.1.card≠1 → q.1=f) :
    (∀ C∈t.map Action.output, ∀q∈C,q.1.card≠1 → q.1=f) ∧
    (∀ C D p, Action.res C D p∈t → p.card≠1 → p=f) := by
  induction trace with
  | nil => simp
  | @cons e t before rule parents ih =>
    obtain ⟨old,known⟩ := ih (fun C D m => targets C D (List.mem_cons_of_mem _ m))
    have first : ∀q∈e.output,q.1.card≠1 → q.1=f := by
      cases e with
      | ax C => exact fun q m non => (non (raw_no_nonsingleton C rule q m)).elim
      | weak C D => exact targets C D (List.mem_cons_self ..)
      | res C D p =>
        intro q m n
        rcases Finset.mem_union.mp m with l|r
        · exact old C (parents C (by simp [Action.inputs])) q (Finset.mem_of_mem_erase l) n
        · exact old D (parents D (by simp [Action.inputs])) q (Finset.mem_of_mem_erase r) n
    constructor
    · intro C m
      rcases List.mem_cons.mp m with rfl|m
      · exact first
      · exact old C m
    · intro C D p m n
      rcases List.mem_cons.mp m with eq|m
      · subst e
        exact old C (parents C (by simp [Action.inputs])) (p,false) rule.1 n
      · exact known C D p m n

theorem two_heavy_targets {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (Q R : Guard) (nq : Q.Nonempty) (nr : R.Nonempty)
    (parents : ∀ C D, Action.weak C D∈t → ordinary D → ordinary C)
    (targets : ∀ C D, Action.weak C D∈t → ordinary D ∨ heavy D=Q ∨ heavy D=R) :
    (∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs) ∨
    ∃ f : Finset Var, (∀C∈t.map Action.output,∀q∈C,q.1.card≠1 → q.1=f) ∧
      (∀C D p, Action.res C D p∈t → p.card≠1 → p=f) := by
  classical
  by_cases model : ∃ a : Finset Var→Bool, (∃l∈Q,a l.1=l.2) ∧ (∃m∈R,a m.1=m.2)
  · obtain ⟨a,q,r⟩ := model
    apply Or.inl (heavy_colour_restriction_game a trace empty ?_)
    intro e m
    cases e with
    | ax C => trivial
    | res C D p => trivial
    | weak C D =>
      refine ⟨parents C D m,?_⟩
      rcases targets C D m with reg|eq|eq
      · exact Or.inl reg
      · obtain ⟨l,mem,col⟩ := q
        have hm : l∈heavy D := eq ▸ mem
        obtain ⟨inD,n⟩ := Finset.mem_filter.mp hm
        exact Or.inr ⟨l,inD,n,col⟩
      · obtain ⟨l,mem,col⟩ := r
        have hm : l∈heavy D := eq ▸ mem
        obtain ⟨inD,n⟩ := Finset.mem_filter.mp hm
        exact Or.inr ⟨l,inD,n,col⟩
  · obtain ⟨f,b,eqQ,eqR⟩ := only_opposite_pair Q R nq nr model
    refine Or.inr ⟨f,single_form_trace f trace ?_⟩
    intro C D m q qm non
    have mem : q∈heavy D := Finset.mem_filter.mpr ⟨qm,non⟩
    rcases targets C D m with reg|eq|eq
    · exact (non (reg q qm)).elim
    · rw [eq,eqQ,Finset.mem_singleton] at mem
      exact congrArg Prod.fst mem
    · rw [eq,eqR,Finset.mem_singleton] at mem
      exact congrArg Prod.fst mem

private noncomputable def mixedTarget : Action Var → Option Guard
  | .weak _ D => if heavy D=∅ then none else some (heavy D)
  | _ => none

private theorem two_mixed_inventory (t : List (Action Var)) (few : total t Action.weakCost≤2) :
    ∃ Q R : Guard,Q.Nonempty ∧ R.Nonempty ∧
      ∀C D, Action.weak C D∈t → ordinary D ∨ heavy D=Q ∨ heavy D=R := by
  classical
  let ts := t.filterMap mixedTarget
  have length (l : List (Action Var)) : (l.filterMap mixedTarget).length≤total l Action.weakCost := by
    induction l with
    | nil => simp [total]
    | cons e l ih =>
      cases e with
      | ax C => simpa [List.filterMap_cons,mixedTarget,total,Action.weakCost] using ih
      | res C D f => simpa [List.filterMap_cons,mixedTarget,total,Action.weakCost] using ih
      | weak C D =>
        by_cases h : heavy D=∅ <;> simp [mixedTarget,h,total,Action.weakCost] at * <;> omega
  have nonempty (H) (m : H∈ts) : H.Nonempty := by
    obtain ⟨e,_,hm⟩ := List.mem_filterMap.mp m
    cases e with
    | ax C => simp [mixedTarget] at hm
    | res C D f => simp [mixedTarget] at hm
    | weak C D =>
      by_cases eq : heavy D=∅
      · simp [mixedTarget,eq] at hm
      · have he : heavy D=H := by simpa [mixedTarget,eq] using hm
        exact he ▸ Finset.nonempty_iff_ne_empty.mpr eq
  have short : ts.length≤2 := (length t).trans few
  have cover : ∃Q R : Guard,Q.Nonempty ∧ R.Nonempty ∧ ∀H∈ts,H=Q ∨ H=R := by
    cases h : ts with
    | nil =>
      let Q : Guard := {(∅,false)}
      exact ⟨Q,Q,Finset.singleton_nonempty _,Finset.singleton_nonempty _,by simp⟩
    | cons a rest =>
      have na := nonempty a (by simp [h])
      cases k : rest with
      | nil => exact ⟨a,a,na,na,by simp⟩
      | cons b tail =>
        have nb := nonempty b (by simp [h,k])
        have l : tail=[] := by
          have cap : (a::b::tail).length≤2 := by simpa only [h,k] using short
          have n : tail.length=0 := by simp only [List.length_cons] at cap; omega
          exact List.length_eq_zero_iff.mp n
        exact ⟨a,b,na,nb,by simp [l]⟩
  obtain ⟨Q,R,nq,nr,covers⟩ := cover
  refine ⟨Q,R,nq,nr,?_⟩
  intro C D m
  by_cases eq : heavy D=∅
  · exact Or.inl ((heavy_clear _).mp eq)
  · exact Or.inr (covers _ (List.mem_filterMap.mpr ⟨.weak C D,m,by simp [mixedTarget,eq]⟩))

theorem two_weak_single_form_or_rectangle {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤2)
    (parents : ∀C D, Action.weak C D∈t → ordinary D → ordinary C) :
    (∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs) ∨
    ∃f : Finset Var, (∀C∈t.map Action.output,∀q∈C,q.1.card≠1 → q.1=f) ∧
      (∀C D p, Action.res C D p∈t → p.card≠1 → p=f) := by
  obtain ⟨Q,R,nq,nr,targets⟩ := two_mixed_inventory t few
  exact two_heavy_targets trace empty Q R nq nr parents targets

#print axioms two_weak_single_form_or_rectangle

def featureBit (f : Finset Var) (d : Input) : Bool :=
  decide (Odd (f.filter fun v => assignment d v = true).card)

def featureShape (f : Finset Var) (G : Input→Prop) : Prop :=
  ∃ B : Input→Prop, rect B ∧ ∃ P : Bool→Prop, ∀ d, G d ↔ B d ∧ P (featureBit f d)

private theorem feature_literal (q : Finset Var × Bool) (d : Input) :
    LinEqSat (assignment d) q ↔ featureBit q.1 d=q.2 := by
  obtain ⟨u,b⟩ := q
  cases b <;> simp [LinEqSat,featureBit,test]

theorem all_heavy_of_one_form (C : Guard) (f : Finset Var) (forms : ∀q∈C,q.1.card≠1 → q.1=f) :
    featureShape f (bad C) := by
  classical
  let light : Guard := C.filter fun q => q.1.card=1
  have ord : ordinary light := fun q m => (Finset.mem_filter.mp m).2
  refine ⟨bad light,bad_rectangle light ord,fun b => ∀q∈C,q.1.card≠1 → b≠q.2,?_⟩
  intro d
  constructor
  · intro h
    constructor
    · rintro ⟨q,m,sat⟩
      exact h ⟨q,(Finset.mem_filter.mp m).1,sat⟩
    · intro q m n eq
      have value := (feature_literal q d).2 (by simpa [forms q m n] using eq)
      exact h ⟨q,m,value⟩
  · rintro ⟨l,p⟩ ⟨q,m,sat⟩
    by_cases one : q.1.card=1
    · exact l ⟨q,Finset.mem_filter.mpr ⟨m,one⟩,sat⟩
    · exact p q m one (by simpa [forms q m one] using (feature_literal q d).1 sat)

theorem two_weak_guard_shapes {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤2)
    (parents : ∀C D, Action.weak C D∈t → ordinary D → ordinary C) :
    (∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs) ∨
    ∃f : Finset Var, (∀ C∈t.map Action.output,featureShape f (bad C)) ∧
      (∀C D p, Action.res C D p∈t → p.card≠1 → p=f) := by
  rcases two_weak_single_form_or_rectangle tr empty few parents with short|⟨f,forms,pivots⟩
  · exact Or.inl short
  · exact Or.inr ⟨f,fun C m => all_heavy_of_one_form C f (forms C m),pivots⟩

#print axioms two_weak_guard_shapes

private def coordLit (coord : Finset Var→Var) (inv : Finset Var→Bool)
    (q : LinEq Var) : LinEq Var := ({coord q.1},xor q.2 (inv q.1))

private def coordImage (coord : Finset Var→Var) (inv : Finset Var→Bool) (C : Guard) : Guard :=
  C.image (coordLit coord inv)

private theorem image_regular (coord : Finset Var→Var) (inv : Finset Var→Bool) (C : Guard) :
    ordinary (coordImage coord inv C) := by
  intro q m
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp m
  simp [coordLit]

private theorem erase_proxy {E : Guard} (τ : LinEq Var→LinEq Var) {C : Guard}
    {q : LinEq Var} (sub : E⊆C.image τ) :
    E.erase (τ q)⊆(C.erase q).image τ := by
  intro z m
  obtain ⟨l,h,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_of_mem_erase m))
  have n : l≠q := by
    intro same
    exact (Finset.mem_erase.mp m).1 (eq.symm.trans (congrArg τ same))
  exact Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨n,h⟩,eq⟩

private theorem proxy_transfer (coord : Finset Var→Var) (inv : Finset Var→Bool)
    {t : List (Action Var)} (tr : Traced raw t)
    (rawMap : ∀C∈raw,coordImage coord inv C=C)
    (weakMap : ∀C D,Action.weak C D∈t →
      ∀a,LinClauseSat a (coordImage coord inv C) → LinClauseSat a (coordImage coord inv D)) :
    ∃u : List (Action Var),Traced raw u ∧ (∀e∈u,simple e ∧ ordinary e.output) ∧
      (∀C∈t.map Action.output,∃E∈u.map Action.output,E⊆coordImage coord inv C) ∧
      u.length+total t Action.weakCost≤t.length+total u Action.weakCost := by
  classical
  let τ := coordLit coord inv
  induction tr with
  | nil => exact ⟨[],.nil,by simp,by simp,by simp [total]⟩
  | @cons e t prev sound earlier ih =>
    obtain ⟨u,valid,regular,proxy,budget⟩ := ih (fun C D m => weakMap C D (List.mem_cons_of_mem _ m))
    have add (a : Action Var) (law : a.sound raw) (pre : ∀C∈a.inputs,C∈u.map Action.output)
        (good : simple a ∧ ordinary a.output) (sub : a.output⊆coordImage coord inv e.output)
        (charge : e.weakCost≤a.weakCost) :
        ∃v : List (Action Var),Traced raw v ∧ (∀q∈v,simple q ∧ ordinary q.output) ∧
          (∀C∈(e::t).map Action.output,∃E∈v.map Action.output,E⊆coordImage coord inv C) ∧
          v.length+total (e::t) Action.weakCost≤(e::t).length+total v Action.weakCost := by
      refine ⟨a::u,.cons valid law pre,?_,?_,?_⟩
      · intro q m
        rcases List.mem_cons.mp m with rfl|old
        · exact good
        · exact regular q old
      · intro C m
        rcases List.mem_cons.mp m with rfl|old
        · exact ⟨_,List.mem_cons_self ..,sub⟩
        · obtain ⟨E,h,small⟩ := proxy C old
          exact ⟨E,List.mem_cons_of_mem _ h,small⟩
      · change (u.length+1)+(e.weakCost+total t Action.weakCost)≤(t.length+1)+(a.weakCost+total u Action.weakCost)
        omega
    have skip (E : Guard) (old : E∈u.map Action.output) (sub : E⊆coordImage coord inv e.output)
        (free : e.weakCost=0) :
        ∃v : List (Action Var),Traced raw v ∧ (∀q∈v,simple q ∧ ordinary q.output) ∧
          (∀C∈(e::t).map Action.output,∃A∈v.map Action.output,A⊆coordImage coord inv C) ∧
          v.length+total (e::t) Action.weakCost≤(e::t).length+total v Action.weakCost := by
      refine ⟨u,valid,regular,?_,?_⟩
      · intro C m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨E,old,sub⟩
        · exact proxy C m
      · change u.length+(e.weakCost+total t Action.weakCost)≤(t.length+1)+total u Action.weakCost
        omega
    cases e with
    | ax C =>
      have eq := rawMap C sound
      exact add (.ax C) sound (by simp [Action.inputs])
        ⟨trivial,raw_no_nonsingleton C sound⟩ (by simp [Action.output,eq]) (by rfl)
    | weak C D =>
      obtain ⟨E,m,h⟩ := proxy C (earlier C (by simp [Action.inputs]))
      let a := Action.weak E (coordImage coord inv D)
      have law : a.sound raw := by
        intro x sat
        apply weakMap C D (List.mem_cons_self ..) x
        obtain ⟨l,k,eq⟩ := sat
        exact ⟨l,h k,eq⟩
      exact add a law (by simpa [a,Action.inputs] using m)
        ⟨trivial,image_regular coord inv D⟩ (by rfl) (by rfl)
    | res C D f =>
      obtain ⟨A,ha,sa⟩ := proxy C (earlier C (by simp [Action.inputs]))
      obtain ⟨B,hb,sb⟩ := proxy D (earlier D (by simp [Action.inputs]))
      let R := (Action.res C D f).output
      have l : A.erase (τ (f,false))⊆coordImage coord inv R := by
        exact (erase_proxy τ sa).trans (Finset.image_mono τ Finset.subset_union_left)
      have r : B.erase (τ (f,true))⊆coordImage coord inv R := by
        exact (erase_proxy τ sb).trans (Finset.image_mono τ Finset.subset_union_right)
      by_cases ma : τ (f,false)∈A
      · by_cases mb : τ (f,true)∈B
        · let v := coord f
          cases side : inv f
          · have sub : (Action.res A B {v}).output⊆coordImage coord inv R := by
              simpa [Action.output,τ,coordLit,side,v] using Finset.union_subset l r
            exact add (.res A B {v}) (by simpa [τ,coordLit,side,v,Action.sound] using And.intro ma mb)
              (by simpa [Action.inputs] using And.intro ha hb)
              ⟨⟨v,rfl⟩,fun q m => image_regular _ _ _ q (sub m)⟩ sub (by rfl)
          · have sub : (Action.res B A {v}).output⊆coordImage coord inv R := by
              simpa [Action.output,τ,coordLit,side,v] using Finset.union_subset r l
            exact add (.res B A {v}) (by simpa [τ,coordLit,side,v,Action.sound] using And.intro mb ma)
              (by simpa [Action.inputs] using And.intro hb ha)
              ⟨⟨v,rfl⟩,fun q m => image_regular _ _ _ q (sub m)⟩ sub (by rfl)
        · exact skip B hb (by simpa [Finset.erase_eq_of_notMem mb] using r) rfl
      · exact skip A ha (by simpa [Finset.erase_eq_of_notMem ma] using l) rfl

theorem coordinate_trace_game (coord : Finset Var→Var) (inv : Finset Var→Bool)
    {t : List (Action Var)} (tr : Traced raw t) (empty : (∅ : Guard)∈t.map Action.output)
    (rawMap : ∀C∈raw,coordImage coord inv C=C)
    (weakMap : ∀C D,Action.weak C D∈t →
      ∀a,LinClauseSat a (coordImage coord inv C) → LinClauseSat a (coordImage coord inv D)) :
    ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨u,hu,g,rep,num⟩ := proxy_transfer coord inv tr rawMap weakMap
  obtain ⟨E,old,sub⟩ := rep ∅ empty
  have zero : E=∅ := by simpa [coordImage] using sub
  have shapes (C) (m : C∈u.map Action.output) : RectRigid.rectangle (bad C) := by
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
    exact bad_rectangle _ (g e em).2
  obtain ⟨vs,len,ok⟩ := rectangular_restriction_game hu (zero ▸ old) (fun e m => (g e m).1) shapes
  exact ⟨vs,by omega,ok⟩

#print axioms coordinate_trace_game

open PortalAffine (interpreted weak_coordinate_if_nonempty)

private noncomputable def owner (w : Var) (p : Finset Var) : Var :=
  if one : ∃v, p={v} then Classical.choose one else w

private theorem owner_single (v w : Var) : owner w {v}=v := by
  classical
  have h : ∃z : Var, ({v}:Finset Var)={z} := ⟨v,rfl⟩
  simpa [owner,h] using (Finset.singleton_inj.mp (Classical.choose_spec h)).symm

private def reversed (s : Bool) (f p : Finset Var) : Bool := if p=f then !s else false

private theorem member_rule {t : List (Action Var)} (tr : Traced raw t) :
    ∀e∈t,e.sound raw ∧ ∀C∈e.inputs,C∈t.map Action.output := by
  induction tr with
  | nil => simp
  | @cons a t old law seen ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|prev
    · exact ⟨law,fun C k => List.mem_cons_of_mem _ (seen C k)⟩
    · obtain ⟨l,i⟩ := ih e prev
      exact ⟨l,fun C k => List.mem_cons_of_mem _ (i C k)⟩

private theorem replaced_row (f : Finset Var) (badSize : f.card≠1) (w : Var) (s : Bool) {C : Guard}
    (ordinaryC : ordinary C) : coordImage (owner w) (reversed s f) C=C := by
  classical
  have fix (q) (m : q∈C) : coordLit (owner w) (reversed s f) q=q := by
    obtain ⟨p,b⟩ := q
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (ordinaryC _ m)
    have different : ({v}:Finset Var)≠f := fun eq => badSize (eq ▸ Finset.card_singleton v)
    simp [coordLit,reversed,owner_single,different]
  ext q
  constructor
  · intro m
    obtain ⟨r,h,eq⟩ := Finset.mem_image.mp m
    exact ((fix r h).symm.trans eq) ▸ h
  · intro m
    exact Finset.mem_image.mpr ⟨q,m,fix q m⟩

private theorem replacement_meaning (f : Finset Var) (non : f.card≠1) (w : Var) (s : Bool) (C : Guard)
    (only : ∀q∈C,q.1.card≠1 → q.1=f) (a : Var→Bool) :
    LinClauseSat a (coordImage (owner w) (reversed s f) C) ↔ interpreted f (decide (a w=s)) a C := by
  classical
  let τ := coordLit (owner w) (reversed s f)
  have literal (q : LinEq Var) (m : q∈C) :
      LinEqSat a (τ q) ↔ (if q.1=f then decide (a w=s) else PortalAffine.ans q.1 a)=q.2 := by
    obtain ⟨p,b⟩ := q
    by_cases same : p=f
    · subst p
      have no : ¬∃v : Var,f={v} := fun ⟨v,h⟩ => non (h.symm ▸ Finset.card_singleton v)
      change LinEqSat a (({owner w f} : Finset Var),xor b (reversed s f f)) ↔ _
      rw [singleton_eq]
      cases av : a w <;> cases b <;> cases s <;> simp [owner,no,reversed,av]
    · have size : p.card=1 := by by_contra n; exact same (only _ m n)
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp size
      have one : PortalAffine.ans {v} a=a v := by
        cases bit : a v <;> simp [PortalAffine.ans,Finset.filter_singleton,bit]
      simp [τ,coordLit,reversed,same,owner_single,singleton_eq,one]
  constructor
  · rintro ⟨r,mem,sat⟩
    obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨q,m,(literal q m).mp sat⟩
  · rintro ⟨q,m,sat⟩
    exact ⟨τ q,Finset.mem_image.mpr ⟨q,m,rfl⟩,(literal q m).mpr sat⟩

theorem opposite_nonempty_game {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (f : Finset Var) (non : f.card≠1) (has : f.Nonempty)
    (C₁ D₁ C₀ D₀ : Guard)
    (one : Action.weak C₁ D₁∈t) (zero : Action.weak C₀ D₀∈t)
    (allWeak : ∀C D,Action.weak C D∈t → (C=C₁ ∧ D=D₁) ∨ (C=C₀ ∧ D=D₀))
    (heavy₁ : heavy D₁={(f,true)}) (heavy₀ : heavy D₀={(f,false)}) :
    ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  have target (D : Guard) (b : Bool) (h : heavy D={(f,b)}) (q) (m : q∈D) (n : q.1.card≠1) :
      q=(f,b) := by
    have inH : q∈heavy D := Finset.mem_filter.mpr ⟨m,n⟩
    simpa [h] using inH
  have present (D : Guard) (b : Bool) (h : heavy D={(f,b)}) : (f,b)∈D := by
    have m : (f,b)∈heavy D := by simp [h]
    exact (Finset.mem_filter.mp m).1
  obtain ⟨forms,_⟩ := single_form_trace f tr (by
    intro C D m q inD n
    rcases allWeak C D m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact congrArg Prod.fst (target _ _ heavy₁ q inD n)
    · exact congrArg Prod.fst (target _ _ heavy₀ q inD n))
  have parent {C D} (m : Action.weak C D∈t) : C∈t.map Action.output := by
    exact (member_rule tr _ m).2 C (by simp [Action.inputs])
  have sound₁ := (member_rule tr _ one).1
  have sound₀ := (member_rule tr _ zero).1
  obtain ⟨w,_,s,ok⟩ := weak_coordinate_if_nonempty has non sound₁ sound₀
    (forms _ (parent one)) (forms _ (parent zero)) (target _ _ heavy₁) (target _ _ heavy₀)
    (present _ _ heavy₁) (present _ _ heavy₀)
  apply coordinate_trace_game (owner w) (reversed s f) tr empty
  · exact fun C m => replaced_row f non w s (raw_no_nonsingleton C m)
  · intro C D m a h
    have out : D∈t.map Action.output := List.mem_map.mpr ⟨.weak C D,m,rfl⟩
    apply (replacement_meaning f non w s D (forms D out) a).mpr
    have src := (replacement_meaning f non w s C (forms C (parent m)) a).mp h
    rcases allWeak C D m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ok a).1 src
    · exact (ok a).2 src

#print axioms opposite_nonempty_game

private theorem empty_form_game {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output)
    (forms : ∀C∈t.map Action.output,∀q∈C,q.1.card≠1 → q.1=∅)
    (piv : ∀C D f,Action.res C D f∈t → f.card≠1 → f=∅) :
    ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  apply retained_rectangular_restriction_game tr empty
  · intro C D f m needed
    by_cases one : f.card=1
    · exact Finset.card_eq_one.mp one
    · obtain rfl := piv C D f m one
      exfalso
      apply needed (Or.inl ?_)
      intro d
      exact ⟨(∅,false),(member_rule tr _ m).1.1,by simp [LinEqSat]⟩
  · intro C m
    obtain ⟨B,box,P,eq⟩ := all_heavy_of_one_form C ∅ (forms C m)
    intro x y hx hy j
    apply (eq _).mpr
    exact ⟨box x y ((eq x).mp hx).1 ((eq y).mp hy).1 j,by
      simpa [featureBit] using ((eq x).mp hx).2⟩

private def weakPairs (t : List (Action Var)) : List (Guard×Guard) :=
  t.filterMap (fun e => match e with | .weak C D => some (C,D) | _ => none)

private theorem pairMember {C D : Guard} {t : List (Action Var)} (m : Action.weak C D∈t) :
    (C,D)∈weakPairs t := List.mem_filterMap.mpr ⟨.weak C D,m,rfl⟩

private theorem weakPairs_length (t : List (Action Var)) : (weakPairs t).length=total t Action.weakCost := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    cases e <;> simpa [weakPairs,List.filterMap_cons,total,Action.weakCost,Nat.add_comm] using ih

private theorem twoEntries {X : Type} (l : List X) (x y : X) (ne : x≠y)
    (hx : x∈l) (hy : y∈l) (small : l.length≤2) : ∀z∈l,z=x ∨ z=y := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    cases l with
    | nil => simp_all
    | cons b l =>
      have eq : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
      subst l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      grind

theorem two_weak_ordinary_parents_game {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (few : total t Action.weakCost≤2)
    (parents : ∀C D,Action.weak C D∈t → ordinary D → ordinary C) :
    ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  classical
  obtain ⟨Q,R,nq,nr,targets⟩ := two_mixed_inventory t few
  by_cases model : ∃a : Finset Var→Bool,(∃l∈Q,a l.1=l.2) ∧ ∃r∈R,a r.1=r.2
  · obtain ⟨a,hq,hr⟩ := model
    apply heavy_colour_restriction_game a tr empty
    intro e m
    cases e with
    | ax C => trivial
    | res C D f => trivial
    | weak C D =>
      refine ⟨parents C D m,?_⟩
      rcases targets C D m with ord|eq|eq
      · exact Or.inl ord
      · obtain ⟨q,h,col⟩ := hq
        obtain ⟨mem,non⟩ := Finset.mem_filter.mp (show q∈heavy D from eq ▸ h)
        exact Or.inr ⟨q,mem,non,col⟩
      · obtain ⟨q,h,col⟩ := hr
        obtain ⟨mem,non⟩ := Finset.mem_filter.mp (show q∈heavy D from eq ▸ h)
        exact Or.inr ⟨q,mem,non,col⟩
  obtain ⟨f,b,hq,hr⟩ := only_opposite_pair Q R nq nr model
  have signs (C D) (m : Action.weak C D∈t) :
      ordinary D ∨ heavy D={(f,true)} ∨ heavy D={(f,false)} := by
    rcases targets C D m with ord|p|p
    · exact Or.inl ord
    · cases b <;> simp_all
    · cases b <;> simp_all
  have only (C D) (m : Action.weak C D∈t) (q) (hm : q∈D) (n : q.1.card≠1) : q.1=f := by
    have mem : q∈heavy D := Finset.mem_filter.mpr ⟨hm,n⟩
    rcases signs C D m with o|e|e
    · exact (n (o q hm)).elim
    · exact congrArg Prod.fst (Finset.mem_singleton.mp (e ▸ mem))
    · exact congrArg Prod.fst (Finset.mem_singleton.mp (e ▸ mem))
  obtain ⟨forms,piv⟩ := single_form_trace f tr only
  by_cases ef : f=∅
  · subst f
    exact empty_form_game tr empty forms piv
  let occurs (b : Bool) := ∃C D,Action.weak C D∈t ∧ heavy D={(f,b)}
  have absentSide (s : Bool) (miss : ¬occurs s) :
      ∃vs : List Var,85+total t Action.weakCost+vs.length≤t.length ∧
        Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
    apply heavy_colour_restriction_game (fun _ => !s) tr empty
    intro e m
    cases e with
    | ax C => trivial
    | res C D g => trivial
    | weak C D =>
      refine ⟨parents C D m,?_⟩
      rcases signs C D m with o|e|e
      · exact Or.inl o
      · have side : s=false := by
          cases s with
          | false => rfl
          | true => exact (miss ⟨C,D,m,e⟩).elim
        have h : (f,true)∈heavy D := by simp [e]
        exact Or.inr ⟨_,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2,by simp [side]⟩
      · have side : s=true := by
          cases s with
          | true => rfl
          | false => exact (miss ⟨C,D,m,e⟩).elim
        have h : (f,false)∈heavy D := by simp [e]
        exact Or.inr ⟨_,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2,by simp [side]⟩
  by_cases p : occurs true
  · by_cases n : occurs false
    · obtain ⟨C₁,D₁,m₁,t₁⟩ := p
      obtain ⟨C₀,D₀,m₀,t₀⟩ := n
      have inH : (f,true)∈heavy D₁ := by simp [t₁]
      have non : f.card≠1 := (Finset.mem_filter.mp inH).2
      apply opposite_nonempty_game tr empty f non (Finset.nonempty_iff_ne_empty.mpr ef) C₁ D₁ C₀ D₀ m₁ m₀ _ t₁ t₀
      intro C D mem
      have different : (C₁,D₁)≠(C₀,D₀) := by
        intro eq
        have same := congrArg (fun q : Guard×Guard => heavy q.2) eq
        simp [t₁,t₀] at same
      have oneOf := twoEntries (weakPairs t) (C₁,D₁) (C₀,D₀) different (pairMember m₁) (pairMember m₀)
        (by simpa [weakPairs_length] using few) (C,D) (pairMember mem)
      simpa only [Prod.mk.injEq] using oneOf
    · exact absentSide false n
  · exact absentSide true p

#print axioms two_weak_ordinary_parents_game

-- Insert in PEqualNP.Outside.Astra178.Missing after `compile_rect` helpers.
-- The intended exceptional-weak projection is `proj C := if heavy C = ∅ then C
-- else light C ∪ T`, where T is its ordinary target. When T is tautological,
-- mixed projected outputs are skipped as universal guards; otherwise the same
-- interface uses the tau false/branch lemmas in HeavyComplement.lean.
private theorem compile_rect_projected {t : List (Action Var)}
    (ht : Traced raw t) (proj : Guard → Guard)
    (raw_id : ∀ C ∈ raw, proj C = C) :
    ∀ (rectangles : ∀ C ∈ t.map Action.output,
      RectRigid.rectangle (bad (proj C)))
    (weak_step : ∀ C D, Action.weak C D ∈ t →
      ∀ d, bad (proj D) d → bad (proj C) d)
    (res_skip_left : ∀ C D f, Action.res C D f ∈ t → universal C →
      ∀ d, bad (proj (Action.res C D f).output) d → bad (proj D) d)
    (res_skip_right : ∀ C D f, Action.res C D f ∈ t → universal D →
      ∀ d, bad (proj (Action.res C D f).output) d → bad (proj C) d)
    (res_left : ∀ C D f, Action.res C D f ∈ t →
      ∀ d, bad (proj (Action.res C D f).output) d → test f d → bad (proj C) d)
    (res_right : ∀ C D f, Action.res C D f ∈ t →
      ∀ d, bad (proj (Action.res C D f).output) d → ¬test f d → bad (proj D) d)
    (unit_res : ∀ C D f, Action.res C D f ∈ t →
      ¬ universal (proj (Action.res C D f).output) →
      ¬ universal C → ¬ universal D → ∃ v, f={v}),
    ∃ gs vs, Program gs vs ∧ vs.length ≤ total t cost ∧
      (∀ G ∈ gs, RectRigid.rectangle (bad G)) ∧
      ∀ C ∈ t.map Action.output, Avail gs (proj C) := by
  classical
  induction ht with
  | nil => exact fun _ _ _ _ _ _ _ => ⟨[], [], .nil, by simp, by simp, by simp⟩
  | @cons e t _ rule input ih =>
    intro rectangles weak_step skipL skipR resL resR unit_res
    obtain ⟨gs,vs,pg,ln,oldRect,old⟩ := ih
      (fun C h => rectangles C (List.mem_cons_of_mem _ h))
      (fun C D he => weak_step C D (List.mem_cons_of_mem _ he))
      (fun C D f he => skipL C D f (List.mem_cons_of_mem _ he))
      (fun C D f he => skipR C D f (List.mem_cons_of_mem _ he))
      (fun C D f he => resL C D f (List.mem_cons_of_mem _ he))
      (fun C D f he => resR C D f (List.mem_cons_of_mem _ he))
      (fun C D f he => unit_res C D f (List.mem_cons_of_mem _ he))
    have reuse (avail : Avail gs (proj e.output)) :
        ∀ L ∈ e.output :: t.map Action.output, Avail gs (proj L) := by
      intro L h
      rcases List.mem_cons.mp h with rfl|h
      · exact avail
      · exact old L h
    cases e with
    | ax C =>
      have hc : C ∈ raw := rule
      have base : Avail gs C := by
        rcases raw_types C rule with row|coll
        · exact ⟨C,Or.inl row,fun _ h => h⟩
        · refine ⟨linOfClause (pigeon 0),
            Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
          exact fun d hc => (hc (coll_true coll d)).elim
      refine ⟨gs,vs,pg,by simpa [total,cost] using ln,oldRect,reuse ?_⟩
      change Avail gs (proj C)
      rw [raw_id C hc]
      exact base
    | weak C D =>
      obtain ⟨A,reg,covered⟩ := old C (input C (by simp [Action.inputs]))
      by_cases hu : universal (proj D)
      · refine ⟨gs,vs,pg,by simpa [total,cost] using ln,oldRect,
          reuse ?_⟩
        refine ⟨linOfClause (pigeon 0),
          Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
        intro d h
        exact (h (hu d)).elim
      · refine ⟨gs,vs,pg,by simpa [total,cost] using ln,oldRect,
          reuse ⟨A,reg,?_⟩⟩
        intro d hd
        exact covered d (weak_step C D (List.mem_cons_self ..) d hd)
    | res C D f =>
      obtain ⟨A,ra,ca⟩ := old C (input C (by simp [Action.inputs]))
      obtain ⟨B,rb,cb⟩ := old D (input D (by simp [Action.inputs]))
      let R := Action.res C D f
      let G := proj R.output
      by_cases universalG : universal G
      · refine ⟨gs,vs,pg,?_,oldRect,reuse ?_⟩
        · simp [total] at ln ⊢
          omega
        · refine ⟨linOfClause (pigeon 0),
            Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
          intro d h
          exact (h (universalG d)).elim
      · by_cases skip : (∀ d, bad G d → bad (proj C) d) ∨
            (∀ d, bad G d → bad (proj D) d)
        · refine ⟨gs,vs,pg,?_,oldRect,reuse ?_⟩
          · simp [total,cost] at ln ⊢
            omega
          · rcases skip with left|right
            · exact ⟨A,ra,fun d h => ca d (left d h)⟩
            · exact ⟨B,rb,fun d h => cb d (right d h)⟩
        · by_cases zs : universal C ∨ universal D
          · refine ⟨gs,vs,pg,?_,oldRect,reuse ?_⟩
            · simp [total,cost,zs] at ln ⊢
              exact ln
            · rcases zs with hc|hd
              · exact ⟨B,rb,fun d h => cb d
                  (skipL C D f (List.mem_cons_self ..) hc d h)⟩
              · exact ⟨A,ra,fun d h => ca d
                  (skipR C D f (List.mem_cons_self ..) hd d h)⟩
          · obtain ⟨v,hv⟩ := unit_res C D f (List.mem_cons_self ..)
              universalG (fun hc => zs (Or.inl hc)) (fun hd => zs (Or.inr hd))
            have lft (d : Input) (h : bad G d) (bit : test f d) : bad A d := by
              apply ca d
              exact resL C D f (List.mem_cons_self ..) d h bit
            have rgt (d : Input) (h : bad G d) (bit : ¬test f d) : bad B d := by
              apply cb d
              exact resR C D f (List.mem_cons_self ..) d h bit
            refine ⟨G::gs,v::vs,.query v pg ra rb (hv ▸ lft) (hv ▸ rgt),
              ?_,?_ ,?_⟩
            · simp [total,cost,zs] at ln ⊢
              omega
            · intro U hu
              rcases List.mem_cons.mp hu with rfl|old
              · exact rectangles R.output (by simp [R])
              · exact oldRect U old
            · intro L h
              rcases List.mem_cons.mp h with eq|mem
              · exact ⟨G,Or.inr (List.mem_cons_self ..),by cases eq; exact fun _ h => h⟩
              · exact lift_avail (old _ mem)

theorem projected_restriction_game {t : List (Action Var)}
    (trace : Traced raw t) (empty : (∅ : Guard)∈t.map Action.output)
    (proj : Guard → Guard)
    (raw_id : ∀ C ∈ raw, proj C = C)
    (proj_empty : proj ∅ = ∅)
    (rectangles : ∀ C∈t.map Action.output,
      RectRigid.rectangle (bad (proj C)))
    (weak_step : ∀ C D, Action.weak C D∈t →
      ∀ d, bad (proj D) d → bad (proj C) d)
    (res_skip_left : ∀ C D f, Action.res C D f∈t → universal C →
      ∀ d, bad (proj (Action.res C D f).output) d → bad (proj D) d)
    (res_skip_right : ∀ C D f, Action.res C D f∈t → universal D →
      ∀ d, bad (proj (Action.res C D f).output) d → bad (proj C) d)
    (res_left : ∀ C D f, Action.res C D f∈t →
      ∀ d, bad (proj (Action.res C D f).output) d → test f d → bad (proj C) d)
    (res_right : ∀ C D f, Action.res C D f∈t →
      ∀ d, bad (proj (Action.res C D f).output) d → ¬test f d → bad (proj D) d)
    (unit_res : ∀ C D f, Action.res C D f∈t →
      ¬ universal (proj (Action.res C D f).output) →
      ¬ universal C → ¬ universal D → ∃ v, f={v}) :
    ∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨gs,vs,pg,len,rects,available⟩ :=
    compile_rect_projected trace proj raw_id rectangles weak_step
      res_skip_left res_skip_right res_left res_right unit_res
  have availEmpty : Avail gs (∅ : Guard) := by
    simpa [proj_empty] using available ∅ empty
  obtain ⟨C,reg,all⟩ := availEmpty
  obtain ⟨G,m,covered⟩ := inPool reg
  have solved : Solves rect asks (remainingPool gs) [] :=
    .done m (fun d => covered d (all d (by simp [bad,LinClauseSat])))
  have count := (Finset.card_le_card (all_ax trace empty essential)).trans
    (collect_card_le axSet t)
  rw [raw_card] at count
  have paid := pay_for_collision_axioms trace empty
  have budget := charge t
  refine ⟨vs.reverse,by rw [List.length_reverse]; omega,?_⟩
  simpa [initialLeaves] using program_schedule pg rects [] solved

-- Insert in PEqualNP.Outside.Astra178.Missing, where `ordinary`, `heavy`,
-- `heavy_resolution`, `raw_no_nonsingleton`, and the trace definitions are in scope.

private theorem heavy_res_subset (C D : Guard) (f : Finset Var) :
    heavy (Action.res C D f).output ⊆ heavy C ∪ heavy D := by
  intro q hq
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hq
  rcases Finset.mem_union.mp hm with hc|hd
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨
      Finset.mem_of_mem_erase hc, hn⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨
      Finset.mem_of_mem_erase hd, hn⟩)

private theorem mixed_output_has_weak {t : List (Action Var)}
    (tr : Traced raw t) {C : Guard} (hc : C ∈ t.map Action.output)
    (hm : ¬ordinary C) :
    ∃ A B, Action.weak A B ∈ t ∧ ¬ordinary B := by
  revert C hc hm
  induction tr with
  | nil => simp
  | @cons e t _ rule input ih =>
    intro C hc hm
    rcases List.mem_cons.mp hc with hhead|htail
    · subst C
      cases e with
      | ax C =>
        have ord : ordinary C := fun q m => raw_no_nonsingleton C rule q m
        exact (hm ord).elim
      | weak C D => exact ⟨C,D,List.mem_cons_self ..,hm⟩
      | res C D f =>
        have hne : heavy (Action.res C D f).output ≠ ∅ := by
          intro he
          exact hm ((heavy_clear _).mp he)
        obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rcases Finset.mem_union.mp (heavy_res_subset C D f hq) with left|right
        · have notOrd : ¬ordinary C := by
            intro ord
            have emptyHeavy := (heavy_clear C).mpr ord
            simpa [emptyHeavy] using left
          obtain ⟨A,B,hweak,notOrdB⟩ :=
            ih (input C (by simp [Action.inputs])) notOrd
          exact ⟨A,B,List.mem_cons_of_mem _ hweak,notOrdB⟩
        · have notOrd : ¬ordinary D := by
            intro ord
            have emptyHeavy := (heavy_clear D).mpr ord
            simpa [emptyHeavy] using right
          obtain ⟨A,B,hweak,notOrdB⟩ :=
            ih (input D (by simp [Action.inputs])) notOrd
          exact ⟨A,B,List.mem_cons_of_mem _ hweak,notOrdB⟩
    · obtain ⟨A,B,hweak,notOrdB⟩ := ih htail hm
      exact ⟨A,B,List.mem_cons_of_mem _ hweak,notOrdB⟩

private def weakActions (t : List (Action Var)) : List (Action Var) :=
  t.filter fun e => match e with
    | .weak _ _ => true
    | _ => false

private theorem weakActions_length (t : List (Action Var)) :
    (weakActions t).length = total t Action.weakCost := by
  induction t with
  | nil => simp [weakActions,total]
  | cons e t ih =>
    cases e with
    | ax C => simpa [weakActions,total,Action.weakCost] using ih
    | res C D f => simpa [weakActions,total,Action.weakCost] using ih
    | weak C D =>
      change (weakActions t).length + 1 = 1 + total t Action.weakCost
      rw [ih]
      omega

private theorem trace_suffix_of_mem {t : List (Action Var)}
    (tr : Traced raw t) {e : Action Var} (he : e ∈ t) :
    ∃ pre suf, t = pre ++ e :: suf ∧ Traced raw suf ∧
      ∀ C ∈ e.inputs, C ∈ suf.map Action.output := by
  induction tr with
  | nil => simp at he
  | @cons a t old rule input ih =>
    rcases List.mem_cons.mp he with same|later
    · subst e
      exact ⟨[],t,by simp,old,input⟩
    · obtain ⟨pre,suf,eq,subtrace,inputs⟩ := ih later
      refine ⟨a::pre,suf,?_,subtrace,inputs⟩
      simp [eq]

private theorem list_mem_eq_two_of_length_le_two {α : Type} {l : List α}
    {x y : α} (hlen : l.length ≤ 2) (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : ∀ z ∈ l, z = x ∨ z = y := by
  cases l with
  | nil => simp at hx
  | cons a rest =>
    cases rest with
    | nil =>
      simp at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    | cons b rest =>
      have restEmpty : rest = [] := by
        have hlen' : (a::b::rest).length ≤ 2 := hlen
        simp at hlen'
        omega
      subst rest
      have hx' : x=a ∨ x=b := by simpa using hx
      have hy' : y=a ∨ y=b := by simpa using hy
      intro z hz
      have hz' : z=a ∨ z=b := by simpa using hz
      rcases hx' with hxa|hxb <;> rcases hy' with hya|hyb
      · exact (hxy (hxa.trans hya.symm)).elim
      · subst x
        subst y
        simpa using hz'
      · subst x
        subst y
        simpa [or_comm] using hz'
      · exact (hxy (hxb.trans hyb.symm)).elim

private theorem weak_action_mem {t : List (Action Var)} {e : Action Var}
    (he : e ∈ t) (weak : ∃ C D, e = Action.weak C D) :
    e ∈ weakActions t := by
  apply List.mem_filter.mpr
  refine ⟨he,?_⟩
  obtain ⟨C,D,rfl⟩ := weak
  simp [weakActions]

private theorem output_tags_of_trace {t : List (Action Var)}
    (tr : Traced raw t) (Q : Guard)
    (weakTag : ∀ C D, Action.weak C D ∈ t →
      heavy D = ∅ ∨ heavy D = Q) :
    ∀ C ∈ t.map Action.output, heavy C = ∅ ∨ heavy C = Q := by
  revert weakTag
  induction tr with
  | nil => simp
  | @cons e t _ rule input ih =>
    intro weakTag C mem
    rcases List.mem_cons.mp mem with head|tail
    · subst C
      cases e with
      | ax C =>
        apply Or.inl
        apply (heavy_clear C).mpr
        intro q hq
        exact raw_no_nonsingleton C rule q hq
      | weak C D => exact weakTag C D (List.mem_cons_self ..)
      | res C D f =>
        have hc := ih (fun C D h => weakTag C D (List.mem_cons_of_mem _ h))
          C (input C (by simp [Action.inputs]))
        have hd := ih (fun C D h => weakTag C D (List.mem_cons_of_mem _ h))
          D (input D (by simp [Action.inputs]))
        have hu := heavy_resolution C D Q f rule hc hd
        rw [hu]
        rcases hc with hc|hc <;> rcases hd with hd|hd <;> simp [hc,hd]
    · exact ih (fun C D h => weakTag C D (List.mem_cons_of_mem _ h)) C tail

theorem mixed_ordinary_w2_structure {t : List (Action Var)}
    (tr : Traced raw t) (few : total t Action.weakCost ≤ 2)
    (S T : Guard) (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∃ A B Q,
      Action.weak A B ∈ t ∧ ordinary A ∧ ¬ordinary B ∧ heavy B = Q ∧
      Q.Nonempty ∧
      (∀ C ∈ t.map Action.output, heavy C = ∅ ∨ heavy C = Q) ∧
      (∀ C D, Action.weak C D ∈ t →
        (C=A ∧ D=B) ∨ (C=S ∧ D=T)) := by
  let ex : Action Var := Action.weak S T
  obtain ⟨pre,suf,split,sufTrace,sufInput⟩ := trace_suffix_of_mem tr exception
  have S_in_suf : S ∈ suf.map Action.output := by
    exact sufInput S (by simp [ex,Action.inputs])
  obtain ⟨A,B,firstInSuf,firstMixed⟩ :=
    mixed_output_has_weak sufTrace S_in_suf sourceMixed
  let first : Action Var := Action.weak A B
  have firstMem : first ∈ t := by
    rw [split]
    exact List.mem_append_right _ (List.mem_cons_of_mem ex firstInSuf)
  have firstNeEx : first ≠ ex := by
    intro eq
    have outEq : B = T := by
      simpa [first,ex,Action.output] using congrArg Action.output eq
    subst T
    exact firstMixed targetOrdinary
  have exWeak : ex ∈ weakActions t := weak_action_mem exception ⟨S,T,rfl⟩
  have firstWeak : first ∈ weakActions t := weak_action_mem firstMem ⟨A,B,rfl⟩
  have wlen : (weakActions t).length ≤ 2 := by
    rw [weakActions_length]
    exact few
  have only : ∀ e ∈ weakActions t, e=ex ∨ e=first :=
    list_mem_eq_two_of_length_le_two wlen exWeak firstWeak firstNeEx.symm
  have shapeWeak : ∀ C D, Action.weak C D ∈ t →
      (C=A ∧ D=B) ∨ (C=S ∧ D=T) := by
    intro C D h
    have hmem : Action.weak C D ∈ weakActions t :=
      weak_action_mem h ⟨C,D,rfl⟩
    rcases only _ hmem with eq|eq
    · right
      have : Action.weak C D = Action.weak S T := eq
      cases this
      exact ⟨rfl,rfl⟩
    · left
      have : Action.weak C D = Action.weak A B := eq
      cases this
      exact ⟨rfl,rfl⟩
  have firstTail : total suf Action.weakCost = 1 := by
    have firstSuffixWeak : 1 ≤ total suf Action.weakCost := by
      have mem := weak_action_mem firstInSuf ⟨A,B,rfl⟩
      have pos : 0 < (weakActions suf).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem mem)
      rw [weakActions_length] at pos
      exact pos
    have splitCost : total t Action.weakCost =
        total pre Action.weakCost + 1 + total suf Action.weakCost := by
      rw [split]
      simp [total,Action.weakCost,List.map_append,List.sum_append]
      omega
    rw [splitCost] at few
    omega
  have preZero : total pre Action.weakCost = 0 := by
    have splitCost : total t Action.weakCost =
        total pre Action.weakCost + 1 + total suf Action.weakCost := by
      rw [split]
      simp [total,Action.weakCost,List.map_append,List.sum_append]
      omega
    rw [splitCost] at few
    omega
  obtain ⟨pre₂,suf₂,split₂,suf₂Trace,suf₂Input⟩ :=
    trace_suffix_of_mem sufTrace firstInSuf
  have suf₂Zero : total suf₂ Action.weakCost = 0 := by
    have splitCost : total suf Action.weakCost =
        total pre₂ Action.weakCost + 1 + total suf₂ Action.weakCost := by
      rw [split₂]
      simp [total,Action.weakCost,List.map_append,List.sum_append]
      omega
    rw [splitCost] at firstTail
    omega
  have ordinary_before_first := no_weak_ordinary suf₂Trace suf₂Zero
  have sourceFirstOrd : ordinary A := by
    exact ordinary_before_first.2 A
      (suf₂Input A (by simp [first,Action.inputs]))
  let Q := heavy B
  have qNonempty : Q.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro empty
    exact firstMixed ((heavy_clear B).mp empty)
  have targetTag : ∀ C D, Action.weak C D ∈ t →
      heavy D = ∅ ∨ heavy D = Q := by
    intro C D h
    rcases shapeWeak C D h with ⟨hca,hdb⟩|⟨hcs,hdt⟩
    · rw [hdb]; exact Or.inr rfl
    · rw [hdt]
      exact Or.inl ((heavy_clear T).mpr targetOrdinary)
  have allTags : ∀ C ∈ t.map Action.output,
      heavy C = ∅ ∨ heavy C = Q :=
    output_tags_of_trace tr Q targetTag
  exact ⟨A,B,Q,firstMem,sourceFirstOrd,firstMixed,rfl,qNonempty,allTags,shapeWeak⟩

-- Insert in PEqualNP.Outside.Astra178.Missing after MixedW2Structure.
-- These lemmas discharge the clause-level obligations passed to
-- `projected_restriction_game` for the projection using the exceptional target.

private abbrev light (C : Guard) : Guard :=
  PEqualNP.Outside.Astra178.HeavyComplement.light C

private def projection (T C : Guard) : Guard :=
  if heavy C = ∅ then C else light C ∪ T

private theorem projection_ordinary (T C : Guard) (ordT : ordinary T) :
    ordinary (projection T C) := by
  classical
  by_cases clear : heavy C = ∅
  · simpa [projection,clear] using (heavy_clear C).mp clear
  · intro q hq
    simp only [projection,if_neg clear,Finset.mem_union] at hq
    rcases hq with hq|hq
    · exact (Finset.mem_filter.mp hq).2
    · exact ordT q hq

private theorem projection_eq_ordinary (T C : Guard)
    (clear : heavy C = ∅) : projection T C = C := by
  simp [projection,clear]

private theorem projection_eq_target (T : Guard) (ordT : ordinary T) :
    projection T T = T := by
  have clear : heavy T = ∅ := (heavy_clear T).mpr ordT
  exact projection_eq_ordinary T T clear

private theorem sat_original_projection (T Q C : Guard)
    (tag : heavy C = ∅ ∨ heavy C = Q)
    (heavy_implies_T : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T) :
    ∀ d, LinClauseSat (assignment d) C →
      LinClauseSat (assignment d) (projection T C) := by
  intro d hc
  rcases tag with clear|tag
  · rw [projection_eq_ordinary T C clear]
    exact hc
  · by_cases qempty : Q = ∅
    · have clear : heavy C = ∅ := by rw [tag,qempty]
      exact (projection_eq_ordinary T C clear).symm ▸ hc
    · have hs := PEqualNP.Outside.Astra178.HeavyComplement.tau_sound_from_original
        C T Q tag heavy_implies_T (assignment d) hc
      simpa [projection,tag,qempty,
        PEqualNP.Outside.Astra178.HeavyComplement.tau] using hs

private theorem bad_projection_original (T Q C : Guard)
    (tag : heavy C = ∅ ∨ heavy C = Q)
    (heavy_implies_T : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T) :
    ∀ d, bad (projection T C) d → bad C d := by
  intro d h
  rcases tag with clear|tag
  · simpa [projection,clear,bad] using h
  · by_cases qempty : Q = ∅
    · have clear : heavy C = ∅ := by rw [tag,qempty]
      simpa [projection,clear,bad] using h
    · have ht : ¬ LinClauseSat (assignment d)
          (PEqualNP.Outside.Astra178.HeavyComplement.tau C T) := by
        simpa [projection,tag,qempty,
          PEqualNP.Outside.Astra178.HeavyComplement.tau,bad] using h
      simpa [bad] using
        (PEqualNP.Outside.Astra178.HeavyComplement.tau_false_implies_original_false
          C T Q tag heavy_implies_T (assignment d) ht)

private theorem bad_original_projection
    (T C : Guard) (ordinaryC : ordinary C) (d : Input)
    (badC : bad C d) : bad (projection T C) d := by
  have clear : heavy C = ∅ := (heavy_clear C).mpr ordinaryC
  simpa [projection,clear] using badC

private theorem bad_tau_parent_projection (T Q C : Guard)
    (tag : heavy C = ∅ ∨ heavy C = Q) (qpos : Q.Nonempty)
    (d : Input)
    (h : ¬ LinClauseSat (assignment d) (light C ∪ T)) :
    bad (projection T C) d := by
  rcases tag with clear|tag
  · have ord : ordinary C := (heavy_clear C).mp clear
    have lc : light C = C := by
      ext q
      unfold light PEqualNP.Outside.Astra178.HeavyComplement.light
      simp only [Finset.mem_filter]
      constructor
      · exact And.left
      · intro hq
        exact ⟨hq, ord q hq⟩
    have hc : ¬ LinClauseSat (assignment d) C := by
      intro sat
      apply h
      obtain ⟨q,hq,hqSat⟩ := sat
      exact ⟨q, by rw [lc]; exact Finset.mem_union_left _ hq, hqSat⟩
    simpa [projection,clear,bad] using hc
  · have ne : Q ≠ ∅ := qpos.ne_empty
    simpa [projection,tag,ne,
      PEqualNP.Outside.Astra178.HeavyComplement.tau,bad] using h

private theorem bad_tau_of_bad_target (T C : Guard) (nonempty : heavy C ≠ ∅)
    (weak : ∀ a : Var→Bool, LinClauseSat a C → LinClauseSat a T)
    (d : Input) (badT : bad T d) : bad (projection T C) d := by
  intro sat
  have badTau : ¬ LinClauseSat (assignment d)
      (PEqualNP.Outside.Astra178.HeavyComplement.tau C T) :=
    PEqualNP.Outside.Astra178.HeavyComplement.exceptional_weak_bad_tau C T weak
      (assignment d) badT
  have satTau : LinClauseSat (assignment d)
      (PEqualNP.Outside.Astra178.HeavyComplement.tau C T) := by
    simpa [projection,nonempty,
      PEqualNP.Outside.Astra178.HeavyComplement.tau] using sat
  exact badTau satTau

private theorem action_sound_of_mem {t : List (Action Var)}
    (tr : Traced raw t) {e : Action Var} (he : e ∈ t) : e.sound raw := by
  induction tr generalizing e with
  | nil => simp at he
  | @cons a t old rule inputs ih =>
    rcases List.mem_cons.mp he with same|tail
    · subst e
      exact rule
    · exact ih tail

private theorem action_inputs_in_trace {t : List (Action Var)}
    (tr : Traced raw t) {e : Action Var} (he : e ∈ t) :
    ∀ C ∈ e.inputs, C ∈ t.map Action.output := by
  induction tr generalizing e with
  | nil => simp at he
  | @cons a t old rule inputs ih =>
    intro C hc
    rcases List.mem_cons.mp he with same|tail
    · subst e
      exact List.mem_cons_of_mem _ (inputs C hc)
    · exact List.mem_cons_of_mem _ (ih tail C hc)

private theorem projected_exception_weak_step {t : List (Action Var)}
    (tr : Traced raw t) (few : total t Action.weakCost ≤ 2)
    (S T : Guard) (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∀ C D, Action.weak C D ∈ t → ∀ d,
      bad (projection T D) d → bad (projection T C) d := by
  obtain ⟨A,B,Q,first,ordA,mixedB,hB,qpos,tags,shape⟩ :=
    mixed_ordinary_w2_structure tr few S T exception sourceMixed targetOrdinary
  have Smem : S ∈ t.map Action.output :=
    action_inputs_in_trace tr exception S (by simp [Action.inputs])
  have tagS : heavy S = Q := by
    rcases tags S Smem with clear|same
    · exact False.elim (sourceMixed ((heavy_clear S).mp clear))
    · exact same
  have weakST : ∀ a : Var→Bool, LinClauseSat a S → LinClauseSat a T := by
    have sound := action_sound_of_mem tr exception
    simpa [Action.sound] using sound
  have heavyToT : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T :=
    PEqualNP.Outside.Astra178.HeavyComplement.weak_target_follows_each_heavy_literal
      S T Q tagS weakST
  have clearA : heavy A = ∅ := (heavy_clear A).mpr ordA
  have clearT : heavy T = ∅ := (heavy_clear T).mpr targetOrdinary
  have weakAB : ∀ a : Var→Bool, LinClauseSat a A → LinClauseSat a B := by
    have sound := action_sound_of_mem tr first
    simpa [Action.sound] using sound
  intro C D h d badD
  rcases shape C D h with ⟨hca,hdb⟩|⟨hcs,hdt⟩
  · have badB : bad (projection T B) d := by simpa [hdb] using badD
    intro satProjA
    have satA : LinClauseSat (assignment d) A := by
      simpa [hca,projection,clearA] using satProjA
    exact badB (sat_original_projection T Q B (Or.inr hB) heavyToT d
      (weakAB (assignment d) satA))
  · have badT : bad T d := by
      simpa [hdt,projection,clearT,bad] using badD
    have result := bad_tau_of_bad_target T S (by rw [tagS]; exact qpos.ne_empty)
      weakST d badT
    simpa [hcs] using result

private theorem projected_exception_raw_id
    {T : Guard} (C : Guard) (hc : C ∈ raw) : projection T C = C := by
  have ord : ordinary C := fun q hq => raw_no_nonsingleton C hc q hq
  exact projection_eq_ordinary T C ((heavy_clear C).mpr ord)

private theorem projected_exception_rectangles {t : List (Action Var)}
    (tr : Traced raw t) (few : total t Action.weakCost ≤ 2)
    (S T : Guard) (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∀ C ∈ t.map Action.output, RectRigid.rectangle (bad (projection T C)) := by
  obtain ⟨_,_,Q,_,_,_,_,tags,_⟩ :=
    mixed_ordinary_w2_structure tr few S T exception sourceMixed targetOrdinary
  intro C hc
  exact bad_rectangle (projection T C) (projection_ordinary T C targetOrdinary)

private theorem projected_exception_res_tags {t : List (Action Var)}
    (tr : Traced raw t) (few : total t Action.weakCost ≤ 2)
    (S T : Guard) (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∃ Q, Q.Nonempty ∧ heavy S = Q ∧
      (∀ C ∈ t.map Action.output, heavy C = ∅ ∨ heavy C = Q) ∧
      ∀ C D f, Action.res C D f ∈ t →
        heavy (Action.res C D f).output = heavy C ∪ heavy D := by
  obtain ⟨_,_,Q,_,_,_,_,qpos,tags,_⟩ :=
    mixed_ordinary_w2_structure tr few S T exception sourceMixed targetOrdinary
  have Smem : S ∈ t.map Action.output :=
    action_inputs_in_trace tr exception S (by simp [Action.inputs])
  have tagS : heavy S = Q := by
    rcases tags S Smem with clear|same
    · exact False.elim (sourceMixed ((heavy_clear S).mp clear))
    · exact same
  refine ⟨Q,qpos,tagS,tags,?_⟩
  intro C D f he
  have hc : heavy C = ∅ ∨ heavy C = Q :=
    tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
  have hd : heavy D = ∅ ∨ heavy D = Q :=
    tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
  have rs : (f,false)∈C ∧ (f,true)∈D := by
    simpa [Action.sound] using action_sound_of_mem tr he
  exact heavy_resolution C D Q f rs hc hd

private theorem test_feature (f : Finset Var) (d : Input) :
    test f d ↔ featureBit f d = true := by
  simp [test,featureBit]

private theorem projected_exception_resolution_branches
    {t : List (Action Var)} (tr : Traced raw t)
    (few : total t Action.weakCost ≤ 2) (S T : Guard)
    (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∀ C D f, Action.res C D f ∈ t → ∀ d,
      bad (projection T (Action.res C D f).output) d → test f d →
        bad (projection T C) d := by
  obtain ⟨Q,qpos,tagS,tags,resTags⟩ :=
    projected_exception_res_tags tr few S T exception sourceMixed targetOrdinary
  have qne : Q ≠ ∅ := qpos.ne_empty
  have weakST : ∀ a : Var→Bool, LinClauseSat a S → LinClauseSat a T := by
    simpa [Action.sound] using action_sound_of_mem tr exception
  have heavyToT : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T :=
    PEqualNP.Outside.Astra178.HeavyComplement.weak_target_follows_each_heavy_literal
      S T Q tagS weakST
  intro C D f he d badR bit
  have rule : (f,false)∈C ∧ (f,true)∈D := by
    simpa [Action.sound] using action_sound_of_mem tr he
  have tagC : heavy C=∅ ∨ heavy C=Q :=
    tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
  have tagD : heavy D=∅ ∨ heavy D=Q :=
    tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
  have tagR : heavy (Action.res C D f).output=∅ ∨
      heavy (Action.res C D f).output=Q := by
    rw [resTags C D f he]
    rcases tagC with hc|hc <;> rcases tagD with hd|hd <;>
      simp [hc,hd]
  have pivotFalse : ¬ LinEqSat (assignment d) (f,false) := by
    intro sat
    have fb := (feature_literal (f,false) d).mp sat
    have ft := (test_feature f d).mp bit
    rw [ft] at fb
    cases fb
  rcases tagR with clearR|tagR
  · have clearC : heavy C=∅ := by
      have h := resTags C D f he
      rw [clearR] at h
      have := Finset.union_eq_empty.mp h.symm
      exact this.1
    have hfalse : ¬ LinClauseSat (assignment d)
        (Action.res C D f).output := by
      simpa [projection,clearR,bad] using badR
    have hparent := PEqualNP.Outside.Astra178.HeavyComplement.resolution_false_left
      C D f rule.1 rule.2 (assignment d) hfalse pivotFalse
    simpa [projection,clearC,bad] using hparent
  · have notTaut : ¬ PEqualNP.Outside.Astra178.HeavyComplement.tautological T := by
      intro taut
      have univ : universal (projection T (Action.res C D f).output) := by
        intro d'
        have ht := taut (assignment d')
        have form : projection T (Action.res C D f).output =
            PEqualNP.Outside.Astra178.HeavyComplement.tau
              (Action.res C D f).output T := by
          simp [projection,tagR,qpos.ne_empty,
            PEqualNP.Outside.Astra178.HeavyComplement.tau]
        rw [form]
        obtain ⟨q,hq,sat⟩ := ht
        exact ⟨q,Finset.mem_union_right _ hq,sat⟩
      exact badR (univ d)
    have free := PEqualNP.Outside.Astra178.HeavyComplement.non_taut_weak_target_forces_complement_free
      S T Q tagS weakST notTaut
    have hv := PEqualNP.Outside.Astra178.HeavyComplement.complementary_free_tagged_resolution_is_unit
      C D Q f tagC tagD rule.1 rule.2 free
    have pivot := Finset.card_eq_one.mp hv
    have hfalse : ¬ LinClauseSat (assignment d)
        (PEqualNP.Outside.Astra178.HeavyComplement.tau
          (Action.res C D f).output T) := by
      simpa [projection,tagR,qpos.ne_empty,
        PEqualNP.Outside.Astra178.HeavyComplement.tau,bad] using badR
    have hparent := PEqualNP.Outside.Astra178.HeavyComplement.tau_resolution_false_left
      C D (Action.res C D f).output T Q f rule.1 rule.2 rfl tagR heavyToT
      (assignment d) hfalse pivotFalse
    exact bad_tau_parent_projection T Q C tagC qpos d hparent

private theorem projected_exception_resolution_right
    {t : List (Action Var)} (tr : Traced raw t)
    (few : total t Action.weakCost ≤ 2) (S T : Guard)
    (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∀ C D f, Action.res C D f ∈ t → ∀ d,
      bad (projection T (Action.res C D f).output) d → ¬test f d →
        bad (projection T D) d := by
  obtain ⟨Q,qpos,tagS,tags,resTags⟩ :=
    projected_exception_res_tags tr few S T exception sourceMixed targetOrdinary
  have weakST : ∀ a : Var→Bool, LinClauseSat a S → LinClauseSat a T := by
    simpa [Action.sound] using action_sound_of_mem tr exception
  have heavyToT : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T :=
    PEqualNP.Outside.Astra178.HeavyComplement.weak_target_follows_each_heavy_literal
      S T Q tagS weakST
  intro C D f he d badR bit
  have rule : (f,false)∈C ∧ (f,true)∈D := by
    simpa [Action.sound] using action_sound_of_mem tr he
  have tagC : heavy C=∅ ∨ heavy C=Q :=
    tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
  have tagD : heavy D=∅ ∨ heavy D=Q :=
    tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
  have tagR : heavy (Action.res C D f).output=∅ ∨
      heavy (Action.res C D f).output=Q := by
    rw [resTags C D f he]
    rcases tagC with hc|hc <;> rcases tagD with hd|hd <;>
      simp [hc,hd]
  have pivotTrue : ¬ LinEqSat (assignment d) (f,true) := by
    intro sat
    have fb := (feature_literal (f,true) d).mp sat
    have ft : featureBit f d = false := by
      cases h : featureBit f d with
      | false => rfl
      | true => exact False.elim (bit ((test_feature f d).mpr h))
    rw [ft] at fb
    cases fb
  rcases tagR with clearR|tagR
  · have clearD : heavy D=∅ := by
      have h := resTags C D f he
      rw [clearR] at h
      have := Finset.union_eq_empty.mp h.symm
      exact this.2
    have hfalse : ¬ LinClauseSat (assignment d)
        (Action.res C D f).output := by
      simpa [projection,clearR,bad] using badR
    have hparent := PEqualNP.Outside.Astra178.HeavyComplement.resolution_false_right
      C D f rule.1 rule.2 (assignment d) hfalse pivotTrue
    simpa [projection,clearD,bad] using hparent
  · have notTaut : ¬ PEqualNP.Outside.Astra178.HeavyComplement.tautological T := by
      intro taut
      have univ : universal (projection T (Action.res C D f).output) := by
        intro d'
        have ht := taut (assignment d')
        have form : projection T (Action.res C D f).output =
            PEqualNP.Outside.Astra178.HeavyComplement.tau
              (Action.res C D f).output T := by
          simp [projection,tagR,qpos.ne_empty,
            PEqualNP.Outside.Astra178.HeavyComplement.tau]
        rw [form]
        obtain ⟨q,hq,sat⟩ := ht
        exact ⟨q,Finset.mem_union_right _ hq,sat⟩
      exact badR (univ d)
    have free := PEqualNP.Outside.Astra178.HeavyComplement.non_taut_weak_target_forces_complement_free
      S T Q tagS weakST notTaut
    have _hv := PEqualNP.Outside.Astra178.HeavyComplement.complementary_free_tagged_resolution_is_unit
      C D Q f tagC tagD rule.1 rule.2 free
    have hfalse : ¬ LinClauseSat (assignment d)
        (PEqualNP.Outside.Astra178.HeavyComplement.tau
          (Action.res C D f).output T) := by
      simpa [projection,tagR,qpos.ne_empty,
        PEqualNP.Outside.Astra178.HeavyComplement.tau,bad] using badR
    have hparent := PEqualNP.Outside.Astra178.HeavyComplement.tau_resolution_false_right
      C D (Action.res C D f).output T Q f rule.1 rule.2 rfl tagR heavyToT
      (assignment d) hfalse pivotTrue
    exact bad_tau_parent_projection T Q D tagD qpos d hparent

private theorem projected_exception_resolution_skips
    {t : List (Action Var)} (tr : Traced raw t)
    (few : total t Action.weakCost ≤ 2) (S T : Guard)
    (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    (∀ C D f, Action.res C D f ∈ t → universal C → ∀ d,
      bad (projection T (Action.res C D f).output) d → bad (projection T D) d) ∧
    (∀ C D f, Action.res C D f ∈ t → universal D → ∀ d,
      bad (projection T (Action.res C D f).output) d → bad (projection T C) d) := by
  obtain ⟨Q,qpos,tagS,tags,resTags⟩ :=
    projected_exception_res_tags tr few S T exception sourceMixed targetOrdinary
  have weakST : ∀ a : Var→Bool, LinClauseSat a S → LinClauseSat a T := by
    simpa [Action.sound] using action_sound_of_mem tr exception
  have heavyToT : ∀ q∈Q, ∀ a : Var→Bool,
      LinEqSat a q → LinClauseSat a T :=
    PEqualNP.Outside.Astra178.HeavyComplement.weak_target_follows_each_heavy_literal
      S T Q tagS weakST
  constructor
  · intro C D f he allC d badR satProjD
    have rule : (f,false)∈C ∧ (f,true)∈D := by
      simpa [Action.sound] using action_sound_of_mem tr he
    have tagC : heavy C=∅ ∨ heavy C=Q :=
      tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
    have tagD : heavy D=∅ ∨ heavy D=Q :=
      tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
    have tagR : heavy (Action.res C D f).output=∅ ∨
        heavy (Action.res C D f).output=Q := by
      rw [resTags C D f he]
      rcases tagC with hc|hc <;> rcases tagD with hd|hd <;> simp [hc,hd]
    have satD : LinClauseSat (assignment d) D := by
      rcases tagD with clearD|sameD
      · simpa [projection,clearD] using satProjD
      · have nonempty : Q ≠ ∅ := qpos.ne_empty
        have formD : projection T D = light D ∪ T := by
          simp [projection,sameD,nonempty]
        rw [formD] at satProjD
        obtain ⟨q,hq,satq⟩ := satProjD
        rcases Finset.mem_union.mp hq with lightq|targetq
        · exact ⟨q,(Finset.mem_filter.mp lightq).1,satq⟩
        · have tagR' : heavy (Action.res C D f).output=Q := by
            rw [resTags C D f he,sameD]
            rcases tagC with hc|hc <;> simp [hc]
          have formR : projection T (Action.res C D f).output =
              light (Action.res C D f).output ∪ T := by
            simp [projection,tagR',nonempty]
          have satR : LinClauseSat (assignment d)
              (projection T (Action.res C D f).output) := by
            rw [formR]
            exact ⟨q,Finset.mem_union_right _ targetq,satq⟩
          exact (badR satR).elim
    have satC := allC d
    have satRes := PEqualNP.Outside.Astra178.HeavyComplement.resolution_sound
      C D f rule.1 rule.2 satC satD
    exact (badR (sat_original_projection T Q (Action.res C D f).output tagR
      heavyToT d satRes)).elim
  · intro C D f he allD d badR satProjC
    have rule : (f,false)∈C ∧ (f,true)∈D := by
      simpa [Action.sound] using action_sound_of_mem tr he
    have tagC : heavy C=∅ ∨ heavy C=Q :=
      tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
    have tagD : heavy D=∅ ∨ heavy D=Q :=
      tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
    have tagR : heavy (Action.res C D f).output=∅ ∨
        heavy (Action.res C D f).output=Q := by
      rw [resTags C D f he]
      rcases tagC with hc|hc <;> rcases tagD with hd|hd <;> simp [hc,hd]
    have satC : LinClauseSat (assignment d) C := by
      rcases tagC with clearC|sameC
      · simpa [projection,clearC] using satProjC
      · have nonempty : Q ≠ ∅ := qpos.ne_empty
        have formC : projection T C = light C ∪ T := by
          simp [projection,sameC,nonempty]
        rw [formC] at satProjC
        obtain ⟨q,hq,satq⟩ := satProjC
        rcases Finset.mem_union.mp hq with lightq|targetq
        · exact ⟨q,(Finset.mem_filter.mp lightq).1,satq⟩
        · have tagR' : heavy (Action.res C D f).output=Q := by
            rw [resTags C D f he,sameC]
            rcases tagD with hd|hd <;> simp [hd]
          have formR : projection T (Action.res C D f).output =
              light (Action.res C D f).output ∪ T := by
            simp [projection,tagR',nonempty]
          have satR : LinClauseSat (assignment d)
              (projection T (Action.res C D f).output) := by
            rw [formR]
            exact ⟨q,Finset.mem_union_right _ targetq,satq⟩
          exact (badR satR).elim
    have satD := allD d
    have satRes := PEqualNP.Outside.Astra178.HeavyComplement.resolution_sound
      C D f rule.1 rule.2 satC satD
    exact (badR (sat_original_projection T Q (Action.res C D f).output tagR
      heavyToT d satRes)).elim

private theorem projected_exception_unit_res
    {t : List (Action Var)} (tr : Traced raw t)
    (few : total t Action.weakCost ≤ 2) (S T : Guard)
    (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∀ C D f, Action.res C D f ∈ t →
      ¬ universal (projection T (Action.res C D f).output) →
      ¬ universal C → ¬ universal D → ∃ v, f={v} := by
  obtain ⟨Q,qpos,tagS,tags,resTags⟩ :=
    projected_exception_res_tags tr few S T exception sourceMixed targetOrdinary
  have qne : Q ≠ ∅ := qpos.ne_empty
  have weakST : ∀ a : Var→Bool, LinClauseSat a S → LinClauseSat a T := by
    simpa [Action.sound] using action_sound_of_mem tr exception
  intro C D f he notG _ _
  have rule : (f,false)∈C ∧ (f,true)∈D := by
    simpa [Action.sound] using action_sound_of_mem tr he
  have tagC : heavy C=∅ ∨ heavy C=Q :=
    tags C (action_inputs_in_trace tr he C (by simp [Action.inputs]))
  have tagD : heavy D=∅ ∨ heavy D=Q :=
    tags D (action_inputs_in_trace tr he D (by simp [Action.inputs]))
  have tagR : heavy (Action.res C D f).output=∅ ∨
      heavy (Action.res C D f).output=Q := by
    rw [resTags C D f he]
    rcases tagC with hc|hc <;> rcases tagD with hd|hd <;> simp [hc,hd]
  rcases tagR with clearR|sameR
  · have allEmpty : heavy C ∪ heavy D = ∅ := by
      have h := resTags C D f he
      rw [clearR] at h
      exact h.symm
    have hc : heavy C = ∅ := (Finset.union_eq_empty.mp allEmpty).1
    have ordC := (heavy_clear C).mp hc
    have unit : f.card=1 := ordC (f,false) rule.1
    exact ⟨(Finset.card_eq_one.mp unit).choose,(Finset.card_eq_one.mp unit).choose_spec⟩
  · have notTaut : ¬ PEqualNP.Outside.Astra178.HeavyComplement.tautological T := by
      intro taut
      apply notG
      intro d
      have ht := taut (assignment d)
      have form : projection T (Action.res C D f).output =
          PEqualNP.Outside.Astra178.HeavyComplement.tau
            (Action.res C D f).output T := by
          simp [projection,sameR,qne,
            PEqualNP.Outside.Astra178.HeavyComplement.tau]
      rw [form]
      obtain ⟨q,hq,sat⟩ := ht
      exact ⟨q,Finset.mem_union_right _ hq,sat⟩
    have tagS : heavy S=Q := by
      have Smem := action_inputs_in_trace tr exception S (by simp [Action.inputs])
      rcases tags S Smem with clear|same
      · exact False.elim (sourceMixed ((heavy_clear S).mp clear))
      · exact same
    have free := PEqualNP.Outside.Astra178.HeavyComplement.non_taut_weak_target_forces_complement_free
      S T Q tagS weakST notTaut
    have unit := PEqualNP.Outside.Astra178.HeavyComplement.complementary_free_tagged_resolution_is_unit
      C D Q f tagC tagD rule.1 rule.2 free
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp unit
    exact ⟨v,hv⟩

theorem mixed_exception_restriction_game {t : List (Action Var)}
    (tr : Traced raw t) (empty : (∅ : Guard) ∈ t.map Action.output)
    (few : total t Action.weakCost ≤ 2)
    (S T : Guard) (exception : Action.weak S T ∈ t)
    (sourceMixed : ¬ordinary S) (targetOrdinary : ordinary T) :
    ∃ vs : List Var, 85 + total t Action.weakCost + vs.length ≤ t.length ∧
      Solves rect asks
        (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  let proj : Guard → Guard := projection T
  have rawId : ∀ C∈raw, proj C=C := by
    intro C hc
    exact projected_exception_raw_id C hc
  have projEmpty : proj (∅ : Guard)=∅ := by
    have ord : ordinary (∅ : Guard) := by
      intro q hq
      simp at hq
    exact projection_eq_ordinary T ∅ ((heavy_clear _).mpr ord)
  have shapes := projected_exception_rectangles tr few S T exception sourceMixed targetOrdinary
  have rects : ∀ C∈t.map Action.output, RectRigid.rectangle (bad (proj C)) := by
    intro C hc
    simpa [proj] using shapes C hc
  have weakStep := projected_exception_weak_step tr few S T exception sourceMixed targetOrdinary
  have skips := projected_exception_resolution_skips tr few S T exception sourceMixed targetOrdinary
  have left := projected_exception_resolution_branches tr few S T exception sourceMixed targetOrdinary
  have right := projected_exception_resolution_right tr few S T exception sourceMixed targetOrdinary
  have unit := projected_exception_unit_res tr few S T exception sourceMixed targetOrdinary
  exact projected_restriction_game tr empty proj rawId projEmpty rects weakStep
    skips.1 skips.2 left right unit

theorem restriction_game_eighteen_queries {vs : List (Fin 5 × Fin 4)}
    (game : Solves rect asks
      (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs) :
    18 ≤ vs.length := by
  have localLower (c : BigCell) : 10 ≤ RestrictionBudgets.kept vs c := by
    have h := PEqualNP.Outside.SmallRigid.ten_questions _
      (restrict_missing c vs game)
    rw [project_length] at h
    exact h
  exact RestrictionBudgets.eighteen_queries vs localLower

theorem game_budget_107_when_weak_cost_ge_four {t : List (Action Var)}
    {vs : List (Fin 5 × Fin 4)}
    (budget : 85 + total t Action.weakCost + vs.length ≤ t.length)
    (game : Solves rect asks
      (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs)
    (weakAtLeastFour : 4 ≤ total t Action.weakCost) :
    107 ≤ t.length := by
  have lower := restriction_game_eighteen_queries game
  omega

theorem at_most_two_weaks_game {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard) ∈ t.map Action.output) (few : total t Action.weakCost ≤ 2) :
    ∃ vs : List Var, 85 + total t Action.weakCost + vs.length ≤ t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  classical
  by_cases exc : ∃ S T : Guard, Action.weak S T ∈ t ∧ ¬ordinary S ∧ ordinary T
  · obtain ⟨S,T,mem,source,target⟩ := exc
    exact mixed_exception_restriction_game tr empty few S T mem source target
  · apply two_weak_ordinary_parents_game tr empty few
    intro S T m ordinaryT
    by_contra mixed
    exact exc ⟨S,T,m,mixed,ordinaryT⟩

theorem two_weak_trace_length {t : List (Action Var)} (tr : Traced raw t)
    (empty : (∅ : Guard) ∈ t.map Action.output) (few : total t Action.weakCost ≤ 2) :
    103 + total t Action.weakCost ≤ t.length := by
  obtain ⟨vs,budget,game⟩ := at_most_two_weaks_game tr empty few
  have lower := restriction_game_eighteen_queries game
  omega

#print axioms mixed_exception_restriction_game
#print axioms at_most_two_weaks_game
#print axioms two_weak_trace_length


end PEqualNP.Outside.Astra178.Missing
