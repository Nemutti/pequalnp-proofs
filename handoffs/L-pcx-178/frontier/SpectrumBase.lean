import PEqualNP.Defs.ProofComplexityLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Function.Basic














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

theorem raw_no_nonsingleton : ∀ C ∈ raw, ∀ q ∈ C, q.1.card = 1 := by
  intro C hc q hq
  rcases Finset.mem_union.mp hc with row | edge
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
    simp
  · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp edge
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
    simp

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

private theorem lin_clause_sat' (a : Var → Bool) (C : Clause Var) :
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

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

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

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

variable {W : Type} [DecidableEq W] [Fintype W]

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

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

def pos (x : V) : LinEq V := ({x},true)

theorem singleton_sat (a : V → Bool) (x : V) (s : Bool) :
    LinEqSat a (({x} : Finset V),s) ↔ a x = s := by
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases h : a x <;> cases s <;> simp

def removeBird (a : V → Bool) (x : V) := Function.update a x false

theorem positive_trace {F : Finset (LinClause V)} (edges : Finset (Finset V))
    (rawHas : edges.image encode ⊆ F) (E : Finset V) (x : V) (hx : x ∈ E)
    (a : V → Bool) (ax : a x = true)
    (ordinary : ∀ C ∈ F, ∀ q ∈ C, q.1.card = 1)
    (sole : ∀ C ∈ F, ¬ LinClauseSat a C → C = encode E)
    {t : List (Action V)} (ht : Traced F t) (zero : (∅ : LinClause V) ∈ t.map Action.output) :
    ∃ e ∈ t, match e with
      | .ax _ => False
      | .res C _ f => f = {x} ∧ (C ∉ edges.image encode ∨ C = encode E)
      | .weak C _ => pos x ∈ C ∧ ¬ LinClauseSat (removeBird a x) C := by
  classical
  let K := edges.image encode
  let b := removeBird a x
  have changeAt : b x = false := by simp [b,removeBird]
  have same {y : V} (ne : y ≠ x) : b y = a y := Function.update_of_ne ne _ _
  have orig (C : LinClause V) (hC : C ∈ F) (diff : C ≠ encode E) : LinClauseSat a C := by
    by_contra h
    exact diff (sole C hC h)
  by_contra none
  have avoid (e : Action V) (he : e ∈ t) : ¬ (match e with
      | .ax _ => False
      | .res C _ f => f = {x} ∧ (C ∉ K ∨ C = encode E)
      | .weak C _ => pos x ∈ C ∧ ¬ LinClauseSat b C) := by
    cases e <;> exact fun h => none ⟨_,he,h⟩
  let P (C : LinClause V) := LinClauseSat b C ∨ pos x ∈ C
  have inv := trace_invariant ht P (by
    intro e he valid prev
    cases e with
    | ax C =>
      by_cases sat : LinClauseSat b C
      · exact Or.inl sat
      by_cases eq : C = encode E
      · apply Or.inl
        exact ⟨neg x,eq ▸ neg_in.mpr hx,(singleton_sat b x false).mpr changeAt⟩
      obtain ⟨⟨f,s⟩,mem,satisfied⟩ := orig C valid eq
      obtain ⟨y,fy⟩ := Finset.card_eq_one.mp (ordinary C valid _ mem)
      change f = {y} at fy
      subst f
      have ay := (singleton_sat a y s).mp satisfied
      by_cases ne : y ≠ x
      · exact False.elim (sat ⟨_,mem,(singleton_sat b y s).mpr ((same ne).trans ay)⟩)
      · have ex := Classical.not_not.mp ne
        subst y
        have es : s = true := ay.symm.trans ax
        subst s
        apply Or.inr
        change (({x} : Finset V),true) ∈ C
        simpa only [ax] using mem
    | res C D f =>
      by_cases cs : LinClauseSat b C
      · by_cases ds : LinClauseSat b D
        · exact Or.inl (resolution_sound ⟨f,valid.1,valid.2,rfl⟩ cs ds)
        have xd := (prev D (by simp [Action.inputs])).resolve_left ds
        by_cases pivot : pos x = (f,true)
        · have fx : f = {x} := (congrArg Prod.fst pivot).symm
          by_cases raw : C ∈ K
          · by_cases eq : C = encode E
            · exact False.elim (avoid (.res C D f) he ⟨fx,Or.inr eq⟩)
            obtain ⟨q,hq,sq⟩ := orig C (rawHas raw) eq
            obtain ⟨J,_,Jc⟩ := Finset.mem_image.mp raw
            have qJ := Jc.symm ▸ hq
            obtain ⟨y,_,ey⟩ := Finset.mem_image.mp (show q ∈ encode J from qJ)
            subst q
            have ay := (singleton_sat a y false).mp sq
            have ne : y ≠ x := by intro ex; subst y; simp [ax] at ay
            have diff : neg y ≠ (f,false) := by
              intro h
              exact ne (Finset.singleton_inj.mp ((congrArg Prod.fst h).trans fx))
            exact Or.inl ⟨neg y,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨diff,hq⟩),
              (singleton_sat b y false).mpr ((same ne).trans ay)⟩
          · exact False.elim (avoid (.res C D f) he ⟨fx,Or.inl raw⟩)
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨pivot,xd⟩))
      · have xc := (prev C (by simp [Action.inputs])).resolve_left cs
        have diff : pos x ≠ (f,false) := fun h => Bool.false_ne_true (congrArg Prod.snd h.symm)
        exact Or.inr (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨diff,xc⟩))
    | weak C D =>
      by_cases cs : LinClauseSat b C
      · exact Or.inl (valid b cs)
      exact False.elim (avoid (.weak C D) he ⟨(prev C (by simp [Action.inputs])).resolve_left cs,cs⟩)) ∅ zero
  rcases inv with sat | mem
  · simpa [LinClauseSat] using sat
  · exact Finset.notMem_empty _ mem

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

theorem negative_trace {F K : Finset (LinClause V)} (rawHas : K ⊆ F)
    (x y : V) (ne : x ≠ y) (a : V → Bool)
    (sole : ∀ C ∈ F, ¬ LinClauseSat a C → C = encode {x,y})
    {t : List (Action V)} (ht : Traced F t) (zero : (∅ : LinClause V) ∈ t.map Action.output) :
    ∃ e ∈ t, match e with
      | .ax _ => False
      | .res C _ f => C ∉ K ∧ (f = {x} ∨ f = {y})
      | .weak C _ => (neg x ∈ C ∨ neg y ∈ C) ∧ ¬ LinClauseSat a C := by
  by_contra none
  let P (L : LinClause V) := LinClauseSat a L ∨ ∃ z ∈ ({x,y} : Finset V), neg z ∈ L
  have inv := trace_invariant ht P (by
    intro e he valid prev
    cases e with
    | ax C =>
      by_cases cs : LinClauseSat a C
      · exact Or.inl cs
      · exact Or.inr ⟨x,by simp,(sole C valid cs) ▸ neg_in.mpr (by simp)⟩
    | res C D f =>
      by_cases ds : LinClauseSat a D
      · by_cases cs : LinClauseSat a C
        · exact Or.inl (resolution_sound ⟨f,valid.1,valid.2,rfl⟩ cs ds)
        obtain ⟨z,hz,zc⟩ := (prev C (by simp [Action.inputs])).resolve_left cs
        by_cases pivot : neg z = (f,false)
        · have fz : f = {z} := (congrArg Prod.fst pivot).symm
          by_cases raw : C ∈ K
          · have eq := sole C (rawHas raw) cs
            have choose : ∃ w ∈ ({x,y} : Finset V), w ≠ z := by
              by_cases xz : x = z
              · exact ⟨y,by simp,fun yz => ne (xz.trans yz.symm)⟩
              · exact ⟨x,by simp,xz⟩
            obtain ⟨w,hw,wn⟩ := choose
            have wc : neg w ∈ C := eq ▸ neg_in.mpr hw
            have diff : neg w ≠ (f,false) := fun h => wn (neg_inj (h.trans pivot.symm))
            exact Or.inr ⟨w,hw,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨diff,wc⟩)⟩
          · have zz : z = x ∨ z = y := by simpa using hz
            have disj : f = {x} ∨ f = {y} := by rcases zz with rfl | rfl; exact Or.inl fz; exact Or.inr fz
            exact False.elim (none ⟨.res C D f,he,raw,disj⟩)
        · exact Or.inr ⟨z,hz,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨pivot,zc⟩)⟩
      · obtain ⟨z,hz,zd⟩ := (prev D (by simp [Action.inputs])).resolve_left ds
        have diff : neg z ≠ (f,true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
        exact Or.inr ⟨z,hz,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨diff,zd⟩)⟩
    | weak C D =>
      by_cases cs : LinClauseSat a C
      · exact Or.inl (valid a cs)
      obtain ⟨z,hz,zc⟩ := (prev C (by simp [Action.inputs])).resolve_left cs
      have zz : z = x ∨ z = y := by simpa using hz
      have disj : neg x ∈ C ∨ neg y ∈ C := by rcases zz with rfl | rfl; exact Or.inl zc; exact Or.inr zc
      exact False.elim (none ⟨.weak C D,he,disj,cs⟩)) ∅ zero
  rcases inv with sat | ⟨_,_,h⟩
  · simpa [LinClauseSat] using sat
  · exact Finset.notMem_empty _ h

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

variable {W : Type} [DecidableEq W] [Fintype W]

def rawWeak (K : Finset (LinClause V)) : Action V → Nat
  | .weak C _ => if C ∈ K then 1 else 0
  | _ => 0

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

variable {W : Type} [DecidableEq W] [Fintype W]

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

variable {W : Type} [DecidableEq W] [Fintype W]

def resUse (K : Finset (LinClause V)) : Action V → Finset (LinClause V)
  | .res C D f => use K (.res C D f)
  | _ => ∅

def preferRes (K R : Finset (LinClause V)) (e : Action V) : Finset (LinClause V) :=
  match e with
  | .weak C _ => if C ∈ R then ∅ else use K e
  | _ => use K e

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

def noNegWeak (K : Finset (LinClause V)) : Action V → Nat
  | .weak C _ => if C ∉ K ∧ negVars C = ∅ then 1 else 0
  | _ => 0

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def rowHit (a : Fin 6 → V → Bool) (x : V) : Action V → Finset (Fin 6) := by
  classical
  exact fun e => match e with
    | .weak C _ => if pos x ∈ C then Finset.univ.filter fun i => ¬LinClauseSat (removeBird (a i) x) C else ∅
    | _ => ∅

private theorem rows98 {F : Finset (LinClause V)} (edges : Finset (Finset V))
    (sub : edges.image encode ⊆ F) (x y : V) (ne : x ≠ y) (E : Finset V) (eq : E={x,y})
    (mem : E∈edges) (a : Fin 6 → V → Bool) (on : ∀ i z, z∈E → a i z=true)
    (ordinary : ∀ C ∈ F, ∀ q ∈ C, q.1.card=1)
    (sole : ∀ i C, C∈F → ¬LinClauseSat (a i) C → C=encode E)
    (outside : ∀ z, z∉E → (Finset.univ.filter fun i : Fin 6 => a i z=true).card≤2)
    {t : List (Action V)} (ht : Traced F t) (empty : (∅ : LinClause V) ∈ t.map Action.output)
    (dis : Disjoint E (collect (star (edges.image encode)) t))
    (never : encode E ∉ collect (resUse (edges.image encode)) t) :
    let K := edges.image encode
    6 + total t (rawWeak K) ≤ total t Action.weakCost+2*total t (noNegWeak K) := by
  classical
  let K := edges.image encode
  have key : encode E ∈ K := Finset.mem_image.mpr ⟨E,mem,rfl⟩
  have xe : x∈E := eq ▸ by simp
  have ye : y∈E := eq ▸ by simp
  have allhit (z : V) (ze : z∈E) : 6 ≤ total t (fun e => (rowHit a z e).card) := by
    have incl : Finset.univ ⊆ collect (rowHit a z) t := by
      intro i _
      obtain ⟨e,he,hit⟩ := positive_trace edges sub E z ze (a i) (on i z ze) ordinary (sole i) ht empty
      cases e with
      | ax C => exact False.elim hit
      | res C D f =>
        obtain ⟨rfl,non|rfl⟩ := hit
        · exact False.elim ((Finset.disjoint_left.mp dis ze) (mem_collect.mpr ⟨_,he,by simp [star,non]⟩))
        · exact False.elim (never (mem_collect.mpr ⟨_,he,by simp [resUse,use,key,K]⟩))
      | weak C D =>
        exact mem_collect.mpr ⟨_,he,by simpa [rowHit,hit.1] using hit.2⟩
    simpa using (Finset.card_le_card incl).trans (collect_card_le (rowHit a z) t)
  have bothx := allhit x xe
  have bothy := allhit y ye
  have single (e : Action V) (he : e∈t) :
      (rowHit a x e).card+(rowHit a y e).card+2*rawWeak K e ≤ 2*e.weakCost+4*noNegWeak K e := by
    cases e with
    | ax C => simp [rowHit,rawWeak,Action.weakCost,noNegWeak]
    | res C D f => simp [rowHit,rawWeak,Action.weakCost,noNegWeak]
    | weak C D =>
      by_cases keyC : C∈K
      · obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp keyC
        have xp : pos x ∉ encode B := no_positive
        have yp : pos y ∉ encode B := no_positive
        simp [rowHit,xp,yp,rawWeak,keyC,Action.weakCost,noNegWeak]
      have rowCap (z v : V) (zv : z ≠ v) (ee : E={z,v}) :
          (rowHit a z (.weak C D)).card ≤ 2+4*noNegWeak K (.weak C D) := by
        by_cases no : negVars C=∅
        · have bound := Finset.card_le_univ (rowHit a z (.weak C D))
          simpa [noNegWeak,keyC,no] using bound
        have z0 : noNegWeak K (.weak C D)=0 := by simp [noNegWeak,keyC,no]
        rw [z0]
        by_cases has : (rowHit a z (.weak C D)).Nonempty
        · obtain ⟨i,hi⟩ := has
          have info (j : Fin 6) (hj : j∈rowHit a z (.weak C D)) : ¬LinClauseSat (removeBird (a j) z) C := by
            by_cases p : pos z∈C
            · simpa [rowHit,p] using hj
            · simp [rowHit,p] at hj
          have zn : z∉negVars C := by
            intro hz
            have h := neg_true (info i hi) (mem_negVars.mp hz)
            simp [removeBird] at h
          have witness : ∃ k ∈ negVars C, k∉E := by
            by_contra! inside
            have same : negVars C={v} := by
              have only (k : V) (hk : k∈negVars C) : k=v := by
                have h : k=z ∨ k=v := by simpa [ee] using inside k hk
                exact h.resolve_left (fun e => zn (e ▸ hk))
              obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr no
              ext k
              simp only [Finset.mem_singleton]
              exact ⟨only k,fun e => e ▸ (only j hj ▸ hj)⟩
            have vk : v∈E := ee ▸ by simp
            apply (Finset.disjoint_left.mp dis vk)
            exact mem_collect.mpr ⟨_,he,by simp [star,K,keyC,same]⟩
          obtain ⟨k,hk,kout⟩ := witness
          have kz : k≠z := by rintro rfl; exact zn hk
          have smaller : rowHit a z (.weak C D) ⊆ Finset.univ.filter fun j : Fin 6 => a j k=true := by
            intro j hj
            have h := neg_true (info j hj) (mem_negVars.mp hk)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [removeBird,kz] using h⟩
          exact (Finset.card_le_card smaller).trans (outside k kout)
        · simp [Finset.not_nonempty_iff_eq_empty.mp has]
      have X := rowCap x y ne eq
      have Y := rowCap y x ne.symm (eq.trans (by rw [Finset.pair_comm]))
      by_cases px : pos x∈C
      · have yzero : rowHit a y (.weak C D)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          by_cases py : pos y∈C
          · have bad : ¬LinClauseSat (removeBird (a i) y) C := by simpa [rowHit,py] using hi
            exact bad ⟨pos x,px,(singleton_sat _ x true).mpr (by simpa [removeBird,ne] using on i x xe)⟩
          · simp [rowHit,py] at hi
        simp only [yzero,Finset.card_empty,rawWeak,if_neg keyC,Action.weakCost] at *
        omega
      · have xzero : rowHit a x (.weak C D)=∅ := by simp [rowHit,px]
        simp only [xzero,Finset.card_empty,rawWeak,if_neg keyC,Action.weakCost] at *
        omega
  have sum : ∀ l : List (Action V), (∀ e∈l, e∈t) →
      total l (fun e => (rowHit a x e).card)+total l (fun e => (rowHit a y e).card)+2*total l (rawWeak K) ≤
      2*total l Action.weakCost+4*total l (noNegWeak K) := by
    intro l
    induction l with
    | nil => simp [total]
    | cons e l ih =>
      intro incl
      have oe := single e (incl e (by simp))
      have rest := ih (fun v h => incl v (List.mem_cons_of_mem e h))
      simp only [total,List.map_cons,List.sum_cons] at rest ⊢
      omega
  have fin := sum t (fun _ h => h)
  change 6+total t (rawWeak K) ≤ total t Action.weakCost+2*total t (noNegWeak K)
  omega

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

open CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

private def birdHole (w : Crit) (i : Fin 6) (p : Fin 5) : Fin 4 :=
  let word := (#[487075371314529168,446503366454612868,338364044170285860,121768842828632292,436360365239633793,328221042955306785,111625841613653217,301186212384225033,84591011042571465,30442210707158073,204409353939916677,177361354999154577,123370832999860065,339332714636690913,170599355263964052,116608833264669540,332570714901500388,103111202764845912,319073084401676760,373063554810884472,137705270194678602,124181290070543202,178329987276262290,610887069852093138,120800295039509352,174948992245228440,607506074821059288,188486166546658212,621043249122489060,729182519766446772,125308212977483343,138832231794134643,247077004216078035,896018181699506067,142213236498297468,250458008920240860,899399186403668892,277519202025726708,926460379509154740,1088695673880011748] : Array Nat).getD (10*w.1.val+w.2.val) 0
  ⟨(word >>> (10*i.val+2*p.val)) % 4, Nat.mod_lt _ (by decide)⟩

def variant (w : Crit) (i : Fin 6) (z : Var) := decide (birdHole w i z.1=z.2)

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coord_0 : ∀ j : Fin 10, ∀ i : Fin 6, birdHole ((0,j) : Crit) i (pairAt ((0,j) : Crit).2).1=((0,j) : Crit).1 ∧ birdHole ((0,j) : Crit) i (pairAt ((0,j) : Crit).2).2=((0,j) : Crit).1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coord_1 : ∀ j : Fin 10, ∀ i : Fin 6, birdHole ((1,j) : Crit) i (pairAt ((1,j) : Crit).2).1=((1,j) : Crit).1 ∧ birdHole ((1,j) : Crit) i (pairAt ((1,j) : Crit).2).2=((1,j) : Crit).1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coord_2 : ∀ j : Fin 10, ∀ i : Fin 6, birdHole ((2,j) : Crit) i (pairAt ((2,j) : Crit).2).1=((2,j) : Crit).1 ∧ birdHole ((2,j) : Crit) i (pairAt ((2,j) : Crit).2).2=((2,j) : Crit).1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coord_3 : ∀ j : Fin 10, ∀ i : Fin 6, birdHole ((3,j) : Crit) i (pairAt ((3,j) : Crit).2).1=((3,j) : Crit).1 ∧ birdHole ((3,j) : Crit) i (pairAt ((3,j) : Crit).2).2=((3,j) : Crit).1 := by decide +kernel

private theorem coord_table : ∀ w : Crit, ∀ i : Fin 6, birdHole w i (pairAt w.2).1=w.1 ∧ birdHole w i (pairAt w.2).2=w.1 := by
  rintro ⟨h,j⟩
  fin_cases h <;> first
    | exact coord_0 j
    | exact coord_1 j
    | exact coord_2 j
    | exact coord_3 j

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coll_0 : ∀ j : Fin 10, ∀ (i : Fin 6) (p q : Fin 5), p.val<q.val → birdHole ((0,j) : Crit) i p=birdHole ((0,j) : Crit) i q → (p,q)=pairAt ((0,j) : Crit).2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coll_1 : ∀ j : Fin 10, ∀ (i : Fin 6) (p q : Fin 5), p.val<q.val → birdHole ((1,j) : Crit) i p=birdHole ((1,j) : Crit) i q → (p,q)=pairAt ((1,j) : Crit).2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coll_2 : ∀ j : Fin 10, ∀ (i : Fin 6) (p q : Fin 5), p.val<q.val → birdHole ((2,j) : Crit) i p=birdHole ((2,j) : Crit) i q → (p,q)=pairAt ((2,j) : Crit).2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem coll_3 : ∀ j : Fin 10, ∀ (i : Fin 6) (p q : Fin 5), p.val<q.val → birdHole ((3,j) : Crit) i p=birdHole ((3,j) : Crit) i q → (p,q)=pairAt ((3,j) : Crit).2 := by decide +kernel

private theorem coll_table : ∀ w : Crit, ∀ (i : Fin 6) (p q : Fin 5), p.val<q.val → birdHole w i p=birdHole w i q → (p,q)=pairAt w.2 := by
  rintro ⟨h,j⟩
  fin_cases h <;> first
    | exact coll_0 j
    | exact coll_1 j
    | exact coll_2 j
    | exact coll_3 j

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem freq_0 : ∀ j : Fin 10, ∀ z : Var, z∉critEdge ((0,j) : Crit) → (Finset.univ.filter fun i : Fin 6 => variant ((0,j) : Crit) i z=true).card≤2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem freq_1 : ∀ j : Fin 10, ∀ z : Var, z∉critEdge ((1,j) : Crit) → (Finset.univ.filter fun i : Fin 6 => variant ((1,j) : Crit) i z=true).card≤2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem freq_2 : ∀ j : Fin 10, ∀ z : Var, z∉critEdge ((2,j) : Crit) → (Finset.univ.filter fun i : Fin 6 => variant ((2,j) : Crit) i z=true).card≤2 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 2000000 in

private theorem freq_3 : ∀ j : Fin 10, ∀ z : Var, z∉critEdge ((3,j) : Crit) → (Finset.univ.filter fun i : Fin 6 => variant ((3,j) : Crit) i z=true).card≤2 := by decide +kernel

private theorem freq_table : ∀ w : Crit, ∀ z : Var, z∉critEdge w → (Finset.univ.filter fun i : Fin 6 => variant w i z=true).card≤2 := by
  rintro ⟨h,j⟩
  fin_cases h <;> first
    | exact freq_0 j
    | exact freq_1 j
    | exact freq_2 j
    | exact freq_3 j

theorem variant_on (w : Crit) (i : Fin 6) (z : Var) (hz : z∈critEdge w) : variant w i z=true := by
  obtain a|a := (show z=((pairAt w.2).1,w.1) ∨ z=((pairAt w.2).2,w.1) by simpa [critEdge,edgeOf] using hz)
  · subst z
    simpa [variant] using (coord_table w i).1
  · subst z
    simpa [variant] using (coord_table w i).2

theorem variant_sole (w : Crit) (i : Fin 6) (C : LinClause Var) (hc : C∈raw)
    (bad : ¬LinClauseSat (variant w i) C) : C=edgeRaw (critEdge w) := by
  rcases Finset.mem_union.mp hc with row | hit
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp row
    exfalso
    apply bad
    apply (lin_clause_sat' _ _).mpr
    let h := birdHole w i p
    exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,by simp [variant,h]⟩
  · obtain ⟨⟨⟨p,q⟩,h⟩,hp,rfl⟩ := Finset.mem_image.mp hit
    have lt : p.val<q.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have bad' : ¬ClauseSat (variant w i) (collision p q h) := fun g => bad ((lin_clause_sat' _ _).mpr g)
    have px : birdHole w i p=h := by
      by_contra different
      exact bad' ⟨((p,h),false),Finset.mem_insert_self _ _,by simp [variant,different]⟩
    have qx : birdHole w i q=h := by
      by_contra different
      exact bad' ⟨((q,h),false),Finset.mem_insert_of_mem (Finset.mem_singleton_self _),by simp [variant,different]⟩
    have pair := (coll_table w i p q lt (px.trans qx.symm)).symm
    have home : h=w.1 := by simpa [pair,px] using (coord_table w i).1
    simp [linOfClause,collision,edgeRaw,critEdge,edgeOf,pair,home]

theorem variant_outside : ∀ (w : Crit) (z : Var), z∉critEdge w →
    (Finset.univ.filter fun i : Fin 6 => variant w i z=true).card≤2 := freq_table

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

variable {V : Type} [DecidableEq V] [Fintype V]

variable {W : Type} [DecidableEq W] [Fintype W]

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

open CollisionCount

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

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

namespace CollisionCount

end CollisionCount

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars

private def remainingWeak (K : Finset (LinClause Var)) : Action Var → Nat
  | .weak C _ => if C∉K ∧ negVars C≠∅ then 1 else 0
  | _ => 0

private theorem weak_partition (K : Finset (LinClause Var)) (t : List (Action Var)) :
    total t (rawWeak K)+total t (noNegWeak K)+total t (remainingWeak K)=total t Action.weakCost := by
  have per (e : Action Var) : rawWeak K e+noNegWeak K e+remainingWeak K e=e.weakCost := by
    cases e with
    | ax C => rfl
    | res C D f => rfl
    | weak C D =>
      by_cases hc : C∈K <;> by_cases n : negVars C=∅ <;>
        simp [rawWeak,noNegWeak,remainingWeak,Action.weakCost,hc,n]
  induction t with
  | nil => rfl
  | cons e t ih =>
    have p := per e
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem variant_only_full_edge (w : Crit) (i : Fin 6) (w' : Crit)
    (all : ∀ x∈critEdge w', variant w i x=true) : w'=w := by
  have bad : ¬LinClauseSat (variant w i) (edgeRaw (critEdge w')) := by
    rintro ⟨q,mem,sat⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
    simpa [LinEqSat,Finset.filter_singleton,all x hx] using sat
  have eq := variant_sole w i _ (crit_edge_raw_mem w') bad
  exact edgeOf_injective (CollisionCount.encode_inj eq)

set_option maxRecDepth 15000 in

set_option maxHeartbeats 3200000 in

private theorem common_outside_0 : ∀ p : Fin 10, ∀ i j : Fin 6, i≠j →
    (Finset.univ.filter fun x => x∉critEdge (0,p) ∧ variant (0,p) i x=true ∧ variant (0,p) j x=true).card≤1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 3200000 in

private theorem common_outside_1 : ∀ p : Fin 10, ∀ i j : Fin 6, i≠j →
    (Finset.univ.filter fun x => x∉critEdge (1,p) ∧ variant (1,p) i x=true ∧ variant (1,p) j x=true).card≤1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 3200000 in

private theorem common_outside_2 : ∀ p : Fin 10, ∀ i j : Fin 6, i≠j →
    (Finset.univ.filter fun x => x∉critEdge (2,p) ∧ variant (2,p) i x=true ∧ variant (2,p) j x=true).card≤1 := by decide +kernel

set_option maxRecDepth 15000 in

set_option maxHeartbeats 3200000 in

private theorem common_outside_3 : ∀ p : Fin 10, ∀ i j : Fin 6, i≠j →
    (Finset.univ.filter fun x => x∉critEdge (3,p) ∧ variant (3,p) i x=true ∧ variant (3,p) j x=true).card≤1 := by decide +kernel

theorem variant_two_outside : ∀ (w : Crit) (i j : Fin 6), i≠j →
    (Finset.univ.filter fun x => x∉critEdge w ∧ variant w i x=true ∧ variant w j x=true).card≤1 := by
  rintro ⟨h,p⟩
  fin_cases h <;> first | exact common_outside_0 p | exact common_outside_1 p | exact common_outside_2 p | exact common_outside_3 p

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem traced_input_has_later {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) :
    ∀ i, (hi : i < t.length) → ∀ C, C ∈ Action.inputs (t[i]'hi) →
      ∃ j, ∃ (hj : j < t.length), i < j ∧ Action.output (t[j]'hj) = C := by
  induction ht with
  | nil => intro i hi; simp at hi
  | @cons e t ht sound hinputs ih =>
    intro i hi C hc
    cases i with
    | zero =>
      have hC : C ∈ t.map Action.output := hinputs C hc
      obtain ⟨j, hj, hout⟩ := List.mem_iff_getElem.mp hC
      have hjt : j < t.length := by simpa using hj
      refine ⟨j + 1, ⟨by simp; omega, by omega, ?_⟩⟩
      simpa using hout
    | succ i =>
      have hi' : i < t.length := by simp at hi; omega
      have hc' : C ∈ Action.inputs (t[i]'hi') := by simpa using hc
      obtain ⟨j, hjt, hij, hout⟩ := ih i hi' C hc'
      refine ⟨j + 1, ⟨by simp; omega, by omega, ?_⟩⟩
      simpa using hout

theorem traced_root_index {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t)
    (zero : (∅ : LinClause V) ∈ t.map Action.output) :
    ∃ root : Fin t.length, Action.output (t[root.val]'root.isLt) = ∅ := by
  obtain ⟨i, hi, hout⟩ := List.mem_iff_getElem.mp zero
  refine ⟨⟨i, by simpa using hi⟩, ?_⟩
  simpa using hout

inductive InputSlot where
  | left | right | weak
  deriving DecidableEq

def InputSlot.all : Finset InputSlot := {InputSlot.left, InputSlot.right, InputSlot.weak}

def Action.slotInput {V : Type} : Action V → InputSlot → Option (LinClause V)
  | .ax _, _ => none
  | .res C _ _, .left => some C
  | .res _ D _, .right => some D
  | .res _ _ _, .weak => none
  | .weak C _, .weak => some C
  | .weak _ _, _ => none

def Action.resCost {V : Type} : Action V → Nat
  | .res _ _ _ => 1
  | _ => 0

theorem traced_slot_has_later {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) (i : Fin t.length) (s : InputSlot)
    {C : LinClause V} (hs : Action.slotInput (t[i.val]'i.isLt) s = some C) :
    ∃ j : Fin t.length, i.val < j.val ∧ Action.output (t[j.val]'j.isLt) = C := by
  have hc : C ∈ Action.inputs (t[i.val]'i.isLt) := by
    cases e : t[i.val]'i.isLt <;> cases s <;> simp [Action.slotInput, Action.inputs] at hs ⊢ <;> aesop
  obtain ⟨j, hj, hij, hout⟩ := traced_input_has_later ht i.val i.isLt C hc
  exact ⟨⟨j,hj⟩, hij, hout⟩

def ParentWitness {V : Type} [DecidableEq V]
    {t : List (Action V)} (i : Fin t.length) (s : InputSlot) : Prop :=
  ∃ j : Fin t.length, i.val < j.val ∧
    ∃ C, Action.slotInput (t[i.val]'i.isLt) s = some C ∧
      Action.output (t[j.val]'j.isLt) = C

noncomputable def chosenParent {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) (i : Fin t.length) (s : InputSlot) : Fin t.length := by
  classical
  exact if h : ParentWitness i s then Classical.choose h else i

theorem chosenParent_later {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) (i : Fin t.length) (s : InputSlot)
    {C : LinClause V} (hs : Action.slotInput (t[i.val]'i.isLt) s = some C) :
    i.val < (chosenParent ht i s).val ∧
      Action.output (t[(chosenParent ht i s).val]'(chosenParent ht i s).isLt) = C := by
  classical
  obtain ⟨j,hij,hout⟩ := traced_slot_has_later ht i s hs
  let witness : ParentWitness i s := ⟨j,hij,C,hs,hout⟩
  have hchoose := Classical.choose_spec witness
  have hdef : chosenParent ht i s = Classical.choose witness := by
    simp [chosenParent, witness]
  obtain ⟨hpar,C',hs',hout'⟩ := hchoose
  have hC' : C' = C := Option.some.inj (hs'.symm.trans hs)
  constructor
  · rw [hdef]
    exact hpar
  · rw [hdef]
    simpa [hC'] using hout'

inductive SlotAncestor {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) (root : Fin t.length) : Fin t.length → Prop
  | rootNode (h : Action.output (t[root.val]'root.isLt) = ∅) : SlotAncestor ht root root
  | parentNode {i : Fin t.length} {s : InputSlot} {C : LinClause V}
      (hi : SlotAncestor ht root i)
      (hs : Action.slotInput (t[i.val]'i.isLt) s = some C) :
      SlotAncestor ht root (chosenParent ht i s)

theorem slot_ancestor_nonroot_used {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    {root j : Fin t.length} (h : SlotAncestor ht root j) (hne : j ≠ root) :
    ∃ i, ∃ s, ∃ C, ∃ hs : Action.slotInput (t[i.val]'i.isLt) s = some C,
      SlotAncestor ht root i ∧ chosenParent ht i s = j := by
  induction h with
  | rootNode hz => exact (hne rfl).elim
  | @parentNode i s C hi hs ih => exact ⟨i,s,C,hs,hi,rfl⟩

theorem slot_ancestor_ge_root {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    {root j : Fin t.length} (h : SlotAncestor ht root j) : root.val ≤ j.val := by
  induction h with
  | rootNode _ => exact Nat.le_refl _
  | @parentNode i s C hi hs ih =>
    exact ih.trans (Nat.le_of_lt (chosenParent_later ht i s hs).1)

theorem chosen_parent_not_root {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    {root i : Fin t.length} (hi : SlotAncestor ht root i) (s : InputSlot)
    {C : LinClause V} (hs : Action.slotInput (t[i.val]'i.isLt) s = some C) :
    chosenParent ht i s ≠ root := by
  intro eq
  have hparent := chosenParent_later ht i s hs
  have hrootle := slot_ancestor_ge_root hi
  have hiLess : i.val < root.val := by rw [← eq]; exact hparent.1
  exact (Nat.not_lt_of_ge hrootle) hiLess

structure TraceDAG {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t) where
  root : Fin t.length
  rootEmpty : Action.output (t[root.val]'root.isLt) = ∅
  active : Fin t.length → Prop
  rootActive : active root
  parentActive : ∀ i, active i → ∀ s C
    (hs : Action.slotInput (t[i.val]'i.isLt) s = some C),
    active (chosenParent ht i s)
  activeNonrootUsed : ∀ j, active j → j ≠ root →
    ∃ i, ∃ s, ∃ C, ∃ hs : Action.slotInput (t[i.val]'i.isLt) s = some C,
      active i ∧ chosenParent ht i s = j
  activeIndicesAfterRoot : ∀ i, active i → root.val ≤ i.val
  rootHasNoActiveParent : ∀ i, active i → ∀ s C
    (hs : Action.slotInput (t[i.val]'i.isLt) s = some C),
    chosenParent ht i s ≠ root

noncomputable def traced_to_indexed_dag {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} (ht : Traced F t)
    (zero : (∅ : LinClause V) ∈ t.map Action.output) : TraceDAG ht := by
  let root : Fin t.length := Classical.choose (traced_root_index ht zero)
  have rootEmpty := Classical.choose_spec (traced_root_index ht zero)
  refine ⟨root,rootEmpty,SlotAncestor ht root,?_,?_,?_,?_,?_⟩
  · exact SlotAncestor.rootNode rootEmpty
  · intro i hi s C hs
    exact SlotAncestor.parentNode hi hs
  · intro j hj hne
    obtain ⟨i,s,C,hs,hi,hparent⟩ := slot_ancestor_nonroot_used hj hne
    exact ⟨i,s,C,hs,hi,hparent⟩
  · intro i hi
    exact slot_ancestor_ge_root hi
  · intro i hi s C hs
    exact chosen_parent_not_root hi s hs

noncomputable def TraceDAG.nodes {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht) : Finset (Fin t.length) := by
  classical
  exact Finset.univ.filter D.active

def Action.validSlots {V : Type} : Action V → Finset InputSlot
  | .ax _ => ∅
  | .res _ _ _ => {InputSlot.left, InputSlot.right}
  | .weak _ _ => {InputSlot.weak}

theorem Action.validSlots_card {V : Type} (e : Action V) :
    (Action.validSlots e).card = (Action.inputs e).length := by
  cases e <;> simp [Action.validSlots, Action.inputs]

noncomputable def TraceDAG.slotSet {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : Finset (Fin t.length × InputSlot) := by
  classical
  exact D.nodes.biUnion fun i =>
    ({i} : Finset (Fin t.length)) ×ˢ Action.validSlots (t[i.val]'i.isLt)

theorem Action.slotInput_valid {V : Type} (e : Action V) {s : InputSlot}
    (hs : s ∈ Action.validSlots e) : ∃ C, Action.slotInput e s = some C := by
  cases e <;> cases s <;> simp [Action.validSlots, Action.slotInput] at hs ⊢

theorem Action.slotInput_mem_valid {V : Type} (e : Action V) {s : InputSlot}
    {C : LinClause V} (hs : Action.slotInput e s = some C) : s ∈ Action.validSlots e := by
  cases e <;> cases s <;> simp [Action.slotInput, Action.validSlots] at hs ⊢

noncomputable def TraceDAG.slotTarget {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) (p : Fin t.length × InputSlot) : Fin t.length := by
  exact chosenParent ht p.1 p.2

theorem trace_dag_slotTarget_eq_parent {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) {C : LinClause V}
    (hC : Action.slotInput (t[i.val]'i.isLt) s = some C) :
    D.slotTarget (i,s) = chosenParent ht i s := by
  rfl

noncomputable def TraceDAG.outdegree {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) (j : Fin t.length) : Nat := by
  classical
  exact (D.slotSet.filter fun p => D.slotTarget p = j).card

theorem trace_dag_slotTarget_active {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) {p : Fin t.length × InputSlot} (hp : p ∈ D.slotSet) :
    D.active (D.slotTarget p) := by
  classical
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
  have hactive : D.active i := (Finset.mem_filter.mp hi).2
  obtain ⟨hiSingle, hs⟩ := Finset.mem_product.mp hp
  have pi : p.1 = i := Finset.mem_singleton.mp hiSingle
  rcases p with ⟨a,b⟩
  change a = i at pi
  subst a
  obtain ⟨C,hC⟩ := Action.slotInput_valid (t[i.val]'i.isLt) hs
  have htarget := trace_dag_slotTarget_eq_parent D i b hC
  rw [htarget]
  exact D.parentActive i hactive b C hC

theorem trace_dag_outdegree_sum {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : D.nodes.sum (fun j => D.outdegree j) = D.slotSet.card := by
  classical
  have hmaps : ∀ p ∈ D.slotSet, D.slotTarget p ∈ D.nodes := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trace_dag_slotTarget_active D hp⟩
  simpa only [TraceDAG.outdegree, Finset.card_eq_sum_ones] using
    (Finset.sum_fiberwise_of_maps_to (s := D.slotSet) (t := D.nodes)
      (g := D.slotTarget) (f := fun _ : Fin t.length × InputSlot => 1) hmaps)

theorem trace_dag_slotSet_card {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) :
    D.slotSet.card = D.nodes.sum (fun i => (Action.inputs (t[i.val]'i.isLt)).length) := by
  classical
  have hdj : (↑D.nodes : Set (Fin t.length)).PairwiseDisjoint (fun i =>
      ({i} : Finset (Fin t.length)) ×ˢ Action.validSlots (t[i.val]'i.isLt)) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hip := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hjp := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hne (hip.symm.trans hjp)
  change (D.nodes.biUnion fun i =>
      ({i} : Finset (Fin t.length)) ×ˢ Action.validSlots (t[i.val]'i.isLt)).card = _
  rw [Finset.card_biUnion hdj]
  simp only [Finset.card_product, Finset.card_singleton]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [one_mul] using Action.validSlots_card (t[i.val]'i.isLt)

theorem trace_dag_node_partition {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht) :
    (D.nodes.sum fun i => Action.axCost (t[i.val]'i.isLt)) +
      (D.nodes.sum fun i => Action.resCost (t[i.val]'i.isLt)) +
      (D.nodes.sum fun i => Action.weakCost (t[i.val]'i.isLt)) = D.nodes.card := by
  classical
  have hpoint : ∀ i : Fin t.length,
      Action.axCost (t[i.val]'i.isLt) + Action.resCost (t[i.val]'i.isLt) +
        Action.weakCost (t[i.val]'i.isLt) = 1 := by
    intro i
    cases t[i.val]'i.isLt <;> simp [Action.axCost, Action.resCost, Action.weakCost]
  calc
    _ = D.nodes.sum fun i =>
        Action.axCost (t[i.val]'i.isLt) + Action.resCost (t[i.val]'i.isLt) +
          Action.weakCost (t[i.val]'i.isLt) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = D.nodes.sum (fun _ => 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = D.nodes.card := by simp

theorem trace_dag_slot_count {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
    {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht) :
    D.nodes.sum (fun i => (Action.inputs (t[i.val]'i.isLt)).length) =
      2 * D.nodes.sum (fun i => Action.resCost (t[i.val]'i.isLt)) +
        D.nodes.sum (fun i => Action.weakCost (t[i.val]'i.isLt)) := by
  classical
  have hpoint (i : Fin t.length) :
      (Action.inputs (t[i.val]'i.isLt)).length =
        2 * Action.resCost (t[i.val]'i.isLt) + Action.weakCost (t[i.val]'i.isLt) := by
    cases t[i.val]'i.isLt <;> simp [Action.inputs, Action.resCost, Action.weakCost]
  calc
    _ = D.nodes.sum (fun i => 2 * Action.resCost (t[i.val]'i.isLt) +
        Action.weakCost (t[i.val]'i.isLt)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = D.nodes.sum (fun i => 2 * Action.resCost (t[i.val]'i.isLt)) +
        D.nodes.sum (fun i => Action.weakCost (t[i.val]'i.isLt)) := by
      rw [Finset.sum_add_distrib]
    _ = _ := by simp [two_mul, Finset.sum_add_distrib]

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem trace_dag_root_outdegree_zero {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : D.outdegree D.root = 0 := by
  classical
  unfold TraceDAG.outdegree
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hslot, htargetRoot⟩
  rcases Finset.mem_biUnion.mp hslot with ⟨i, hi, hp⟩
  have hai : D.active i := (Finset.mem_filter.mp hi).2
  rcases Finset.mem_product.mp hp with ⟨hfirst, hsecond⟩
  have hfirst' : p.1 = i := Finset.mem_singleton.mp hfirst
  rcases p with ⟨a,s⟩
  change a = i at hfirst'
  subst a
  obtain ⟨C,hC⟩ := Action.slotInput_valid (t[i.val]'i.isLt) hsecond
  have htarget := trace_dag_slotTarget_eq_parent D i s hC
  have heq : chosenParent ht i s = D.root := by
    rw [← htarget]
    exact htargetRoot
  exact (D.rootHasNoActiveParent i hai s C hC) heq

theorem trace_dag_nonroot_outdegree_pos {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) {j : Fin t.length} (hj : j ∈ D.nodes) (hne : j ≠ D.root) :
    1 ≤ D.outdegree j := by
  classical
  have haj : D.active j := (Finset.mem_filter.mp hj).2
  obtain ⟨i,s,C,hs,hai,hparent⟩ := D.activeNonrootUsed j haj hne
  have hvalid : s ∈ Action.validSlots (t[i.val]'i.isLt) :=
    Action.slotInput_mem_valid (t[i.val]'i.isLt) hs
  have hslot : (i,s) ∈ D.slotSet := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hai⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl,hvalid⟩
  have htarget : D.slotTarget (i,s) = j := by
    rw [trace_dag_slotTarget_eq_parent D i s hs, hparent]
  have hmem : (i,s) ∈ D.slotSet.filter (fun p => D.slotTarget p = j) :=
    Finset.mem_filter.mpr ⟨hslot,htarget⟩
  have hpos : 0 < (D.slotSet.filter (fun p => D.slotTarget p = j)).card :=
    Finset.card_pos.mpr ⟨(i,s),hmem⟩
  simpa [TraceDAG.outdegree] using Nat.succ_le_of_lt hpos

noncomputable def dagAxiomCount {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : Nat := D.nodes.sum (fun i => Action.axCost (t[i.val]'i.isLt))

noncomputable def dagResolutionCount {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : Nat := D.nodes.sum (fun i => Action.resCost (t[i.val]'i.isLt))

noncomputable def dagWeakeningCount {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : Nat := D.nodes.sum (fun i => Action.weakCost (t[i.val]'i.isLt))

noncomputable def dagReuseExcess {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) : Nat :=
  ∑ i ∈ D.nodes.erase D.root, (D.outdegree i - 1)

theorem trace_dag_partition_counts {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) :
    dagAxiomCount D + dagResolutionCount D + dagWeakeningCount D = D.nodes.card := by
  simpa [dagAxiomCount, dagResolutionCount, dagWeakeningCount] using trace_dag_node_partition D

theorem trace_dag_slot_count_named {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) :
    D.slotSet.card = 2 * dagResolutionCount D + dagWeakeningCount D := by
  rw [trace_dag_slotSet_card D, trace_dag_slot_count D]
  rfl

theorem trace_dag_reuse_identity {V : Type} [DecidableEq V]
    {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
    (D : TraceDAG ht) :
    dagReuseExcess D + D.nodes.card = D.slotSet.card + 1 := by
  classical
  have hroot : D.root ∈ D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have hroot0 := trace_dag_root_outdegree_zero D
  have hused : ∀ j ∈ D.nodes, j ≠ D.root → 1 ≤ D.outdegree j := by
    intro j hj hne
    exact trace_dag_nonroot_outdegree_pos D hj hne
  have hsum := trace_dag_outdegree_sum D
  have htotal : (∑ j ∈ D.nodes.erase D.root, D.outdegree j) = D.slotSet.card := by
    have hdecomp : (∑ j ∈ D.nodes, D.outdegree j) =
        (∑ j ∈ D.nodes.erase D.root, D.outdegree j) + D.outdegree D.root := by
      rw [Finset.sum_erase_add _ _ hroot]
    rw [hroot0] at hdecomp
    calc
      _ = ∑ j ∈ D.nodes, D.outdegree j := hdecomp.symm
      _ = D.slotSet.card := hsum
  have hterm : (∑ j ∈ D.nodes.erase D.root, D.outdegree j) =
      dagReuseExcess D + (D.nodes.erase D.root).card := by
    unfold dagReuseExcess
    calc
      _ = ∑ j ∈ D.nodes.erase D.root, ((D.outdegree j - 1) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (Nat.sub_add_cancel (hused j (Finset.mem_of_mem_erase hj)
          (Finset.mem_erase.mp hj).1)).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  have hcard := Finset.card_erase_add_one hroot
  rw [hterm] at htotal
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

namespace MultiCut

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
  {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht)

theorem weightedSlots (f : Fin t.length → Nat) :
    (∑ i ∈ D.nodes, ∑ s ∈ (t[i.val]'i.isLt).validSlots,
        f (D.slotTarget (i,s))) =
      ∑ j ∈ D.nodes, D.outdegree j * f j := by
  classical
  have dj : (↑D.nodes : Set (Fin t.length)).PairwiseDisjoint (fun i =>
      ({i} : Finset (Fin t.length)) ×ˢ (t[i.val]'i.isLt).validSlots) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp hp).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hq).1))
  have slots : (∑ q ∈ D.slotSet, f (D.slotTarget q)) =
      ∑ i ∈ D.nodes, ∑ s ∈ (t[i.val]'i.isLt).validSlots, f (D.slotTarget (i,s)) := by
    rw [TraceDAG.slotSet, Finset.sum_biUnion dj]
    apply Finset.sum_congr rfl
    intro i hi
    have image : ({i} : Finset (Fin t.length)) ×ˢ (t[i.val]'i.isLt).validSlots =
        (t[i.val]'i.isLt).validSlots.image (fun s => (i,s)) := by
      ext ⟨j,s⟩
      constructor
      · intro h
        obtain ⟨m,n⟩ := Finset.mem_product.mp h
        have eq : j=i := Finset.mem_singleton.mp m
        subst j
        exact Finset.mem_image.mpr ⟨s,n,rfl⟩
      · intro h
        obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
        rw [← eq]
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hs⟩
    rw [image, Finset.sum_image]
    intro s hs r hr eq
    exact congrArg Prod.snd eq
  have target : ∀ q ∈ D.slotSet, D.slotTarget q ∈ D.nodes := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_dag_slotTarget_active D hq⟩
  rw [← slots]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=D.slotSet) (t:=D.nodes)
    (g:=D.slotTarget) (f:=fun q => f (D.slotTarget q)) target]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = ∑ q ∈ D.slotSet.filter (fun p => D.slotTarget p=j), f j := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = D.outdegree j * f j := by simp [TraceDAG.outdegree]

theorem allCuts_mass {K : Finset (Fin t.length)}
    (cutsActive : ∀ j ∈ K, j ∈ D.nodes)
    (unitOutside : ∀ j ∈ D.nodes, j ∉ K → D.outdegree j = 1)
    (mass source : Fin t.length → Nat)
    (balance : ∀ i ∈ D.nodes, mass i = source i +
      ∑ s ∈ (t[i.val]'i.isLt).validSlots,
        if D.slotTarget (i,s) ∈ K then 0 else mass (D.slotTarget (i,s))) :
    (∑ i ∈ K, mass i) = ∑ i ∈ D.nodes, source i := by
  classical
  let f : Fin t.length → Nat := fun j => if j ∈ K then 0 else mass j
  have summed : (∑ i ∈ D.nodes, mass i) = (∑ i ∈ D.nodes, source i) +
      ∑ j ∈ D.nodes, D.outdegree j * f j := by
    rw [← weightedSlots D f, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [balance i hi]
  have outside : (∑ j ∈ D.nodes, D.outdegree j * f j) =
      ∑ j ∈ D.nodes.filter (fun j => j ∉ K), mass j := by
    rw [Finset.sum_filter]
    symm
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hk : j ∈ K
    · simp [f,hk]
    · simp [f,hk,unitOutside j hj hk]
  rw [outside] at summed
  have partition := Finset.sum_filter_add_sum_filter_not D.nodes (fun j => j ∈ K) mass
  have ksubset : D.nodes.filter (fun j => j ∈ K) = K := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro hj
      exact ⟨cutsActive j hj,hj⟩
  rw [ksubset] at partition
  omega

end MultiCut

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.MultiCut

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
  {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht)

noncomputable def sharedNodes : Finset (Fin t.length) :=
  (D.nodes.erase D.root).filter (fun i => 1 < D.outdegree i)

noncomputable def allPortals : Nat :=
  ∑ i ∈ sharedNodes D, D.outdegree i

theorem allPortals_le_two_reuse : allPortals D ≤ 2 * dagReuseExcess D := by
  classical
  let N := D.nodes.erase D.root
  let S := sharedNodes D
  have hterm : ∀ i ∈ S, D.outdegree i ≤ 2 * (D.outdegree i - 1) := by
    intro i hi
    have hdeg : 1 < D.outdegree i := (Finset.mem_filter.mp hi).2
    omega
  have hsubset : S ⊆ N := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hnonneg : ∀ i ∈ N, 0 ≤ D.outdegree i - 1 := by
    intro i hi
    have hn := trace_dag_nonroot_outdegree_pos D (Finset.mem_erase.mp hi).2
      (Finset.mem_erase.mp hi).1
    omega
  have hsum : (∑ i ∈ S, (D.outdegree i - 1)) ≤
      ∑ i ∈ N, (D.outdegree i - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro i hi _
      exact hnonneg i hi)
  calc
    allPortals D ≤ ∑ i ∈ S, 2 * (D.outdegree i - 1) := by
      unfold allPortals
      apply Finset.sum_le_sum
      intro i hi
      exact hterm i hi
    _ = 2 * ∑ i ∈ S, (D.outdegree i - 1) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i ∈ N, (D.outdegree i - 1) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * dagReuseExcess D := by rfl

theorem nonshared_degree_one {j : Fin t.length}
    (hj : j ∈ D.nodes) (hne : j ≠ D.root) (hnot : j ∉ sharedNodes D) :
    D.outdegree j = 1 := by
  have pos := trace_dag_nonroot_outdegree_pos D hj hne
  by_contra h
  have large : 1 < D.outdegree j := by omega
  have mem : j ∈ sharedNodes D := by
    unfold sharedNodes
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hj⟩,large⟩
  exact hnot mem

theorem uniqueConsumerSlot {j : Fin t.length} (degree : D.outdegree j = 1) :
    ∃ p, p ∈ D.slotSet ∧ D.slotTarget p=j ∧
      ∀ q, q ∈ D.slotSet → D.slotTarget q=j → q=p := by
  classical
  let S := D.slotSet.filter (fun p => D.slotTarget p=j)
  have card : S.card=1 := by
    simpa [S,TraceDAG.outdegree] using degree
  obtain ⟨p,hS⟩ := Finset.card_eq_one.mp card
  have hp : p∈S := by rw [hS]; simp
  have hp' := Finset.mem_filter.mp hp
  refine ⟨p,hp'.1,hp'.2,?_⟩
  intro q hq ht
  have hqS : q∈S := Finset.mem_filter.mpr ⟨hq,ht⟩
  rw [hS] at hqS
  exact Finset.mem_singleton.mp hqS

end PEqualNP.Outside.Astra178.MultiCut

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MultiCut

inductive DerivTree (V : Type) where
  | ax (C : LinClause V)
  | weak (D : LinClause V) (t : DerivTree V)
  | res (f : Finset V) (l r : DerivTree V)

def output {V : Type} [DecidableEq V] : DerivTree V → LinClause V
  | .ax C => C
  | .weak D _ => D
  | .res f l r => (output l).erase (f,false) ∪ (output r).erase (f,true)

def valid {V : Type} [DecidableEq V] : DerivTree V → Prop
  | .ax _ => True
  | .weak D t => valid t ∧ ∀ a, LinClauseSat a (output t) → LinClauseSat a D
  | .res _ l r => valid l ∧ valid r

def leaves {V : Type} : DerivTree V → List (LinClause V)
  | .ax C => [C]
  | .weak _ t => leaves t
  | .res _ l r => leaves l ++ leaves r

inductive Origin (n : Nat) where
  | raw (i : Fin n)
  | portal (i : Fin n)
  deriving DecidableEq

def originLine {V : Type} {n : Nat} (line : Fin n → LinClause V) : Origin n → LinClause V
  | .raw i => line i
  | .portal i => line i

def isRawOrigin {n : Nat} : Origin n → Bool
  | .raw _ => true
  | .portal _ => false

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
  {t : List (Action V)} {ht : Traced F t}

abbrev line (i : Fin t.length) := (t[i.val]'i.isLt).output

structure Piece (F : Finset (LinClause V)) (t : List (Action V)) (C : LinClause V) where
  tree : DerivTree V
  out : output tree = C
  sound : valid tree
  tags : List (Origin t.length)
  split : leaves tree = tags.map (originLine line)
  rawTags : ∀ i, Origin.raw i ∈ tags → ∃ C, t[i.val]'i.isLt = .ax C ∧ C∈F

def fromAxiom (i : Fin t.length) (C : LinClause V)
    (ha : t[i.val]'i.isLt = .ax C) (h : C∈F) : Piece F t C :=
  ⟨.ax C,rfl,trivial,[.raw i],by simp [leaves,originLine,line,
      PEqualNP.Outside.Astra178.Action.output,ha],by
    intro j hj
    have eq : j=i := by simpa using hj
    subst j
    exact ⟨C,ha,h⟩⟩

def fromPortal (j : Fin t.length) : Piece F t (line j) :=
  ⟨.ax (line j),rfl,trivial,[.portal j],by simp [leaves,originLine],by
    intro i hi
    simp at hi⟩

def relabel {C D : LinClause V} (e : C=D) (x : Piece F t C) : Piece F t D :=
  ⟨x.tree,x.out.trans e,x.sound,x.tags,x.split,x.rawTags⟩

def fromWeak {C D : LinClause V} (l : Piece F t C)
    (weak : ∀ a, LinClauseSat a C → LinClauseSat a D) : Piece F t D :=
  ⟨.weak D l.tree,rfl,⟨l.sound,fun a s => weak a (l.out ▸ s)⟩,l.tags,l.split,l.rawTags⟩

def fromRes {C D : LinClause V} (f : Finset V) (l : Piece F t C) (r : Piece F t D) :
    Piece F t (C.erase (f,false) ∪ D.erase (f,true)) := by
  refine ⟨.res f l.tree r.tree,by simp [output,l.out,r.out],⟨l.sound,r.sound⟩,
    l.tags++r.tags,?_,?_⟩
  · simp [leaves,List.map_append,l.split,r.split]
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact l.rawTags i h
    · exact r.rawTags i h

def assemble (i : Fin t.length) : (e : Action V) → e = t[i.val]'i.isLt → e.sound F →
    (∀ s C, e.slotInput s=some C → Piece F t C) → Piece F t e.output
  | .ax C, ha, h, _ => fromAxiom i C ha.symm h
  | .weak C D, _, h, part => fromWeak (part .weak C rfl) h
  | .res C D f, _, _, part => fromRes f (part .left C rfl) (part .right D rfl)

private theorem indexedSound (htrace : Traced F t) : ∀ e∈t, e.sound F := by
  induction htrace with
  | nil => simp
  | @cons e t _ sound _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun h => h ▸ sound) (ih a)

section Indexed

variable (K : Finset (Fin t.length))

abbrev measureAt (i : Fin t.length) := t.length-i.val

private theorem parent_small (htrace : Traced F t) (i : Fin t.length) (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) :
    measureAt (chosenParent htrace i s)<measureAt i := by
  have h₁ := (chosenParent_later htrace i s hs).1
  have h₂ := (chosenParent htrace i s).isLt
  unfold measureAt
  omega

noncomputable def cutChild (htrace : Traced F t) (i : Fin t.length)
    (rec : ∀ j : Fin t.length, measureAt j < measureAt i → Piece F t (line j))
    (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) : Piece F t C :=
  let j := chosenParent htrace i s
  let e : line j=C := (chosenParent_later htrace i s hs).2
  if cut : j∈K then relabel e (fromPortal j)
  else relabel e (rec j (parent_small htrace i s C hs))

theorem cutChild_tags (htrace : Traced F t) (i : Fin t.length)
    (rec : ∀ j : Fin t.length, measureAt j < measureAt i → Piece F t (line j))
    (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) :
    (cutChild K htrace i rec s C hs).tags =
      if h : chosenParent htrace i s ∈ K then [.portal (chosenParent htrace i s)]
      else (rec (chosenParent htrace i s) (parent_small htrace i s C hs)).tags := by
  by_cases h : chosenParent htrace i s ∈ K
  · simp [cutChild,h,relabel,fromPortal]
  · simp [cutChild,h,relabel]

noncomputable def unfoldStep (htrace : Traced F t) (K : Finset (Fin t.length))
    (i : Fin t.length) (rec : ∀ j : Fin t.length,
    measureAt j < measureAt i → Piece F t (line j)) : Piece F t (line i) := by
  apply assemble i (t[i.val]'i.isLt) rfl
    (indexedSound htrace (t[i.val]'i.isLt) (List.getElem_mem _))
  intro s C hs
  exact cutChild K htrace i rec s C hs

noncomputable def componentTree (htrace : Traced F t) (K : Finset (Fin t.length))
    (i : Fin t.length) : Piece F t (line i) :=
  (measure (measureAt (t:=t))).wf.fix (fun i rec => unfoldStep htrace K i rec) i

theorem componentTree_eq (htrace : Traced F t) (K : Finset (Fin t.length))
    (i : Fin t.length) :
    componentTree htrace K i=unfoldStep htrace K i
      (fun j _ => componentTree htrace K j) := by
  rw [componentTree,WellFounded.fix_eq]
  rfl

def slotUse (D : TraceDAG ht) (producer consumer : Fin t.length) : Prop :=
  ∃ s, (consumer,s) ∈ D.slotSet ∧ D.slotTarget (consumer,s)=producer

inductive IndexForced (D : TraceDAG ht) : Fin t.length → Fin t.length → Prop where
  | done (i : Fin t.length) : IndexForced D i i
  | step {i j k : Fin t.length} (edge : slotUse D i j)
      (only : ∀ v, slotUse D i v → v=j) (tail : IndexForced D j k) : IndexForced D i k

theorem IndexForced.append {i j k : Fin t.length} (chain : IndexForced D i j)
    (edge : slotUse D j k) (only : ∀ v, slotUse D j v → v=k) : IndexForced D i k := by
  induction chain with
  | done x => exact .step edge only (.done k)
  | @step x y z used unique tail ih => exact .step used unique (ih edge only)

theorem consumer_unique {j i : Fin t.length} (degree : D.outdegree j=1)
    (edge : slotUse D j i) : ∀ v, slotUse D j v → v=i := by
  obtain ⟨q,hq,hqj,unique⟩ := uniqueConsumerSlot D degree
  obtain ⟨s,his,hisj⟩ := edge
  have eqi : (i,s)=q := unique (i,s) his hisj
  intro v hv
  obtain ⟨s',hvs',hvs'j⟩ := hv
  have eqv : (v,s')=q := unique (v,s') hvs' hvs'j
  have : (v,s')=(i,s) := eqv.trans eqi.symm
  exact congrArg Prod.fst this

theorem slotUse_parent (D : TraceDAG ht) (i : Fin t.length) (hi : i∈D.nodes)
    (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) :
    slotUse D (chosenParent ht i s) i := by
  classical
  have hvalid := Action.slotInput_mem_valid (t[i.val]'i.isLt) hs
  have hactive : D.active i := (Finset.mem_filter.mp hi).2
  have hslot : (i,s) ∈ D.slotSet := by
    unfold TraceDAG.slotSet
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hactive⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hvalid⟩
  refine ⟨s,hslot,?_⟩
  exact (trace_dag_slotTarget_eq_parent D i s hs).symm

theorem cutChild_indexPath (D : TraceDAG ht) (K : Finset (Fin t.length))
    (hroot : D.root∈K) (hshared : ∀ j∈sharedNodes D, j∈K)
    (i : Fin t.length) (hi : i∈D.nodes)
    (rec : ∀ j : Fin t.length, measureAt j < measureAt i → Piece F t (line j))
    (recPath : ∀ j hlt, j∈D.nodes → ∀ k,
      Origin.raw k ∈ (rec j hlt).tags → IndexForced D k j)
    (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) (k : Fin t.length)
    (hraw : Origin.raw k ∈ (cutChild K ht i rec s C hs).tags) :
    IndexForced D k i := by
  classical
  let j := chosenParent ht i s
  have hiActive : D.active i := (Finset.mem_filter.mp hi).2
  have hj : j∈D.nodes := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,D.parentActive i hiActive s C hs⟩
  by_cases hcut : j∈K
  · rw [cutChild_tags K ht i rec s C hs] at hraw
    simp [j,hcut] at hraw
  · rw [cutChild_tags K ht i rec s C hs] at hraw
    have path : IndexForced D k j := recPath j (parent_small ht i s C hs) hj k
      (by simpa [j,hcut] using hraw)
    have hne : j≠D.root := by
      intro e
      apply hcut
      rw [e]
      exact hroot
    have hnotShared : j∉sharedNodes D := by
      intro h
      exact hcut (hshared j h)
    have degree := nonshared_degree_one D hj hne hnotShared
    have edge : slotUse D j i := slotUse_parent D i hi s C hs
    exact path.append edge (consumer_unique degree edge)

theorem assemble_indexPaths (D : TraceDAG ht) (i : Fin t.length)
    (e : Action V) (he : e=t[i.val]'i.isLt) (sound : e.sound F)
    (child : ∀ s C, e.slotInput s=some C → Piece F t C)
    (childPath : ∀ s C (hs : e.slotInput s=some C) k,
      Origin.raw k ∈ (child s C hs).tags → IndexForced D k i) :
    ∀ k, Origin.raw k ∈ (assemble i e he sound child).tags → IndexForced D k i := by
  cases e with
  | ax C =>
    intro k hk
    simp [assemble,fromAxiom] at hk
    subst k
    exact .done i
  | weak C Q =>
    intro k hk
    simp [assemble,fromWeak] at hk
    exact childPath InputSlot.weak C rfl k hk
  | res C Q f =>
    intro k hk
    simp [assemble,fromRes] at hk
    rcases hk with hk|hk
    · exact childPath InputSlot.left C rfl k hk
    · exact childPath InputSlot.right Q rfl k hk

theorem componentTree_rawPaths (D : TraceDAG ht) (K : Finset (Fin t.length))
    (cutsActive : ∀ j∈K, j∈D.nodes) (hroot : D.root∈K)
    (hshared : ∀ j∈sharedNodes D, j∈K)
    (i : Fin t.length) (hi : i∈D.nodes) :
    ∀ k, Origin.raw k ∈ (componentTree ht K i).tags → IndexForced D k i := by
  classical
  induction hmeasure : measureAt i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rw [componentTree_eq ht K i]
    change ∀ k, Origin.raw k ∈
      (unfoldStep ht K i (fun j _ => componentTree ht K j)).tags → IndexForced D k i
    unfold unfoldStep
    refine assemble_indexPaths D i (t[i.val]'i.isLt) rfl
      (indexedSound ht (t[i.val]'i.isLt) (List.getElem_mem _))
      (fun s C hs => cutChild K ht i (fun j hlt => componentTree ht K j) s C hs) ?_
    intro s C hs k hk
    exact cutChild_indexPath D K hroot hshared i hi
      (fun j hlt => componentTree ht K j)
      (fun j hlt hnode k hmem => ih (measureAt j)
        (by rw [← hmeasure]; exact hlt) j hnode rfl k hmem)
      s C hs k hk

end Indexed

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def edgeClause (E : Finset V) : LinClause V :=
  E.image fun x => (({x} : Finset V),false)

private theorem edge_no_positive (E f : Finset V) : (f,true)∉edgeClause E := by
  rintro h
  obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
  exact Bool.false_ne_true (congrArg Prod.snd e)

inductive T (V : Type) where
  | edge (fresh : Bool) (E : Finset V)
  | other (fresh : Bool) (C : LinClause V)
  | weak (C : LinClause V) (child : T V)
  | res (f : Finset V) (neg pos : T V)

def output : T V → LinClause V
  | .edge _ E => edgeClause E
  | .other _ C => C
  | .weak C _ => C
  | .res f l r => (output l).erase (f,false) ∪ (output r).erase (f,true)

def edges : T V → Finset (Finset V)
  | .edge true E => {E}
  | .edge false _ | .other _ _ => ∅
  | .weak _ t => edges t
  | .res _ l r => edges l ∪ edges r

def rows : T V → Nat
  | .other true _ => 1
  | .other false _ | .edge _ _ => 0
  | .weak _ t => rows t
  | .res _ l r => rows l + rows r

def pending : T V → Option (Finset V)
  | .edge true E => some E
  | _ => none

def cost (raw : LinClause V → Bool) : T V → Nat
  | .edge _ _ | .other true _ => 0
  | .other false _ => 1
  | .weak _ t => cost raw t + if raw (output t) then 1 else 0
  | .res _ l r => cost raw l + cost raw r

def marks (raw : LinClause V → Bool) : T V → Prop
  | .edge _ E => raw (edgeClause E)=true ∧ E.Nonempty
  | .other _ _ => True
  | .weak _ t => marks raw t
  | .res f l r => marks raw l ∧ marks raw r ∧ (f,true)∈output r ∧
      (∀ E, pending l=some E → rows l + rows r=0 ∧
         ∃ y, ∀ B∈edges l ∪ edges r, y∈B)

private theorem no_tokens (raw : LinClause V → Bool) (t : T V) (ok : marks raw t)
    (noRows : rows t=0) (noCost : cost raw t=0) :
    ∃ E, output t=edgeClause E ∧ raw (edgeClause E)=true := by
  induction t with
  | edge fresh E => exact ⟨E,rfl,ok.1⟩
  | other fresh C => cases fresh <;> simp [rows,cost] at noRows noCost
  | weak C t ih =>
    have h : cost raw t + (if raw (output t) then 1 else 0)=0 := noCost
    obtain ⟨E,eq,he⟩ := ih ok noRows (by omega)
    rw [eq,he] at h
    simp at h
  | res f l r il ir =>
    change rows l+rows r=0 at noRows
    change cost raw l+cost raw r=0 at noCost
    obtain ⟨E,eq,_⟩ := ir ok.2.1 (by omega) (by omega)
    exact (edge_no_positive E f (eq ▸ ok.2.2.1)).elim

private theorem pending_inv {t : T V} {E : Finset V} (h : pending t=some E) : t=.edge true E := by
  cases t with
  | edge b F => cases b <;> simp_all [pending]
  | other b C => simp [pending] at h
  | weak C t => simp [pending] at h
  | res f l r => simp [pending] at h

def covers (X : Finset V) (L : Finset (Finset V)) := ∀ E∈L, ∃ x∈X, x∈E

theorem component_cover (raw : LinClause V → Bool) (t : T V) (ok : marks raw t)
    (root : pending t=none) : ∃ X : Finset V, X.card≤cost raw t ∧ covers X (edges t) := by
  induction t with
  | edge fresh E =>
    cases fresh with
    | true => simp [pending] at root
    | false => exact ⟨∅,by simp [cost],by simp [covers,edges]⟩
  | other fresh C => exact ⟨∅,by simp,by simp [covers,edges]⟩
  | weak C t ih =>
    cases h : pending t with
    | none =>
      obtain ⟨X,hx,hc⟩ := ih ok h
      exact ⟨X,hx.trans (Nat.le_add_right _ _),hc⟩
    | some E =>
      obtain rfl := pending_inv h
      obtain ⟨y,hy⟩ := ok.2
      refine ⟨{y},?_,?_⟩
      · simp [cost,output,ok.1]
      · simpa [edges,covers] using hy
  | res f l r il ir =>
    cases h : pending l with
    | some E =>
      obtain ⟨noRows,y,all⟩ := ok.2.2.2 E h
      have positive : 0<cost raw (.res f l r) := by
        by_contra! zero
        have c : cost raw r=0 := by change cost raw l+cost raw r≤0 at zero; omega
        obtain ⟨F,eq,_⟩ := no_tokens raw r ok.2.1 (by omega) c
        exact edge_no_positive F f (eq ▸ ok.2.2.1)
      exact ⟨{y},by rw [Finset.card_singleton]; omega,fun B hB => ⟨y,Finset.mem_singleton_self _,all B hB⟩⟩
    | none =>
      have right : pending r=none := by
        cases hr : pending r with
        | none => rfl
        | some E =>
          obtain rfl := pending_inv hr
          exact (edge_no_positive E f ok.2.2.1).elim
      obtain ⟨X,hx,hX⟩ := il ok.1 h
      obtain ⟨Y,hy,hY⟩ := ir ok.2.1 right
      refine ⟨X∪Y,(Finset.card_union_le _ _).trans (Nat.add_le_add hx hy),?_⟩
      intro B hb
      rcases Finset.mem_union.mp hb with b|b
      · obtain ⟨v,hv,hb⟩ := hX B b
        exact ⟨v,Finset.mem_union_left _ hv,hb⟩
      · obtain ⟨v,hv,hb⟩ := hY B b
        exact ⟨v,Finset.mem_union_right _ hv,hb⟩

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def otherLeaves : T V → Finset (LinClause V)
  | .edge _ _ | .other false _ => ∅
  | .other true C => {C}
  | .weak _ t => otherLeaves t
  | .res _ l r => otherLeaves l ∪ otherLeaves r

def sources (t : T V) := (edges t).image edgeClause ∪ otherLeaves t

def privateAt (F : Finset (LinClause V)) (C : LinClause V) (a : V → Bool) :=
  ∀ D∈F, D≠C → LinClauseSat a D

def forced (F : Finset (LinClause V)) : T V → Prop
  | .edge _ _ | .other _ _ => True
  | .weak _ t => forced F t
  | .res f l r => forced F l ∧ forced F r ∧
      (∀ E, pending l=some E → ∀ C∈sources (.res f l r), ∀ a,
        privateAt F C a → ¬LinClauseSat a (output (.res f l r)))

def legal (F : Finset (LinClause V)) (K : Finset (Finset V)) : T V → Prop
  | .edge _ E => E∈K
  | .other true C => C∈F ∧ C∉K.image edgeClause
  | .other false _ => True
  | .weak _ t => legal F K t
  | .res f l r => legal F K l ∧ legal F K r ∧ (f,true)∈output r

private theorem rows_empty (t : T V) : rows t=0 ↔ otherLeaves t=∅ := by
  induction t with
  | edge b E => simp [rows,otherLeaves]
  | other b C => cases b <;> simp [rows,otherLeaves]
  | weak C t ih => exact ih
  | res f l r il ir => simp [rows,otherLeaves,il,ir]

private theorem source_legal {F : Finset (LinClause V)} {K : Finset (Finset V)}
    (t : T V) (h : legal F K t) :
    (∀ E∈edges t, E∈K) ∧ ∀ C∈otherLeaves t, C∈F ∧ C∉K.image edgeClause := by
  induction t with
  | edge b E => cases b <;> simp_all [edges,otherLeaves,legal]
  | other b C => cases b <;> simp_all [edges,otherLeaves,legal]
  | weak C t ih => exact ih h
  | res f l r il ir =>
    obtain ⟨ea,oa⟩ := il h.1
    obtain ⟨eb,ob⟩ := ir h.2.1
    exact ⟨fun E he => (Finset.mem_union.mp he).elim (ea E) (eb E),
      fun C hc => (Finset.mem_union.mp hc).elim (oa C) (ob C)⟩

private theorem negative_true (a : V → Bool) (C : LinClause V) (z : V)
    (bad : ¬LinClauseSat a C) (mem : (({z} : Finset V),false)∈C) : a z=true := by
  cases h : a z with
  | true => rfl
  | false =>
    apply False.elim (bad ⟨_,mem,?_⟩)
    unfold LinEqSat
    simp [Finset.filter_singleton,h]

theorem marks_of_forced (F : Finset (LinClause V)) (K : Finset (Finset V))
    (two : ∀ E∈K, E.card=2)
    (offEdge : ∀ E∈K, ∀ z∉E, ∃ a, privateAt F (edgeClause E) a ∧ a z=false)
    (offRow : ∀ C∈F, C∉K.image edgeClause → ∀ z, ∃ a, privateAt F C a ∧ a z=false)
    (t : T V) (ok : legal F K t) (paths : forced F t) :
    marks (fun C => decide (C∈K.image edgeClause)) t := by
  classical
  induction t with
  | edge b E =>
    exact ⟨decide_eq_true (Finset.mem_image.mpr ⟨E,ok,rfl⟩),
      Finset.card_pos.mp (by rw [two E ok]; decide)⟩
  | other b C => trivial
  | weak C t ih => exact ih ok paths
  | res f l r il ir =>
    refine ⟨il ok.1 paths.1,ir ok.2.1 paths.2.1,ok.2.2,?_⟩
    intro E marked
    obtain rfl := pending_inv marked
    have hE : E∈K := ok.1
    obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (two E hE)
    have retained : ∃ z∈E, (({z} : Finset V),false)∈output (.res f (.edge true E) r) := by
      have keep (z : V) (hz : z∈E) (neq : ({z} : Finset V)≠f) :
          (({z} : Finset V),false)∈output (.res f (.edge true E) r) := by
        apply Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩)
        exact fun e => neq (congrArg Prod.fst e)
      by_cases same : ({x} : Finset V)=f
      · have yn : ({y} : Finset V)≠f := fun h => ne (Finset.singleton_inj.mp (same.trans h.symm))
        exact ⟨y,eq ▸ by simp,keep y (eq ▸ by simp) yn⟩
      · exact ⟨x,eq ▸ by simp,keep x (eq ▸ by simp) same⟩
    obtain ⟨z,hz,inOutput⟩ := retained
    let node := T.res f (.edge true E) r
    have force (C : LinClause V) (hc : C∈sources node) (a : V → Bool) (ha : privateAt F C a) :
        a z=true := negative_true a _ z (paths.2.2 E rfl C hc a ha) inOutput
    obtain ⟨edgeOK,rowOK⟩ := source_legal node ok
    have noRow : otherLeaves node=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hc
      obtain ⟨cf,ce⟩ := rowOK C hc
      obtain ⟨a,p,absent⟩ := offRow C cf ce z
      exact Bool.false_ne_true (absent.symm.trans (force C (Finset.mem_union_right _ hc) a p))
    refine ⟨(rows_empty node).mpr noRow,z,?_⟩
    intro B hb
    by_contra off
    obtain ⟨a,p,absent⟩ := offEdge B (edgeOK B hb) z off
    exact Bool.false_ne_true (absent.symm.trans
      (force (edgeClause B) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B,hb,rfl⟩)) a p))

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def bare (t : T V) : Nat := if (pending t).isSome then 1 else 0

def rawWeakCount (raw : LinClause V → Bool) : T V → Nat
  | .edge _ _ | .other _ _ => 0
  | .weak _ t => rawWeakCount raw t + if raw (output t) then 1 else 0
  | .res _ l r => rawWeakCount raw l + rawWeakCount raw r

def otherPortalCount : T V → Nat
  | .edge _ _ | .other true _ => 0
  | .other false _ => 1
  | .weak _ t => otherPortalCount t
  | .res _ l r => otherPortalCount l + otherPortalCount r

theorem cost_split (raw : LinClause V → Bool) (t : T V) :
    cost raw t=rawWeakCount raw t+otherPortalCount t := by
  induction t with
  | edge b E => rfl
  | other b C => cases b <;> rfl
  | weak C t ih => simp only [cost,rawWeakCount,otherPortalCount,ih]; omega
  | res f l r il ir => simp only [cost,rawWeakCount,otherPortalCount,il,ir]; omega

theorem forest_cover (raw : LinClause V → Bool) (ts : List (T V))
    (ok : ∀ t∈ts, marks raw t) :
    ∃ X : Finset V, X.card≤(ts.map (rawWeakCount raw)).sum+(ts.map otherPortalCount).sum+(ts.map bare).sum ∧
      ∀ t∈ts, covers X (edges t) := by
  induction ts with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons t ts ih =>
    have here := ok t (by simp)
    obtain ⟨Y,hy,coverY⟩ := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    have step : ∃ X : Finset V, X.card≤cost raw t+bare t ∧ covers X (edges t) := by
      cases hp : pending t with
      | some E =>
        obtain rfl := pending_inv hp
        obtain ⟨x,hx⟩ := here.2
        exact ⟨{x},by simp [cost,bare,pending],by simpa [covers,edges] using hx⟩
      | none =>
        obtain ⟨X,hC,c⟩ := component_cover raw t here hp
        exact ⟨X,hC.trans (Nat.le_add_right _ _),c⟩
    obtain ⟨X,hx,coverX⟩ := step
    refine ⟨X∪Y,?_,?_⟩
    · have c := Finset.card_union_le X Y
      rw [cost_split] at hx
      simp only [List.map_cons,List.sum_cons]
      omega
    intro q hm E he
    rcases List.mem_cons.mp hm with rfl|mem
    · obtain ⟨x,hv,hh⟩ := coverX E he
      exact ⟨x,Finset.mem_union_left _ hv,hh⟩
    · obtain ⟨x,hv,hh⟩ := coverY q mem E he
      exact ⟨x,Finset.mem_union_right _ hv,hh⟩

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

noncomputable def classifyLeaf (K : Finset (Finset V)) (fresh : Bool) (C : LinClause V) : T V := by
  classical
  exact if h : ∃ E∈K, edgeClause E=C then .edge fresh h.choose else .other fresh C

theorem classifyLeaf_spec (K : Finset (Finset V)) (b : Bool) (C : LinClause V) :
    (∃ E∈K, edgeClause E=C ∧ classifyLeaf K b C=.edge b E) ∨
    (C∉K.image edgeClause ∧ classifyLeaf K b C=.other b C) := by
  classical
  by_cases h : ∃ E∈K, edgeClause E=C
  · exact Or.inl ⟨h.choose,h.choose_spec.1,h.choose_spec.2,by simp [classifyLeaf,h]⟩
  · exact Or.inr ⟨fun m => h (Finset.mem_image.mp m),by simp [classifyLeaf,h]⟩

theorem classifyLeaf_output (K : Finset (Finset V)) (b : Bool) (C : LinClause V) :
    output (classifyLeaf K b C)=C := by
  rcases classifyLeaf_spec K b C with ⟨E,_,e,h⟩|⟨_,h⟩
  · simpa [h,output] using e
  · simp [h,output]

theorem classifyLeaf_legal (F : Finset (LinClause V)) (K : Finset (Finset V))
    (b : Bool) (C : LinClause V) (hf : b=true → C∈F) :
    legal F K (classifyLeaf K b C) ∧ forced F (classifyLeaf K b C) := by
  rcases classifyLeaf_spec K b C with ⟨E,m,_,h⟩|⟨m,h⟩
  · rw [h]; exact ⟨m,trivial⟩
  · cases b <;> simp_all [legal,forced]

theorem classifyLeaf_sources (K : Finset (Finset V)) (b : Bool) (C : LinClause V) :
    sources (classifyLeaf K b C) = if b then {C} else ∅ := by
  rcases classifyLeaf_spec K b C with ⟨E,_,e,h⟩|⟨_,h⟩
  · cases b <;> simp [h,sources,edges,otherLeaves,e]
  · cases b <;> simp [h,sources,edges,otherLeaves]

theorem sources_res (f : Finset V) (l r : T V) :
    sources (.res f l r)=sources l ∪ sources r := by
  simp only [sources,edges,otherLeaves,Finset.image_union]
  ac_rfl

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity

open MarkedCover

variable {V : Type} [DecidableEq V] {n : Nat}

noncomputable def markTree (K : Finset (Finset V)) : DerivTree V → List (Origin n) → MarkedCover.T V
  | .ax C, ls => classifyLeaf K (ls.head?.any isRawOrigin) C
  | .weak C a, ls => .weak C (markTree K a ls)
  | .res f a b, ls => .res f (markTree K a (ls.take (leaves a).length))
      (markTree K b (ls.drop (leaves a).length))

theorem markTree_output (K : Finset (Finset V)) (tr : DerivTree V) (ls : List (Origin n)) :
    MarkedCover.output (markTree K tr ls)=MultiCutTree.output tr := by
  induction tr generalizing ls with
  | ax C => exact classifyLeaf_output _ _ _
  | weak D a ih => rfl
  | res f a b ai bi => simp only [markTree,MarkedCover.output,output,ai,bi]

def rawLines (f : Fin n → LinClause V) (ls : List (Origin n)) : Finset (LinClause V) :=
  (ls.filterMap (fun o => match o with
    | .raw j => some (f j)
    | .portal _ => none)).toFinset

theorem rawLines_append (f : Fin n → LinClause V) (a b : List (Origin n)) :
    rawLines f (a++b)=rawLines f a ∪ rawLines f b := by simp [rawLines]

theorem mem_rawLines (f : Fin n → LinClause V) (ls : List (Origin n)) (C : LinClause V) :
    C∈rawLines f ls ↔ ∃ j, Origin.raw j ∈ ls ∧ f j=C := by
  simp only [rawLines,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨o,m,h⟩
    cases o with
    | raw j => exact ⟨j,m,Option.some.inj h⟩
    | portal j => contradiction
  · rintro ⟨j,m,rfl⟩
    exact ⟨.raw j,m,rfl⟩

theorem markTree_sources (K : Finset (Finset V)) (f : Fin n → LinClause V)
    (tr : DerivTree V) (ls : List (Origin n)) (aligned : leaves tr=ls.map (originLine f)) :
    sources (markTree K tr ls)=rawLines f ls := by
  induction tr generalizing ls with
  | ax C =>
    have len := congrArg List.length aligned
    simp only [leaves,List.length_singleton,List.length_map] at len
    obtain ⟨o,rfl⟩ := List.length_eq_one_iff.mp len.symm
    have eq : C=originLine f o := by simpa only [leaves,List.map_singleton,List.singleton_inj] using aligned
    cases o with
    | raw j => simp [markTree,classifyLeaf_sources,rawLines,isRawOrigin,eq,originLine]
    | portal j => simp [markTree,classifyLeaf_sources,rawLines,isRawOrigin]
  | weak D tr ih => exact ih ls aligned
  | res p a b ai bi =>
    let k := (leaves a).length
    have la : leaves a=(ls.take k).map (originLine f) := by
      change leaves a=(ls.take (leaves a).length).map (originLine f)
      simpa [leaves] using congrArg (List.take (leaves a).length) aligned
    have lb : leaves b=(ls.drop k).map (originLine f) := by
      change leaves b=(ls.drop (leaves a).length).map (originLine f)
      simpa [leaves] using congrArg (List.drop (leaves a).length) aligned
    rw [markTree,sources_res,ai _ la,bi _ lb,←rawLines_append,List.take_append_drop]

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} {C D : LinClause V} (K : Finset (Finset V))

noncomputable def marked (p : Piece F t C) := markTree K p.tree p.tags

theorem marked_out (p : Piece F t C) : MarkedCover.output (marked K p)=C :=
  (markTree_output K p.tree p.tags).trans p.out

def good (p : Piece F t C) := legal F K (marked K p) ∧ forced F (marked K p)

theorem marked_fromRes (f : Finset V) (l : Piece F t C) (r : Piece F t D) :
    marked K (fromRes f l r)=.res f (marked K l) (marked K r) := by
  have le := congrArg List.length l.split
  simp only [List.length_map] at le
  simp [marked,fromRes,markTree,le]

theorem fromRes_good (f : Finset V) (l : Piece F t C) (r : Piece F t D)
    (gl : good K l) (gr : good K r) (positive : (f,true)∈D)
    (bad : ∀ j, Origin.raw j∈(fromRes f l r).tags → ∀ a,
      privateAt F (line (t:=t) j) a →
        ¬LinClauseSat a (C.erase (f,false)∪D.erase (f,true))) :
    good K (fromRes f l r) := by
  unfold good
  rw [marked_fromRes]
  refine ⟨⟨gl.1,gr.1,(marked_out K r).symm ▸ positive⟩,gl.2,gr.2,?_⟩
  intro _ _ B hm a hpriv
  rw [←marked_fromRes] at hm ⊢
  have src := markTree_sources K line (fromRes f l r).tree (fromRes f l r).tags (fromRes f l r).split
  obtain ⟨j,m,e⟩ := (mem_rawLines ..).mp (src ▸ hm)
  rw [marked_out]
  exact bad j m a (e.symm ▸ hpriv)

theorem assemble_good (i : Fin t.length) (e : Action V) (eq : e=t[i.val])
    (hsound : e.sound F) (child : ∀ s C, e.slotInput s=some C → Piece F t C)
    (children : ∀ s C (h : e.slotInput s=some C), good K (child s C h))
    (bad : ∀ j, Origin.raw j∈(assemble i e eq hsound child).tags → ∀ a,
      privateAt F (line (t:=t) j) a → ¬LinClauseSat a e.output) :
    good K (assemble i e eq hsound child) := by
  cases e with
  | ax C => exact classifyLeaf_legal F K true C (fun _ => hsound)
  | weak C D => exact children .weak C rfl
  | res C D f => exact fromRes_good K f _ _ (children .left C rfl) (children .right D rfl) hsound.2 bad

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCut

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
  {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht)

noncomputable def starCuts := insert D.root (sharedNodes D)

theorem starCuts_active : starCuts D ⊆ D.nodes := by
  classical
  intro j hj
  rcases Finset.mem_insert.mp hj with h|h
  · exact h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2

theorem starCuts_unit (i : Fin t.length) (h : i∈D.nodes) (no : i∉starCuts D) :
    D.outdegree i=1 := by
  apply nonshared_degree_one D h
  · exact fun eq => no (Finset.mem_insert.mpr (Or.inl eq))
  · exact fun m => no (Finset.mem_insert.mpr (Or.inr m))

theorem components_cost_bound (mass weak borrowed bare : Fin t.length → Nat)
    (bal : ∀ i∈D.nodes, mass i=weak i+
      ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈starCuts D then
        borrowed (D.slotTarget (i,s)) else mass (D.slotTarget (i,s)))
    (rootBare : bare D.root=0)
    (cap : ∀ j∈sharedNodes D, D.outdegree j*borrowed j+bare j≤D.outdegree j) :
    (∑ i∈starCuts D, (mass i+bare i)) ≤ (∑ i∈D.nodes, weak i)+allPortals D := by
  classical
  let K := starCuts D
  let port (j : Fin t.length) := if j∈K then borrowed j else 0
  let fee (i : Fin t.length) := ∑ s∈t[i.val].validSlots, port (D.slotTarget (i,s))
  have split : ∀ i∈D.nodes, mass i=(weak i+fee i)+
      ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈K then 0 else mass (D.slotTarget (i,s)) := by
    intro i hi
    rw [bal i hi,Nat.add_assoc]
    apply congrArg (weak i + ·)
    unfold fee
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases m : D.slotTarget (i,s)∈K <;> simp [port,m,K] at *
  have massEq := allCuts_mass D (K:=K) (starCuts_active D) (starCuts_unit D) mass
      (fun i => weak i+fee i) split
  have degree : (∑ i∈D.nodes, fee i) = ∑ j∈K, D.outdegree j*borrowed j := by
    change (∑ i∈D.nodes, ∑ s∈t[i.val].validSlots, port (D.slotTarget (i,s)))=_
    rw [weightedSlots D port]
    calc
      _ = ∑ j∈D.nodes, if j∈K then D.outdegree j*borrowed j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j∈K <;> simp [port,h]
      _ = ∑ j∈K, D.outdegree j*borrowed j := by
        rw [←Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter,and_iff_right_iff_imp]
        exact fun h => starCuts_active D h
  have rootNot : D.root∉sharedNodes D := fun h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have slotCap : (∑ j∈K, (D.outdegree j*borrowed j+bare j)) ≤ allPortals D := by
    change (∑ j∈insert D.root (sharedNodes D), _)≤_
    rw [Finset.sum_insert rootNot,trace_dag_root_outdegree_zero,rootBare]
    simpa [allPortals] using Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib] at massEq slotCap ⊢
  rw [massEq,degree]
  change _+(∑ x∈K,bare x)≤_
  omega

end PEqualNP.Outside.Astra178.MultiCut

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}

structure PieceVal (F : Finset (LinClause V)) (t : List (Action V)) where
  val {C : LinClause V} : Piece F t C → Nat
  raw : LinClause V → Nat
  portal : LinClause V → Nat
  weakening : LinClause V → LinClause V → Nat
  atRaw : ∀ i C (ha : t[i.val]'i.isLt=.ax C) (m : C∈F), val (fromAxiom i C ha m)=raw C
  atPortal : ∀ i : Fin t.length, val (fromPortal (F:=F) i)=portal (line i)
  atWeak : ∀ {C D : LinClause V} (p : Piece F t C) (h : ∀ a, LinClauseSat a C → LinClauseSat a D),
    val (fromWeak p h)=weakening C D+val p
  atRes : ∀ {C D : LinClause V} (f : Finset V) (p : Piece F t C) (q : Piece F t D),
    val (fromRes f p q)=val p+val q
  atRelabel : ∀ {C D : LinClause V} (eq : C=D) (p : Piece F t C), val (relabel eq p)=val p

namespace PieceVal

variable (v : PieceVal F t)

def localCost : Action V → Nat
  | .ax C => v.raw C
  | .weak C D => v.weakening C D
  | .res _ _ _ => 0

def childVal (e : Action V) (child : ∀ s C, e.slotInput s=some C → Piece F t C) (s : InputSlot) :=
  match h : e.slotInput s with
  | some C => v.val (child s C h)
  | none => 0

theorem assemble_val (i : Fin t.length) (e : Action V) (eq : e=t[i.val])
    (sound : e.sound F) (child : ∀ s C, e.slotInput s=some C → Piece F t C) :
    v.val (assemble i e eq sound child)= v.localCost e + ∑ s∈e.validSlots, v.childVal e child s := by
  cases e <;> simp [assemble,localCost,childVal,Action.validSlots,Action.slotInput] <;> first | exact v.atRaw .. | exact v.atWeak .. | exact v.atRes ..

theorem component_balance (D : TraceDAG ht) (K : Finset (Fin t.length)) (i : Fin t.length) :
    v.val (componentTree ht K i)=v.localCost t[i.val]+∑ s∈t[i.val].validSlots,
      if D.slotTarget (i,s)∈K then v.portal (line (D.slotTarget (i,s)))
      else v.val (componentTree ht K (D.slotTarget (i,s))) := by
  rw [componentTree_eq]
  change v.val (assemble i (t[i.val]) rfl _
    (fun s C h => cutChild K ht i (fun j _ => componentTree ht K j) s C h))=_
  rw [v.assemble_val]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ hs
  rw [trace_dag_slotTarget_eq_parent D i s hC]
  unfold childVal
  split
  · rename_i B hb
    by_cases h : chosenParent ht i s∈K
    · simp [cutChild,h,v.atRelabel,v.atPortal]
    · simp [cutChild,h,v.atRelabel]
  · rename_i hn
    rw [hC] at hn
    contradiction

end PieceVal

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} {C D : LinClause V}

noncomputable def starVal (K : Finset (Finset V)) : PieceVal F t where
  val p := cost (fun C => decide (C∈K.image edgeClause)) (marked K p)
  raw _ := 0
  portal C := if C∈K.image edgeClause then 0 else 1
  weakening C _ := if C∈K.image edgeClause then 1 else 0
  atRaw i C hi hm := by
    change cost _ (classifyLeaf K true C)=0
    rcases classifyLeaf_spec K true C with ⟨E,m,e,h⟩|⟨m,h⟩ <;> rw [h] <;> rfl
  atPortal i := by
    change cost _ (classifyLeaf K false (line i))=_
    rcases classifyLeaf_spec K false (line i) with ⟨E,m,e,h⟩|⟨m,h⟩
    · have mem : line i∈K.image edgeClause := Finset.mem_image.mpr ⟨E,m,e⟩
      simp [h,mem,cost]
    · simp [h,m,cost]
  atWeak := by
    intro C D p h
    change cost _ (.weak D (marked K p))=_
    simp only [cost,marked_out,decide_eq_true_eq]
    omega
  atRes := by intro C D f p q; rw [marked_fromRes]; rfl
  atRelabel := by intro C D eq p; rfl

noncomputable def edgeLeafVal (B : LinClause V) : PieceVal F t where
  val p := (p.tags.filter fun o => match o with
    | .raw j => decide (line (t:=t) j=B)
    | .portal _ => false).length
  raw C := if C=B then 1 else 0
  portal _ := 0
  weakening _ _ := 0
  atRaw i C h m := by by_cases eq : C=B <;> simp [fromAxiom,line,h,Action.output,eq]
  atPortal i := by simp [fromPortal]
  atWeak := by intro C D p h; simp [fromWeak]
  atRes := by intro C D f p q; simp [fromRes,List.filter_append]
  atRelabel := by intro C D eq p; rfl

theorem edgeLeafVal_pos (B : LinClause V) (p : Piece F t C) :
    0<(edgeLeafVal B).val p ↔ B∈rawLines line p.tags := by
  change 0<(p.tags.filter _).length ↔ _
  rw [List.length_pos_iff_exists_mem,mem_rawLines]
  constructor
  · rintro ⟨o,m⟩
    obtain ⟨inTags,test⟩ := List.mem_filter.mp m
    cases o with
    | raw j => exact ⟨j,inTags,of_decide_eq_true test⟩
    | portal j => contradiction
  · rintro ⟨j,m,e⟩
    exact ⟨.raw j,List.mem_filter.mpr ⟨m,decide_eq_true e⟩⟩

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover MultiCut

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V))

noncomputable abbrev cuts := starCuts D

noncomputable abbrev pieceAt (i : Fin t.length) := componentTree ht (cuts D) i

noncomputable abbrev markedAt (i : Fin t.length) := marked K (pieceAt D i)

theorem all_good
    (bad : ∀ i∈D.nodes, ∀ j, Origin.raw j ∈ (pieceAt D i).tags → ∀ a,
      privateAt F (line (t:=t) j) a → ¬LinClauseSat a (line (t:=t) i)) :
    ∀ i∈D.nodes, good K (pieceAt D i) := by
  classical
  intro i
  induction i using (measure (measureAt (t:=t))).wf.induction with
  | h i ih =>
    intro hi
    have localBad := bad i hi
    unfold pieceAt at localBad ⊢
    rw [componentTree_eq] at localBad ⊢
    apply assemble_good K i (t[i.val]) rfl _
      (fun s C h => cutChild (cuts D) ht i (fun j _ => componentTree ht (cuts D) j) s C h)
    · intro s C hs
      let j := chosenParent ht i s
      have act : j∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        D.parentActive i (Finset.mem_filter.mp hi).2 s C hs⟩
      by_cases hc : chosenParent ht i s∈cuts D
      · simp only [cutChild,dif_pos hc]
        exact classifyLeaf_legal F K false (line j) (by simp)
      · simp only [cutChild,dif_neg hc]
        exact ih j (parent_small ht i s C hs) act
    · exact localBad

private theorem edgeValAt_ax (B : LinClause V) (C : LinClause V) :
    (edgeLeafVal (F:=F) (t:=t) B).localCost (.ax C) = if C=B then 1 else 0 := rfl

theorem edge_somewhere (B : LinClause V) (occ : ∃ j∈D.nodes, t[j.val]=.ax B) :
    ∃ i∈cuts D, B∈sources (markedAt D K i) := by
  classical
  let v : PieceVal F t := edgeLeafVal B
  let m := fun i => v.val (pieceAt D i)
  have sumEq := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
      (fun i => v.localCost t[i.val]) (fun i _ => v.component_balance D (cuts D) i)
  obtain ⟨j,hj,eq⟩ := occ
  have lower := Finset.single_le_sum (f:=fun i : Fin t.length => v.localCost t[i.val])
    (fun i _ => Nat.zero_le _) hj
  rw [eq] at lower
  have pos : 0<∑ i∈cuts D,m i := by
    rw [sumEq]; exact lt_of_lt_of_le (by simp [v,edgeValAt_ax]) lower
  by_contra! none
  have zero : ∑ i∈cuts D,m i=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_contra! pos
    have mem := (edgeLeafVal_pos B (pieceAt D i)).mp (Nat.pos_of_ne_zero pos)
    have eq := markTree_sources K line (pieceAt D i).tree (pieceAt D i).tags (pieceAt D i).split
    exact none i hi (eq.symm ▸ mem)
  omega

end PEqualNP.Outside.Astra178.MultiCutTree

namespace FalsePath

variable {α : Type*} {R : α → α → Prop} {bad : α → Prop}

inductive Walk (R : α → α → Prop) (bad : α → Prop) : α → α → Prop
  | nil {a} (ha : bad a) : Walk R bad a a
  | cons {a b c} (ha : bad a) (edge : R a b) (tail : Walk R bad b c) : Walk R bad a c

theorem Walk.first {a b} (path : Walk R bad a b) : bad a := by
  cases path with
  | nil h => exact h
  | cons h _ _ => exact h

theorem Walk.extend {a b c} (path : Walk R bad a b) (edge : R b c) (hc : bad c) :
    Walk R bad a c := by
  induction path with
  | nil ha => exact .cons ha edge (.nil hc)
  | cons ha e tail ih => exact .cons ha e (ih edge)

theorem path_from_unique_source (rank : α → Nat) (source : α)
    (parent : ∀ u, bad u → u ≠ source → ∃ p, rank p < rank u ∧ R p u ∧ bad p)
    (dest : α) (h : bad dest) : Walk R bad source dest := by
  induction dest using (measure rank).wf.induction with
  | h u ih =>
    by_cases e : u = source
    · subst u
      exact .nil h
    · obtain ⟨p,lt,edge,hp⟩ := parent u h e
      exact (ih p lt hp).extend edge h

inductive Forced (R : α → α → Prop) : α → α → Prop
  | done (a : α) : Forced R a a
  | step {a b n} (edge : R a b) (only : ∀ v, R a v → v = b)
      (tail : Forced R b n) : Forced R a n

theorem forced_mark_is_bad {a n d : α} (chain : Forced R a n) (path : Walk R bad a d)
    (sink : ∀ v, ¬ R d v) : bad n := by
  induction chain with
  | done => exact path.first
  | @step a b n edge only tail ih =>
    cases path with
    | nil _ => exact (sink _ edge).elim
    | cons _ used rest =>
      cases only _ used
      exact ih rest

theorem unique_source_forces_mark (rank : α → Nat) (source mark terminal : α)
    (parent : ∀ u, bad u → u ≠ source → ∃ p, rank p < rank u ∧ R p u ∧ bad p)
    (chain : Forced R source mark) (falseTerminal : bad terminal)
    (sink : ∀ v, ¬ R terminal v) : bad mark :=
  forced_mark_is_bad chain (path_from_unique_source rank source parent terminal falseTerminal) sink

def retained {β : Type*} : List β → List β
  | [x] => [x]
  | _ => []

open PEqualNP.ProofComplexity

private theorem res_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D Q : LinClause V}
    (res : IsLinResolvent C D Q) (satC : LinClauseSat a C) (satD : LinClauseSat a D) :
    LinClauseSat a Q := by
  obtain ⟨f,_,_,rfl⟩ := res
  obtain ⟨c,cm,good⟩ := satC
  obtain ⟨d,dm,valid⟩ := satD
  by_cases eq : c = (f,false)
  · subst c
    have keep : d ≠ (f,true) := by
      intro e
      subst d
      exact Bool.false_ne_true (good.mp (valid.mpr rfl))
    exact ⟨d,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep,dm⟩),valid⟩
  · exact ⟨c,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,cm⟩),good⟩

end FalsePath

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}

def validSlotUse (D : TraceDAG ht) (producer consumer : Fin t.length) : Prop :=
  ∃ s, (consumer,s)∈D.slotSet ∧ D.slotTarget (consumer,s)=producer

private theorem slot_pair_iff (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) :
    (i,s)∈D.slotSet ↔ i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simp [TraceDAG.slotSet]

private theorem slot_used_of_input (D : TraceDAG ht) (i : Fin t.length) (active : D.active i)
    (s : InputSlot) (C : LinClause V) (hs : t[i.val].slotInput s=some C) :
    validSlotUse D (chosenParent ht i s) i := by
  classical
  have ok : s∈t[i.val].validSlots := by
    cases e : t[i.val] <;> cases s <;> simp_all [Action.slotInput,Action.validSlots]
  exact ⟨s,(slot_pair_iff D i s).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,ok⟩,
    trace_dag_slotTarget_eq_parent D i s hs⟩

private theorem rawRule (ht : Traced F t) : ∀ e∈t, e.sound F := by
  induction ht with
  | nil => simp
  | @cons e t _ rule _ ih =>
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ rule) (ih v)

theorem actual_mark_false (D : TraceDAG ht) (source mark : Fin t.length) (C : LinClause V)
    (unique : ∀ j, D.active j → t[j.val]=.ax C → j=source)
    (chain : FalsePath.Forced (validSlotUse D) source mark)
    (a : V → Bool) (priv : privateAt F C a) :
    ¬LinClauseSat a t[mark.val].output := by
  classical
  let bad (j : Fin t.length) := D.active j ∧ ¬LinClauseSat a t[j.val].output
  have walk (i : Fin t.length) (bi : bad i) (different : i≠source) : ∃ j,
      t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
    have route (s : InputSlot) (P : LinClause V) (hs : t[i.val].slotInput s=some P)
        (bp : ¬LinClauseSat a P) : ∃ j, t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
      let j := chosenParent ht i s
      obtain ⟨lt,out⟩ := chosenParent_later ht i s hs
      have bounded := j.isLt
      have smaller : t.length-j.val<t.length-i.val := by change i.val<j.val at lt; omega
      exact ⟨j,smaller,slot_used_of_input D i bi.1 s P hs,
        D.parentActive i bi.1 s P hs,by simpa only [j,out] using bp⟩
    have rule := rawRule ht t[i.val] (List.getElem_mem _)
    obtain ⟨active,fail⟩ := bi
    cases e : t[i.val] with
    | ax B =>
      rw [e] at rule fail
      have ne : B≠C := by rintro rfl; exact different (unique i active e)
      exact (fail (priv B rule ne)).elim
    | weak B Q =>
      rw [e] at rule fail
      exact route .weak B (by simp [e,Action.slotInput]) (fun yes => fail (rule a yes))
    | res B Q f =>
      rw [e] at rule fail
      by_cases sb : LinClauseSat a B
      · apply route .right Q (by simp [e,Action.slotInput])
        intro sq
        exact fail (FalsePath.res_sound a ⟨f,rule.1,rule.2,rfl⟩ sb sq)
      · exact route .left B (by simp [e,Action.slotInput]) sb
  have empty : bad D.root := by
    refine ⟨D.rootActive,?_⟩
    rw [D.rootEmpty]
    simp [LinClauseSat]
  have sink (i : Fin t.length) : ¬validSlotUse D D.root i := by
    rintro ⟨s,hm,eq⟩
    obtain ⟨ha,hs⟩ := (slot_pair_iff D i s).mp hm
    obtain ⟨P,hP⟩ := Action.slotInput_valid _ hs
    exact D.rootHasNoActiveParent i (Finset.mem_filter.mp ha).2 s P hP ((trace_dag_slotTarget_eq_parent D i s hP).symm.trans eq)
  have final := FalsePath.unique_source_forces_mark (bad:=bad) (fun j : Fin t.length => t.length-j.val)
    source mark D.root walk chain empty sink
  exact final.2

theorem unique_axiom_occurrence (nd : (t.map Action.output).Nodup) (source : Fin t.length)
    (C : LinClause V) (atSource : t[source.val]=.ax C) (j : Fin t.length)
    (same : t[j.val]=.ax C) : j=source := by
  have hj : j.val<(t.map Action.output).length := by simpa using j.isLt
  have hs : source.val<(t.map Action.output).length := by simpa using source.isLt
  apply Fin.ext
  apply (nd.getElem_inj_iff (hi:=hj) (hj:=hs)).mp
  simp [List.getElem_map,same,atSource]

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover MultiCut

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V))

theorem full_good (unique : (t.map Action.output).Nodup) (i : Fin t.length) (hi : i∈D.nodes) :
    good K (pieceAt D i) := by
  classical
  apply all_good D K _ i hi
  intro k hk j mem a hp
  obtain ⟨C,ax,m⟩ := (pieceAt D k).rawTags j mem
  have eq : line (t:=t) j=C := by simp [line,ax,Action.output]
  obtain path := componentTree_rawPaths D (cuts D) (starCuts_active D) (Finset.mem_insert_self ..)
    (fun _ m => Finset.mem_insert_of_mem m) k hk j mem
  have toPath {u v : Fin t.length} (h : IndexForced D u v) : FalsePath.Forced (validSlotUse D) u v := by
    induction h with
    | done i => exact .done i
    | step e on tail ih => exact .step e on ih
  exact actual_mark_false D j k C (fun b _ => unique_axiom_occurrence unique j C ax b)
    (toPath path) a (eq ▸ hp)

theorem edgeClause_injective : Function.Injective (edgeClause (V:=V)) := by
  intro A B eq
  ext x
  have mem (S : Finset V) : (({x} : Finset V),false)∈edgeClause S ↔ x∈S := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
      exact Finset.singleton_inj.mp (congrArg Prod.fst e) ▸ hy
    · exact fun m => Finset.mem_image.mpr ⟨x,m,rfl⟩
  exact (mem A).symm.trans (eq ▸ mem B)

theorem all_edges_somewhere (unique : (t.map Action.output).Nodup)
    (occ : ∀ E∈K, ∃ j∈D.nodes, t[j.val]=.ax (edgeClause E)) :
    ∀ E∈K, ∃ i∈cuts D, E∈MarkedCover.edges (markedAt D K i) := by
  intro E he
  obtain ⟨i,hi,src⟩ := edge_somewhere D K (edgeClause E) (occ E he)
  refine ⟨i,hi,?_⟩
  obtain ⟨edgeOK,rowOK⟩ := MarkedCover.source_legal _ (full_good D K unique i (starCuts_active D hi)).1
  rcases Finset.mem_union.mp src with m|m
  · obtain ⟨B,hB,e⟩ := Finset.mem_image.mp m
    exact edgeClause_injective e ▸ hB
  · exact ((rowOK _ m).2 (Finset.mem_image.mpr ⟨E,he,rfl⟩)).elim

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover MultiCut

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V))

theorem bare_of_missing {C : LinClause V} (p : Piece F t C)
    (well : legal F K (marked K p)) (absent : C∉K.image edgeClause) : bare (marked K p)=0 := by
  classical
  have eq := marked_out K p
  cases h : pending (marked K p) with
  | none => simp [bare,h]
  | some E =>
    have id := MarkedCover.pending_inv h
    rw [id] at well eq
    exact (absent (Finset.mem_image.mpr ⟨E,well,eq⟩)).elim

theorem total_component_cost (unique : (t.map Action.output).Nodup)
    (emptyOut : (∅ : LinClause V)∉K.image edgeClause) :
    (∑ i∈cuts D, (cost (fun C => decide (C∈K.image edgeClause)) (markedAt D K i)+
      bare (markedAt D K i))) ≤
      (∑ i∈D.nodes,(starVal (F:=F) (t:=t) K).localCost t[i.val])+allPortals D := by
  classical
  let v : PieceVal F t := starVal K
  have well (i : Fin t.length) (m : i∈D.nodes) := (full_good D K unique i m).1
  apply components_cost_bound D _ _ (fun j => v.portal (line j))
  · exact fun i _ => v.component_balance D (cuts D) i
  · apply bare_of_missing K (pieceAt D D.root) (well _ (starCuts_active D (Finset.mem_insert_self ..)))
    change t[D.root.val].output∉_
    rw [D.rootEmpty]
    exact emptyOut
  · intro j hj
    have d : 1<D.outdegree j := (Finset.mem_filter.mp hj).2
    by_cases inside : line (t:=t) j∈K.image edgeClause
    · change D.outdegree j * (if line j∈K.image edgeClause then 0 else 1)+bare _≤_
      simp only [if_pos inside,Nat.mul_zero,Nat.zero_add]
      unfold bare
      split <;> omega
    · have b := bare_of_missing K (pieceAt D j)
          (well _ ((Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2)) inside
      change D.outdegree j * (if line j∈K.image edgeClause then 0 else 1)+bare _≤_
      simp only [if_neg inside,Nat.mul_one,b,Nat.add_zero,le_refl]

theorem sum_list_nodes {α : Type} [DecidableEq α] (S : Finset α) (v : α → Nat) :
    (S.toList.map v).sum=∑ i∈S,v i := by
  classical
  have list_sum (xs : List α) (h : xs.Nodup) :
      (xs.map v).sum=∑ i∈xs.toFinset,v i := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp h
      simp [ih nd,no]
  simpa using list_sum S.toList S.nodup_toList

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MarkedCover

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

theorem list_cost_and_bare (raw : LinClause V → Bool) (ts : List (T V)) :
    (ts.map (rawWeakCount raw)).sum+(ts.map otherPortalCount).sum+(ts.map bare).sum=
      (ts.map fun u => cost raw u+bare u).sum := by
  induction ts with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [cost_split raw u]
    omega

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MarkedCover MultiCut

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V))

theorem full_cost_sum {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum= ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons e l ih =>
    change f e+(l.map f).sum= ∑ i : Fin (l.length+1), f ((e::l)[i.val])
    rw [Fin.sum_univ_succ,ih]
    rfl

theorem forest_cost_closes (unique : (t.map Action.output).Nodup)
    (emptyOut : (∅ : LinClause V)∉K.image edgeClause)
    (occ : ∀ E∈K, ∃ j∈D.nodes,t[j.val]=.ax (edgeClause E))
    (lower : Nat) (forest : ∀ ts : List (T V), (∀ p∈ts,legal F K p) →
      (∀ p∈ts,forced F p) → (∀ E∈K,∃ p∈ts,E∈MarkedCover.edges p) →
      lower ≤ (ts.map (rawWeakCount fun C => decide (C∈K.image edgeClause))).sum+
        (ts.map otherPortalCount).sum+(ts.map bare).sum) :
    lower ≤ (t.map (starVal (F:=F) (t:=t) K).localCost).sum+2*dagReuseExcess D := by
  classical
  let ts := (cuts D).toList.map (markedAt D K)
  have both : ∀ u∈ts,legal F K u ∧ forced F u := by
    intro u hu
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hu
    exact full_good D K unique i (starCuts_active D (Finset.mem_toList.mp m))
  have coverSum := forest ts (fun u m => (both u m).1) (fun u m => (both u m).2) (by
    intro E he
    obtain ⟨i,m,em⟩ := all_edges_somewhere D K unique occ E he
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr m,rfl⟩,em⟩)
  rw [list_cost_and_bare] at coverSum
  let v := starVal (F:=F) (t:=t) K
  have listSum := sum_list_nodes (cuts D) (fun i =>
    cost (fun C => decide (C∈K.image edgeClause)) (markedAt D K i)+bare (markedAt D K i))
  simp only [ts,List.map_map] at coverSum

  have enough := total_component_cost D K unique emptyOut
  have le := Finset.sum_le_sum_of_subset_of_nonneg (s:=D.nodes) (t:=Finset.univ)
    (f:=fun i : Fin t.length => v.localCost t[i.val]) (Finset.subset_univ _)
    (fun _ _ _ => Nat.zero_le _)
  rw [full_cost_sum]
  have portals := allPortals_le_two_reuse D
  exact ((coverSum.trans_eq listSum).trans enough).trans (Nat.add_le_add le portals)

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}

def compactTrace : List (Action V) → List (Action V)
  | [] => []
  | e::t =>
    let u := compactTrace t
    if e.output∈u.map Action.output then u else e::u

theorem compactTrace_mem (t : List (Action V)) (C : LinClause V) :
    C∈(compactTrace t).map Action.output ↔ C∈t.map Action.output := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases hit : e.output∈(compactTrace t).map Action.output
    · simp only [compactTrace,if_pos hit,List.map_cons,List.mem_cons]
      constructor
      · exact fun h => Or.inr (ih.mp h)
      · rintro (rfl|mem)
        · exact hit
        · exact ih.mpr mem
    · simpa only [compactTrace,if_neg hit,List.map_cons,List.mem_cons,ih]

theorem compactTrace_valid {t : List (Action V)} (ht : Traced F t) : Traced F (compactTrace t) := by
  induction ht with
  | nil => exact .nil
  | @cons e t _ rule use ih =>
    by_cases hit : e.output∈(compactTrace t).map Action.output
    · simpa [compactTrace,hit] using ih
    · simpa only [compactTrace,if_neg hit] using
        Traced.cons ih rule (fun C hc => (compactTrace_mem t C).mpr (use C hc))

theorem compactTrace_distinct (t : List (Action V)) : ((compactTrace t).map Action.output).Nodup := by
  induction t with
  | nil => simp [compactTrace]
  | cons e t ih =>
    by_cases hit : e.output∈(compactTrace t).map Action.output
    · simpa [compactTrace,hit] using ih
    · simpa [compactTrace,hit] using ih

theorem compactTrace_length (t : List (Action V)) : (compactTrace t).length≤t.length := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases hit : e.output∈(compactTrace t).map Action.output
    · simpa only [compactTrace,if_pos hit,List.length_cons] using Nat.le_trans ih (Nat.le_succ _)
    · simpa only [compactTrace,if_neg hit,List.length_cons] using Nat.succ_le_succ ih

theorem refuting_trace_with_unique_outputs {t : List (Action V)} (ht : Traced F t)
    (ref : (∅ : LinClause V)∈t.map Action.output) :
    ∃ u : List (Action V), Traced F u ∧ (∅ : LinClause V)∈u.map Action.output ∧
      (u.map Action.output).Nodup ∧ u.length≤t.length :=
  ⟨compactTrace t,compactTrace_valid ht,(compactTrace_mem t _).mpr ref,compactTrace_distinct t,compactTrace_length t⟩

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity MultiCut

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}

section CanonicalBounds

variable {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht)

private abbrev cLine (i : Fin t.length) := (t[i.val]'i.isLt).output

theorem every_raw_axiom_active
    (privateAx : ∀ C∈F, ∃ a : V → Bool, ¬LinClauseSat a C ∧
      ∀ E∈F, E≠C → LinClauseSat a E)
    (C : LinClause V) (hc : C∈F) :
    ∃ i∈D.nodes, t[i.val]'i.isLt = .ax C := by
  classical
  by_contra missing
  obtain ⟨a,notC,good⟩ := privateAx C hc
  have correct (i : Fin t.length) (active : D.active i) : LinClauseSat a (cLine (t:=t) i) := by
    induction hmeasure : (t.length-i.val) using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      have parent (s : InputSlot) (P : LinClause V)
          (hs : (t[i.val]'i.isLt).slotInput s=some P) : LinClauseSat a P := by
        let j := chosenParent ht i s
        have satj := ih (t.length-j.val) (by
          have lt := (chosenParent_later ht i s hs).1
          rw [← hmeasure]
          dsimp [j]
          omega) j (D.parentActive i active s P hs) rfl
        simpa only [cLine,j,(chosenParent_later ht i s hs).2] using satj
      have rule := indexedSound ht (t[i.val]'i.isLt) (List.getElem_mem _)
      cases e : t[i.val]'i.isLt with
      | ax E =>
        rw [e] at rule
        have ne : E≠C := by
          intro eq
          subst E
          apply missing
          exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,e⟩
        simpa [cLine,e,Action.output] using good E rule ne
      | weak E P =>
        rw [e] at rule
        have hp := parent .weak E (by simp [e,Action.slotInput])
        simpa [cLine,e,Action.output] using rule a hp
      | res E P f =>
        rw [e] at rule
        have hp := parent .left E (by simp [e,Action.slotInput])
        have hq := parent .right P (by simp [e,Action.slotInput])
        have res : IsLinResolvent E P (Action.output (.res E P f)) :=
          ⟨f,rule.1,rule.2,rfl⟩
        have sat := FalsePath.res_sound a res hp hq
        simpa [cLine,e,Action.output] using sat
  have rootSat := correct D.root D.rootActive
  change LinClauseSat a (Action.output (t[D.root.val]'D.root.isLt)) at rootSat
  rw [D.rootEmpty] at rootSat
  rcases rootSat with ⟨q,hq,_⟩
  exact Finset.notMem_empty _ hq

private noncomputable def axiomNodes : Finset (Fin t.length) :=
  D.nodes.filter fun i => Action.axCost (t[i.val]'i.isLt)=1

private theorem axiomNodes_card :
    (axiomNodes D).card = dagAxiomCount D := by
  classical
  rw [axiomNodes,Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold dagAxiomCount
  apply Finset.sum_congr rfl
  intro i hi
  cases t[i.val]'i.isLt <;> simp [Action.axCost]

theorem axiom_count_lower (privateAx : ∀ C∈F, ∃ a : V → Bool,
    ¬LinClauseSat a C ∧ ∀ E∈F, E≠C → LinClauseSat a E) :
    F.card ≤ dagAxiomCount D := by
  classical
  have image : (axiomNodes D).image cLine=F := by
    ext C
    constructor
    · intro hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      have ax := (Finset.mem_filter.mp hi).2
      have sound := indexedSound ht (t[i.val]'i.isLt) (List.getElem_mem _)
      cases e : t[i.val]'i.isLt with
      | ax E =>
        have hE : E∈F := by simpa [e,Action.sound] using sound
        simpa [cLine,e,Action.output] using hE
      | weak E P => simp [e,Action.axCost] at ax
      | res E P f => simp [e,Action.axCost] at ax
    · intro hc
      obtain ⟨i,hi,e⟩ := every_raw_axiom_active D privateAx C hc
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by simp [e,Action.axCost]⟩,
        by simp [cLine,e,Action.output]⟩
  calc
    F.card = ((axiomNodes D).image cLine).card := congrArg Finset.card image.symm
    _ ≤ (axiomNodes D).card := Finset.card_image_le
    _ = dagAxiomCount D := axiomNodes_card D

private theorem list_full_sum {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum=∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change f x+(xs.map f).sum=∑ i : Fin (xs.length+1), f ((x::xs)[i.val])
    rw [Fin.sum_univ_succ,ih]
    rfl

theorem active_nonstrength_full_weak :
    dagAxiomCount D + dagResolutionCount D + (t.map Action.weakCost).sum ≤ t.length := by
  classical
  have listWeak := list_full_sum t Action.weakCost
  have activeCost : (Finset.sum D.nodes (fun i : Fin t.length =>
      Action.axCost (t[i.val]'i.isLt)+Action.resCost (t[i.val]'i.isLt))) =
      dagAxiomCount D+dagResolutionCount D := by
    unfold dagAxiomCount dagResolutionCount
    rw [← Finset.sum_add_distrib]
  have expand (f : Fin t.length → Nat) : Finset.sum D.nodes f =
      ∑ i : Fin t.length, if i∈D.nodes then f i else 0 := by
    simp [TraceDAG.nodes,Finset.sum_filter]
  have total : (∑ i : Fin t.length,
      (Action.axCost (t[i.val]'i.isLt) + Action.resCost (t[i.val]'i.isLt) +
        Action.weakCost (t[i.val]'i.isLt)))=t.length := by
    have one (i : Fin t.length) :
        Action.axCost (t[i.val]'i.isLt) + Action.resCost (t[i.val]'i.isLt) +
          Action.weakCost (t[i.val]'i.isLt)=1 := by
      cases t[i.val]'i.isLt <;> rfl
    simp [one]
  calc
    _ = Finset.sum D.nodes (fun i : Fin t.length =>
          Action.axCost (t[i.val]'i.isLt)+Action.resCost (t[i.val]'i.isLt))+
        ∑ i : Fin t.length, Action.weakCost (t[i.val]'i.isLt) := by
          rw [← activeCost,listWeak]
    _ = ∑ i : Fin t.length,
          ((if i∈D.nodes then Action.axCost (t[i.val]'i.isLt)+Action.resCost (t[i.val]'i.isLt) else 0)+
            Action.weakCost (t[i.val]'i.isLt)) := by
          rw [expand,← Finset.sum_add_distrib]
    _ ≤ ∑ i : Fin t.length, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases h : i∈D.nodes
          · simp [h]
            cases t[i.val]'i.isLt <;> simp [Action.axCost,Action.resCost,Action.weakCost]
          · simp [h]
            cases t[i.val]'i.isLt <;> simp [Action.axCost,Action.resCost,Action.weakCost]
    _ = t.length := by simp

end CanonicalBounds

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178.MultiCutTree

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}

theorem canonical_full_budget (D : TraceDAG ht) (privateAx : ∀ C∈F, ∃ a : V → Bool,
    ¬LinClauseSat a C ∧ ∀ E∈F,E≠C → LinClauseSat a E) (size : F.card=45) :
    89+dagReuseExcess D+(t.map Action.weakCost).sum≤t.length := by
  have lo := axiom_count_lower D privateAx
  have nodes := trace_dag_partition_counts D
  have slots := trace_dag_slot_count_named D
  have reuse := trace_dag_reuse_identity D
  have total := active_nonstrength_full_weak D
  omega

end PEqualNP.Outside.Astra178.MultiCutTree

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

open MarkedCover

private def rowShift (i : Fin 5) (b : Bool) (z : Var) : Bool :=
  rowPoint i (z.1,if b then z.2+1 else z.2)

private theorem shift_off : ∀ (i : Fin 5) (z : Var), ∃ b : Bool, rowShift i b z=false := by decide

set_option maxRecDepth 10000 in

private theorem shift_rows : ∀ (i : Fin 5) (b : Bool),
    (∀ j : Fin 5, j≠i → ClauseSat (rowShift i b) (pigeon j)) ∧
    (∀ j k : Fin 5, ∀ h : Fin 4, j.val<k.val → ClauseSat (rowShift i b) (collision j k h)) := by decide

theorem edge_private_off (E : Finset Var) (he : E∈Astra178.edges) (z : Var) (off : z∉E) :
    ∃ a, privateAt raw (edgeClause E) a ∧ a z=false := by
  classical
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
  have someOff : ∃ i, variant w i z=false := by
    by_contra! never
    have all : Finset.univ.filter (fun i : Fin 6 => variant w i z=true)=Finset.univ := by
      ext i
      cases e : variant w i z <;> simp_all
    have n := variant_outside w z off
    rw [all] at n
    simp at n
  obtain ⟨i,h⟩ := someOff
  refine ⟨variant w i,?_,h⟩
  intro C hc ne
  by_contra bad
  exact ne (variant_sole w i C hc bad)

theorem row_private_off (C : LinClause Var) (hc : C∈raw)
    (outside : C∉Astra178.edges.image edgeClause) (z : Var) :
    ∃ a, privateAt raw C a ∧ a z=false := by
  rcases Finset.mem_union.mp hc with row|col
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
    obtain ⟨b,hb⟩ := shift_off i z
    refine ⟨rowShift i b,?_,hb⟩
    intro D hd ne
    rcases Finset.mem_union.mp hd with prow|pcol
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp prow
      exact (lin_clause_sat' _ _).mpr ((shift_rows i b).1 j (by rintro rfl; exact ne rfl))
    · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp pcol
      exact (lin_clause_sat' _ _).mpr ((shift_rows i b).2 j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))
  · obtain ⟨⟨⟨i,j⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp col
    obtain ⟨n,eq⟩ := pairAt_surj i j (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2
    apply False.elim (outside (Finset.mem_image.mpr ⟨critEdge (h,n),crit_edge_mem_edges _,?_⟩))
    simp [edgeClause,critEdge,edgeOf,eq,linOfClause,collision]

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

open MarkedCover

def isCollision (C : LinClause Var) := decide (C∈Astra178.edges.image edgeClause)

theorem php_forest_star_budget (ts : List (T Var))
    (well : ∀ t∈ts, legal raw Astra178.edges t)
    (paths : ∀ t∈ts, forced raw t)
    (occurs : ∀ E∈Astra178.edges, ∃ t∈ts, E∈MarkedCover.edges t) :
    16≤(ts.map (rawWeakCount isCollision)).sum+(ts.map otherPortalCount).sum+(ts.map bare).sum := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  obtain ⟨X,count,hX⟩ := forest_cover isCollision ts (fun t ht =>
    marks_of_forced raw Astra178.edges two edge_private_off row_private_off t (well t ht) (paths t ht))
  have all : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) X)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨t,ht,he⟩ := occurs (critEdge w) (crit_edge_mem_edges w)
    obtain ⟨x,hx,ex⟩ := hX t ht _ he
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2 ex hx
  have lb := crit_inventory_sharp X
  rw [all] at lb
  simpa using (show 16≤_ from (by simpa using lb : 16≤X.card).trans count)

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity CollisionCount MultiCutTree

open MarkedCover

theorem php_trace_star_budget {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    16≤total t (rawWeak (Astra178.edges.image encode))+2*dagReuseExcess D := by
  classical
  have absent : (∅ : LinClause Var)∉Astra178.edges.image edgeClause := by
    rintro h
    obtain ⟨E,m,eq⟩ := Finset.mem_image.mp h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    have pos : 0<(critEdge w).card := by rw [crit_edge_card]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have m : (({x} : Finset Var),false)∈edgeClause (critEdge w) :=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    change edgeClause (critEdge w)=∅ at eq
    rw [eq] at m
    exact Finset.notMem_empty _ m
  have eocc (E : Finset Var) (he : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))
  have budget := forest_cost_closes D Astra178.edges unique absent eocc 16 php_forest_star_budget
  have same : (starVal (F:=raw) (t:=t) Astra178.edges).localCost=rawWeak (Astra178.edges.image encode) := by
    funext e
    cases e <;> rfl
  simpa only [same,total] using budget

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity CollisionCount MultiCutTree

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem four_mask_cover (T : Finset Var) (B : Finset (Finset Var))
    (n : B.card ≤ 4) (size : ∀ N ∈ B, 2 ≤ N.card)
    (noedge : ∀ N ∈ B, ∀ w, ¬critEdge w ⊆ N)
    (cover : ∀ w, Disjoint (critEdge w) T → ∀ i, ∃ N ∈ B,
      (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true) :
    16 ≤ T.card+B.card := by
  classical
  by_contra! short
  let U := Finset.univ.filter fun w => Disjoint (critEdge w) T
  let small := B.filter fun N => N.card=2
  let hit (w : Crit) (N : Finset Var) := Finset.univ.filter fun i : Fin 6 =>
    (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true
  let touch (w : Crit) := B.filter fun N => (hit w N).Nonempty
  have cap (w : Crit) (N : Finset Var) (inB : N∈B) : (hit w N).card≤2 := by
    obtain ⟨y,hy,ey⟩ : ∃ y∈N, y∉critEdge w := by
      by_contra! sub
      exact noedge N inB w (Finset.eq_of_subset_of_card_le sub (by
        rw [crit_edge_card]; exact size N inB) ▸ Finset.Subset.rfl)
    exact (Finset.card_le_card (show hit w N ⊆ Finset.univ.filter (fun i => variant w i y=true) from by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2 y hy⟩)).trans
        (variant_outside w y ey)
  have capLarge (w : Crit) (N : Finset Var) (inB : N∈B) (ne : N.card≠2) : (hit w N).card≤1 := by
    by_contra! two
    obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp two
    have sub : N \ critEdge w ⊆ Finset.univ.filter (fun x =>
        x∉critEdge w ∧ variant w i x=true ∧ variant w j x=true) := by
      intro x hx
      obtain ⟨mem,non⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, non, (Finset.mem_filter.mp hi).2.2 x mem,
        (Finset.mem_filter.mp hj).2.2 x mem⟩
    have one := (Finset.card_le_card sub).trans (variant_two_outside w i j ij)
    have add := Finset.card_sdiff_add_card_inter N (critEdge w)
    have sz := size N inB
    have inter := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=N) (s₂:=critEdge w))
      (by have ec := crit_edge_card w; omega)
    exact noedge N inB w (inter ▸ Finset.inter_subset_left)
  have inv : 16 ≤ T.card+U.card := by simpa [U] using crit_inventory_sharp T
  obtain ⟨w₀,hw₀⟩ := Finset.card_pos.mp (by omega : 0<U.card)
  have count (w : Crit) (hw : w∈U) : 6 ≤ ∑ N∈B, (hit w N).card := by
    have sub : (Finset.univ : Finset (Fin 6)) ⊆ B.biUnion (hit w) := by
      intro i _
      obtain ⟨N,hN,mem⟩ := cover w (Finset.mem_filter.mp hw).2 i
      exact Finset.mem_biUnion.mpr ⟨N,hN,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩⟩
    exact (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have mins : 6 ≤ B.card+small.card := by
    have ub := Finset.sum_le_sum (s:=B) (f:=fun N => (hit w₀ N).card)
      (g:=fun N => 1 + if N.card=2 then 1 else 0) (fun N hN => by
        by_cases b : N.card=2
        · simpa [b] using cap w₀ N hN
        · simpa [b] using capLarge w₀ N hN b)
    have lower := count w₀ hw₀
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at ub
    simp [small] at ub ⊢
    omega
  have touchMin (w : Crit) (hw : w∈U) : 3 ≤ (touch w).card := by
    have ub := Finset.sum_le_sum (s:=B) (f:=fun N => (hit w N).card)
      (g:=fun N => if (hit w N).Nonempty then 2 else 0) (fun N hN => by
        by_cases b : (hit w N).Nonempty
        · simpa [b] using cap w N hN
        · simp [b,Finset.not_nonempty_iff_eq_empty.mp b])
    have lower := count w hw
    rw [← Finset.sum_filter] at ub
    simp [touch] at ub ⊢
    omega
  obtain ⟨S,inside,cardS⟩ := Finset.exists_subset_card_eq (s:=small)
    (show B.card-2≤small.card by omega)
  let added := S.biUnion fun N => N
  have cost : added.card ≤ 2*S.card := by
    have exactSum : (∑ N∈S, N.card)=∑ _N∈S, 2 :=
      Finset.sum_congr rfl (fun N hN => (Finset.mem_filter.mp (inside hN)).2)
    have upper := Finset.card_biUnion_le (s:=S) (t:=fun N => N)
    simpa [added,exactSum,Nat.mul_comm] using upper
  have allHit (w : Crit) (hw : w∈U) : ¬Disjoint (critEdge w) added := by
    have both : ¬Disjoint S (touch w) := by
      intro dis
      have card := Finset.card_union_of_disjoint dis
      have sub : S ∪ touch w ⊆ B := Finset.union_subset
        (Finset.Subset.trans inside (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      have sum := Finset.card_le_card sub
      have large := touchMin w hw
      omega
    obtain ⟨N,hS,hT⟩ := Finset.not_disjoint_iff.mp both
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hT).2
    obtain ⟨x,hE,hN⟩ := (Finset.mem_filter.mp hi).2.1
    exact Finset.not_disjoint_iff.mpr ⟨x,hE,Finset.mem_biUnion.mpr ⟨N,hS,hN⟩⟩
  have none : (Finset.univ.filter fun w => Disjoint (critEdge w) (T∪added))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have dis := (Finset.mem_filter.mp hw).2
    exact allHit w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, dis.mono_right Finset.subset_union_left⟩)
      (dis.mono_right Finset.subset_union_right)
  have final := crit_inventory_sharp (T∪added)
  rw [none] at final
  simp only [one_mul,Finset.card_empty,Nat.add_zero] at final
  have unionCost := Finset.card_union_le T added
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

def edgeFree (N : Finset Var) : Prop := ∀ w, ¬critEdge w ⊆ N
noncomputable instance (N : Finset Var) : Decidable (edgeFree N) := inferInstanceAs (Decidable (∀ w, ¬critEdge w ⊆ N))

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars

def unseenEdge (T : Finset Var) (C : LinClause Var) : Prop :=
  ∃ w, C=encode (critEdge w) ∧ Disjoint (critEdge w) T

noncomputable def maskSet (K : Finset (LinClause Var)) (T : Finset Var) : Action Var → Finset (Finset Var)
  | .weak C _ => by
    classical
    exact if 2≤(negVars C).card ∧ (C∉K ∨ unseenEdge T C) then {negVars C} else ∅
  | _ => ∅

noncomputable def overlap (K R : Finset (LinClause Var)) (T : Finset Var) : Action Var → Nat
  | .weak C _ => by classical exact if C∈K ∧ C∉R ∧ unseenEdge T C then 1 else 0
  | _ => 0

def nonUnitStep : Action Var → Nat
  | .res _ _ f => if f.card=1 then 0 else 1
  | _ => 0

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

theorem trace_mask_coverage {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) :
    let K := edges.image encode
    let T := collect (star K) t
    let B := collect (maskSet K T) t
    ∀ w, Disjoint (critEdge w) T → ∀ i, ∃ N∈B,
      (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true := by
  classical
  intro K T B w dis i
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  obtain ⟨e,he,why⟩ := negative_trace edges_sub_raw x y ne (variant w i)
    (by intro C hc hb; rw [←pair]; exact variant_sole w i C hc hb) ht zero
  cases e with
  | ax C => exact False.elim why
  | res C D f =>
    obtain ⟨non,p|p⟩ := why
    · subst f; exact False.elim (Finset.disjoint_left.mp dis (pair ▸ Finset.mem_insert_self _ _)
        (mem_collect.mpr ⟨_,he,by simp [star,K,non]⟩))
    · subst f; exact False.elim (Finset.disjoint_left.mp dis (pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (mem_collect.mpr ⟨_,he,by simp [star,K,non]⟩))
  | weak C D =>
    obtain ⟨z,edge,inN⟩ : ∃ z∈critEdge w, z∈negVars C := by
      rcases why.1 with hx|hy
      · exact ⟨x,pair ▸ by simp,mem_negVars.mpr hx⟩
      · exact ⟨y,pair ▸ by simp,mem_negVars.mpr hy⟩
    have key : C∉K ∨ unseenEdge T C := by
      by_cases rawC : C∈K
      · exact Or.inr ⟨w,variant_sole w i C (edges_sub_raw rawC) why.2,dis⟩
      · exact Or.inl rawC
    have large : 2≤(negVars C).card := by
      by_cases k : C∈K
      · have eq := variant_sole w i C (edges_sub_raw k) why.2
        have id : negVars C=critEdge w := by ext v; rw [eq]; exact mem_negVars.trans neg_in
        rw [id,crit_edge_card]
      · have pos := Finset.card_pos.mpr ⟨z,inN⟩
        by_contra! h
        have one : (negVars C).card=1 := by omega
        exact Finset.disjoint_left.mp dis edge (mem_collect.mpr ⟨_,he,by simpa [star,k,one] using inN⟩)
    exact ⟨negVars C,mem_collect.mpr ⟨_,he,by simp [maskSet,large,key]⟩,⟨z,edge,inN⟩,
      fun a ha => neg_true why.2 (mem_negVars.mp ha)⟩

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars maskSet overlap

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

abbrev Input := Fin 4 → Fin 5

abbrev Guard := LinClause Var

def assignment (d : Input) (v : Var) : Bool := decide (d v.2 = v.1)

def bad (C : Guard) (d : Input) : Prop := ¬LinClauseSat (assignment d) C

def test (f : Finset Var) (d : Input) : Prop := Odd (f.filter (fun v => assignment d v = true)).card

def rows : Finset Guard := Finset.univ.image fun i => linOfClause (pigeon i)

def collisions : Finset Guard := edges.image encode

private theorem raw_types : ∀ C ∈ raw, C ∈ rows ∨ C ∈ collisions := by decide

private theorem coll_data : ∀ C ∈ collisions, ∃ i j : Fin 5, ∃ h : Fin 4,
    i ≠ j ∧ C = linOfClause (collision i j h) := by decide

private theorem coll_true {C : Guard} (hc : C ∈ collisions) (d : Input) :
    LinClauseSat (assignment d) C := by
  obtain ⟨i,j,h,ne,rfl⟩ := coll_data C hc
  rw [lin_clause_sat']
  by_cases e : d h = i
  · exact ⟨((j,h),false),by simp [collision],by simp [assignment,e,ne]⟩
  · exact ⟨((i,h),false),by simp [collision],by simp [assignment,e]⟩

def Reg (gs : List Guard) (C : Guard) : Prop := C ∈ rows ∨ C ∈ gs

def Avail (gs : List Guard) (C : Guard) : Prop :=
  ∃ A, Reg gs A ∧ ∀ d, bad C d → bad A d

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

private theorem lift_avail {gs G C} (h : Avail gs C) : Avail (G :: gs) C := by
  obtain ⟨A,ha,r⟩ := h
  exact ⟨A,ha.elim Or.inl (fun mem => Or.inr (List.mem_cons_of_mem _ mem)),r⟩

private theorem pay_for_collision_axioms {t : List (Action Var)}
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

private theorem charge (t : List (Action Var)) :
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

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

inductive ProgramOn : List (Finset Var) → List Guard → Prop
  | nil : ProgramOn [] []
  | query {fs : List (Finset Var)} {gs : List Guard} {A B G : Guard} (f : Finset Var) (prev : ProgramOn fs gs)
      (left : Reg gs A) (right : Reg gs B)
      (one : ∀ d, bad G d → test f d → bad A d)
      (zero : ∀ d, bad G d → ¬test f d → bad B d) : ProgramOn (f :: fs) (G :: gs)

noncomputable def retained : List (Action Var) → List (Finset Var)
  | [] => []
  | .ax _ :: t | .weak _ _ :: t => retained t
  | .res C D f :: t => by
    classical
    exact if universal C ∨ universal D then retained t else f :: retained t

def nonUnit : Action Var → Nat
  | .res _ _ f => if f.card = 1 then 0 else 1
  | _ => 0

theorem retained_counts (t : List (Action Var)) :
    (retained t).length = total t cost ∧
    ((retained t).filter (fun f => decide (f.card ≠ 1))).length ≤ total t nonUnit := by
  classical
  induction t with
  | nil => simp [retained,total]
  | cons e t ih =>
    cases e with
    | ax C => simpa [retained,cost,total,nonUnit] using ih
    | weak C D => simpa [retained,cost,total,nonUnit] using ih
    | res C D f =>
      by_cases z : universal C ∨ universal D <;> by_cases u : f.card = 1 <;>
        simp [retained,total,cost,nonUnit,z,u,List.filter_cons] at * <;> omega

theorem compileTracked {t : List (Action Var)} (ht : Traced raw t) :
    ∃ gs, ProgramOn (retained t) gs ∧ gs.length = total t cost ∧ ∀ C ∈ t.map Action.output, Avail gs C := by
  classical
  induction ht with
  | nil => exact ⟨[],by simpa [retained] using ProgramOn.nil,rfl,by simp⟩
  | @cons e t _ rule input ih =>
    obtain ⟨gs,pg,ln,old⟩ := ih
    have reuse (g : Guard) (avail : Avail gs g) : ∀ L ∈ g :: t.map Action.output, Avail gs L := by
      intro L h
      rcases List.mem_cons.mp h with rfl|h
      · exact avail
      · exact old L h
    cases e with
    | ax C =>
      refine ⟨gs,by simpa [retained] using pg,by simpa [total,cost] using ln,reuse C ?_⟩
      rcases raw_types C rule with row|coll
      · exact ⟨C,Or.inl row,fun _ h => h⟩
      · refine ⟨linOfClause (pigeon 0),Or.inl (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),?_⟩
        exact fun d hc => (hc (coll_true coll d)).elim
    | weak C D =>
      obtain ⟨A,reg,covered⟩ := old C (input C (by simp [Action.inputs]))
      refine ⟨gs,by simpa [retained] using pg,by simpa [total,cost] using ln,reuse D ⟨A,reg,?_⟩⟩
      exact fun d hd => covered d (fun hc => hd (rule (assignment d) hc))
    | res C D f =>
      obtain ⟨A,ra,ca⟩ := old C (input C (by simp [Action.inputs]))
      obtain ⟨B,rb,cb⟩ := old D (input D (by simp [Action.inputs]))
      let G := C.erase (f,false) ∪ D.erase (f,true)
      by_cases zs : universal C ∨ universal D
      · refine ⟨gs,by simpa [retained,zs] using pg,by simpa [total,cost,zs] using ln,reuse G ?_⟩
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
        refine ⟨G::gs,by simpa [retained,zs] using ProgramOn.query f pg ra rb lft rgt,by simpa [total,cost,zs,Nat.add_comm] using congrArg Nat.succ ln,?_⟩
        intro L h
        rcases List.mem_cons.mp h with eq|mem
        · exact ⟨G,Or.inr (List.mem_cons_self ..),by cases eq; exact fun _ h => h⟩
        · exact lift_avail (old _ mem)

theorem program_signature {fs gs} (pg : ProgramOn fs gs) (d : Input) :
    ∀ C, Reg gs C → ∃ i : Fin 5, ∀ x : Input, (∀ f ∈ fs, test f x ↔ test f d) →
      bad C x → ∀ h, x h ≠ i := by
  induction pg with
  | nil =>
    intro C reg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (reg.resolve_right (by simp))
    refine ⟨i,?_⟩
    intro x _ hc h eq
    apply hc
    apply (lin_clause_sat' _ _).mpr
    exact ⟨((i,h),true), Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩, by simp [assignment,eq]⟩
  | @query fs gs A B G f pg ra rb one zero ih =>
    intro C reg
    by_cases eq : C = G
    · subst C
      by_cases bit : test f d
      · obtain ⟨i,hi⟩ := ih A ra
        exact ⟨i,fun x sig hg => hi x (fun q hq => sig q (List.mem_cons_of_mem _ hq))
          (one x hg ((sig f (by simp)).mpr bit))⟩
      · obtain ⟨i,hi⟩ := ih B rb
        exact ⟨i,fun x sig hg => hi x (fun q hq => sig q (List.mem_cons_of_mem _ hq))
          (zero x hg (fun b => bit ((sig f (by simp)).mp b)))⟩
    · have old : Reg gs C := reg.elim Or.inl (fun mem => Or.inr ((List.mem_cons.mp mem).resolve_left eq))
      obtain ⟨i,hi⟩ := ih C old
      exact ⟨i,fun x sig => hi x (fun q hq => sig q (List.mem_cons_of_mem _ hq))⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

def unitCells (fs : List (Finset Var)) : Finset Var :=
  ((fs.filter fun f => decide (f.card=1)).toFinset).biUnion id

def otherForms (fs : List (Finset Var)) : List (Finset Var) :=
  fs.filter fun f => decide (f.card≠1)

theorem split_forms_cost (fs : List (Finset Var)) :
    (unitCells fs).card+(otherForms fs).length≤fs.length := by
  classical
  induction fs with
  | nil => simp [unitCells,otherForms]
  | cons f fs ih =>
    by_cases size : f.card=1
    · have eq : unitCells (f::fs)=f∪unitCells fs := by simp [unitCells,size,Finset.biUnion_insert]
      have bound := Finset.card_union_le f (unitCells fs)
      simp only [eq,otherForms,List.filter_cons,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,List.length_cons] at *
      simp [size] at *
      omega
    · simp [unitCells,otherForms,size] at ih ⊢
      omega

theorem on_singleton (d : Input) (v : Var) : test {v} d ↔ assignment d v=true := by
  unfold test
  cases eq : assignment d v <;> simp [Finset.filter_singleton,eq]

theorem split_forms_signature (fs : List (Finset Var)) (x d : Input)
    (single : ∀ v∈unitCells fs, assignment x v=assignment d v)
    (other : ∀ f∈otherForms fs, test f x ↔ test f d) :
    ∀ f∈fs, test f x ↔ test f d := by
  classical
  intro f mem
  by_cases size : f.card=1
  · obtain ⟨v,eq⟩ := Finset.card_eq_one.mp size
    subst f
    rw [on_singleton,on_singleton,single v (Finset.mem_biUnion.mpr
      ⟨{v},List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,by simp⟩),Finset.mem_singleton_self _⟩)]
  · exact other f (List.mem_filter.mpr ⟨mem,by simp [size]⟩)

theorem at_most_two_forms {α : Type} (xs : List α) (len : xs.length≤2) (fallback : α) :
    ∀ f∈xs, f=xs.getD 0 fallback ∨ f=xs.getD 1 fallback := by
  cases xs with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b rest =>
      have re : rest=[] := by cases rest <;> simp_all
      subst rest
      simp [List.getD]

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

def badSignature (S : Finset Var) (F₀ F₁ : Finset Var) : Prop :=
  ∃ d : Input, ∀ i : Fin 5, ∃ x : Input, ∃ h : Fin 4, x h=i ∧
    (∀ v∈S, assignment x v=assignment d v) ∧ (test F₀ x ↔ test F₀ d) ∧ (test F₁ x ↔ test F₁ d)

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

private def pairLeft (w : Crit) (h : Fin 4) : Fin 5 :=
  ([0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 1, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 2, 0, 1, 4, 2, 0, 1, 3, 3, 0, 1, 2, 2, 0, 3, 4, 1, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 0, 2, 1, 4, 0, 2, 1, 3, 0, 3, 1, 2, 2, 3, 0, 4, 1, 3, 0, 4, 1, 2, 0, 4, 1, 2, 0, 3, 0, 3, 1, 4, 0, 2, 1, 4, 0, 2, 1, 3, 0, 1, 2, 4, 0, 1, 2, 3, 0, 1, 3, 2, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 0, 0, 3, 4, 1, 0, 2, 4, 1, 0, 2, 3, 1, 0, 1, 4, 2, 0, 1, 3, 2, 0, 1, 2, 3] : List (Fin 5)).getD (40*w.1.val+4*w.2.val+h.val) 0

private def pairRight (w : Crit) (h : Fin 4) : Fin 5 :=
  ([1, 2, 3, 4, 2, 1, 3, 4, 3, 1, 2, 4, 4, 1, 2, 3, 2, 0, 3, 4, 3, 0, 2, 4, 4, 0, 2, 3, 3, 0, 1, 4, 4, 0, 1, 3, 4, 0, 1, 2, 2, 1, 3, 4, 1, 2, 3, 4, 1, 3, 2, 4, 1, 4, 2, 3, 0, 2, 3, 4, 0, 3, 2, 4, 0, 4, 2, 3, 0, 3, 1, 4, 0, 4, 1, 3, 0, 4, 1, 2, 2, 3, 1, 4, 1, 3, 2, 4, 1, 2, 3, 4, 1, 2, 4, 3, 0, 3, 2, 4, 0, 2, 3, 4, 0, 2, 4, 3, 0, 1, 3, 4, 0, 1, 4, 3, 0, 1, 4, 2, 2, 3, 4, 1, 1, 3, 4, 2, 1, 2, 4, 3, 1, 2, 3, 4, 0, 3, 4, 2, 0, 2, 4, 3, 0, 2, 3, 4, 0, 1, 4, 3, 0, 1, 3, 4, 0, 1, 2, 4] : List (Fin 5)).getD (40*w.1.val+4*w.2.val+h.val) 0

set_option maxRecDepth 10000 in

private theorem pair_cells : ∀ w : Crit, ∀ v : Var, v ∉ critEdge w →
    assignment (pairLeft w) v = assignment (pairRight w) v := by decide

set_option maxRecDepth 10000 in

private theorem shows_all : ∀ w : Crit, ∀ i : Fin 5,
    (∃ h, pairLeft w h=i) ∨ ∃ h, pairRight w h=i := by decide

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.MissingPath4

open PEqualNP.ProofComplexity

abbrev Input := Fin 4 → Fin 5

def assignment (d : Input) (v : Var) : Bool := decide (d v.2 = v.1)

def test (f : Finset Var) (d : Input) : Prop :=
  Odd (f.filter fun v => assignment d v = true).card

def answerOn (f : Finset Var) (a : Var → Bool) : Bool :=
  decide (Odd (f.filter fun v => a v = true).card)

def answer (f : Finset Var) (d : Input) : Bool := answerOn f (assignment d)

theorem answer_true_iff_test (f : Finset Var) (d : Input) :
    answer f d = true ↔ test f d := by
  simp [answer, answerOn, test]

private theorem even_odd (n : Nat) : decide (Even n) = !decide (Odd n) := by
  by_cases h : Odd n
  · have e := Nat.not_even_iff_odd.mpr h
    simp [h, e]
  · have e := Nat.not_odd_iff_even.mp h
    simp [h, e]

private theorem answer_insert {F : Finset Var} {z : Var} (hz : z ∉ F)
    (a : Var → Bool) :
    answerOn (insert z F) a = xor (a z) (answerOn F a) := by
  cases h : a z with
  | false => simp [answerOn, Finset.filter_insert, h]
  | true =>
    have hf : z ∉ F.filter (fun v => a v = true) := by
      intro hz'
      exact hz (Finset.mem_filter.mp hz').1
    simp [answerOn, Finset.filter_insert, h, hf, Nat.odd_add_one, even_odd]

private theorem answer_xor (f : Finset Var) (a b : Var → Bool) :
    answerOn f (fun v => xor (a v) (b v)) = xor (answerOn f a) (answerOn f b) := by
  induction f using Finset.induction_on with
  | empty => simp [answerOn]
  | @insert z f hz ih =>
    rw [answer_insert hz, answer_insert hz, answer_insert hz, ih]
    cases a z <;> cases b z <;> cases answerOn f a <;> cases answerOn f b <;> rfl

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.MissingPath4

abbrev Code := Bool × Bool

def sumCode (a b : Code) : Code := (xor a.1 b.1,xor a.2 b.2)

def code (f g : Finset Var) (d : Input) : Code := (answer f d,answer g d)

def signature (S : Finset Var) (f g : Finset Var) (d e : Input) : Prop :=
  (∀ v∈S, assignment e v=assignment d v) ∧ code f g e=code f g d

def badFiber (S : Finset Var) (f g : Finset Var) : Prop :=
  ∃ d, ∀ i : Fin 5, ∃ e : Input, (∃ h, e h=i) ∧ signature S f g d e

private def three (a b c : Code) (n : Fin 3) : Code :=
  if n=0 then a else if n=1 then b else c

private theorem leftover_birds : ∀ a b c : Fin 5, ∃ s t : Fin 5,
    a≠b → a≠c → b≠c → ∀ i : Fin 5, i=a ∨ i=b ∨ i=c ∨ i=s ∨ i=t := by decide

private theorem leftover_holes : ∀ h k : Fin 4, h≠k → ∃ j l : Fin 4,
    j≠h ∧ j≠k ∧ l≠h ∧ l≠k ∧ l≠j := by decide

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.MissingPath4

private def birdBit (f : Finset Var) (h : Fin 4) (i : Fin 5) : Bool :=
  answerOn f (fun v => decide (v.2=h ∧ v.1=i))

private theorem one_change (f : Finset Var) (h : Fin 4) (i j : Fin 5) (d : Input)
    (eq : birdBit f h i=birdBit f h j) :
    answer f (Function.update d h i)=answer f (Function.update d h j) := by
  let across (v : Var) := decide (v.2≠h ∧ d v.2=v.1)
  have sum (b : Fin 5) : answer f (Function.update d h b) = xor (birdBit f h b) (answerOn f across) := by
    have split : assignment (Function.update d h b) = fun v : Var => xor (decide (v.2=h ∧ v.1=b)) (across v) := by
      funext v
      by_cases same : v.2=h
      · simp [assignment,same,across,eq_comm]
      · simp [assignment,Function.update_of_ne same,across,same]
    simp only [answer,split,answer_xor,birdBit]
  rw [sum,sum,eq]

private theorem two_of_three (f : Fin 3 → Bool) : ∃ a b, a≠b ∧ f a=f b := by
  by_cases p : f 0=f 1
  · exact ⟨0,1,by decide,p⟩
  by_cases q : f 0=f 2
  · exact ⟨0,2,by decide,q⟩
  refine ⟨1,2,by decide,?_⟩
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> simp_all

theorem one_bit_slice (S f : Finset Var) (h : Fin 4) (u : Fin 3 → Fin 5)
    (inj : Function.Injective u) (unused : ∀ w, (u w,h)∉S)
    (place : ∀ a b : Fin 5, a≠b → ∃ d : Input,
      ∀ i : Fin 5, i≠a → i≠b → ∃ k, k≠h ∧ d k=i) : badFiber S f ∅ := by
  obtain ⟨x,y,ne,same⟩ := two_of_three (fun w => birdBit f h (u w))
  have diff : u x≠u y := fun e => ne (inj e)
  obtain ⟨d,used⟩ := place (u x) (u y) diff
  let X := Function.update d h (u x)
  let Y := Function.update d h (u y)
  have sig : signature S f ∅ X Y := by
    constructor
    · intro v mem
      by_cases hv : v.2=h
      · have no (w : Fin 3) : u w≠v.1 := fun e => unused w (by simpa [e,←hv] using mem)
        simp [assignment,X,Y,hv,no]
      · simp [assignment,X,Y,Function.update_of_ne hv]
    · apply Prod.ext
      · exact (one_change f h _ _ d same).symm
      · simp [code,answer,answerOn]
  refine ⟨X,?_⟩
  intro i
  by_cases a : i=u x
  · exact ⟨X,⟨h,by simp [X,a]⟩,(fun _ _ => rfl),rfl⟩
  by_cases b : i=u y
  · exact ⟨Y,⟨h,by simp [Y,b]⟩,sig⟩
  obtain ⟨k,kh,e⟩ := used i a b
  exact ⟨X,⟨k,by simpa [X,Function.update_of_ne kh] using e⟩,(fun _ _ => rfl),rfl⟩

private theorem distinct_rows : ∀ T : Finset (Fin 5), T.card≤2 →
    ∃ a b c : Fin 5, a≠b ∧ a≠c ∧ b≠c ∧ a∉T ∧ b∉T ∧ c∉T := by decide

private theorem place_rest (h : Fin 4) (a b : Fin 5) (ne : a≠b) :
    ∃ d : Input, ∀ i : Fin 5, i≠a → i≠b → ∃ k, k≠h ∧ d k=i := by
  have holes : ∀ h : Fin 4, ∃ j k l : Fin 4,
      j≠h ∧ k≠h ∧ l≠h ∧ k≠j ∧ l≠j ∧ l≠k := by decide
  have birds : ∀ a b : Fin 5, a≠b → ∃ r s t : Fin 5, ∀ i : Fin 5,
      i≠a → i≠b → i=r ∨ i=s ∨ i=t := by decide
  obtain ⟨j,k,l,jh,kh,lh,kj,lj,lk⟩ := holes h
  obtain ⟨r,s,t,all⟩ := birds a b ne
  refine ⟨fun z => if z=j then r else if z=k then s else t,?_⟩
  intro i ia ib
  rcases all i ia ib with rfl|rfl|rfl
  · exact ⟨j,jh,by simp⟩
  · exact ⟨k,kh,by simp [kj]⟩
  · exact ⟨l,lh,by simp [lj,lk]⟩

set_option maxHeartbeats 2500000 in

theorem eleven_and_one (S f : Finset Var) (small : S.card≤11) : badFiber S f ∅ := by
  classical
  let T (h : Fin 4) := Finset.univ.filter (fun i : Fin 5 => (i,h)∈S)
  have total : ∑ h, (T h).card=S.card := by
    calc
      _ = ∑ h : Fin 4, ∑ i : Fin 5, (if (i,h) ∈ S then 1 else 0) := by simp only [T,Finset.card_filter]
      _ = ∑ i : Fin 5, ∑ h : Fin 4, (if (i,h) ∈ S then 1 else 0) := Finset.sum_comm
      _ = ∑ v : Var, (if v∈S then 1 else 0) :=
        (Fintype.sum_prod_type (fun v : Fin 5 × Fin 4 => if v∈S then (1:Nat) else 0)).symm
      _ = _ := by rw [← Finset.card_filter]; simp
  have has : ∃ h : Fin 4, (T h).card≤2 := by
    by_contra! all
    have a := all 0
    have b := all 1
    have c := all 2
    have e := all 3
    simp [Fin.sum_univ_succ] at total
    omega
  obtain ⟨h,h2⟩ := has
  obtain ⟨a,b,c,ab,ac,bc,na,nb,nc⟩ := distinct_rows (T h) h2
  let u (x : Fin 3) : Fin 5 := if x=0 then a else if x=1 then b else c
  apply one_bit_slice S f h u _ _ (place_rest h)
  · intro x y eq
    fin_cases x <;> fin_cases y <;> simp_all [u,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  · intro w
    have each (i : Fin 5) (n : i∉T h) : (i,h)∉S := by simpa [T] using n
    fin_cases w
    · exact each a na
    · exact each b nb
    · exact each c nc

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount MultiCutTree

theorem from_badFiber (S f g : Finset Var) (fiber : MissingPath4.badFiber S f g) :
    badSignature S f g := by
  obtain ⟨d,all⟩ := fiber
  refine ⟨d,fun i => ?_⟩
  obtain ⟨e,⟨h,atH⟩,sig,eq⟩ := all i
  have b : MissingPath4.answer f e=MissingPath4.answer f d := congrArg Prod.fst eq
  have c : MissingPath4.answer g e=MissingPath4.answer g d := congrArg Prod.snd eq
  have agree (p) (eq : MissingPath4.answer p e=MissingPath4.answer p d) :
      test p e ↔ test p d := by
    change MissingPath4.test p e ↔ MissingPath4.test p d
    rw [←MissingPath4.answer_true_iff_test,←MissingPath4.answer_true_iff_test,eq]
  exact ⟨e,h,atH,sig,agree f b,agree g c⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.MissingPath4

def atCode (f g : Finset Var) (h : Fin 4) (b : Fin 5) : Code := (birdBit f h b,birdBit g h b)

def freeAt (S : Finset Var) (h : Fin 4) : Finset (Fin 5) := Finset.univ.filter fun b => (b,h)∉S

theorem duplicate_at_hole (S f g : Finset Var) (h : Fin 4) (a b : Fin 5) (ne : a≠b)
    (na : (a,h)∉S) (nb : (b,h)∉S) (same : atCode f g h a=atCode f g h b) :
    badFiber S f g := by
  obtain ⟨d,used⟩ := place_rest h a b ne
  let X := Function.update d h a
  let Y := Function.update d h b
  have sig : signature S f g X Y := by
    constructor
    · intro v mem
      by_cases vh : v.2=h
      · have aa : a≠v.1 := fun e => na (by simpa [e,←vh] using mem)
        have bb : b≠v.1 := fun e => nb (by simpa [e,←vh] using mem)
        simp [assignment,X,Y,vh,aa,bb]
      · simp [assignment,X,Y,Function.update_of_ne vh]
    · exact Prod.ext (one_change f h a b d (congrArg Prod.fst same)).symm
        (one_change g h a b d (congrArg Prod.snd same)).symm
  refine ⟨X,?_⟩
  intro i
  by_cases ac : i=a
  · exact ⟨X,⟨h,by simp [X,ac]⟩,(fun _ _ => rfl),rfl⟩
  by_cases bc : i=b
  · exact ⟨Y,⟨h,by simp [Y,bc]⟩,sig⟩
  obtain ⟨k,kh,eq⟩ := used i ac bc
  exact ⟨X,⟨k,by simpa [X,Function.update_of_ne kh] using eq⟩,(fun _ _ => rfl),rfl⟩

private def twoRows (h k : Fin 4) (d : Input) (x y : Fin 5) : Input := fun i =>
  if i=h then x else if i=k then y else d i

theorem two_hole_fiber (S f g : Finset Var) (h k : Fin 4) (ne : h≠k)
    (z : Code) (r s t : Fin 5) (rs : r≠s) (rt : r≠t) (st : s≠t)
    (covers : ∀ b, b=r ∨ b=s ∨ b=t → ∃ x∈freeAt S h, ∃ y∈freeAt S k,
      (x=b ∨ y=b) ∧ sumCode (atCode f g h x) (atCode f g k y)=z) : badFiber S f g := by
  obtain ⟨u,v,others⟩ := leftover_birds r s t
  obtain ⟨j,l,jh,jk,lh,lk,lj⟩ := leftover_holes h k ne
  let base (o : Fin 4) := if o=j then u else v
  let column (o : Fin 4) (b : Fin 5) (w : Var) := decide (w.2=o ∧ w.1=b)
  let rest (w : Var) := decide (w.2≠h ∧ w.2≠k ∧ base w.2=w.1)
  let shift : Code := (answerOn f rest,answerOn g rest)
  have eqcode (x y) : code f g (twoRows h k base x y) =
      sumCode (sumCode (atCode f g h x) (atCode f g k y)) shift := by
    have split : assignment (twoRows h k base x y) = fun w : Var =>
        xor (column h x w) (xor (column k y w) (rest w)) := by
      funext w
      by_cases hh : w.2=h <;> by_cases kk : w.2=k <;>
        simp_all [assignment,twoRows,rest,column,eq_comm]
    simp only [code,answer,split,answer_xor,shift,sumCode,atCode,birdBit,column,Bool.xor_assoc]
  obtain ⟨a,ma,b,mb,_,start⟩ := covers r (Or.inl rfl)
  let D := twoRows h k base a b
  have fixed (x y) (hx : x∈freeAt S h) (hy : y∈freeAt S k) (w : Var) (mem : w∈S) :
      assignment (twoRows h k base x y) w = assignment D w := by
    have outside (o : Fin 4) (p : Fin 5) (no : p∈freeAt S o) (eq : w.2=o) : p≠w.1 :=
      fun same => (Finset.mem_filter.mp no).2 (by simpa [same,←eq] using mem)
    by_cases hh : w.2=h
    · simp [assignment,D,twoRows,hh,outside h x hx hh,outside h a ma hh]
    by_cases kk : w.2=k
    · simp [assignment,D,twoRows,hh,kk,Ne.symm ne,outside k y hy kk,outside k b mb kk]
    · simp [assignment,D,twoRows,hh,kk]
  have selected (i : Fin 5) (q : i=r ∨ i=s ∨ i=t) :
      ∃ e : Input, (∃ p, e p=i) ∧ signature S f g D e := by
    obtain ⟨x,hx,y,hy,where_,val⟩ := covers i q
    refine ⟨twoRows h k base x y,?_,fixed x y hx hy,?_⟩
    · rcases where_ with eq|eq
      · exact ⟨h,by simp [twoRows,eq]⟩
      · exact ⟨k,by simp [twoRows,Ne.symm ne,eq]⟩
    · change code f g (twoRows h k base x y)=code f g (twoRows h k base a b)
      rw [eqcode,eqcode,val,start]
  refine ⟨D,fun i => ?_⟩
  rcases others rs rt st i with e|e|e|e|e
  · exact selected _ (Or.inl e)
  · exact selected _ (Or.inr (Or.inl e))
  · exact selected _ (Or.inr (Or.inr e))
  · exact ⟨D,⟨j,by simp [D,twoRows,base,jh,jk,e]⟩,(fun _ _ => rfl),rfl⟩
  · exact ⟨D,⟨l,by simp [D,twoRows,base,lh,lk,lj,e]⟩,(fun _ _ => rfl),rfl⟩

private theorem choose_three : ∀ R : Finset (Fin 5), 3≤R.card →
    ∃ a b c, a∈R ∧ b∈R ∧ c∈R ∧ a≠b ∧ a≠c ∧ b≠c := by decide

private theorem choose_two : ∀ R : Finset (Fin 5), 2≤R.card →
    ∃ a b, a∈R ∧ b∈R ∧ a≠b := by decide

private theorem choose_outside : ∀ (R : Finset (Fin 5)) (a b : Fin 5), 3≤R.card →
    ∃ c∈R, c≠a ∧ c≠b := by decide

private def sharedCodes (A B : Finset Code) (z : Code) : Finset Code :=
  A.filter (fun a => ∃ b∈B, sumCode a b=z)

set_option maxHeartbeats 3000000 in

private theorem translate_three : ∀ A B : Finset Code, 3≤A.card → 3≤B.card →
    ∃ z, 3≤(sharedCodes A B z).card := by decide

private theorem wide_three (S f g : Finset Var) (h k : Fin 4) (ne : h≠k)
    (wideH : 3≤(freeAt S h).card) (wideK : 3≤(freeAt S k).card)
    (ih : Set.InjOn (atCode f g h) (↑(freeAt S h) : Set (Fin 5)))
    (ik : Set.InjOn (atCode f g k) (↑(freeAt S k) : Set (Fin 5))) : badFiber S f g := by
  classical
  let A := (freeAt S h).image (atCode f g h)
  let B := (freeAt S k).image (atCode f g k)
  have ha : A.card=(freeAt S h).card := Finset.card_image_of_injOn ih
  have hb : B.card=(freeAt S k).card := Finset.card_image_of_injOn ik
  obtain ⟨z,many⟩ := translate_three A B (by omega) (by omega)
  let T := (freeAt S h).filter (fun x => ∃ y∈freeAt S k, sumCode (atCode f g h x) (atCode f g k y)=z)
  have subset : sharedCodes A B z ⊆ T.image (atCode f g h) := by
    intro s m
    obtain ⟨ma,⟨t,mb,eq⟩⟩ := Finset.mem_filter.mp m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mb
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,y,hy,eq⟩,rfl⟩
  have tc := (Finset.card_le_card subset).trans Finset.card_image_le
  obtain ⟨a,b,c,ta,tb,tc',ab,ac,bc⟩ := choose_three T (by omega)
  apply two_hole_fiber S f g h k ne z a b c ab ac bc
  intro i member
  have inside : i∈T := member.elim (fun eq => eq ▸ ta) (fun eq => eq.elim (fun e => e ▸ tb) (fun e => e ▸ tc'))
  obtain ⟨hi,y,hy,eq⟩ := Finset.mem_filter.mp inside
  exact ⟨i,hi,y,hy,Or.inl rfl,eq⟩

private theorem wide_four (S f g : Finset Var) (h k : Fin 4) (ne : h≠k)
    (large : 4≤(freeAt S h).card) (two : 2≤(freeAt S k).card)
    (inj : Set.InjOn (atCode f g h) (↑(freeAt S h) : Set (Fin 5))) : badFiber S f g := by
  classical
  let A := (freeAt S h).image (atCode f g h)
  have eq : A.card=(freeAt S h).card := Finset.card_image_of_injOn inj
  have count : (Finset.univ : Finset Code).card=4 := by decide
  have all : A=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by omega)
  obtain ⟨p,q,hp,hq,pq⟩ := choose_two (freeAt S k) two
  obtain ⟨r,hr,rp,rq⟩ := choose_outside (freeAt S h) p q (by omega)
  let z := sumCode (atCode f g h r) (atCode f g k p)
  have member : sumCode z (atCode f g k q)∈A := all ▸ Finset.mem_univ _
  obtain ⟨s,hs,eqs⟩ := Finset.mem_image.mp member
  have cancel : ∀ x y : Code, sumCode (sumCode x y) y=x := by decide
  have val : sumCode (atCode f g h s) (atCode f g k q)=z := by rw [eqs,cancel]
  apply two_hole_fiber S f g h k ne z r p q rp rq pq
  intro i belongs
  rcases belongs with rfl|rfl|rfl
  · exact ⟨_,hr,_,hp,Or.inl rfl,rfl⟩
  · exact ⟨_,hr,_,hp,Or.inr rfl,rfl⟩
  · exact ⟨_,hs,_,hq,Or.inr rfl,val⟩

private def fourSizes (a b c d : Fin 6) (h : Fin 4) : Nat :=
  if h=0 then a.val else if h=1 then b.val else if h=2 then c.val else d.val

set_option maxHeartbeats 3000000 in

private theorem choose_holes : ∀ a b c d : Fin 6, 10≤a.val+b.val+c.val+d.val →
    ∃ h k : Fin 4, h≠k ∧ ((3≤fourSizes a b c d h ∧ 3≤fourSizes a b c d k) ∨
                              (4≤fourSizes a b c d h ∧ 2≤fourSizes a b c d k)) := by decide

private theorem free_count (S : Finset Var) : 20-S.card = ∑ h, (freeAt S h).card := by
  classical
  let M := (Finset.univ : Finset Var) \ S
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have capacity : (Finset.univ : Finset Var).card=20 := by decide
  have m : M.card=20-S.card := by change M.card+S.card=_ at split; omega
  rw [←m]
  symm
  calc
    _ = ∑ h : Fin 4, ∑ i : Fin 5, (if (i,h)∈M then 1 else 0) := by simp [freeAt,Finset.card_filter,M]
    _ = ∑ i : Fin 5, ∑ h : Fin 4, (if (i,h)∈M then 1 else 0) := Finset.sum_comm
    _ = ∑ v : Var, (if v∈M then 1 else 0) :=
      (Fintype.sum_prod_type (fun v : Fin 5 × Fin 4 => if v∈M then (1:Nat) else 0)).symm
    _ = _ := by rw [← Finset.card_filter]; simp

set_option maxHeartbeats 1800000 in

theorem ten_and_two (S f g : Finset Var) (few : S.card≤10) : badFiber S f g := by
  classical
  by_cases dup : ∃ (h : Fin 4) (a b : Fin 5), a∈freeAt S h ∧ b∈freeAt S h ∧ a≠b ∧ atCode f g h a=atCode f g h b
  · obtain ⟨h,a,b,ha,hb,ab,eq⟩ := dup
    exact duplicate_at_hole S f g h a b ab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 eq
  have inj (h : Fin 4) : Set.InjOn (atCode f g h) (↑(freeAt S h) : Set (Fin 5)) := by
    intro a ha b hb eq
    by_contra ne
    exact dup ⟨h,a,b,ha,hb,ne,eq⟩
  let size (h : Fin 4) : Fin 6 := ⟨(freeAt S h).card,by have top := Finset.card_le_univ (freeAt S h); change _≤5 at top; omega⟩
  have total := free_count S
  simp [Fin.sum_univ_succ] at total
  obtain ⟨h,k,ne,wide⟩ := choose_holes (size 0) (size 1) (size 2) (size 3) (by dsimp [size]; omega)
  have rep (i : Fin 4) : fourSizes (size 0) (size 1) (size 2) (size 3) i=(freeAt S i).card := by
    fin_cases i <;> rfl
  rw [rep,rep] at wide
  rcases wide with ⟨a,b⟩|⟨a,b⟩
  · exact wide_three S f g h k ne a b (inj h) (inj k)
  · exact wide_four S f g h k ne a b (inj h)

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.MissingPath4

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

end PEqualNP.Outside.Astra178.Missing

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

end PEqualNP.Outside.RectRigid

namespace PEqualNP.Outside.Astra178.Ordinary102

open PEqualNP.ProofComplexity CollisionCount

abbrev Input := Fin 4 → Fin 5

abbrev Guard := LinClause Var

def assignment (d : Input) (v : Var) : Bool := decide (d v.2 = v.1)

def bad (C : Guard) (d : Input) : Prop := ¬LinClauseSat (assignment d) C

def test (f : Finset Var) (d : Input) : Prop := Odd (f.filter (fun v => assignment d v = true)).card

def rows : Finset Guard := Finset.univ.image fun i => linOfClause (pigeon i)

def universal (C : Guard) : Prop := ∀ d, LinClauseSat (assignment d) C

noncomputable def cost (e : Action Var) : Nat := by
  classical
  exact match e with
  | .res C D _ => if universal C ∨ universal D then 0 else 1
  | _ => 0

end PEqualNP.Outside.Astra178.Ordinary102

namespace PEqualNP.Outside.PairHitCore

open PEqualNP.ProofComplexity

abbrev Var := Fin 5 × Fin 4

abbrev Input := Fin 4 → Fin 5

abbrev Guard := LinClause Var

def assignment (d : Input) (v : Var) : Bool := decide (d v.2 = v.1)

def bad (C : Guard) (d : Input) : Prop := ¬LinClauseSat (assignment d) C

def test (f : Finset Var) (d : Input) : Prop := Odd (f.filter (fun v => assignment d v = true)).card

def pigeon (i : Fin 5) : Clause Var := Finset.univ.image fun h : Fin 4 => ((i,h),true)

def rowGuard (i : Fin 5) : Guard := linOfClause (pigeon i)

def rows : Finset Guard := Finset.univ.image rowGuard

def group (o : Fin 4 → Fin 5) (v : Var) (b : Fin 5) : Prop := b = v.1 ∨ b = o v.2

def mandatory (o : Fin 4 → Fin 5) (v : Var) (d : Input) : Prop :=
  group o v (d v.2) ∧ ∀ h, h ≠ v.2 → ¬group o v (d h)

def rectangle (G : Input → Prop) : Prop :=
  ∀ a b, G a → G b → ∀ h, G (Function.update a h (b h))

end PEqualNP.Outside.PairHitCore

namespace PEqualNP.Outside.Astra178.Ordinary102

open PEqualNP.ProofComplexity CollisionCount

open PEqualNP.Outside

private def ordinary (C : Guard) : Prop := ∀ q∈C, q.1.card=1

private def heavy (C : Guard) : Guard := C.filter fun q => q.1.card≠1

end PEqualNP.Outside.Astra178.Ordinary102

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

theorem pure_list_cost (fs : List (Finset Var)) (nil : otherForms fs=[])
    (success : ∀ d : Input, ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i) :
    16≤(unitCells fs).card := by
  let S := unitCells fs
  have all (w : Crit) : ¬Disjoint (critEdge w) S := by
    intro dis
    obtain ⟨i,hi⟩ := success (pairLeft w)
    rcases shows_all w i with ⟨h,eq⟩|⟨h,eq⟩
    · exact hi _ (fun _ _ => Iff.rfl) h eq
    · apply hi (pairRight w) (split_forms_signature fs _ _ ?_ ?_) h eq
      · intro v hv
        exact (pair_cells w v (fun m => Finset.disjoint_left.mp dis m hv)).symm
      · simp [nil]
  have lower := crit_inventory_sharp S
  simpa [all,S] using lower

theorem few_parity_list_impossible (fs : List (Finset Var))
    (success : ∀ d : Input, ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i)
    (small : (otherForms fs).length≤2) (budget : fs.length≤12)
    (single : (otherForms fs).length=1 → (unitCells fs).card≤11)
    (double : (otherForms fs).length=2 → (unitCells fs).card≤10) : False := by
  let S := unitCells fs
  let us := otherForms fs
  let f := us.getD 0 ∅
  let g := us.getD 1 ∅
  have cost := split_forms_cost fs
  have bad : badSignature S f g := by
    by_cases pair : us.length=2
    · exact from_badFiber _ _ _ (MissingPath4.ten_and_two S f g (double pair))
    by_cases one : us.length=1
    · have fallback : g=∅ := by
        change us.getD 1 ∅=∅
        cases eq : us with
        | nil => rfl
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b tail => rw [eq] at one; simp at one
      rw [fallback]
      exact from_badFiber _ _ _ (MissingPath4.eleven_and_one S f (single one))
    · have nil : us=[] := List.length_eq_zero_iff.mp (by change us.length≤2 at small; omega)
      have sixteen := pure_list_cost fs nil success
      omega
  obtain ⟨d,hit⟩ := bad
  obtain ⟨i,good⟩ := success d
  obtain ⟨x,h,eq,sig,b₀,b₁⟩ := hit i
  apply good x (split_forms_signature fs x d sig ?_) h eq
  intro a mem
  rcases at_most_two_forms us small ∅ a mem with e|e
  · exact e ▸ b₀
  · exact e ▸ b₁

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.AffineSquare

def lookup (s : Nat) : Nat := (0xfffffffffffffffff8fffffffffffffffff8fffffffffffffffff8fffffffffffffffff8fffffffffffffffff8fffffffffffffffff8fffffffffffffffff8e3f1f8fc7e3f1f8fc0fffffffffffffffff8ffedbffb6ffedb63b0fffffffffffffffff8ffedbffb6ffedb63b0fffffffffffffffff8ffedbffb6ffedb63b0ffe3bff8effe3b1388e3e1b8f86e3e1b0380fffffffffffffffff8fffffffffffffffff8ffffedb6dffdaadb68ffffedb6dffdaadb68fffffffffffffffff8ffffeab55ffd4aab50ffffedb6dffdaadb68e3f1e8b45e3d0a8b40fffffffffffffffff8ffedbffb6ffedb63b0ffffedb6dffdaadb68ffedadb2491c8a4320fffffff1c8dc6e3718ffedaab148dc4a2310ffe3adb0c8dc2a1308e3e1a8b0481c0a0300fffffffffffffffff8fffffffffffffffff8fffffffffffffffff8ffffffee471b8dc6e0ffffffedc6db6db6d8ffffffedc6db6db6d8ffffffedc6db6db6d8e3f1f8ec461b0d86c0fffffffffffffffff8ffedbffb6ffedb63b0ffffd5aadffaa95aa8ffed95aa471a8942a0ffffffedc6db6db6d8ffed92a946da492290ffe395a8c6da291288e3e190a8461a090280fffffffffffffffff8ff9dbfe76ff9d8e270ffffedb6dffdaadb68ff9dada6471988c260ffffffedc6db6db6d8ff9daaa546d948a250ff93ada4c6d9289248e391a8a446190882401f8fc7e3f1f8fc7e381f8d87e361f8d862301f8fc5a2d1f8a85a281f8d85a241188842201f8fc7e1c0d86c36181f8d82a140d84822101f8385a0c0d8281208038180a04018080200 >>> (9*s)) &&& 511

def term (s : Nat) : Bool :=
  s &&& 79 == 0 || s &&& 186 == 0 || s &&& 484 == 0

def leafOrPass (s : Nat) (next : Bool) : Bool := next || term s

def two (init1 init2 q1 q2 : Nat) : Bool :=
  let a := lookup init1
  let on := a &&& q1
  let off := a &&& (511 ^^^ q1)
  [false,true].any fun x => [false,true].any fun y =>
    leafOrPass on x && leafOrPass off y &&
    (let b := lookup (init2 ||| (if x then on else 0) ||| (if y then off else 0))
     term (b &&& q2) && term (b &&& (511 ^^^ q2)))

def three (q0 q1 q2 : Nat) : Bool :=
  let on := q0
  let off := 511 ^^^ q0
  [0,1,2].any fun x => [0,1,2].any fun y =>
    (x != 0 || term on) && (y != 0 || term off) &&
    (let g1 := (if x==1 then on else 0) ||| (if y==1 then off else 0)
     let g2 := (if x==2 then on else 0) ||| (if y==2 then off else 0)
     two g1 g2 q1 q2)

def viable (q : Nat) : Bool :=
  three q 448 292 || three q 292 448 || three 448 q 292 ||
    three 292 q 448 || three 448 292 q || three 292 448 q

set_option maxHeartbeats 2000000 in

private theorem block_0 : ∀ i : Fin 32, viable (0+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_1 : ∀ i : Fin 32, viable (32+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_2 : ∀ i : Fin 32, viable (64+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_3 : ∀ i : Fin 32, viable (96+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_4 : ∀ i : Fin 32, viable (128+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_5 : ∀ i : Fin 32, viable (160+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_6 : ∀ i : Fin 32, viable (192+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_7 : ∀ i : Fin 32, viable (224+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_8 : ∀ i : Fin 32, viable (256+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_9 : ∀ i : Fin 32, viable (288+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_10 : ∀ i : Fin 32, viable (320+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_11 : ∀ i : Fin 32, viable (352+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_12 : ∀ i : Fin 32, viable (384+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_13 : ∀ i : Fin 32, viable (416+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_14 : ∀ i : Fin 32, viable (448+i.val)=false := by decide +kernel

set_option maxHeartbeats 2000000 in

private theorem block_15 : ∀ i : Fin 32, viable (480+i.val)=false := by decide +kernel

private theorem all_blocks (k : Fin 16) (i : Fin 32) : viable (32*k.val+i.val)=false := by
  fin_cases k
  · exact block_0 i
  · exact block_1 i
  · exact block_2 i
  · exact block_3 i
  · exact block_4 i
  · exact block_5 i
  · exact block_6 i
  · exact block_7 i
  · exact block_8 i
  · exact block_9 i
  · exact block_10 i
  · exact block_11 i
  · exact block_12 i
  · exact block_13 i
  · exact block_14 i
  · exact block_15 i

theorem no_three_gate_tables (q : Fin 512) : viable q.val=false := by
  let i : Fin 32 := ⟨q.val%32,Nat.mod_lt _ (by decide)⟩
  let k : Fin 16 := ⟨q.val/32,by have := q.isLt; omega⟩
  have value : q.val=32*k.val+i.val := by dsimp [k,i]; omega
  exact value ▸ all_blocks k i

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.AffineSquare

def plane (t : Fin 64) : Nat := (0xfffe38fc01f8e00e00db6c71d893b1c49c49b6daaab5256aa92a929248e391b7238db8db6db71c6e48dc7247244925554ada9556d56d24938e276c4e3b63b60001c703fe071ff1ff >>> (9*t.val)) &&& 511

theorem plane_bit : ∀ (t : Fin 64) (r c : Fin 3),
    (plane t).testBit (3*r.val+c.val) = (t.val.testBit r.val == t.val.testBit (3+c.val)) := by decide +kernel

theorem six_bits (u v : Fin 3 → Bool) : ∃ t : Fin 64,
    (∀ r, t.val.testBit r.val=u r) ∧ (∀ c, t.val.testBit (3+c.val)=v c) := by
  let code (n : Nat) (b : Bool) : Nat := if b then 2^n else 0
  let repr (a b c d e f : Bool) : Fin 64 := ⟨code 0 a + code 1 b + code 2 c + code 3 d +
    code 4 e + code 5 f, by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide⟩
  have valid : ∀ a b c d e f, (∀ r : Fin 3, (repr a b c d e f).val.testBit r.val= (if r=0 then a else if r=1 then b else c)) ∧
      (∀ col : Fin 3, (repr a b c d e f).val.testBit (3+col.val)= (if col=0 then d else if col=1 then e else f)) := by decide +kernel
  refine ⟨repr (u 0) (u 1) (u 2) (v 0) (v 1) (v 2), ?_⟩
  obtain ⟨h,k⟩ := valid (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  constructor
  · intro r; specialize h r; fin_cases r <;> exact h
  · intro c; specialize k c; fin_cases c <;> exact k

def planeSafe (s : Nat) (t : Fin 64) : Prop :=
  s &&& plane t = s → lookup s &&& plane t = lookup s

set_option maxHeartbeats 3000000 in

private theorem plane_block_0 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (0+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_1 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (32+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_2 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (64+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_3 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (96+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_4 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (128+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_5 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (160+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_6 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (192+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_7 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (224+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_8 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (256+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_9 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (288+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_10 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (320+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_11 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (352+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_12 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (384+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_13 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (416+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_14 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (448+i.val) t := by unfold planeSafe; decide +kernel

set_option maxHeartbeats 3000000 in

private theorem plane_block_15 : ∀ (i : Fin 32) (t : Fin 64), planeSafe (480+i.val) t := by unfold planeSafe; decide +kernel

private theorem plane_blocks (k : Fin 16) (i : Fin 32) (t : Fin 64) : planeSafe (32*k.val+i.val) t := by
  fin_cases k
  · exact plane_block_0 i t
  · exact plane_block_1 i t
  · exact plane_block_2 i t
  · exact plane_block_3 i t
  · exact plane_block_4 i t
  · exact plane_block_5 i t
  · exact plane_block_6 i t
  · exact plane_block_7 i t
  · exact plane_block_8 i t
  · exact plane_block_9 i t
  · exact plane_block_10 i t
  · exact plane_block_11 i t
  · exact plane_block_12 i t
  · exact plane_block_13 i t
  · exact plane_block_14 i t
  · exact plane_block_15 i t

theorem lookup_plane (s : Fin 512) (t : Fin 64) : planeSafe s.val t := by
  let i : Fin 32 := ⟨s.val%32,Nat.mod_lt _ (by decide)⟩
  let k : Fin 16 := ⟨s.val/32,by have := s.isLt; omega⟩
  have value : s.val=32*k.val+i.val := by dsimp [k,i]; omega
  exact value ▸ plane_blocks k i t

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.AffineSquare

def holds (s : Nat) (r c : Fin 3) : Prop := s.testBit (3*r.val+c.val)=true

def fits (s : Nat) (p : Fin 3 → Fin 3 → Prop) : Prop := ∀ r c, holds s r c → p r c

private theorem and_of_covers {s : Fin 512} {m : Nat} (h : fits s.val (holds m)) :
    s.val &&& m=s.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  by_cases hn : n<9
  · let r : Fin 3 := ⟨n/3,by omega⟩
    let c : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
    have pos : 3*r.val+c.val=n := by dsimp [r,c]; omega
    by_cases e : s.val.testBit n=true
    · have mh := h r c (by simpa [holds,pos] using e)
      simp only [holds,pos] at mh
      simp [e,mh]
    · simp [Bool.eq_false_iff.mpr e]
  · have lo : s.val < 2^9 := s.isLt
    have le := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 9≤n)
    simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le lo le)]

theorem lookup_preserves {s : Fin 512} {p : Fin 3 → Fin 3 → Prop}
    (bound : fits s.val p)
    (separate : ∀ r c, ¬p r c → ∃ t : Fin 64, ¬holds (plane t) r c ∧
      ∀ a b, p a b → holds (plane t) a b) :
    fits (lookup s.val) p := by
  intro r c included
  by_contra no
  obtain ⟨t,outside,within⟩ := separate r c no
  have sub := and_of_covers (s:=s) (m:=plane t) (fun a b hx => within _ _ (bound _ _ hx))
  have cl := lookup_plane s t sub
  have eq := congrArg (fun m : Nat => m.testBit (3*r.val+c.val)) cl
  change (lookup s.val &&& plane t).testBit (3*r.val+c.val)=(lookup s.val).testBit (3*r.val+c.val) at eq
  rw [Nat.testBit_and] at eq
  change (lookup s.val).testBit (3*r.val+c.val)=true at included
  simp [included] at eq
  exact outside eq

end PEqualNP.Outside.Astra178.AffineSquare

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

end PEqualNP.Outside.Astra178.PortalAffine

namespace PEqualNP.Outside.Astra178.AffineSquare

open PEqualNP.ProofComplexity

theorem guard_lookup (C : LinClause (Fin 5 × Fin 4))
    (left right : Fin 3 → (Fin 5 × Fin 4) → Bool) (s : Fin 512)
    (bound : fits s.val fun r c => ¬LinClauseSat (fun v => xor (left r v) (right c v)) C) :
    fits (lookup s.val) fun r c => ¬LinClauseSat (fun v => xor (left r v) (right c v)) C := by
  apply lookup_preserves bound
  intro r c live
  obtain ⟨⟨f,k⟩,mem,hit⟩ := Classical.not_not.mp live
  let A (a : Fin 3) := PortalAffine.ans f (left a)
  let B (b : Fin 3) := xor (PortalAffine.ans f (right b)) (!k)
  obtain ⟨t,hd,he⟩ := six_bits A B
  have correct (a b : Fin 3) : holds (plane t) a b ↔
      ¬LinEqSat (fun v => xor (left a v) (right b v)) (f,k) := by
    rw [PortalAffine.literal_iff,PortalAffine.ans_xor]
    change (plane t).testBit (3*a.val+b.val)=true ↔ _
    rw [plane_bit,hd,he]
    dsimp [A,B]
    cases PortalAffine.ans f (left a) <;> cases PortalAffine.ans f (right b) <;> cases k <;> decide
  refine ⟨t,fun h => (correct r c).mp h hit,?_⟩
  exact fun a b no => (correct a b).mpr (fun yes => no ⟨_,mem,yes⟩)

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.AffineSquare

open PEqualNP.ProofComplexity

private theorem mask511 : ∀ r c : Fin 3, holds 511 r c := by unfold holds; decide

theorem fits_on {s q : Nat} {P Q : Fin 3 → Fin 3 → Prop} (all : fits s P)
    (send : ∀ r c, P r c → holds q r c → Q r c) : fits (s &&& q) Q := by
  intro r c mem
  simp only [holds,Nat.testBit_and,Bool.and_eq_true] at mem
  exact send r c (all r c mem.1) mem.2

theorem fits_off {s q : Nat} {P Q : Fin 3 → Fin 3 → Prop} (all : fits s P)
    (send : ∀ r c, P r c → ¬holds q r c → Q r c) : fits (s &&& (511 ^^^ q)) Q := by
  intro r c mem
  have base := mask511 r c
  simp only [holds] at base
  simp only [holds,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true,base,Bool.true_xor] at mem
  exact send r c (all r c mem.1) (by simpa [holds] using mem.2)

set_option exponentiation.threshold 6000 in

set_option maxRecDepth 20000 in

theorem overflow_hull (s : Nat) (large : 512≤s) : lookup s=0 := by
  unfold lookup
  rw [Nat.shiftRight_eq_div_pow]
  have hi : 4608≤9*s := by omega
  have le : 2^4608≤2^(9*s) := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide +kernel) le)]
  rfl

theorem guard_lookup_total (C : LinClause (Fin 5 × Fin 4))
    (left right : Fin 3 → (Fin 5 × Fin 4) → Bool) (s : Nat)
    (bound : fits s fun r c => ¬LinClauseSat (fun v => xor (left r v) (right c v)) C) :
    fits (lookup s) fun r c => ¬LinClauseSat (fun v => xor (left r v) (right c v)) C := by
  by_cases small : s<512
  · exact guard_lookup C left right ⟨s,small⟩ bound
  · rw [overflow_hull s (by omega)]
    simp [fits,holds]

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.AffineSquare

private theorem term_fin : ∀ s : Fin 512, (∃ k : Fin 3, ∀ r c : Fin 3, holds s.val r c →
    r≠k ∧ c≠k) → term s.val=true := by unfold holds term; decide +kernel

theorem term_of_missing (s : Nat) (k : Fin 3)
    (miss : ∀ r c : Fin 3, holds s r c → r≠k ∧ c≠k) : term s=true := by
  let t : Fin 512 := ⟨s &&& 511,Nat.lt_succ_of_le Nat.and_le_right⟩
  have h := term_fin t ⟨k,fun r c m => miss r c (by
    change (s &&& 511).testBit (3*r.val+c.val)=true at m
    rw [Nat.testBit_and,Bool.and_eq_true] at m
    exact m.1)⟩
  change ((s &&& 511) &&& 79 == 0 || (s &&& 511) &&& 186 == 0 || (s &&& 511) &&& 484 == 0)=true at h
  repeat rw [Nat.and_assoc] at h
  exact h

theorem flag_row : ∀ r c : Fin 3, holds 448 r c ↔ r=2 := by unfold holds; decide

theorem flag_column : ∀ r c : Fin 3, holds 292 r c ↔ c=2 := by unfold holds; decide

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity AffineSquare CollisionCount

def squareInput (h k : Fin 4) (u : Fin 3 → Fin 5) (base : Input) (point : Fin 3 × Fin 3) : Input :=
  fun j => if j=h then u point.1 else if j=k then u point.2 else base j

private def leftCol (h : Fin 4) (u : Fin 3 → Fin 5) (r : Fin 3) (v : Var) : Bool :=
  if v.2=h then decide (u r=v.1) else false

private def rightCol (h k : Fin 4) (u : Fin 3 → Fin 5) (base : Input) (c : Fin 3) (v : Var) : Bool :=
  if v.2=h then false else if v.2=k then decide (u c=v.1) else decide (base v.2=v.1)

private theorem split_square (h k : Fin 4) (u : Fin 3 → Fin 5) (base : Input) (r c : Fin 3) :
    assignment (squareInput h k u base (r,c)) =
      fun v => xor (leftCol h u r v) (rightCol h k u base c v) := by
  funext v
  by_cases a : v.2=h <;> by_cases b : v.2=k <;> by_cases kh : k=h <;> simp_all [assignment,squareInput,leftCol,rightCol]

theorem square_guard (h k : Fin 4) (u : Fin 3 → Fin 5) (base : Input) (C : Guard) (s : Nat)
    (seed : fits s fun r c => bad C (squareInput h k u base (r,c))) :
    fits (lookup s) fun r c => bad C (squareInput h k u base (r,c)) := by
  simp only [bad,split_square] at seed ⊢
  exact guard_lookup_total C (leftCol h u) (rightCol h k u base) s seed

theorem square_test (h k : Fin 4) (u : Fin 3 → Fin 5) (base : Input) (f : Finset Var) :
    ∃ q : Fin 512, ∀ r c, holds q.val r c ↔ test f (squareInput h k u base (r,c)) := by
  let A r := PortalAffine.ans f (leftCol h u r)
  let B c := !PortalAffine.ans f (rightCol h k u base c)
  obtain ⟨t,ht,kt⟩ := six_bits A B
  refine ⟨⟨plane t,Nat.lt_succ_of_le Nat.and_le_right⟩,?_⟩
  intro r c
  have eq : test f (squareInput h k u base (r,c)) ↔
      PortalAffine.ans f (assignment (squareInput h k u base (r,c)))=true := by simp [test,PortalAffine.ans]
  rw [eq,split_square,PortalAffine.ans_xor]
  change (plane t).testBit (3*r.val+c.val)=true ↔ _
  rw [plane_bit,ht,kt]
  dsimp [A,B]
  cases PortalAffine.ans f (leftCol h u r) <;> cases PortalAffine.ans f (rightCol h k u base c) <;> decide

theorem square_raw_terminal (h k : Fin 4) (ne : h≠k) (u : Fin 3 → Fin 5) (base : Input)
    (full : ∀ i : Fin 5, (∃ w, u w=i) ∨ ∃ j, j≠h ∧ j≠k ∧ base j=i)
    (C : Guard) (row : C∈rows) (s : Nat)
    (seed : fits s fun r c => bad C (squareInput h k u base (r,c))) : term s=true := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp row
  have avoid (r c : Fin 3) (mem : holds s r c) (j : Fin 4) : squareInput h k u base (r,c) j≠i := by
    intro present
    apply seed r c mem
    apply (lin_clause_sat' _ _).mpr
    exact ⟨((i,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,by simp [assignment,present]⟩
  rcases full i with ⟨w,uw⟩|⟨j,jh,jk,bj⟩
  · apply term_of_missing s w
    intro r c mem
    constructor
    · rintro rfl
      exact avoid _ _ mem h (by simp [squareInput,uw])
    · rintro rfl
      exact avoid _ _ mem k (by simp [squareInput,Ne.symm ne,uw])
  · apply term_of_missing s 0
    intro r c mem
    exact (avoid _ _ mem j (by simp [squareInput,jh,jk,bj])).elim

theorem square_flag_row (h k : Fin 4) (u : Fin 3 → Fin 5) (inj : Function.Injective u) (base : Input)
    (r c : Fin 3) : holds 448 r c ↔ test {(u 2,h)} (squareInput h k u base (r,c)) := by
  rw [flag_row,on_singleton]
  simp [assignment,squareInput,inj.eq_iff]

theorem square_flag_column (h k : Fin 4) (ne : h≠k) (u : Fin 3 → Fin 5) (inj : Function.Injective u)
    (base : Input) (r c : Fin 3) : holds 292 r c ↔ test {(u 2,k)} (squareInput h k u base (r,c)) := by
  rw [flag_column,on_singleton]
  simp [assignment,squareInput,Ne.symm ne,inj.eq_iff]

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.AffineSquare

theorem three_orders {X : Type} {l : List X} (a b c : X) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (perm : l.Perm [a,b,c]) :
    l=[a,b,c] ∨ l=[a,c,b] ∨ l=[b,a,c] ∨ l=[b,c,a] ∨ l=[c,a,b] ∨ l=[c,b,a] := by
  have size := perm.length_eq
  have ma : a∈l := perm.mem_iff.mpr (by simp)
  have mb : b∈l := perm.mem_iff.mpr (by simp)
  have mc : c∈l := perm.mem_iff.mpr (by simp)
  cases l with
  | nil => simp at size
  | cons x xs =>
    cases xs with
    | nil => simp at size
    | cons y ys =>
      cases ys with
      | nil => simp at size
      | cons z zs =>
        have nil : zs=[] := List.length_eq_zero_iff.mp (by simpa using size)
        subst zs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb mc
        grind

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

section Restriction

variable {X : Type} (atPoint : X → Input)

def relativeAvail (gs : List Guard) (C : Guard) : Prop :=
  ∃ A, Reg gs A ∧ ∀ x, bad C (atPoint x) → bad A (atPoint x)

inductive DomainProgram : List (Finset Var) → List Guard → Prop
  | nil : DomainProgram [] []
  | query {fs gs} {A B G : Guard} (f : Finset Var) (prev : DomainProgram fs gs)
    (l : Reg gs A) (r : Reg gs B)
    (one : ∀ x, bad G (atPoint x) → test f (atPoint x) → bad A (atPoint x))
    (zero : ∀ x, bad G (atPoint x) → ¬test f (atPoint x) → bad B (atPoint x)) :
    DomainProgram (f::fs) (G::gs)

def varies (f : Finset Var) : Prop := (∃ x, test f (atPoint x)) ∧ ∃ x, ¬test f (atPoint x)

private theorem extendRelative {gs C G} (h : relativeAvail atPoint gs C) : relativeAvail atPoint (G::gs) C := by
  obtain ⟨A,ra,yes⟩ := h
  exact ⟨A,ra.elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)),yes⟩

end Restriction

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

variable {X : Type} (atPoint : X → Input)

theorem restrict_selected (keep : Finset Var → Bool) {fs gs} (pg : ProgramOn fs gs)
    (const : ∀ f∈fs, keep f=false → ¬varies atPoint f) :
    ∃ hs, DomainProgram atPoint (fs.filter keep) hs ∧
      ∀ C, Reg gs C → relativeAvail atPoint hs C := by
  classical
  induction pg with
  | nil =>
    refine ⟨[], by simpa using DomainProgram.nil (atPoint:=atPoint),?_⟩
    intro C r
    exact ⟨C,r,fun _ z => z⟩
  | @query fs gs A B G f pg la rb one zero ih =>
    obtain ⟨hs,prev,old⟩ := ih (fun q mq => const q (List.mem_cons_of_mem _ mq))
    obtain ⟨L,lreg,left⟩ := old A la
    obtain ⟨R,rreg,right⟩ := old B rb
    by_cases change : keep f=true
    · have new : DomainProgram atPoint (f :: fs.filter keep) (G :: hs) :=
        .query f prev lreg rreg (fun x bx bit => left x (one _ bx bit))
          (fun x bx bit => right x (zero _ bx bit))
      refine ⟨G::hs,by simpa [change] using new,?_⟩
      rintro C (raw|mem)
      · exact ⟨C,Or.inl raw,fun _ hx => hx⟩
      · rcases List.mem_cons.mp mem with rfl|prevG
        · exact ⟨_,Or.inr (List.mem_cons_self ..),fun _ hx => hx⟩
        · exact extendRelative atPoint (old C (Or.inr prevG))
    · refine ⟨hs,by simpa [change] using prev,?_⟩
      rintro C (raw|mem)
      · exact ⟨C,Or.inl raw,fun _ hx => hx⟩
      · rcases List.mem_cons.mp mem with rfl|prevG
        · by_cases yes : ∃ x, test f (atPoint x)
          · have all : ∀ x,test f (atPoint x) := by
              intro x
              by_contra miss
              exact const f (List.mem_cons_self ..) (Bool.eq_false_iff.mpr change) ⟨yes,x,miss⟩
            exact ⟨L,lreg,fun x b => left x (one _ b (all x))⟩
          · exact ⟨R,rreg,fun x b => right x (zero _ b (fun q => yes ⟨x,q⟩))⟩
        · exact old C (Or.inr prevG)

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.AffineSquare

abbrev Pred := Fin 3 → Fin 3 → Prop

theorem fits_zero (P : Pred) : fits 0 P := by simp [fits,holds]

theorem fits_or {s t : Nat} {P : Pred} (a : fits s P) (b : fits t P) : fits (s ||| t) P := by
  intro r c h
  simp only [holds,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a r c) (b r c)

private theorem pickThree (s : Nat) (P Q : Pred) (cover : term s=true ∨ fits s P ∨ fits s Q) :
    ∃ i∈([0,1,2] : List Nat), (i != 0 || term s)=true ∧
      fits (if i==1 then s else 0) P ∧ fits (if i==2 then s else 0) Q := by
  rcases cover with terminal|p|q
  · exact ⟨0,by decide,by simp [terminal],by simpa using fits_zero P,by simpa using fits_zero Q⟩
  · exact ⟨1,by decide,by simp,by simpa using p,by simpa using fits_zero Q⟩
  · exact ⟨2,by decide,by simp,by simpa using fits_zero P,by simpa using q⟩

private theorem pickTwo (s : Nat) (Q : Pred) (cover : term s=true ∨ fits s Q) :
    ∃ use∈([false,true] : List Bool), leafOrPass s use=true ∧ fits (if use then s else 0) Q := by
  rcases cover with terminal|q
  · exact ⟨false,by decide,by simp [leafOrPass,terminal],by simpa using fits_zero Q⟩
  · exact ⟨true,by decide,by simp [leafOrPass],by simpa using q⟩

theorem three_semantics (q0 q1 q2 : Nat) (P Q : Pred)
    (firstOn : term q0=true ∨ fits q0 P ∨ fits q0 Q)
    (firstOff : term (511 ^^^ q0)=true ∨ fits (511 ^^^ q0) P ∨ fits (511 ^^^ q0) Q)
    (closeP : ∀ s, fits s P → fits (lookup s) P)
    (closeQ : ∀ s, fits s Q → fits (lookup s) Q)
    (middle : ∀ a, fits a P →
      (term (a &&& q1)=true ∨ fits (a &&& q1) Q) ∧
      (term (a &&& (511 ^^^ q1))=true ∨ fits (a &&& (511 ^^^ q1)) Q))
    (last : ∀ b, fits b Q → term (b &&& q2)=true ∧ term (b &&& (511 ^^^ q2))=true) :
    three q0 q1 q2=true := by
  obtain ⟨x,mx,okx,px,qx⟩ := pickThree q0 P Q firstOn
  obtain ⟨y,my,oky,py,qy⟩ := pickThree (511 ^^^ q0) P Q firstOff
  let g1 := (if x==1 then q0 else 0) ||| (if y==1 then 511 ^^^ q0 else 0)
  let g2 := (if x==2 then q0 else 0) ||| (if y==2 then 511 ^^^ q0 else 0)
  have p : fits g1 P := fits_or px py
  have q : fits g2 Q := fits_or qx qy
  obtain ⟨left,right⟩ := middle _ (closeP _ p)
  obtain ⟨u,mu,lu,qu⟩ := pickTwo _ Q left
  obtain ⟨v,mv,lv,qv⟩ := pickTwo _ Q right
  have answer := last _ (closeQ _ (fits_or (fits_or q qu) qv))
  simp only [three,List.any_eq_true]
  refine ⟨x,mx,y,my,?_⟩
  change ((x != 0 || term q0) && (y != 0 || term (511 ^^^ q0)) && two g1 g2 q1 q2)=true
  rw [okx,oky]
  simp only [Bool.true_and,two,List.any_eq_true]
  refine ⟨u,mu,v,mv,?_⟩
  simpa only [Bool.and_eq_true] using And.intro (And.intro lu lv) answer

end PEqualNP.Outside.Astra178.AffineSquare

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity AffineSquare

theorem domain_three_table {pts : Fin 3 × Fin 3 → Input}
    {f0 f1 f2 : Finset Var} {gs : List Guard} (pg : DomainProgram pts [f0,f1,f2] gs)
    (start : ∃ C, Reg gs C ∧ ∀ x, bad C (pts x))
    (q0 q1 q2 : Nat)
    (bit0 : ∀ r c, holds q0 r c ↔ test f0 (pts (r,c)))
    (bit1 : ∀ r c, holds q1 r c ↔ test f1 (pts (r,c)))
    (bit2 : ∀ r c, holds q2 r c ↔ test f2 (pts (r,c)))
    (negative0 : ∀ r c, holds (511 ^^^ q0) r c → ¬test f0 (pts (r,c)))
    (closed : ∀ C s, fits s (fun r c => bad C (pts (r,c))) →
      fits (lookup s) (fun r c => bad C (pts (r,c))))
    (raw : ∀ C∈rows, ∀ s, fits s (fun r c => bad C (pts (r,c))) → term s=true) :
    three q0 q1 q2=true := by
  classical
  cases pg with
  | @query _ _ A0 B0 G0 _ tail0 ra0 rb0 yes0 no0 =>
    cases tail0 with
    | @query _ _ A1 B1 G1 _ tail1 ra1 rb1 yes1 no1 =>
      cases tail1 with
      | @query _ _ A2 B2 G2 _ tail2 ra2 rb2 yes2 no2 =>
        cases tail2
        let P (C : Guard) (r c : Fin 3) := bad C (pts (r,c))
        have one {C : Guard} {s} (r : Reg [G2] C) (m : fits s (P C)) :
            term s=true ∨ fits s (P G2) := by
          rcases r with row|mem
          · exact Or.inl (raw _ row _ m)
          · have eq : C=G2 := List.mem_singleton.mp mem
            exact Or.inr (eq ▸ m)
        have two {C : Guard} {s} (r : Reg [G1,G2] C) (m : fits s (P C)) :
            term s=true ∨ fits s (P G1) ∨ fits s (P G2) := by
          rcases r with row|mem
          · exact Or.inl (raw _ row _ m)
          · rcases List.mem_cons.mp mem with e|rest
            · exact Or.inr (Or.inl (e ▸ m))
            · have eq : C=G2 := List.mem_singleton.mp rest
              exact Or.inr (Or.inr (eq ▸ m))
        obtain ⟨C,reg,full⟩ := start
        have first (s : Nat) (direction :
            (∀ r c, holds s r c → test f0 (pts (r,c))) ∨
            (∀ r c, holds s r c → ¬test f0 (pts (r,c)))) :
            term s=true ∨ fits s (P G1) ∨ fits s (P G2) := by
          rcases reg with row|mem
          · exact Or.inl (raw _ row _ (fun r c _ => full _))
          · rcases List.mem_cons.mp mem with eq|old
            · subst C
              rcases direction with pos|neg
              · exact two ra0 (fun r c m => yes0 _ (full _) (pos _ _ m))
              · exact two rb0 (fun r c m => no0 _ (full _) (neg _ _ m))
            · exact two (Or.inr old) (fun r c _ => full _)
        apply three_semantics _ _ _ (P G1) (P G2) (first _ (Or.inl (fun r c => (bit0 r c).mp)))
          (first _ (Or.inr negative0)) (closed G1) (closed G2)
        · intro s m
          exact ⟨one ra1 (fits_on m (fun r c b h => yes1 _ b ((bit1 r c).mp h))),
            one rb1 (fits_off m (fun r c b h => no1 _ b (fun yes => h ((bit1 r c).mpr yes))))⟩
        · intro s m
          exact ⟨raw _ (ra2.resolve_right (by simp)) _ (fits_on m (fun r c b h => yes2 _ b ((bit2 r c).mp h))),
            raw _ (rb2.resolve_right (by simp)) _ (fits_off m (fun r c b h => no2 _ b (fun yes => h ((bit2 r c).mpr yes))))⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity AffineSquare

theorem no_square_program (h k : Fin 4) (ne : h≠k) (u : Fin 3 → Fin 5) (inj : Function.Injective u)
    (base : Input) (full : ∀ i : Fin 5, (∃ w,u w=i) ∨ ∃ j, j≠h ∧ j≠k ∧ base j=i)
    (f : Finset Var) (heavy : f.card≠1) (fs : List (Finset Var)) (gs : List Guard)
    (perm : fs.Perm [f,{(u 2,h)},{(u 2,k)}])
    (pg : DomainProgram (squareInput h k u base) fs gs)
    (start : ∃ C, Reg gs C ∧ ∀ x, bad C (squareInput h k u base x)) : False := by
  let pts := squareInput h k u base
  obtain ⟨q,bit⟩ := square_test h k u base f
  have bitH := square_flag_row h k u inj base
  have bitK := square_flag_column h k ne u inj base
  let Bits (p : Finset Var) (n : Nat) := ∀ r c : Fin 3, holds n r c ↔ test p (pts (r,c))
  have check (x y z : Finset Var) (q0 q1 q2 : Nat) (eq : fs=[x,y,z])
      (bx : Bits x q0) (by_ : Bits y q1) (bz : Bits z q2) : three q0 q1 q2=true := by
    have off (r c : Fin 3) (m : holds (511 ^^^ q0) r c) : ¬test x (pts (r,c)) := by
      intro pos
      have on := (bx r c).mpr pos
      have fullMask : ∀ r c : Fin 3, holds 511 r c := by unfold holds; decide
      have basebit := fullMask r c
      simp only [holds] at basebit on m
      simp [Nat.testBit_xor,basebit,on] at m
    exact domain_three_table (pts:=pts) (eq ▸ pg) start q0 q1 q2 bx by_ bz off
      (square_guard h k u base) (square_raw_terminal h k ne u base full)
  have notH : f≠{(u 2,h)} := by intro e; apply heavy; simp [e]
  have notK : f≠{(u 2,k)} := by intro e; apply heavy; simp [e]
  have diff : ({(u 2,h)} : Finset Var)≠{(u 2,k)} := by simp [ne]
  have cannot := Bool.eq_false_iff.mp (no_three_gate_tables q)
  apply cannot
  simp only [viable,Bool.or_eq_true]
  rcases three_orders f {(u 2,h)} {(u 2,k)} notH notK diff perm with e|e|e|e|e|e
  · have := check _ _ _ _ _ _ e bit bitH bitK
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl this)))))
  · have := check _ _ _ _ _ _ e bit bitK bitH
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))
  · have := check _ _ _ _ _ _ e bitH bit bitK
    exact (Or.inl (Or.inl (Or.inl (Or.inr this))))
  · have := check _ _ _ _ _ _ e bitH bitK bit
    exact (Or.inl (Or.inr this))
  · have := check _ _ _ _ _ _ e bitK bit bitH
    exact (Or.inl (Or.inl (Or.inr this)))
  · have := check _ _ _ _ _ _ e bitK bitH bit
    exact (Or.inr this)

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.LocalPair

def names (a b : Fin 2 → Fin 5) (q : Fin 2 → Fin 2 → Bool) (z : Bool) : Finset (Fin 5) :=
  Finset.univ.filter fun bird => ∃ i j, q i j=z ∧ (a i=bird ∨ b j=bird)

private theorem three_mem {T : Finset (Fin 5)} {x y z : Fin 5}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (hx : x∈T) (hy : y∈T) (hz : z∈T) : 3≤T.card := by
  have sub : ({x,y,z} : Finset (Fin 5))⊆T := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have h := Finset.card_le_card sub
  simpa [xy,xz,yz] using h

private theorem outside (a b : Fin 2 → Fin 5) (ha : a 0≠a 1) (hb : b 0≠b 1)
    (diff : ¬((a 0=b 0 ∧ a 1=b 1) ∨ (a 0=b 1 ∧ a 1=b 0))) :
    ∃ k, a k≠b 0 ∧ a k≠b 1 := by
  by_cases i : a 0=b 0
  · exact ⟨1,fun h => ha (i.trans h.symm),fun h => diff (Or.inl ⟨i,h⟩)⟩
  by_cases j : a 0=b 1
  · exact ⟨1,fun h => diff (Or.inr ⟨j,h⟩),fun h => ha (j.trans h.symm)⟩
  exact ⟨0,i,j⟩

theorem different_pair_fiber (a b : Fin 2 → Fin 5) (A B : Fin 2 → Bool)
    (ha : a 0≠a 1) (hb : b 0≠b 1)
    (diff : ¬((a 0=b 0 ∧ a 1=b 1) ∨ (a 0=b 1 ∧ a 1=b 0))) :
    ∃ z : Bool, 3 ≤ (names a b (fun i j => xor (A i) (B j)) z).card := by
  obtain ⟨i,hi0,hi1⟩ := outside a b ha hb diff
  have rev : ¬((b 0=a 0 ∧ b 1=a 1) ∨ (b 0=a 1 ∧ b 1=a 0)) := by
    rintro (⟨p,q⟩|⟨p,q⟩)
    · exact diff (Or.inl ⟨p.symm,q.symm⟩)
    · exact diff (Or.inr ⟨q.symm,p.symm⟩)
  obtain ⟨j,hj0,hj1⟩ := outside b a hb ha rev
  let T (z : Bool) := names a b (fun i j => xor (A i) (B j)) z
  have mem (x y : Fin 2) (z : Bool) (e : xor (A x) (B y)=z) :
      a x∈T z ∧ b y∈T z := by
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,e,Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,e,Or.inr rfl⟩
  by_cases hA : A 0=A 1
  · let z := xor (A 0) (B j)
    have l := mem 0 j z rfl
    have r := mem 1 j z (by simp [z,hA])
    exact ⟨z,three_mem ha hj0.symm hj1.symm l.1 r.1 l.2⟩
  by_cases hB : B 0=B 1
  · let z := xor (A i) (B 0)
    have l := mem i 0 z rfl
    have r := mem i 1 z (by simp [z,hB])
    exact ⟨z,three_mem hb hi0.symm hi1.symm l.2 r.2 l.1⟩
  let z := xor (A 0) (B 0)
  have flip : ∀ (p q r s : Bool), p≠q → r≠s → xor q s=xor p r := by decide
  have m0 := mem 0 0 z rfl
  have m1 := mem 1 1 z (flip _ _ _ _ hA hB)
  have mj : b j∈T z := by fin_cases j <;> first | exact m0.2 | exact m1.2
  exact ⟨z,three_mem ha hj0.symm hj1.symm m0.1 m1.1 mj⟩

end PEqualNP.Outside.Astra178.LocalPair

namespace PEqualNP.Outside.Astra178.MissingPath4

theorem common_free_pair (S f : Finset Var) (h k : Fin 4) (ne : h≠k)
    (a b : Fin 2 → Fin 5) (ha : a 0≠a 1) (hb : b 0≠b 1)
    (freeH : ∀ i, a i∈freeAt S h) (freeK : ∀ i, b i∈freeAt S k)
    (no : ¬badFiber S f ∅) :
    (a 0=b 0 ∧ a 1=b 1) ∨ (a 0=b 1 ∧ a 1=b 0) := by
  by_contra different
  let A (i : Fin 2) := (atCode f ∅ h (a i)).1
  let B (i : Fin 2) := (atCode f ∅ k (b i)).1
  obtain ⟨z,hz⟩ := LocalPair.different_pair_fiber a b A B ha hb different
  let T := LocalPair.names a b (fun i j => xor (A i) (B j)) z
  have count3 : ∀ t : Finset (Fin 5), 3≤t.card →
      ∃ x∈t, ∃ y∈t, ∃ w∈t, x≠y ∧ x≠w ∧ y≠w := by decide
  obtain ⟨r,hr,s,hs,t,ht,rs,rt,st⟩ := count3 T hz
  apply no
  apply two_hole_fiber S f ∅ h k ne (z,false) r s t rs rt st
  intro w which
  have hw : w∈T := by rcases which with rfl|rfl|rfl <;> assumption
  obtain ⟨i,j,bit,side⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨_,freeH i,_,freeK j,side,Prod.ext bit ?_⟩
  simp [sumCode,atCode,birdBit,answerOn]

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.MissingPath4

theorem free_at_most_two (S f : Finset Var) (no : ¬badFiber S f ∅) (h : Fin 4) :
    (freeAt S h).card≤2 := by
  let b (i : Fin 5) := (atCode f ∅ h i).1
  have inj : Set.InjOn b (↑(freeAt S h) : Set (Fin 5)) := by
    intro i hi j hj eq
    by_contra ne
    apply no (duplicate_at_hole S f ∅ h i j ne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ?_)
    apply Prod.ext eq
    simp [atCode,birdBit,answerOn]
  have upper := Finset.card_le_univ ((freeAt S h).image b)
  rw [Finset.card_image_of_injOn inj] at upper
  exact upper

private theorem choose_two_full : ∀ a b c d : Fin 3,
    6≤a.val+b.val+c.val+d.val → ∃ h k : Fin 4, h≠k ∧
      (if h=0 then a else if h=1 then b else if h=2 then c else d)=2 ∧
      (if k=0 then a else if k=1 then b else if k=2 then c else d)=2 := by decide

theorem two_common_pairs (S f : Finset Var) (small : S.card≤14) (no : ¬badFiber S f ∅) :
    12≤S.card ∧ ∃ h k : Fin 4, h≠k ∧ ∃ a b : Fin 5, a≠b ∧
      freeAt S h={a,b} ∧ freeAt S k={a,b} := by
  let n (h : Fin 4) : Fin 3 := ⟨(freeAt S h).card, by have := free_at_most_two S f no h; omega⟩
  have total := free_count S
  simp only [Fin.sum_univ_succ] at total
  simp at total
  have sizes : 6≤(n 0).val+(n 1).val+(n 2).val+(n 3).val := by dsimp [n]; omega
  obtain ⟨h,k,ne,hh,hk⟩ := choose_two_full (n 0) (n 1) (n 2) (n 3) sizes
  have rep (o : Fin 4) : (if o=0 then n 0 else if o=1 then n 1 else if o=2 then n 2 else n 3)=n o := by
    fin_cases o <;> rfl
  rw [rep] at hh hk
  have hc : (freeAt S h).card=2 := congrArg Fin.val hh
  have kc : (freeAt S k).card=2 := congrArg Fin.val hk
  obtain ⟨a,b,ab,eh⟩ := Finset.card_eq_two.mp hc
  obtain ⟨c,d,cd,ek⟩ := Finset.card_eq_two.mp kc
  let A (i : Fin 2) := if i=0 then a else b
  let B (i : Fin 2) := if i=0 then c else d
  have fh (i) : A i∈freeAt S h := by rw [eh]; fin_cases i <;> simp [A]
  have fk (i) : B i∈freeAt S k := by rw [ek]; fin_cases i <;> simp [B]
  have same := common_free_pair S f h k ne A B ab cd fh fk no
  change (a=c ∧ b=d) ∨ (a=d ∧ b=c) at same
  have lim (i : Fin 4) := free_at_most_two S f no i
  refine ⟨by have := lim 0; have := lim 1; have := lim 2; have := lim 3; omega,h,k,ne,a,b,ab,eh,?_⟩
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ek
  · simpa [Finset.pair_comm] using ek

end PEqualNP.Outside.Astra178.MissingPath4

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

theorem mem_unitCells (fs : List (Finset Var)) (v : Var) : v∈unitCells fs ↔ ({v} : Finset Var)∈fs := by
  constructor
  · intro m
    obtain ⟨f,mf,mv⟩ := Finset.mem_biUnion.mp m
    obtain ⟨mem,one⟩ := List.mem_filter.mp (List.mem_toFinset.mp mf)
    obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (of_decide_eq_true one)
    simpa [Finset.mem_singleton.mp mv] using mem
  · exact fun mem => Finset.mem_biUnion.mpr
      ⟨{v},List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,by simp⟩),Finset.mem_singleton_self _⟩

def repeatedCells (fs : List (Finset Var)) : Finset Var :=
  Finset.univ.filter fun v => 2≤fs.count ({v} : Finset Var)

theorem repeated_cost (fs : List (Finset Var)) :
    (unitCells fs).card+(repeatedCells fs).card+(otherForms fs).length≤fs.length := by
  classical
  have totals (l : List (Finset Var)) :
      (∑ v : Var, l.count ({v} : Finset Var))+(otherForms l).length=l.length := by
    induction l with
    | nil => simp [otherForms]
    | cons f l ih =>
      have count (v : Var) : (f::l).count {v}=l.count {v}+(if f={v} then 1 else 0) := by
        by_cases same : f={v}
        · subst f; simp
        · simp [List.count_cons,same,Ne.symm same]
      simp only [count,Finset.sum_add_distrib]
      by_cases one : f.card=1
      · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp one
        simpa [otherForms,add_assoc,add_comm,add_left_comm] using congrArg Nat.succ ih
      · have absent (v : Var) : f≠{v} := by rintro rfl; simp at one
        simpa [otherForms,one,absent,add_assoc,add_comm,add_left_comm] using congrArg Nat.succ ih
  have budget := totals fs
  have lower : (unitCells fs).card+(repeatedCells fs).card ≤ ∑ v : Var, fs.count ({v} : Finset Var) := by
    have countcard (S : Finset Var) : S.card=∑ v : Var, if v∈S then 1 else 0 := by
      rw [←Finset.card_filter]; simp
    rw [countcard (unitCells fs),countcard (repeatedCells fs),←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    by_cases mem : ({v} : Finset Var)∈fs
    · have pos : 0<fs.count {v} := List.count_pos_iff.mpr mem
      by_cases two : 2≤fs.count {v} <;> simp [mem_unitCells,mem,repeatedCells,two] <;> omega
    · have zero : fs.count {v}=0 := List.count_eq_zero.mpr mem
      simp [mem_unitCells,mem,repeatedCells,zero]
  omega

theorem choose_single_bird {fs : List (Finset Var)} (a b : Fin 5)
    (cover : 12≤(unitCells fs).card) (budget : fs.length≤14+(otherForms fs).length) :
    ∃ c : Fin 5, c≠a ∧ c≠b ∧ ∀ h : Fin 4, fs.count ({(c,h)} : Finset Var)≤1 := by
  have pay := repeated_cost fs
  let R := (repeatedCells fs).image Prod.fst
  have rows : R.card≤(repeatedCells fs).card := Finset.card_image_le
  have pairs : ({a,b} : Finset (Fin 5)).card≤2 := by by_cases eq : a=b <;> simp [eq]
  have all := Finset.card_union_le ({a,b} : Finset (Fin 5)) R
  have small : (({a,b} : Finset (Fin 5))∪R).card<5 := by omega
  have unused : ∃ c : Fin 5, c∉({a,b} : Finset (Fin 5))∪R := by
    by_contra! no
    have eq : ({a,b} : Finset (Fin 5))∪R=Finset.univ := Finset.eq_univ_of_forall no
    simp [eq] at small
  obtain ⟨c,hc⟩ := unused
  rw [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hc
  refine ⟨c,fun e => hc (Or.inl (Or.inl e)),fun e => hc (Or.inl (Or.inr e)),?_⟩
  intro h
  by_contra! many
  apply hc (Or.inr (Finset.mem_image.mpr ⟨(c,h),Finset.mem_filter.mpr ⟨Finset.mem_univ _,many⟩,rfl⟩))

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

def keepSquare (x y : Var) (q : Finset Var) : Bool := decide (q.card≠1 ∨ q={x} ∨ q={y})

theorem keep_square_perm (fs : List (Finset Var)) (x y : Var) (ne : x≠y) (f : Finset Var)
    (other : otherForms fs=[f]) (nx : fs.count {x}=1) (ny : fs.count {y}=1) :
    (fs.filter (keepSquare x y)).Perm [f,{x},{y}] := by
  have fmem : f∈otherForms fs := by simp [other]
  have heavy : f.card≠1 := of_decide_eq_true (List.mem_filter.mp fmem).2
  have fx : f≠{x} := by rintro rfl; simp at heavy
  have fy : f≠{y} := by rintro rfl; simp at heavy
  have xy : ({x} : Finset Var)≠{y} := by simp [ne]
  apply List.perm_iff_count.mpr
  intro q
  by_cases pq : keepSquare x y q=true
  · rw [List.count_filter pq]
    have cases : q.card≠1 ∨ q={x} ∨ q={y} := of_decide_eq_true pq
    rcases cases with nh|rfl|rfl
    · have equal : fs.count q=[f].count q := by
        rw [←other]
        exact (List.count_filter (p:=fun v : Finset Var => decide (v.card≠1)) (by simp [nh])).symm
      by_cases eq : q=f
      · subst q
        simpa [List.count_cons,fx,fy,Ne.symm fx,Ne.symm fy] using equal
      · have qx : q≠{x} := by rintro rfl; simp at nh
        have qy : q≠{y} := by rintro rfl; simp at nh
        simpa [List.count_cons,eq,Ne.symm eq,qx,Ne.symm qx,qy,Ne.symm qy] using equal
    · simpa [List.count_cons,fx,Ne.symm fx,xy,Ne.symm xy] using nx
    · simpa [List.count_cons,fy,Ne.symm fy,xy,Ne.symm xy] using ny
  · have missing : q∉fs.filter (keepSquare x y) := fun m => pq (List.mem_filter.mp m).2
    rw [List.count_eq_zero.mpr missing,eq_comm,List.count_eq_zero]
    intro m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    apply pq
    rcases m with rfl|rfl|rfl <;> simp [keepSquare,heavy]

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity

theorem fixed_outside_square (fs : List (Finset Var)) (h k : Fin 4) (ne : h≠k)
    (u : Fin 3 → Fin 5) (base : Input)
    (free : ∀ i : Fin 3, i≠2 → (u i,h)∉unitCells fs ∧ (u i,k)∉unitCells fs) :
    ∀ q∈fs, keepSquare (u 2,h) (u 2,k) q=false → ¬varies (squareInput h k u base) q := by
  intro q mq dropped
  by_cases size : q.card=1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp size
    have mem := (mem_unitCells fs v).mpr mq
    have xh : v≠(u 2,h) := by intro e; simp [e,keepSquare] at dropped
    have xk : v≠(u 2,k) := by intro e; simp [e,keepSquare] at dropped
    have outside (j : Fin 4) (eq : v.2=j) (diff : v≠(u 2,j))
        (not_ : ∀ i, i≠2 → (u i,j)∉unitCells fs) : ∀ i, u i≠v.1 := by
      intro i match_
      have same : v=(u i,j) := Prod.ext match_.symm eq
      by_cases special : i=2
      · exact diff (special ▸ same)
      · exact not_ i special (same ▸ mem)
    have constant (p z : Fin 3 × Fin 3) :
        assignment (squareInput h k u base p) v = assignment (squareInput h k u base z) v := by
      by_cases atH : v.2=h
      · have no := outside h atH xh (fun i ex => (free i ex).1)
        simp [assignment,squareInput,atH,no]
      by_cases atK : v.2=k
      · have no := outside k atK xk (fun i ex => (free i ex).2)
        simp [assignment,squareInput,atK,Ne.symm ne,no]
      · simp [assignment,squareInput,atH,atK]
    rintro ⟨⟨p,hit⟩,z,miss⟩
    exact miss ((on_singleton _ v).mpr ((constant p z).symm.trans ((on_singleton _ v).mp hit)))
  · simp [keepSquare,size] at dropped

private def threeName (a b c : Fin 5) (i : Fin 3) : Fin 5 := if i=0 then a else if i=1 then b else c

theorem board_after_restriction (fs : List (Finset Var)) (gs : List Guard) (pg : ProgramOn fs gs)
    (start : ∃ C, Reg gs C ∧ ∀ d : Input, bad C d)
    (f : Finset Var) (only : otherForms fs=[f]) (small : fs.length≤15)
    (no : ¬MissingPath4.badFiber (unitCells fs) f ∅) : False := by
  let S := unitCells fs
  have costs := split_forms_cost fs
  have nf : (otherForms fs).length=1 := by simp [only]
  have hS : S.card≤14 := by dsimp [S]; omega
  obtain ⟨twelve,h,k,ne,a,b,ab,eh,ek⟩ := MissingPath4.two_common_pairs S f hS no
  obtain ⟨c,ca,cb,once⟩ := choose_single_bird a b twelve (by omega)
  let u := threeName a b c
  have injective : Function.Injective u := by
    intro r s e
    fin_cases r <;> fin_cases s <;> simp_all [u,threeName]
  have unused (i : Fin 3) (ex : i≠2) : (u i,h)∉S ∧ (u i,k)∉S := by
    have hfree : u i∈MissingPath4.freeAt S h := by rw [eh]; fin_cases i <;> simp_all [u,threeName]
    have kfree : u i∈MissingPath4.freeAt S k := by rw [ek]; fin_cases i <;> simp_all [u,threeName]
    exact ⟨(Finset.mem_filter.mp hfree).2,(Finset.mem_filter.mp kfree).2⟩
  have occupied (j : Fin 4) (eq : MissingPath4.freeAt S j={a,b}) : fs.count ({(c,j)} : Finset Var)=1 := by
    have out : c∉MissingPath4.freeAt S j := by rw [eq]; simp [ca,cb]
    have cell : (c,j)∈S := by simpa [MissingPath4.freeAt] using out
    have pos := List.count_pos_iff.mpr ((mem_unitCells fs _).mp cell)
    have hi := once j
    omega
  have birds : ∀ a b c : Fin 5, ∃ s t, a≠b → a≠c → b≠c → ∀ i : Fin 5,
      i=a ∨ i=b ∨ i=c ∨ i=s ∨ i=t := by decide
  have holes : ∀ h k : Fin 4, h≠k → ∃ j l, j≠h ∧ j≠k ∧ l≠h ∧ l≠k ∧ l≠j := by decide
  obtain ⟨s,t,all⟩ := birds a b c
  obtain ⟨j,l,jh,jk,lh,lk,lj⟩ := holes h k ne
  let base (o : Fin 4) := if o=j then s else t
  have every (i : Fin 5) : (∃ w,u w=i) ∨ ∃ o, o≠h ∧ o≠k ∧ base o=i := by
    rcases all ab ca.symm cb.symm i with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    · exact Or.inl ⟨2,rfl⟩
    · exact Or.inr ⟨j,jh,jk,by simp [base]⟩
    · exact Or.inr ⟨l,lh,lk,by simp [base,lj]⟩
  let keep := keepSquare (c,h) (c,k)
  have flat := fixed_outside_square fs h k ne u base unused
  obtain ⟨hs,prog,transfer⟩ := restrict_selected (squareInput h k u base) keep pg flat
  obtain ⟨root,reg,always⟩ := start
  obtain ⟨active,good,maps⟩ := transfer root reg
  have perm := keep_square_perm fs (c,h) (c,k) (by simpa using ne) f only (occupied h eh) (occupied k ek)
  have fm : f∈otherForms fs := by simp [only]
  have heavy : f.card≠1 := of_decide_eq_true (List.mem_filter.mp fm).2
  exact no_square_program h k ne u injective base every f heavy _ _ perm prog
      ⟨active,good,fun p => maps p (always _)⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

theorem retained_size_facts {t : List (Action Var)} (ht : Traced raw t) (zero : (∅ : Guard)∈t.map Action.output) :
    85+total t Action.weakCost+(retained t).length≤t.length ∧
    (otherForms (retained t)).length≤total t nonUnit := by
  have ax := (Finset.card_le_card (all_ax ht zero essential)).trans (collect_card_le axSet t)
  rw [raw_card] at ax
  have pay := pay_for_collision_axioms ht zero
  have hc := charge t
  obtain ⟨len,nu⟩ := retained_counts t
  exact ⟨by omega,nu⟩

theorem eliminate_one_retained {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (short : t.length≤102)
    (limit : (otherForms (retained t)).length≤1) (weak : 2≤total t Action.weakCost) : False := by
  let fs := retained t
  obtain ⟨gs,pg,_,av⟩ := compileTracked ht
  obtain ⟨C,reg,miss⟩ := av ∅ zero
  have full (d : Input) : bad C d := miss d (by simp [bad,LinClauseSat])
  have size := (retained_size_facts ht zero).1
  have small : fs.length≤15 := by dsimp [fs]; omega
  have success (d : Input) : ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i := by
    obtain ⟨i,hi⟩ := program_signature pg d C reg
    exact ⟨i,fun x eq => hi x eq (full x)⟩
  have cost := split_forms_cost fs
  by_cases none : otherForms fs=[]
  · have balance := pure_list_cost fs none success
    omega
  · have one : (otherForms fs).length=1 := by
      change (otherForms fs).length≤1 at limit
      have pos := List.length_pos_iff.mpr none
      omega
    obtain ⟨f,only⟩ := List.length_eq_one_iff.mp one
    apply board_after_restriction fs gs pg ⟨C,reg,full⟩ f only small
    intro fiber
    obtain ⟨d,hit⟩ := from_badFiber _ _ _ fiber
    obtain ⟨i,serve⟩ := success d
    obtain ⟨x,h,present,units,equal,_⟩ := hit i
    apply serve x (split_forms_signature fs x d units ?_) h present
    intro q mem
    have eq : q=f := List.mem_singleton.mp (only ▸ mem)
    exact eq ▸ equal

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem variant_true_card (w : Crit) (i : Fin 6) :
    (Finset.univ.filter fun v => variant w i v=true).card≤6 := by
  classical
  let X := Finset.univ.filter fun v => variant w i v=true
  have inj : Set.InjOn Prod.fst (↑X : Set Var) := by
    intro v hv q hq eq
    obtain ⟨p,h⟩ := v
    obtain ⟨r,k⟩ := q
    simp only at eq
    subst r
    have l : birdHole w i p=h := by simpa [variant] using (Finset.mem_filter.mp hv).2
    have r : birdHole w i p=k := by simpa [variant] using (Finset.mem_filter.mp hq).2
    rw [←l,←r]
  have im := Finset.card_image_of_injOn (s:=X) inj
  have bound := Finset.card_le_univ (X.image Prod.fst)
  change (X.image Prod.fst).card≤5 at bound
  change X.card≤6
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

private theorem edge_avoids_small (P : Finset Var) (short : P.card<16) :
    ∃ w, Disjoint (critEdge w) P := by
  by_contra! no
  have low := crit_inventory_sharp P
  simp [no] at low
  omega

theorem double_mask_cover (T : Finset Var) (B : Finset (Finset Var))
    (size : ∀ N∈B, N.card=2)
    (three : ∀ w, Disjoint (critEdge w) T →
      3≤(B.filter fun N => ¬Disjoint (critEdge w) N).card) : 16≤T.card+B.card := by
  classical
  let deg (v : Var) := (B.filter fun N => v∈N).card
  let heavy := Finset.univ.filter fun v => 2≤deg v
  have degSum : ∑ x:Var, deg x=2*B.card := by
    have eq (x : Var) : deg x=∑ N∈B, if x∈N then 1 else 0 := by
      rw [←Finset.sum_filter]
      simp [deg]
    simp only [eq, Finset.sum_comm (s:=Finset.univ) (t:=B)]
    have col (N : Finset Var) (hN : N∈B) : (∑ x:Var, if x∈N then 1 else 0)=2 := by
      rw [←Finset.sum_filter]
      simpa using size N hN
    rw [Finset.sum_congr rfl col]
    simp [Nat.mul_comm]
  have heavyBound : heavy.card≤B.card := by
    have lo := Finset.sum_le_sum (s:=heavy) (f:=fun _ => 2) (g:=deg)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have up := Finset.sum_le_sum_of_subset_of_nonneg (s:=heavy) (t:=Finset.univ) (f:=deg)
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.sum_const,smul_eq_mul] at lo
    omega
  by_contra! short
  obtain ⟨w,avoid⟩ := edge_avoids_small (T∪heavy) (by have := Finset.card_union_le T heavy; omega)
  obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have lt (z : Var) (hz : z∈critEdge w) : deg z<2 := by
    by_contra! ge
    exact Finset.disjoint_left.mp avoid hz
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩))
  have lx := lt x (pair ▸ Finset.mem_insert_self _ _)
  have ly := lt y (pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hit := three w (avoid.mono_right Finset.subset_union_left)
  have sub : (B.filter fun N => ¬Disjoint (critEdge w) N) ⊆
      (B.filter fun N => x∈N) ∪ (B.filter fun N => y∈N) := by
    intro N hN
    obtain ⟨inB,m⟩ := Finset.mem_filter.mp hN
    obtain ⟨z,hz,mem⟩ := Finset.not_disjoint_iff.mp m
    rw [pair] at hz
    rcases Finset.mem_insert.mp hz with rfl|hy
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inB,mem⟩)
    · have eq : z=y := Finset.mem_singleton.mp hy
      subst z
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inB,mem⟩)
  have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change _≤deg x+deg y at cnt
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem six_mask_cover (T : Finset Var) (B : Finset (Finset Var))
    (n : B.card ≤ 6) (size : ∀ N ∈ B, 2 ≤ N.card)
    (noedge : ∀ N ∈ B, ∀ w, ¬critEdge w ⊆ N)
    (trueCap : ∀ w i, (Finset.univ.filter fun v => variant w i v=true).card≤6)
    (cover : ∀ w, Disjoint (critEdge w) T → ∀ i, ∃ N ∈ B,
      (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true) :
    16 ≤ T.card+B.card := by
  classical
  by_cases old : B.card≤4
  · exact four_mask_cover T B old size noedge cover
  by_contra! short
  let U := Finset.univ.filter fun w => Disjoint (critEdge w) T
  let small := B.filter fun N => N.card=2
  let hit (w : Crit) (N : Finset Var) := Finset.univ.filter fun i : Fin 6 =>
    (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true
  let touch (w : Crit) := B.filter fun N => (hit w N).Nonempty
  have cap (w : Crit) (N : Finset Var) (inB : N∈B) : (hit w N).card≤2 := by
    obtain ⟨y,hy,ey⟩ : ∃ y∈N, y∉critEdge w := by
      by_contra! sub
      exact noedge N inB w (Finset.eq_of_subset_of_card_le sub (by
        rw [crit_edge_card]; exact size N inB) ▸ Finset.Subset.rfl)
    exact (Finset.card_le_card (show hit w N ⊆ Finset.univ.filter (fun i => variant w i y=true) from by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2 y hy⟩)).trans
        (variant_outside w y ey)
  have capLarge (w : Crit) (N : Finset Var) (inB : N∈B) (ne : N.card≠2) : (hit w N).card≤1 := by
    by_contra! two
    obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp two
    have sub : N \ critEdge w ⊆ Finset.univ.filter (fun x =>
        x∉critEdge w ∧ variant w i x=true ∧ variant w j x=true) := by
      intro x hx
      obtain ⟨mem,non⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, non, (Finset.mem_filter.mp hi).2.2 x mem,
        (Finset.mem_filter.mp hj).2.2 x mem⟩
    have one := (Finset.card_le_card sub).trans (variant_two_outside w i j ij)
    have add := Finset.card_sdiff_add_card_inter N (critEdge w)
    have sz := size N inB
    have inter := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=N) (s₂:=critEdge w))
      (by have ec := crit_edge_card w; omega)
    exact noedge N inB w (inter ▸ Finset.inter_subset_left)

  have missed (S : Finset (Finset Var)) (sm : (S.biUnion id).card≤B.card) :
      ∃ w, w∈U ∧ ∀ N∈S, hit w N=∅ := by
    obtain ⟨w,dis⟩ := edge_avoids_small (T∪S.biUnion id) (by
      have add := Finset.card_union_le T (S.biUnion id); omega)
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dis.mono_right Finset.subset_union_left⟩,?_⟩
    intro N inS
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨v,ve,vN⟩ := (Finset.mem_filter.mp hi).2.1
    exact Finset.disjoint_left.mp dis ve (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N,inS,vN⟩))
  have sumLow (w : Crit) (hw : w∈U) (S : Finset (Finset Var)) (none : ∀ N∈S, hit w N=∅) :
      6≤(B \ S).card + ((B \ S).filter fun N => N.card=2).card := by
    have inc : (Finset.univ : Finset (Fin 6)) ⊆ (B \ S).biUnion (hit w) := by
      intro i _
      obtain ⟨N,hN,yes⟩ := cover w (Finset.mem_filter.mp hw).2 i
      have m : i∈hit w N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
      have non : N∉S := fun nS => Finset.notMem_empty i (none N nS ▸ m)
      exact Finset.mem_biUnion.mpr ⟨N,Finset.mem_sdiff.mpr ⟨hN,non⟩,m⟩
    have c := (Finset.card_le_card inc).trans Finset.card_biUnion_le
    have ub := Finset.sum_le_sum (s:=B \ S) (f:=fun N => (hit w N).card)
      (g:=fun N => 1 + if N.card=2 then 1 else 0) (fun N h => by
        have inB := (Finset.mem_sdiff.mp h).1
        by_cases b : N.card=2
        · simpa [b] using cap w N inB
        · simpa [b] using capLarge w N inB b)
    rw [Finset.sum_add_distrib, ←Finset.sum_filter] at ub
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at ub
    exact c.trans ub
  let z := min (B.card-3) small.card
  obtain ⟨S,inside,cs⟩ := Finset.exists_subset_card_eq (s:=small) (show z≤small.card from min_le_right ..)
  have union : (S.biUnion id).card≤B.card := by
    have ex : (∑ N∈S, N.card)=∑ _N∈S, 2 := Finset.sum_congr rfl (fun N m => (Finset.mem_filter.mp (inside m)).2)
    have up := Finset.card_biUnion_le (s:=S) (t:=id)
    change (S.biUnion id).card≤∑ N∈S,N.card at up
    rw [ex] at up
    simp only [Finset.sum_const,smul_eq_mul] at up
    dsimp [z] at cs
    omega
  obtain ⟨w,hw,none⟩ := missed S union
  have bound := sumLow w hw S none
  have sub : S⊆B := Finset.Subset.trans inside (Finset.filter_subset _ _)
  have diff : ((B \ S).filter fun N => N.card=2) = small \ S := by ext; simp [small,and_assoc,and_comm,and_left_comm]
  rw [diff,Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset inside] at bound
  have bsz := Finset.card_le_card (show small⊆B from Finset.filter_subset _ _)
  have alternatives : small.card=B.card ∨ (small.card=0 ∧ B.card=6) := by
    dsimp [z] at cs
    omega
  rcases alternatives with full|empty
  · have eq := Finset.eq_of_subset_of_card_le (show small⊆B from Finset.filter_subset _ _) (by omega)
    apply (Nat.not_le_of_gt short) (double_mask_cover T B (fun N h => (Finset.mem_filter.mp (eq ▸ h : N∈small)).2) ?_)
    intro u dis
    let H := B.filter fun N => ¬Disjoint (critEdge u) N
    have inc : (Finset.univ : Finset (Fin 6)) ⊆ H.biUnion (hit u) := by
      intro i _
      obtain ⟨N,inB,hN⟩ := cover u dis i
      exact Finset.mem_biUnion.mpr ⟨N,Finset.mem_filter.mpr ⟨inB,Finset.not_disjoint_iff.mpr hN.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN⟩⟩
    have six := (Finset.card_le_card inc).trans Finset.card_biUnion_le
    have lim := Finset.sum_le_sum (s:=H) (f:=fun N => (hit u N).card) (g:=fun _ => 2)
      (fun N hN => cap u N (Finset.mem_filter.mp hN).1)
    simp only [Finset.sum_const,smul_eq_mul] at lim
    change 3≤H.card
    change 6≤_ at six
    omega
  · obtain ⟨N,hN,_,good⟩ := cover w (Finset.mem_filter.mp hw).2 0
    have nc := (Finset.card_le_card (show N⊆Finset.univ.filter (fun v => variant w 0 v=true) from
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,good v hv⟩)).trans (trueCap w 0)
    obtain ⟨w',hw',none'⟩ := missed {N} (by simpa [empty.2] using nc)
    have up := sumLow w' hw' {N} none'
    have no : ((B \ {N}).filter fun v => v.card=2)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro M hm
      have inSmall : M∈small := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1,
        (Finset.mem_filter.mp hm).2⟩
      exact Finset.notMem_empty _ (Finset.card_eq_zero.mp empty.1 ▸ inSmall)
    rw [no,Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hN)] at up
    simp [empty.2] at up

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem mask_cover_normalize_six (T : Finset Var) (B : Finset (Finset Var))
    (few : (B.filter edgeFree).card ≤6) (size : ∀ N∈B, 2≤N.card)
    (cover : ∀ w, Disjoint (critEdge w) T → ∀ i, ∃ N∈B,
      (∃ x∈critEdge w, x∈N) ∧ ∀ x∈N, variant w i x=true) :
    16 ≤ T.card+B.card := by
  classical
  let B₀ := B.filter edgeFree
  let B₁ := B.filter fun N => ¬edgeFree N
  have edge (N : Finset Var) (bad : ¬edgeFree N) : ∃ w, critEdge w ⊆ N := by
    simpa [edgeFree] using bad
  let wOf (N : Finset Var) := if h : ¬edgeFree N then (edge N h).choose else (0:Crit)
  have sub (N : Finset Var) (bad : ¬edgeFree N) : critEdge (wOf N)⊆N := by
    simpa [wOf,bad] using (edge N bad).choose_spec
  have has (N : Finset Var) : (critEdge (wOf N)).Nonempty :=
    Finset.card_pos.mp (by rw [crit_edge_card]; decide)
  let point (N : Finset Var) := (has N).choose
  let P := B₁.image point
  have bound := six_mask_cover (T∪P) B₀ few (fun N h => size N (Finset.mem_filter.mp h).1)
    (fun N h => (Finset.mem_filter.mp h).2) variant_true_card (by
      intro w dis i
      obtain ⟨N,hN,hit,truth⟩ := cover w (dis.mono_right Finset.subset_union_left) i
      by_cases free : edgeFree N
      · exact ⟨N,Finset.mem_filter.mpr ⟨hN,free⟩,hit,truth⟩
      · have eq := variant_only_full_edge w i (wOf N) (fun x hx => truth x (sub N free hx))
        have on : point N ∈ critEdge w := eq ▸ (has N).choose_spec
        have mem : point N ∈ P := Finset.mem_image.mpr ⟨N,Finset.mem_filter.mpr ⟨hN,free⟩,rfl⟩
        exact (Finset.disjoint_left.mp dis on (Finset.mem_union_right _ mem)).elim)
  have hsize : B₀.card+B₁.card=B.card := Finset.card_filter_add_card_filter_not ..
  have hP : P.card≤B₁.card := Finset.card_image_le
  have hu := Finset.card_union_le T P
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] edges raw critEdge variant negVars maskSet overlap

set_option maxHeartbeats 3000000 in

theorem charge_with_repetitions {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (few : total t Action.weakCost≤total t (rawWeak (edges.image encode))+6) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    101+total t nonUnitStep+total t (noNegWeak K)+total t (fun e => (star K e).card) ≤ t.length+total t (overlap K R T)+T.card := by
  classical
  intro K T R
  let B := collect (maskSet K T) t
  obtain ⟨sizes,multis⟩ := mask_caps (t:=t) K T rfl
  have low := mask_cover_normalize_six T B (by change (B.filter edgeFree).card+total t (rawWeak K)≤total t Action.weakCost at multis; change total t Action.weakCost≤total t (rawWeak K)+6 at few; omega) sizes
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


set_option maxHeartbeats 3000000 in
theorem trace_103_charge {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (few : total t Action.weakCost≤total t (rawWeak (edges.image encode))+6) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    101+total t nonUnitStep+total t (noNegWeak K) ≤ t.length + total t (overlap K R T) := by
  classical
  intro K T R
  let B := collect (maskSet K T) t
  obtain ⟨sizes,multis⟩ := mask_caps (t:=t) K T rfl
  have low := mask_cover_normalize_six T B (by change (B.filter edgeFree).card+total t (rawWeak K)≤total t Action.weakCost at multis; change total t Action.weakCost≤total t (rawWeak K)+6 at few; omega) sizes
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

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem two_color_inventory (T X : Finset Var) (H : Finset Crit)
    (cross : ∀ w, Disjoint (critEdge w) T → w∉H →
      ¬Disjoint (critEdge w) X ∧ ¬Disjoint (critEdge w) Xᶜ) :
    12≤T.card+H.card := by
  classical
  let A := T∪X
  let B := T∪Xᶜ
  let U (Q : Finset Var) := Finset.univ.filter fun w => Disjoint (critEdge w) Q
  have lowA : 16≤A.card+(U A).card := by simpa [U] using crit_inventory_sharp A
  have lowB : 16≤B.card+(U B).card := by simpa [U] using crit_inventory_sharp B
  have sub : U A∪U B ⊆ H := by
    intro w hw
    by_contra missing
    rcases Finset.mem_union.mp hw with a|b
    · have hd := (Finset.mem_filter.mp a).2
      exact (cross w (hd.mono_right Finset.subset_union_left) missing).1 (hd.mono_right Finset.subset_union_right)
    · have hd := (Finset.mem_filter.mp b).2
      exact (cross w (hd.mono_right Finset.subset_union_left) missing).2 (hd.mono_right Finset.subset_union_right)
  have apart : Disjoint (U A) (U B) := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(critEdge w).card by rw [crit_edge_card]; decide)
    by_cases mem : x∈X
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp ha).2 hx (Finset.mem_union_right _ mem)
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hb).2 hx (Finset.mem_union_right _ (Finset.mem_compl.mpr mem))
  have uh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint apart] at uh
  have union : A∪B=Finset.univ := by ext x; simp [A,B]; tauto
  have inter : A∩B=T := by ext x; simp [A,B]; tauto
  have sum := Finset.card_union_add_card_inter A B
  rw [union,inter] at sum
  change 20+T.card=A.card+B.card at sum
  omega

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] raw edges critEdge variant negVars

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

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

attribute [local irreducible] raw edges critEdge variant negVars

private def extraUse (K R : Finset (LinClause Var)) : Action Var → Finset (LinClause Var)
  | .weak C _ => if C∈K ∧ C∈R then {C} else ∅
  | _ => ∅

set_option maxHeartbeats 2000000 in

theorem two_empty_inputs_budget {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output)
    (two : total t Action.weakCost=total t (rawWeak (edges.image encode))+2)
    (zTwo : total t (noNegWeak (edges.image encode))=2) :
    99+total t nonUnitStep≤t.length := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  let H := Finset.univ.filter fun w : Crit => Disjoint (critEdge w) T ∧ encode (critEdge w)∈R
  change total t Action.weakCost=total t (rawWeak K)+2 at two
  change total t (noNegWeak K)=2 at zTwo
  have part := weak_partition K t
  have none : total t (remainingWeak K)=0 := by omega
  have emptyNeg (C D) (key : C∉K) (he : Action.weak C D∈t) : negVars C=∅ := by
    by_contra nw
    have bound := List.le_sum_of_mem (List.mem_map_of_mem (f:=remainingWeak K) he)
    change remainingWeak K (.weak C D)≤total t (remainingWeak K) at bound
    simp [remainingWeak,key,nw,none] at bound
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
    apply edgeOf_injective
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
  omega

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

theorem at_most_three_nonunit {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤102)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+10)
    : total t nonUnitStep≤3 := by
  by_contra! nonzero
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  change 2*total t Action.weakCost≤total t (rawWeak K)+10 at stars
  have partition := weak_partition K t
  have few : total t Action.weakCost≤total t (rawWeak K)+6 := by omega
  have count := trace_103_charge ht zero few
  change 101+total t nonUnitStep+total t (noNegWeak K) ≤ t.length+total t (overlap K R T) at count
  obtain ⟨e,he,has⟩ : ∃ e∈t, overlap K R T e≠0 := by
    by_contra! all
    have nil : total t (overlap K R T)=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact all a ha
    omega
  have get : ∃ w, Disjoint (critEdge w) T ∧ encode (critEdge w)∉R := by
    cases e with
    | ax _ => simp [overlap] at has
    | res _ _ _ => simp [overlap] at has
    | weak C D =>
      by_cases h : C∈K ∧ C∉R ∧ unseenEdge T C
      · obtain ⟨w,e,dis⟩ := h.2.2
        exact ⟨w,dis,e ▸ h.2.1⟩
      · simp [overlap,h] at has
  obtain ⟨w,dis,never⟩ := get
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have need := rows98 edges edges_sub_raw x y ne (critEdge w) pair (crit_edge_mem_edges w)
      (variant w) (variant_on w) raw_no_nonsingleton (variant_sole w) (variant_outside w) ht zero dis never
  change 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K) at need
  have overlapBound (l : List (Action Var)) : total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have per : overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => simp [overlap,rawWeak]
        | res _ _ _ => simp [overlap,rawWeak]
        | weak C D =>
          by_cases key : C∈K <;> by_cases old : C∈R <;> by_cases un : unseenEdge T C <;>
            simp [overlap,rawWeak,key,old,un]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have capped := overlapBound t
  have split : total t Action.weakCost=total t (rawWeak K)+2 := by omega
  have zTwo : total t (noNegWeak K)=2 := by omega
  have stronger := two_empty_inputs_budget ht zero split zTwo
  omega

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

theorem weak_min_when_two {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤102)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+10)
    (nonzero : 2≤total t nonUnitStep) : total t nonUnitStep+3≤total t Action.weakCost := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  change 2*total t Action.weakCost≤total t (rawWeak K)+10 at stars
  have partition := weak_partition K t
  have few : total t Action.weakCost≤total t (rawWeak K)+6 := by omega
  have count := trace_103_charge ht zero few
  change 101+total t nonUnitStep+total t (noNegWeak K) ≤ t.length+total t (overlap K R T) at count
  obtain ⟨e,he,has⟩ : ∃ e∈t, overlap K R T e≠0 := by
    by_contra! all
    have nil : total t (overlap K R T)=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact all a ha
    omega
  have get : ∃ w, Disjoint (critEdge w) T ∧ encode (critEdge w)∉R := by
    cases e with
    | ax _ => simp [overlap] at has
    | res _ _ _ => simp [overlap] at has
    | weak C D =>
      by_cases h : C∈K ∧ C∉R ∧ unseenEdge T C
      · obtain ⟨w,e,dis⟩ := h.2.2
        exact ⟨w,dis,e ▸ h.2.1⟩
      · simp [overlap,h] at has
  obtain ⟨w,dis,never⟩ := get
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have need := rows98 edges edges_sub_raw x y ne (critEdge w) pair (crit_edge_mem_edges w)
      (variant w) (variant_on w) raw_no_nonsingleton (variant_sole w) (variant_outside w) ht zero dis never
  change 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K) at need
  have overlapBound (l : List (Action Var)) : total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have per : overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => simp [overlap,rawWeak]
        | res _ _ _ => simp [overlap,rawWeak]
        | weak C D =>
          by_cases key : C∈K <;> by_cases old : C∈R <;> by_cases un : unseenEdge T C <;>
            simp [overlap,rawWeak,key,old,un]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have capped := overlapBound t
  omega

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.ThreeColor

def sym (code pos : Nat) : Nat := if pos=0 then 0 else (code >>> (3*(pos-1))) &&& 7

def birdB (n overlap j : Nat) : Nat := if j<overlap then j else n+(j-overlap)

def cell (i j a b : Nat) : Nat := (1 <<< (8*i+(a ^^^ b))) ||| (1 <<< (8*j+(a ^^^ b)))

def occRow (n overlap a b i : Nat) : Nat :=
  cell i 0 (sym a i) 0 ||| cell i (birdB n overlap 1) (sym a i) (sym b 1) |||
    cell i (birdB n overlap 2) (sym a i) (sym b 2)

def occ (n overlap a b : Nat) : Nat :=
  occRow n overlap a b 0 ||| occRow n overlap a b 1 ||| occRow n overlap a b 2 |||
    (if n=4 then occRow n overlap a b 3 else 0)

def mask (occ bird : Nat) : Nat := (occ >>> (8*bird)) &&& 255

def color (a : Nat) : Nat :=
  let first := a &&& 9
  let second := (a >>> 1) &&& 9
  let third := (a >>> 2) &&& 9
  if first=0 ∨ third=0 then 0 else if second=0 ∨ first=third then 1 else 2

def named (index j : Nat) : Nat := (0x2351988b463110684219088 >>> (3*(3*index+j))) &&& 7

def witness (overlap a b : Nat) : Nat :=
  (0x60600606000000006066066600600060000000006060000000660000606000000603306060101060060010000000600006160000000000006600000000000000606006060000000060610611001000100000000060600000001100006030000003066030006000600600000060006000666600000000000006000000000000000306603000106060010060006000600061160000000000000600000000000000606006060000000060660666000000600000000060600000000600006060000006033060606060600000600000006000006600000000000066000000000000006060060600000000106106110010001000000000106000000011000060300000060110606030306000006000600010006061000000000000660000000000000000000000060606060000000006060606000066660606666600006666060666660006006030606030060060006000000066660000000000006000000000000000000000000606060600000000060606010000606006066666000060600603363600016060306060300600600010006000166100000000000060000000000000000000000006060606000000000606060600006010060616110000106006063336060660606030306000006000000060000066000000000000660000000000000000000000060606060000000001060601000061110106161100001161060333366060060100000000606306360000006000000000606000000006000030600000060600101060601006006000600000006666000000000000160000000000000060600606000000006066066600600060000000006060000000660000606000006000060000000000306603660060006000000000600000000066000030600000000160606060606006006000100060001661000000000000600000000000000060600606000000006063063600000060000000006060000000060000606000006000060000000000306603660060006000000000600000000066000030600000601006010000000060660666001000600000000060100000001600003060000001066010606000100600000060006000666600000000000061000000000000000000000006060601000000000606060600006060060666660000606003063636600001000000000010660161006000600000000010000000006600003030000000000000060606060000000006060606000066660606666600006666060666660606606000106060010060006000600061160000000000000600000000000000000000000606060600000000060606060000601006061611000010600606333660000600000000006066066600600060000000006000000000660000306000000000000006010601000000000606060600006111060116110000116103063336010660106060001006000000600060006336000000000000310000000000000006060010106060100600600060000000366300000000000016000000000000000006006060606060060060006000000036630000000000006000000000000000060660600060006006000000600060006336000000000000060000000000000000000000060606060000000006060606000066660606666600006666060666660000000006010100000000000106010000006666010166610000666603036366000000000606000000000000060600000000666606066666000066610303663600000000060101010000000001060101000066660101166100001661030363366060060100000000606606660000006000000000606000000006000030600000000000000606060100000000060606060000606006063636000060600306363660600606000000006061061100100010000000006060000000110000603000000000000006060606000000000606060100006060060636360000606006033636000000000606000000000000060600000000666103036666000066660303366600000000060606060000000006060606000066660606666600006666060666660000000006060000000000000606000000006666030366660000666103036636000000000606010100000000060601010000616106066666000061610303363606011060606060600000600060001000306100000000000066000000000000000606606060101060060010000000600006160000000000006600000000000000600001000000000010660161006000600000000010000000006600003030000060000600000000006066066600600060000000006000000000660000306000000000000006060000000000000606000000006661060666660000666603033666000000000601010000000000010601000000666601016661000066660303636600000000060606060000000006060606000066660606666600006666060666660000000006010101000000000106010100006611010166110000666603033366606006060000000030630633003000300000000030600000003300006030000000000000060606060000000003060603000063330306363300003363060333366030060300000000606606660030006000000000603000000036000030600000000000000603060300000000060606060000633306033633000033630306333600000000060303030000000003060303000066660303366300003663030363360000000006060303000000000606030300006363060666660000636303033636000000000603030300000000030603030000663303036633000066660303336600000000060606060000000006060606000066660606666600006666060666669070070900000000709709770070007000000000709000000077000090700000090440909020209001008000300090003189000000000000990000000000000090900909000000009092092800100080000000009090000000180000908000000409904030906090090060009000900097790000000000003900000000000000040990403080109008001000900090009229000000000000390000000000000090900909000000009097097900600090000000009090000000690000909000000904409090707090060090003000900036990000000000009900000000000000907007090000000060920923002000200000000060900000002200009040000009022090904040900300900010008000139800000000000099000000000000000000000009070709000000000709090700009777070979770000779709077779030960904090904009009000900060007997000000000000930000000000000000000000090909090000000009090908000096930909797900009693090849490308109040909040090090008000100029920000000000009300000000000000000000000909090900000000090909090000918309092928000081930909484909077090904040900300900060009000639900000000000099000000000000000000000009070709000000000609090300009223060929230000229309044449909009080000000090940949003000900000000090900000003900008090000001096080209090200900900090006000799700000000000081000000000000009070090700000000709707790070009000000000907000000079000070900000903009030000000040990499009000900000000090300000009900004090000006081090709090700900900080001000299200000000000096000000000000009090090900000000909409490030009000000000909000000039000090900000903009030000000040990499009000900000000090300000009900004090000090600903000000007097077900600090000000009060000000690000409000000209902010906080090060009000900097790000000000001800000000000000000000000909090800000000090909090000969309097979000096930809494990100803000000002099029800900090000000008010000000990000408000000000000009070907000000000709070900009777090779770000779707097779070990706080109008001000900090009229000000000000690000000000000000000000090909090000000009090909000091830909292800008193090948499060090300000000709907990090009000000000906000000099000040900000000000000906090300000000070907090000922309062923000022930409444902099020109030800900300090009000944900000000000018000000000000000109308020909020090090009000300049940000000000008100000000000000060930907090907009009000900030004994000000000000960000000000000007099070609030900900300090009000944900000000000069000000000000000000000009070707000000000709070700009779070779970000799707079779000000000908010300000000080901030000999902029998000099990404989900000000090906030000000009090603000099990707999900009998040499890000000009020203000000000209020300009779020269930000699304049449909009080000000090970979006000900000000090900000006900008090000000000000090909080000000009090909000093930909494900009393080949499090090900000000909209280010008000000000909000000018000090800000000000000909090900000000090909080000939309094949000093930908494900000000090903030000000009090303000099980404999900009999040489990000000009090707000000000909070700009797070779790000979707077979000000000909030300000000090903030000999904049999000099980404998900000000090906030000000009090603000096930707797900009693040449490902209090707090060090001000800016980000000000009900000000000000090770909020209001008000600090006189000000000000990000000000000090100803000000002099029800900090000000008010000000990000408000009060090300000000709907990090009000000000906000000099000040900000000000000909060300000000090906030000999807079999000099990404899900000000090801030000000008090103000099990202999800009999040498990000000009070707000000000709070700009977070799770000779907077799000000000902020300000000020902030000996302029963000077990404449990700709000000006094094400400040000000006090000000440000904000000000000009070709000000000609090400009444060949440000449409044449906009040000000070970779006000900000000090600000006900004090000000000000090609040000000007090709000094440906494400004494040944490000000009040404000000000409040400009779040469940000699404049449000000000909060400000000090906040000969407077979000096940404494900000000090404040000000004090404000099640404996400007799040444990000000009070707000000000709070700009777070779770000779707077779 >>> (4*((overlap-1)*4096+a*64+b))) &&& 15

def leafMask (shape leaf : Nat) : Nat :=
  (0xff0000000000ff0000000000ff0000000000ff0000000000ff0000000000ee0110000000bb0004400000aa0114400000aa0000055000aa0000055000aa0000055000aa0000055000ff0000000000dd0220000000770008800000550228800000ff0000000000cc033000000033000cc0000000033cc00000aa0000055000880220055000220008855000000228855000550000000aa0550000000aa0550000000aa0550000000aa0550000000aa0440110000aa0110004400aa0000114400aa0000000055aa0000000055aa0000000055aa0000000055aa >>> (48*shape+8*leaf)) &&& 255

def blocked (occ index : Nat) : Bool :=
  let p := mask occ (named index 0)
  let q := mask occ (named index 1)
  let r := mask occ (named index 2)
  (p &&& q &&& r != 0) ||
    (List.range 36).all (fun shape => (List.range 6).any (fun leaf =>
      let m := leafMask shape leaf
      m &&& p != 0 && m &&& q != 0 && m &&& r != 0))

def fourBlocked (overlap a b : Nat) : Bool :=
  let o := occ 4 overlap a b
  (List.range 10).any fun i =>
    mask o (named i 0) &&& mask o (named i 1) &&& mask o (named i 2) != 0

def colorBlocked (overlap a b : Nat) : Bool :=
  color a != color b || blocked (occ 3 overlap a b) (witness overlap a b)

set_option maxHeartbeats 8000000 in

private theorem triple_1_0 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (0+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_1 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (8+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_2 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (16+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_3 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (24+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_4 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (32+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_5 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (40+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_6 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (48+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_1_7 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 1 (56+a.val) b.val=true := by decide +kernel

private theorem triple_1_split (k a : Fin 8) (b : Fin 64) : colorBlocked 1 (8*k.val+a.val) b.val=true := by
  fin_cases k
  · exact triple_1_0 a b
  · exact triple_1_1 a b
  · exact triple_1_2 a b
  · exact triple_1_3 a b
  · exact triple_1_4 a b
  · exact triple_1_5 a b
  · exact triple_1_6 a b
  · exact triple_1_7 a b

theorem triple_1 (a b : Fin 64) : colorBlocked 1 a.val b.val=true := by
  let u : Fin 8 := ⟨a.val%8,Nat.mod_lt _ (by decide)⟩
  let k : Fin 8 := ⟨a.val/8,by have := a.isLt; omega⟩
  have eq : a.val=8*k.val+u.val := by dsimp [u,k]; omega
  exact eq ▸ triple_1_split k u b

set_option maxHeartbeats 8000000 in

private theorem triple_2_0 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (0+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_1 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (8+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_2 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (16+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_3 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (24+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_4 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (32+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_5 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (40+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_6 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (48+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_2_7 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 2 (56+a.val) b.val=true := by decide +kernel

private theorem triple_2_split (k a : Fin 8) (b : Fin 64) : colorBlocked 2 (8*k.val+a.val) b.val=true := by
  fin_cases k
  · exact triple_2_0 a b
  · exact triple_2_1 a b
  · exact triple_2_2 a b
  · exact triple_2_3 a b
  · exact triple_2_4 a b
  · exact triple_2_5 a b
  · exact triple_2_6 a b
  · exact triple_2_7 a b

theorem triple_2 (a b : Fin 64) : colorBlocked 2 a.val b.val=true := by
  let u : Fin 8 := ⟨a.val%8,Nat.mod_lt _ (by decide)⟩
  let k : Fin 8 := ⟨a.val/8,by have := a.isLt; omega⟩
  have eq : a.val=8*k.val+u.val := by dsimp [u,k]; omega
  exact eq ▸ triple_2_split k u b

set_option maxHeartbeats 8000000 in

private theorem triple_3_0 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (0+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_1 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (8+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_2 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (16+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_3 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (24+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_4 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (32+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_5 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (40+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_6 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (48+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 8000000 in

private theorem triple_3_7 : ∀ a : Fin 8, ∀ b : Fin 64, colorBlocked 3 (56+a.val) b.val=true := by decide +kernel

private theorem triple_3_split (k a : Fin 8) (b : Fin 64) : colorBlocked 3 (8*k.val+a.val) b.val=true := by
  fin_cases k
  · exact triple_3_0 a b
  · exact triple_3_1 a b
  · exact triple_3_2 a b
  · exact triple_3_3 a b
  · exact triple_3_4 a b
  · exact triple_3_5 a b
  · exact triple_3_6 a b
  · exact triple_3_7 a b

theorem triple_3 (a b : Fin 64) : colorBlocked 3 a.val b.val=true := by
  let u : Fin 8 := ⟨a.val%8,Nat.mod_lt _ (by decide)⟩
  let k : Fin 8 := ⟨a.val/8,by have := a.isLt; omega⟩
  have eq : a.val=8*k.val+u.val := by dsimp [u,k]; omega
  exact eq ▸ triple_3_split k u b

set_option maxHeartbeats 9000000 in

private theorem quad_2_0 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (0+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_1 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (16+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_2 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (32+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_3 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (48+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_4 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (64+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_5 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (80+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_6 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (96+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_7 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (112+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_8 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (128+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_9 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (144+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_10 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (160+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_11 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (176+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_12 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (192+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_13 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (208+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_14 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (224+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_15 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (240+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_16 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (256+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_17 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (272+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_18 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (288+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_19 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (304+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_20 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (320+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_21 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (336+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_22 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (352+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_23 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (368+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_24 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (384+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_25 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (400+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_26 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (416+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_27 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (432+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_28 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (448+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_29 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (464+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_30 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (480+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_2_31 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 2 (496+a.val) b.val=true := by decide +kernel

private theorem quad_2_split (k : Fin 32) (a : Fin 16) (b : Fin 64) : fourBlocked 2 (16*k.val+a.val) b.val=true := by
  fin_cases k
  · exact quad_2_0 a b
  · exact quad_2_1 a b
  · exact quad_2_2 a b
  · exact quad_2_3 a b
  · exact quad_2_4 a b
  · exact quad_2_5 a b
  · exact quad_2_6 a b
  · exact quad_2_7 a b
  · exact quad_2_8 a b
  · exact quad_2_9 a b
  · exact quad_2_10 a b
  · exact quad_2_11 a b
  · exact quad_2_12 a b
  · exact quad_2_13 a b
  · exact quad_2_14 a b
  · exact quad_2_15 a b
  · exact quad_2_16 a b
  · exact quad_2_17 a b
  · exact quad_2_18 a b
  · exact quad_2_19 a b
  · exact quad_2_20 a b
  · exact quad_2_21 a b
  · exact quad_2_22 a b
  · exact quad_2_23 a b
  · exact quad_2_24 a b
  · exact quad_2_25 a b
  · exact quad_2_26 a b
  · exact quad_2_27 a b
  · exact quad_2_28 a b
  · exact quad_2_29 a b
  · exact quad_2_30 a b
  · exact quad_2_31 a b

theorem quad_2 (a : Fin 512) (b : Fin 64) : fourBlocked 2 a.val b.val=true := by
  let u : Fin 16 := ⟨a.val%16,Nat.mod_lt _ (by decide)⟩
  let k : Fin 32 := ⟨a.val/16,by have := a.isLt; omega⟩
  have eq : a.val=16*k.val+u.val := by dsimp [u,k]; omega
  exact eq ▸ quad_2_split k u b

set_option maxHeartbeats 9000000 in

private theorem quad_3_0 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (0+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_1 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (16+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_2 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (32+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_3 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (48+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_4 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (64+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_5 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (80+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_6 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (96+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_7 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (112+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_8 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (128+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_9 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (144+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_10 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (160+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_11 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (176+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_12 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (192+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_13 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (208+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_14 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (224+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_15 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (240+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_16 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (256+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_17 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (272+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_18 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (288+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_19 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (304+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_20 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (320+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_21 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (336+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_22 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (352+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_23 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (368+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_24 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (384+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_25 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (400+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_26 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (416+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_27 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (432+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_28 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (448+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_29 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (464+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_30 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (480+a.val) b.val=true := by decide +kernel

set_option maxHeartbeats 9000000 in

private theorem quad_3_31 : ∀ a : Fin 16, ∀ b : Fin 64, fourBlocked 3 (496+a.val) b.val=true := by decide +kernel

private theorem quad_3_split (k : Fin 32) (a : Fin 16) (b : Fin 64) : fourBlocked 3 (16*k.val+a.val) b.val=true := by
  fin_cases k
  · exact quad_3_0 a b
  · exact quad_3_1 a b
  · exact quad_3_2 a b
  · exact quad_3_3 a b
  · exact quad_3_4 a b
  · exact quad_3_5 a b
  · exact quad_3_6 a b
  · exact quad_3_7 a b
  · exact quad_3_8 a b
  · exact quad_3_9 a b
  · exact quad_3_10 a b
  · exact quad_3_11 a b
  · exact quad_3_12 a b
  · exact quad_3_13 a b
  · exact quad_3_14 a b
  · exact quad_3_15 a b
  · exact quad_3_16 a b
  · exact quad_3_17 a b
  · exact quad_3_18 a b
  · exact quad_3_19 a b
  · exact quad_3_20 a b
  · exact quad_3_21 a b
  · exact quad_3_22 a b
  · exact quad_3_23 a b
  · exact quad_3_24 a b
  · exact quad_3_25 a b
  · exact quad_3_26 a b
  · exact quad_3_27 a b
  · exact quad_3_28 a b
  · exact quad_3_29 a b
  · exact quad_3_30 a b
  · exact quad_3_31 a b

theorem quad_3 (a : Fin 512) (b : Fin 64) : fourBlocked 3 a.val b.val=true := by
  let u : Fin 16 := ⟨a.val%16,Nat.mod_lt _ (by decide)⟩
  let k : Fin 32 := ⟨a.val/16,by have := a.isLt; omega⟩
  have eq : a.val=16*k.val+u.val := by dsimp [u,k]; omega
  exact eq ▸ quad_3_split k u b

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.ThreeColor

private theorem sym_bound (a j : Nat) : sym a j<8 := by
  unfold sym
  split
  · decide
  · exact Nat.lt_succ_of_le Nat.and_le_right

def word (a b i j : Nat) : Fin 8 := ⟨sym a i ^^^ sym b j,by
  have small : ∀ x y : Fin 8, x.val ^^^ y.val<8 := by decide
  exact small ⟨_,sym_bound a i⟩ ⟨_,sym_bound b j⟩⟩

private theorem cell_explained (i j u v bird : Nat) (w : Fin 8) (small : u ^^^ v < 8)
    (bit : (cell i j u v).testBit (8*bird+w.val)=true) :
    (i=bird ∨ j=bird) ∧ u ^^^ v=w.val := by
  simp only [cell,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
    decide_eq_true_eq] at bit
  have wh := w.isLt
  rcases bit with hl|hr
  · exact ⟨Or.inl (by omega),by omega⟩
  · exact ⟨Or.inr (by omega),by omega⟩

private theorem row_explained (n ov a b i bird : Nat) (pos : 0<ov) (w : Fin 8)
    (bit : (occRow n ov a b i).testBit (8*bird+w.val)=true) :
    ∃ j : Fin 3, (i=bird ∨ birdB n ov j.val=bird) ∧ word a b i j.val=w := by
  have use (j : Fin 3)
      (m : (cell i (birdB n ov j.val) (sym a i) (sym b j.val)).testBit (8*bird+w.val)=true) :
      (i=bird ∨ birdB n ov j.val=bird) ∧ word a b i j.val=w := by
    obtain ⟨hit,eq⟩ := cell_explained _ _ _ _ _ _ (word a b i j.val).isLt m
    exact ⟨hit,Fin.ext eq⟩
  simp only [occRow,Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with (p|p)|p
  · exact ⟨0,use 0 (by simpa [birdB,sym,pos] using p)⟩
  · exact ⟨1,use 1 p⟩
  · exact ⟨2,use 2 p⟩

theorem occurrence_explained (n ov a b bird : Nat) (dim : n=3 ∨ n=4) (pos : 0<ov) (w : Fin 8)
    (bit : (mask (occ n ov a b) bird).testBit w.val=true) :
    ∃ i : Fin n, ∃ j : Fin 3, (i.val=bird ∨ birdB n ov j.val=bird) ∧ word a b i.val j.val=w := by
  have all : (occ n ov a b).testBit (8*bird+w.val)=true := by
    rw [mask,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at bit
    exact bit.1
  have use (i : Fin n) (m : (occRow n ov a b i.val).testBit (8*bird+w.val)=true) :
      ∃ i : Fin n, ∃ j : Fin 3, (i.val=bird ∨ birdB n ov j.val=bird) ∧ word a b i.val j.val=w :=
    ⟨i,row_explained n ov a b i.val bird pos w m⟩
  simp only [occ,Nat.testBit_or,Bool.or_eq_true] at all
  rcases all with ((p|p)|p)|p
  · exact use ⟨0,by omega⟩ p
  · exact use ⟨1,by omega⟩ p
  · exact use ⟨2,by omega⟩ p
  · by_cases four : n=4
    · exact use ⟨3,by omega⟩ (by simpa [four] using p)
    · simp [four] at p

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.ThreeColor

def threeBits (x y z : Bool) : Fin 8 :=
  ⟨(if x then 1 else 0)+(if y then 2 else 0)+(if z then 4 else 0),by cases x <;> cases y <;> cases z <;> decide⟩

def xorWord (x y : Fin 8) : Fin 8 :=
  ⟨x.val ^^^ y.val,(by decide : ∀ a b : Fin 8, a.val ^^^ b.val<8) x y⟩

theorem bits_three (x y z : Bool) : (threeBits x y z).val.testBit 0=x ∧
    (threeBits x y z).val.testBit 1=y ∧ (threeBits x y z).val.testBit 2=z := by
  cases x <;> cases y <;> cases z <;> decide

theorem bits_xor (x y : Fin 8) (i : Nat) :
    (xorWord x y).val.testBit i=xor (x.val.testBit i) (y.val.testBit i) := Nat.testBit_xor ..

def enc3 (x y : Fin 8) : Fin 64 := ⟨x.val+8*y.val,by have := x.isLt; have := y.isLt; omega⟩

def enc4 (x y z : Fin 8) : Fin 512 := ⟨x.val+8*y.val+64*z.val,by
  have := x.isLt; have := y.isLt; have := z.isLt; omega⟩

private theorem enc3_simp : ∀ (x y : Fin 8) (i : Fin 3),
    sym (enc3 x y).val i.val = (if i=0 then 0 else if i=1 then x.val else y.val) := by decide

private theorem enc4_simp : ∀ (x y z : Fin 8) (i : Fin 4),
    sym (enc4 x y z).val i.val = (if i=0 then 0 else if i=1 then x.val else if i=2 then y.val else z.val) := by decide

def norm3 (v : Fin 3 → Fin 8) : Fin 64 := enc3 (xorWord (v 1) (v 0)) (xorWord (v 2) (v 0))

def norm4 (v : Fin 4 → Fin 8) : Fin 512 :=
  enc4 (xorWord (v 1) (v 0)) (xorWord (v 2) (v 0)) (xorWord (v 3) (v 0))

theorem norm3_eq (v : Fin 3 → Fin 8) (i : Fin 3) :
    sym (norm3 v).val i.val=(xorWord (v i) (v 0)).val := by
  unfold norm3
  rw [enc3_simp]
  fin_cases i <;> simp [xorWord]

theorem norm4_eq (v : Fin 4 → Fin 8) (i : Fin 4) :
    sym (norm4 v).val i.val=(xorWord (v i) (v 0)).val := by
  unfold norm4
  rw [enc4_simp]
  fin_cases i <;> simp [xorWord]

def uniform {X : Type} (U : Finset X) (p : X → Bool) : Prop :=
  ∀ x∈U, ∀ y∈U, p x=p y

noncomputable def columnColor {X : Type} (U : Finset X) (v : X → Fin 8) : Fin 3 := by
  classical
  exact if uniform U (fun x => (v x).val.testBit 0) ∨ uniform U (fun x => (v x).val.testBit 2) then 0
    else if uniform U (fun x => (v x).val.testBit 1) ∨
      uniform U (fun x => xor ((v x).val.testBit 0) ((v x).val.testBit 2)) then 1 else 2

private def threeCoords (a b c : Fin 8) (i : Fin 3) : Fin 8 := if i=0 then a else if i=1 then b else c

private def flat3 (v : Fin 3 → Fin 8) (j : Nat) : Bool :=
  ((v 0).val.testBit j == (v 1).val.testBit j) && ((v 0).val.testBit j == (v 2).val.testBit j)

private def equal3 (v : Fin 3 → Fin 8) : Bool :=
  let bit i := xor ((v i).val.testBit 0) ((v i).val.testBit 2)
  (bit 0==bit 1) && (bit 0==bit 2)

private theorem normal_color : ∀ a b c : Fin 8, let v := threeCoords a b c
    color (norm3 v).val = (if flat3 v 0 || flat3 v 2 then 0 else if flat3 v 1 || equal3 v then 1 else 2) := by decide +kernel

theorem columnColor_real {X : Type} [DecidableEq X] (U : Finset X) (v : X → Fin 8)
    (points : Fin 3 → X) (covers : ∀ x, x∈U ↔ ∃ i, points i=x) :
    (columnColor U v).val=color (norm3 (fun j => v (points j))).val := by
  classical
  let A (i : Fin 3) := v (points i)
  have repr : threeCoords (A 0) (A 1) (A 2)=A := by funext i; fin_cases i <;> rfl
  have eq := normal_color (A 0) (A 1) (A 2)
  dsimp only at eq
  rw [repr] at eq
  have uniformRep (p : X → Bool) : uniform U p ↔ p (points 0)=p (points 1) ∧ p (points 0)=p (points 2) := by
    have mem (i) := (covers _).mpr (Exists.intro i rfl)
    constructor
    · intro hu; exact ⟨hu _ (mem 0) _ (mem 1),hu _ (mem 0) _ (mem 2)⟩
    · rintro ⟨h,k⟩ x hx y hy
      obtain ⟨i,rfl⟩ := (covers _).mp hx
      obtain ⟨j,rfl⟩ := (covers _).mp hy
      fin_cases i <;> fin_cases j <;> simp_all
  rw [eq]
  unfold columnColor
  simp only [uniformRep]
  simp [flat3,equal3,A]
  split <;> first | rfl | (split <;> rfl)

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

variable {X : Type} (pts : X → Input)

def answerAvail (gs : List (X → Fin 5)) (a : X → Fin 5) : Prop :=
  (∃ b : Fin 5, a=(fun _ => b)) ∨ a∈gs

noncomputable def chooseAnswer (f : Finset Var) (l r : X → Fin 5) (x : X) : Fin 5 := by
  classical exact if test f (pts x) then l x else r x

inductive AnswerProgram : List (Finset Var) → List (X → Fin 5) → Prop
  | nil : AnswerProgram [] []
  | query {fs as} (f : Finset Var) (l r : X → Fin 5) (prev : AnswerProgram fs as)
      (left : answerAvail as l) (right : answerAvail as r) :
      AnswerProgram (f::fs) (chooseAnswer pts f l r :: as)

theorem program_answers {fs gs} (pg : DomainProgram pts fs gs) :
    ∃ as, AnswerProgram pts fs as ∧
      ∀ G, Reg gs G → ∃ a, answerAvail as a ∧ ∀ x, bad G (pts x) → ∀ h, pts x h≠a x := by
  classical
  induction pg with
  | nil =>
    refine ⟨[],.nil,?_⟩
    intro G reg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (reg.resolve_right (by simp))
    refine ⟨fun _ => i,Or.inl ⟨i,rfl⟩,?_⟩
    intro x hc h eq
    apply hc
    apply (lin_clause_sat' _ _).mpr
    exact ⟨((i,h),true), Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,by simp [assignment,eq]⟩
  | @query fs gs A B G f pg la rb one zero ih =>
    obtain ⟨as,prev,serve⟩ := ih
    obtain ⟨l,hl,lfit⟩ := serve A la
    obtain ⟨r,hr,rfit⟩ := serve B rb
    let out := chooseAnswer pts f l r
    refine ⟨out::as,.query f l r prev hl hr,?_⟩
    intro C reg
    by_cases eq : C=G
    · subst C
      refine ⟨out,Or.inr (List.mem_cons_self ..),?_⟩
      intro x b h
      by_cases bit : test f (pts x)
      · simpa [out,chooseAnswer,bit] using lfit x (one x b bit) h
      · simpa [out,chooseAnswer,bit] using rfit x (zero x b bit) h
    · have old : Reg gs C := reg.elim Or.inl (fun mem => Or.inr ((List.mem_cons.mp mem).resolve_left eq))
      obtain ⟨a,ha,fit⟩ := serve C old
      exact ⟨a,ha.elim Or.inl (fun mem => Or.inr (List.mem_cons_of_mem _ mem)),fit⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity

structure ThreePolicy where
  step0yes : Fin 3
  step0no : Fin 3
  step1yes : Bool
  step1no : Bool
  leaf0yes : Fin 5
  leaf0no : Fin 5
  leaf1yes : Fin 5
  leaf1no : Fin 5
  leaf2yes : Fin 5
  leaf2no : Fin 5

def route3 (step : Fin 3) (last middle leaf : Fin 5) : Fin 5 :=
  if step=1 then middle else if step=2 then last else leaf

def ThreePolicy.output (P : ThreePolicy) (q0 q1 q2 : Bool) : Fin 5 :=
  let last := if q2 then P.leaf2yes else P.leaf2no
  let middle := if q1 then (if P.step1yes then last else P.leaf1yes)
    else (if P.step1no then last else P.leaf1no)
  if q0 then route3 P.step0yes last middle P.leaf0yes else route3 P.step0no last middle P.leaf0no

private theorem avail0 {X : Type} {a : X → Fin 5} (known : answerAvail [] a) : ∃ b, a=fun _ => b :=
  known.resolve_right (by simp)

private theorem avail1 {X : Type} {a g : X → Fin 5} (known : answerAvail [g] a) :
    ∃ step : Bool, ∃ b : Fin 5, ∀ x, a x=if step then g x else b := by
  rcases known with ⟨b,rfl⟩|mem
  · exact ⟨false,b,fun _ => rfl⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨true,0,fun _ => rfl⟩

private theorem avail2 {X : Type} {a g1 g2 : X → Fin 5} (known : answerAvail [g1,g2] a) :
    ∃ step : Fin 3, ∃ b : Fin 5, ∀ x, a x=route3 step (g2 x) (g1 x) b := by
  rcases known with ⟨b,rfl⟩|mem
  · exact ⟨0,b,fun _ => rfl⟩
  · rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨1,0,fun _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨2,0,fun _ => rfl⟩

def asBool (f : Finset Var) (d : Input) : Bool := @decide (test f d) (by unfold test; infer_instance)

theorem three_policy {X : Type} {pts : X → Input} {f0 f1 f2 : Finset Var} {as} {a : X → Fin 5}
    (pg : AnswerProgram pts [f0,f1,f2] as) (serve : answerAvail as a) :
    ∃ P : ThreePolicy, ∀ x, a x = P.output (asBool f0 (pts x)) (asBool f1 (pts x)) (asBool f2 (pts x)) := by
  classical
  cases pg with
  | @query _ _ _ l0 r0 prev0 hl0 hr0 =>
    cases prev0 with
    | @query _ _ _ l1 r1 prev1 hl1 hr1 =>
      cases prev1 with
      | @query _ _ _ l2 r2 prev2 hl2 hr2 =>
        cases prev2
        let g2 := chooseAnswer pts f2 l2 r2
        let g1 := chooseAnswer pts f1 l1 r1
        let g0 := chooseAnswer pts f0 l0 r0
        obtain ⟨c2l,el⟩ := avail0 hl2
        obtain ⟨c2r,er⟩ := avail0 hr2
        obtain ⟨s1l,c1l,ml⟩ := avail1 hl1
        obtain ⟨s1r,c1r,mr⟩ := avail1 hr1
        have rootParents : ∃ l r, answerAvail [g1,g2] l ∧ answerAvail [g1,g2] r ∧ a=chooseAnswer pts f0 l r := by
          by_cases eq : a=g0
          · exact ⟨l0,r0,hl0,hr0,eq⟩
          · have known : answerAvail [g1,g2] a :=
              serve.elim Or.inl (fun m => Or.inr ((List.mem_cons.mp m).resolve_left eq))
            exact ⟨a,a,known,known,by funext x; simp [chooseAnswer]⟩
        obtain ⟨l,r,hl,hr,shape⟩ := rootParents
        obtain ⟨s0l,c0l,ol⟩ := avail2 hl
        obtain ⟨s0r,c0r,orr⟩ := avail2 hr
        refine ⟨⟨s0l,s0r,s1l,s1r,c0l,c0r,c1l,c1r,c2l,c2r⟩,?_⟩
        intro x
        have last : g2 x = if asBool f2 (pts x) then c2l else c2r := by
          simp [g2,chooseAnswer,asBool,el,er]
        have mid : g1 x = if asBool f1 (pts x) then (if s1l then g2 x else c1l)
            else (if s1r then g2 x else c1r) := by
          simp only [g1,chooseAnswer,asBool,decide_eq_true_eq]; rw [ml x,mr x]
        simp only [ThreePolicy.output,shape,chooseAnswer,asBool,decide_eq_true_eq]
        rw [ol x,orr x,mid,last]
        simp [asBool]

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

def ThreePolicy.flipped (P : ThreePolicy) (a b c : Bool) : ThreePolicy where
  step0yes := if a then P.step0no else P.step0yes
  step0no := if a then P.step0yes else P.step0no
  step1yes := if b then P.step1no else P.step1yes
  step1no := if b then P.step1yes else P.step1no
  leaf0yes := if a then P.leaf0no else P.leaf0yes
  leaf0no := if a then P.leaf0yes else P.leaf0no
  leaf1yes := if b then P.leaf1no else P.leaf1yes
  leaf1no := if b then P.leaf1yes else P.leaf1no
  leaf2yes := if c then P.leaf2no else P.leaf2yes
  leaf2no := if c then P.leaf2yes else P.leaf2no

theorem ThreePolicy.flipped_output (P : ThreePolicy) (a b c A B C : Bool) :
    (P.flipped a b c).output A B C=P.output (xor a A) (xor b B) (xor c C) := by
  cases a <;> cases b <;> cases c <;> cases A <;> cases B <;> cases C <;> rfl

def shapeCode (y n : Fin 3) (p q : Bool) : Fin 36 :=
  ⟨12*y.val+4*n.val+(if p then 2 else 0)+(if q then 1 else 0),by
    have h := y.isLt; have k := n.isLt; cases p <;> cases q <;> simp <;> omega⟩

def reached (y n : Fin 3) (p q a b c : Bool) : Fin 6 :=
  let which := if a then y else n
  if which=0 then (if a then 0 else 1)
  else if which=1 ∧ !(if b then p else q) then (if b then 2 else 3)
  else if c then 4 else 5

def ThreePolicy.leafLabel (P : ThreePolicy) (j : Fin 6) : Fin 5 :=
  if j=0 then P.leaf0yes else if j=1 then P.leaf0no else if j=2 then P.leaf1yes else
    if j=3 then P.leaf1no else if j=4 then P.leaf2yes else P.leaf2no

theorem ThreePolicy.output_reached (P : ThreePolicy) (a b c : Bool) : P.output a b c =
    P.leafLabel (reached P.step0yes P.step0no P.step1yes P.step1no a b c) := by
  rcases P with ⟨x,y,l,r,u,v,w,z,o,p⟩
  cases a
  · fin_cases y <;> cases b <;> cases l <;> cases r <;> cases c <;> rfl
  · fin_cases x <;> cases b <;> cases l <;> cases r <;> cases c <;> rfl

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.ThreeColor

open Missing

theorem leafMask_spec : ∀ (y n : Fin 3) (p q : Bool) (j : Fin 6) (w : Fin 8),
    (leafMask (shapeCode y n p q).val j.val).testBit w.val=true ↔
      reached y n p q (w.val.testBit 0) (w.val.testBit 1) (w.val.testBit 2)=j := by decide +kernel

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.ThreeColor

open Missing

private theorem nonzero_bits : ∀ v : Fin 256, v.val≠0 → ∃ w : Fin 8, v.val.testBit w.val=true := by decide +kernel

private theorem anyBit {v : Nat} (hi : v≤255) (no : v≠0) : ∃ w : Fin 8, v.testBit w.val=true :=
  nonzero_bits ⟨v,Nat.lt_succ_of_le hi⟩ no

private theorem mask_bound (o b : Nat) : mask o b≤255 := Nat.and_le_right

def hits (o ix : Nat) (y n : Fin 3) (p q : Bool) (j : Fin 6) : Prop :=
  ∀ t : Fin 3, ∃ w : Fin 8,
    reached y n p q (w.val.testBit 0) (w.val.testBit 1) (w.val.testBit 2)=j ∧
    (mask o (named ix t.val)).testBit w.val=true

theorem blocked_leaf {o ix : Nat} (bad : blocked o ix=true) (y n : Fin 3) (p q : Bool) :
    ∃ j : Fin 6, hits o ix y n p q j := by
  let P := mask o (named ix 0)
  let Q := mask o (named ix 1)
  let R := mask o (named ix 2)
  simp only [blocked,Bool.or_eq_true,bne_iff_ne,List.all_eq_true,List.any_eq_true] at bad
  rcases bad with same|each
  · obtain ⟨w,hw⟩ := anyBit (v:=P &&& Q &&& R) (Nat.and_le_right.trans (mask_bound _ _)) same
    simp only [Nat.testBit_and,Bool.and_eq_true] at hw
    refine ⟨reached y n p q (w.val.testBit 0) (w.val.testBit 1) (w.val.testBit 2),?_⟩
    intro t
    refine ⟨w,rfl,?_⟩
    fin_cases t
    · exact hw.1.1
    · exact hw.1.2
    · exact hw.2
  · let shape := shapeCode y n p q
    obtain ⟨j,hj,failure⟩ := each shape.val (List.mem_range.mpr shape.isLt)
    let leaf : Fin 6 := ⟨j,List.mem_range.mp hj⟩
    simp only [Bool.and_eq_true,bne_iff_ne] at failure
    have hit (t : Fin 3) (v : leafMask shape.val leaf.val &&& mask o (named ix t.val)≠0) :
        ∃ w : Fin 8, reached y n p q (w.val.testBit 0) (w.val.testBit 1) (w.val.testBit 2)=leaf ∧
          (mask o (named ix t.val)).testBit w.val=true := by
      obtain ⟨w,hw⟩ := anyBit (Nat.and_le_right.trans (mask_bound _ _)) v
      rw [Nat.testBit_and,Bool.and_eq_true] at hw
      exact ⟨w,(leafMask_spec y n p q leaf w).mp hw.1,hw.2⟩
    refine ⟨leaf,fun t => hit t ?_⟩
    fin_cases t
    · exact failure.1.1
    · exact failure.1.2
    · exact failure.2

theorem four_yields_blocked {ov a b : Nat} (fail : fourBlocked ov a b=true) :
    ∃ i : Fin 10, blocked (occ 4 ov a b) i.val=true := by
  obtain ⟨j,hj,stop⟩ := List.any_eq_true.mp fail
  refine ⟨⟨j,List.mem_range.mp hj⟩,?_⟩
  simp only [blocked,Bool.or_eq_true]
  exact Or.inl stop

theorem witness_bound : ∀ (ov : Fin 3) (a b : Fin 64), witness (ov.val+1) a.val b.val<10 := by decide +kernel

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.ThreeColor

open Missing

def play (P : ThreePolicy) (w : Fin 8) : Fin 5 := P.output (w.val.testBit 0) (w.val.testBit 1) (w.val.testBit 2)

def goodMinor (n ov a b : Nat) : Prop :=
  ∀ ix : Fin 10, ∃ P : ThreePolicy, ∀ i : Fin n, ∀ j : Fin 3,
    (∃ t : Fin 3, (play P (word a b i.val j.val)).val=named ix.val t.val) ∧
      (play P (word a b i.val j.val)).val≠i.val ∧
      (play P (word a b i.val j.val)).val≠birdB n ov j.val

theorem blocked_minor (n ov a b : Nat) (dim : n=3 ∨ n=4) (pos : 0<ov)
    (ix : Fin 10) (bad : blocked (occ n ov a b) ix.val=true) : ¬goodMinor n ov a b := by
  intro works
  obtain ⟨P,all⟩ := works ix
  obtain ⟨leaf,hit⟩ := blocked_leaf bad P.step0yes P.step0no P.step1yes P.step1no
  have find (t : Fin 3) : ∃ i : Fin n, ∃ j : Fin 3,
      play P (word a b i.val j.val)=P.leafLabel leaf ∧
      (i.val=named ix.val t.val ∨ birdB n ov j.val=named ix.val t.val) := by
    obtain ⟨w,route,maskOK⟩ := hit t
    obtain ⟨i,j,bird,eq⟩ := occurrence_explained n ov a b _ dim pos w maskOK
    refine ⟨i,j,?_,bird⟩
    rw [eq,play,ThreePolicy.output_reached,route]
  obtain ⟨i,j,endp,_⟩ := find 0
  obtain ⟨t,label⟩ := (all i j).1
  rw [endp] at label
  obtain ⟨x,y,same,occurs⟩ := find t
  have absent := (all x y).2
  rw [same,label] at absent
  exact occurs.elim (fun e => absent.1 e.symm) (fun e => absent.2 e.symm)

theorem incompatible_wide (ov : Nat) (over : ov=2 ∨ ov=3) (a : Fin 512) (b : Fin 64) :
    ¬goodMinor 4 ov a.val b.val := by
  have failure : fourBlocked ov a.val b.val=true := by
    rcases over with rfl|rfl
    · exact quad_2 a b
    · exact quad_3 a b
  obtain ⟨i,bad⟩ := four_yields_blocked failure
  exact blocked_minor _ _ _ _ (Or.inr rfl) (by omega) i bad

theorem incompatible_color (ov : Nat) (over : ov=1 ∨ ov=2 ∨ ov=3) (a b : Fin 64)
    (same : color a.val=color b.val) : ¬goodMinor 3 ov a.val b.val := by
  have failure : colorBlocked ov a.val b.val=true := by
    rcases over with rfl|rfl|rfl
    · exact triple_1 a b
    · exact triple_2 a b
    · exact triple_3 a b
  simp only [colorBlocked,same,bne_self_eq_false,Bool.false_or] at failure
  have small : witness ov a.val b.val<10 := by
    rcases over with rfl|rfl|rfl
    · exact witness_bound 0 a b
    · exact witness_bound 1 a b
    · exact witness_bound 2 a b
  exact blocked_minor _ _ _ _ (Or.inl rfl) (by omega) ⟨_,small⟩ failure

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity

def ThreePolicy.mapLabels (P : ThreePolicy) (label : Fin 5 → Fin 5) : ThreePolicy :=
  ⟨P.step0yes,P.step0no,P.step1yes,P.step1no,label P.leaf0yes,label P.leaf0no,
    label P.leaf1yes,label P.leaf1no,label P.leaf2yes,label P.leaf2no⟩

theorem ThreePolicy.mapLabels_output (P : ThreePolicy) (label : Fin 5 → Fin 5) (a b c : Bool) :
    (P.mapLabels label).output a b c=label (P.output a b c) := by
  rcases P with ⟨x,y,l,r,u,v,w,z,o,p⟩
  cases a
  · fin_cases y <;> cases b <;> cases l <;> cases r <;> cases c <;> rfl
  · fin_cases x <;> cases b <;> cases l <;> cases r <;> cases c <;> rfl

theorem selected_three_policy {X : Type} (pts : X → Input) {fs gs} (pg : ProgramOn fs gs)
    (start : ∃ C, Reg gs C ∧ ∀ d : Input, bad C d)
    (f g k : Finset Var) (three : otherForms fs=[f,g,k])
    (fixed : ∀ v∈unitCells fs, ∀ x y, assignment (pts x) v=assignment (pts y) v) :
    ∃ P : ThreePolicy, ∀ x h, pts x h≠P.output (asBool f (pts x)) (asBool g (pts x)) (asBool k (pts x)) := by
  let pick (p : Finset Var) := decide (p.card≠1)
  have constant (p : Finset Var) (mem : p∈fs) (dropped : pick p=false) : ¬varies pts p := by
    have sz : p.card=1 := by simpa [pick] using dropped
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp sz
    have live := (mem_unitCells fs v).mpr mem
    rintro ⟨⟨x,yes⟩,y,no⟩
    exact no ((on_singleton _ v).mpr ((fixed v live x y).symm.trans ((on_singleton _ v).mp yes)))
  obtain ⟨hs,sub,transfer⟩ := restrict_selected pts pick pg constant
  change DomainProgram pts (otherForms fs) hs at sub
  rw [three] at sub
  obtain ⟨as,answers,good⟩ := program_answers pts sub
  obtain ⟨C,cr,full⟩ := start
  obtain ⟨D,dr,covers⟩ := transfer C cr
  obtain ⟨a,reg,correct⟩ := good D dr
  obtain ⟨P,shape⟩ := three_policy answers reg
  refine ⟨P,fun x h => ?_⟩
  rw [←shape x]
  exact correct x (covers x (full _)) h

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.ThreeColor

private def digit (p : Fin 120) (i : Fin 5) : Nat := (0x538427022e205c2838887016a10d40ca8c150b0a321409988330346308c4c18d030a6222c42d08ca1132234440546428c231a0632846888c189911310a7014cc09c2130a16842c445c08b5017102ca81a30331070a0d421c44305c4438833130622c44c88818d111a10b50168c0d421a0e14c42846540ca70151828b81330231850b09c21464209c28384350b0a14c42d08428ca1191133026540cc4190e22c444468c0d170231845380b50151831305c40c68129c08b80b5032a04cc0d180a8c231831310a6142c44582e20cc40c6842d070a11941384350851911321c444688 >>> (3*(5*p.val+i.val))) &&& 7

private theorem digit_bound : ∀ p i, digit p i<5 := by decide +kernel

def ren (p : Fin 120) (i : Fin 5) : Fin 5 := ⟨digit p i,digit_bound p i⟩

theorem ren_bijective : ∀ p : Fin 120, Function.Bijective (ren p) := by
  have detail : ∀ p : Fin 120, (∀ i j, ren p i=ren p j → i=j) ∧ (∀ k,∃ i,ren p i=k) := by decide +kernel
  exact detail

def atNat (permutation : Fin 5 → Fin 5) (i : Nat) := permutation ⟨i%5,Nat.mod_lt _ (by decide)⟩

def leftNames (n : Nat) (p : Fin 120) : Finset (Fin 5) :=
  Finset.univ.image (fun i : Fin n => atNat (ren p) i.val)

def rightNames (n overlap : Nat) (p : Fin 120) : Finset (Fin 5) :=
  Finset.univ.image (fun j : Fin 3 => atNat (ren p) (birdB n overlap j.val))

private def pairCert3 (key : Nat) : Nat := (0x102005f6f200004763200e00000000004160200b000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001750028ae200002f750005c800000000296900050800000050000000000000000000000016d005a4840000640ba002c8000000004c08a00208000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115002d740000022a220058800000000235d00044000000044800000000000000000000010d00620aa00004245400288000000003405a00140000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180002b49a00002a49200090000000001c020000a80000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd00276800000215c00040000000000209f2004c80000004080000000000000000000000f5004a07a00003204a00100000000003c444001c8000000108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120002546a00001a010000680000000024462000500000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0001800000001f43a00028000000001e43200008000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (9*key)) &&& 511

private def pairCert4 (key : Nat) : Nat := (0x10500296e8000023628005a000000000215f8004e0000000420000000000000000000000101005b08a00004305a002a0000000003d04a001e0000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168002848200002b098000a8000000002506800068000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108002a09000002245200088000000001f038000200000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0002406000001e03000000000000002044200048000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (9*key)) &&& 511

private def setId (U : Finset (Fin 5)) : Nat := (if 0∈U then 1 else 0)+(if 1∈U then 2 else 0)+
  (if 2∈U then 4 else 0)+(if 3∈U then 8 else 0)+(if 4∈U then 16 else 0)

private def pickP3 (U V : Finset (Fin 5)) : Fin 120 :=
  ⟨((pairCert3 (32*setId U+setId V))/4)%120,Nat.mod_lt _ (by decide)⟩

private def pickK3 (U V : Finset (Fin 5)) : Fin 3 :=
  ⟨((pairCert3 (32*setId U+setId V))%4)%3,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2600000 in

private theorem finite_3 : ∀ U V : Finset (Fin 5), U.card=3 → V.card=3 →
    U=leftNames 3 (pickP3 U V) ∧ V=rightNames 3 ((pickK3 U V).val+1) (pickP3 U V) := by decide +kernel

theorem choose33 (U V : Finset (Fin 5)) (h : U.card=3) (k : V.card=3) :
    ∃ p : Fin 120, ∃ ix : Fin 3, U=leftNames 3 p ∧ V=rightNames 3 (ix.val+1) p :=
  ⟨_,_,finite_3 U V h k⟩

private def pickP4 (U V : Finset (Fin 5)) : Fin 120 :=
  ⟨((pairCert4 (32*setId U+setId V))/4)%120,Nat.mod_lt _ (by decide)⟩

private def pickK4 (U V : Finset (Fin 5)) : Fin 2 :=
  ⟨((pairCert4 (32*setId U+setId V))%4)%2,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2600000 in

private theorem finite_4 : ∀ U V : Finset (Fin 5), U.card=4 → V.card=3 →
    U=leftNames 4 (pickP4 U V) ∧ V=rightNames 4 ((pickK4 U V).val+2) (pickP4 U V) := by decide +kernel

theorem choose43 (U V : Finset (Fin 5)) (h : U.card=4) (k : V.card=3) :
    ∃ p : Fin 120, ∃ ix : Fin 2, U=leftNames 4 p ∧ V=rightNames 4 (ix.val+2) p :=
  ⟨_,_,finite_4 U V h k⟩

end PEqualNP.Outside.Astra178.ThreeColor

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity ThreeColor

def fieldBit (f : Finset Var) (h : Fin 4) (i : Fin 5) : Bool :=
  PortalAffine.ans f (fun v => decide (v.2=h ∧ i=v.1))

def fieldWord (f g k : Finset Var) (h : Fin 4) (i : Fin 5) : Fin 8 :=
  threeBits (fieldBit f h i) (fieldBit g h i) (fieldBit k h i)

def twoHoles {X Y : Type} (h k : Fin 4) (u : X → Fin 5) (v : Y → Fin 5) (base : Input)
    (pt : X × Y) : Input := fun o => if o=h then u pt.1 else if o=k then v pt.2 else base o

theorem two_bits {X Y : Type} (h k : Fin 4) (ne : h≠k) (u : X → Fin 5) (v : Y → Fin 5)
    (base : Input) (f : Finset Var) : ∃ s : Bool, ∀ x y, asBool f (twoHoles h k u v base (x,y)) =
      xor (xor (fieldBit f h (u x)) (fieldBit f k (v y))) s := by
  let a (o : Fin 4) (b : Fin 5) (w : Var) := decide (w.2=o ∧ b=w.1)
  let rest (w : Var) := decide (w.2≠h ∧ w.2≠k ∧ base w.2=w.1)
  refine ⟨PortalAffine.ans f rest,?_⟩
  intro x y
  have split : assignment (twoHoles h k u v base (x,y)) =
      fun w => xor (xor (a h (u x) w) (a k (v y) w)) (rest w) := by
    funext w
    by_cases left : w.2=h <;> by_cases right : w.2=k <;> simp_all [assignment,twoHoles,a,rest]
  change PortalAffine.ans f (assignment (twoHoles h k u v base (x,y)))=_
  rw [split,PortalAffine.ans_xor,PortalAffine.ans_xor]
  rfl

theorem two_fixed {X Y : Type} (S : Finset Var) (h k : Fin 4) (ne : h≠k)
    (u : X → Fin 5) (v : Y → Fin 5) (base : Input)
    (uh : ∀ i,(u i,h)∉S) (vk : ∀ j,(v j,k)∉S) :
    ∀ z∈S, ∀ x y, assignment (twoHoles h k u v base x) z=assignment (twoHoles h k u v base y) z := by
  intro z m x y
  by_cases l : z.2=h
  · have outside (i) : u i≠z.1 := fun eq => uh i (by simpa [eq,←l] using m)
    simp [assignment,twoHoles,l,outside]
  by_cases r : z.2=k
  · have outside (i) : v i≠z.1 := fun eq => vk i (by simpa [eq,←r] using m)
    simp [assignment,twoHoles,r,Ne.symm ne,outside]
  · simp [assignment,twoHoles,l,r]

private theorem normalizeBit {a b i j : Nat} {A A0 B B0 : Fin 8}
    (codeA : sym a i=(xorWord A A0).val) (codeB : sym b j=(xorWord B B0).val) (bit : Nat) (s : Bool) :
    xor (xor (xor (A0.val.testBit bit) (B0.val.testBit bit)) s) ((word a b i j).val.testBit bit) =
      xor (xor (A.val.testBit bit) (B.val.testBit bit)) s := by
  change xor _ ((sym a i ^^^ sym b j).testBit bit)=_
  rw [Nat.testBit_xor,codeA,codeB,bits_xor,bits_xor]
  have cancel : ∀ a b c d s : Bool, xor (xor (xor c d) s) (xor (xor a c) (xor b d))=xor (xor a b) s := by decide
  exact cancel _ _ _ _ _

theorem pair_shifts {n : Nat} (h k : Fin 4) (ne : h≠k) (u : Fin n → Fin 5) (v : Fin 3 → Fin 5)
    (base : Input) (f g t : Finset Var) (a b : Nat) (U0 V0 : Fin 8)
    (codeU : ∀ i, sym a i.val=(xorWord (fieldWord f g t h (u i)) U0).val)
    (codeV : ∀ j, sym b j.val=(xorWord (fieldWord f g t k (v j)) V0).val) :
    ∃ p q r : Bool, ∀ i j,
      xor p ((word a b i.val j.val).val.testBit 0)=asBool f (twoHoles h k u v base (i,j)) ∧
      xor q ((word a b i.val j.val).val.testBit 1)=asBool g (twoHoles h k u v base (i,j)) ∧
      xor r ((word a b i.val j.val).val.testBit 2)=asBool t (twoHoles h k u v base (i,j)) := by
  obtain ⟨sf,hf⟩ := two_bits h k ne u v base f
  obtain ⟨sg,hg⟩ := two_bits h k ne u v base g
  obtain ⟨st,ht⟩ := two_bits h k ne u v base t
  let shift (d : Nat) (s : Bool) := xor (xor (U0.val.testBit d) (V0.val.testBit d)) s
  refine ⟨shift 0 sf,shift 1 sg,shift 2 st,?_⟩
  intro i j
  have onF (o : Fin 4) (w : Fin 5) := (bits_three (fieldBit f o w) (fieldBit g o w) (fieldBit t o w)).1
  have onG (o : Fin 4) (w : Fin 5) := (bits_three (fieldBit f o w) (fieldBit g o w) (fieldBit t o w)).2.1
  have onT (o : Fin 4) (w : Fin 5) := (bits_three (fieldBit f o w) (fieldBit g o w) (fieldBit t o w)).2.2
  rw [hf,hg,ht]
  refine ⟨?_,?_,?_⟩
  · simpa only [fieldWord,onF] using normalizeBit (codeU i) (codeV j) 0 sf
  · simpa only [fieldWord,onG] using normalizeBit (codeU i) (codeV j) 1 sg
  · simpa only [fieldWord,onT] using normalizeBit (codeU i) (codeV j) 2 st

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity ThreeColor

private theorem fixed_other_holes : ∀ h k : Fin 4, h≠k → ∃ j l : Fin 4,
    j≠h ∧ j≠k ∧ l≠h ∧ l≠k ∧ l≠j := by decide

private theorem fixed_other_birds : ∀ ix : Fin 10, ∃ c d : Fin 5, ∀ i : Fin 5,
    i=c ∨ i=d ∨ ∃ t : Fin 3, i.val=named ix.val t.val := by decide +kernel

theorem actual_minor {fs gs} (pg : ProgramOn fs gs) (start : ∃ C, Reg gs C ∧ ∀ d : Input, bad C d)
    (f g t : Finset Var) (others : otherForms fs=[f,g,t]) (h k : Fin 4) (ne : h≠k)
    (n ov : Nat) (dim : (n=3 ∧ 1≤ov ∧ ov≤3) ∨ (n=4 ∧ 2≤ov ∧ ov≤3)) (p : Fin 120)
    (a b : Nat) (U0 V0 : Fin 8)
    (hu : ∀ i : Fin n, (atNat (ren p) i.val,h)∉unitCells fs)
    (hv : ∀ j : Fin 3, (atNat (ren p) (birdB n ov j.val),k)∉unitCells fs)
    (codeU : ∀ i : Fin n, sym a i.val=(xorWord (fieldWord f g t h (atNat (ren p) i.val)) U0).val)
    (codeV : ∀ j : Fin 3, sym b j.val=(xorWord (fieldWord f g t k (atNat (ren p) (birdB n ov j.val))) V0).val) :
    goodMinor n ov a b := by
  let u (i : Fin n) := atNat (ren p) i.val
  let v (j : Fin 3) := atNat (ren p) (birdB n ov j.val)
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective (ren p) (ren_bijective p)
  intro ix
  obtain ⟨c,d,colors⟩ := fixed_other_birds ix
  obtain ⟨j,l,jh,jk,lh,lk,lj⟩ := fixed_other_holes h k ne
  let base (o : Fin 4) := if o=j then ren p c else ren p d
  let pts := twoHoles h k u v base
  obtain ⟨P,good⟩ := selected_three_policy pts pg start f g t others
    (two_fixed (unitCells fs) h k ne u v base hu hv)
  obtain ⟨s0,s1,s2,shift⟩ := pair_shifts h k ne u v base f g t a b U0 V0 codeU codeV
  let model := (P.flipped s0 s1 s2).mapLabels e.symm
  refine ⟨model,?_⟩
  intro i z
  let output := play model (word a b i.val z.val)
  have decoded : e output=P.output (asBool f (pts (i,z))) (asBool g (pts (i,z))) (asBool t (pts (i,z))) := by
    obtain ⟨eq0,eq1,eq2⟩ := shift i z
    simp only [output,play,model,ThreePolicy.mapLabels_output,e.apply_symm_apply,ThreePolicy.flipped_output,eq0,eq1,eq2]
    rfl
  have forbidden (o : Fin 4) (bird : Fin 5) (atBird : pts (i,z) o=ren p bird) : output≠bird := by
    intro eq
    apply good (i,z) o
    rw [atBird,←decoded,eq]
    rfl
  have nc := forbidden j c (by simp [pts,twoHoles,jh,jk,base])
  have nd := forbidden l d (by simp [pts,twoHoles,lh,lk,base,lj])
  have choices := ((colors output).resolve_left nc).resolve_left nd
  refine ⟨choices,?_,?_⟩
  · have hi : i.val<5 := by have := i.isLt; omega
    let bird : Fin 5 := ⟨i.val,hi⟩
    have no := forbidden h bird (by simp [pts,twoHoles,u,atNat,bird,Nat.mod_eq_of_lt hi])
    exact fun eq => no (Fin.ext eq)
  · have hi : birdB n ov z.val<5 := by have := z.isLt; unfold birdB; split <;> omega
    let bird : Fin 5 := ⟨birdB n ov z.val,hi⟩
    have no := forbidden k bird (by simp [pts,twoHoles,v,atNat,bird,Nat.mod_eq_of_lt hi,Ne.symm ne])
    exact fun eq => no (Fin.ext eq)

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity ThreeColor

private theorem four_near {U : Fin 4 → Finset (Fin 5)} (large : 12≤∑ h, (U h).card) (h : Fin 4)
    (wide : 4≤(U h).card) : ∃ k : Fin 4, k≠h ∧ 3≤(U k).card := by
  by_contra! no
  have limit (i : Fin 4) : (U i).card≤5 := Finset.card_le_univ _
  simp [Fin.sum_univ_succ] at large
  fin_cases h <;>
    have a := no 0 <;> have b := no 1 <;> have c := no 2 <;> have d := no 3 <;>
    simp at a b c d <;> have h0 := limit 0 <;> have h1 := limit 1 <;> have h2 := limit 2 <;>
    have h3 := limit 3 <;> omega

private theorem collision_color (c : Fin 4 → Fin 3) : ∃ h k, h≠k ∧ c h=c k := by
  by_contra! all
  have pair (i j : Fin 4) (diff : i≠j) : (c i).val≠(c j).val := fun eq => all i j diff (Fin.ext eq)
  have distinct : ∀ a b c d : Fin 3, ¬(a.val≠b.val ∧ a.val≠c.val ∧ a.val≠d.val ∧
      b.val≠c.val ∧ b.val≠d.val ∧ c.val≠d.val) := by decide
  exact distinct _ _ _ _ ⟨pair 0 1 (by decide),pair 0 2 (by decide),pair 0 3 (by decide),
    pair 1 2 (by decide),pair 1 3 (by decide),pair 2 3 (by decide)⟩

theorem no_three_retained_board {fs gs} (pg : ProgramOn fs gs) (start : ∃ C, Reg gs C ∧ ∀ d : Input, bad C d)
    (f g t : Finset Var) (others : otherForms fs=[f,g,t]) (small : (unitCells fs).card≤8) : False := by
  classical
  let S := unitCells fs
  let U (h : Fin 4) := MissingPath4.freeAt S h
  have total := MissingPath4.free_count S
  have large : 12≤∑ h, (U h).card := by change 12≤∑ h,(MissingPath4.freeAt S h).card; dsimp [S] at *; omega
  have free (h : Fin 4) (b : Fin 5) (m : b∈U h) : (b,h)∉S := (Finset.mem_filter.mp m).2
  let code := fieldWord f g t
  by_cases four : ∃ h, 4≤(U h).card
  · obtain ⟨h,wide⟩ := four
    obtain ⟨k,kh,high⟩ := four_near large h wide
    obtain ⟨H,subH,hs⟩ := Finset.exists_subset_card_eq wide
    obtain ⟨K,subK,ks⟩ := Finset.exists_subset_card_eq high
    obtain ⟨p,ov,hh,kk⟩ := choose43 H K hs ks
    let m := ov.val+2
    have ov2 : m=2 ∨ m=3 := by fin_cases ov <;> simp [m]
    let left (i : Fin 4) := code h (atNat (ren p) i.val)
    let right (j : Fin 3) := code k (atNat (ren p) (birdB 4 m j.val))
    have hfree (i : Fin 4) : (atNat (ren p) i.val,h)∉S := by
      apply free _ _ (subH ?_)
      rw [hh]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have kfree (j : Fin 3) : (atNat (ren p) (birdB 4 m j.val),k)∉S := by
      apply free _ _ (subK ?_)
      rw [kk]; exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    apply incompatible_wide m ov2 (norm4 left) (norm3 right)
    exact actual_minor pg start f g t others h k kh.symm 4 m (Or.inr ⟨rfl,by omega,by omega⟩)
      p _ _ (left 0) (right 0) hfree kfree (norm4_eq left) (norm3_eq right)
  · have top (h) : (U h).card≤3 := by by_contra! big; exact four ⟨h,big⟩
    have all3 (h : Fin 4) : (U h).card=3 := by
      have a := top 0; have b := top 1; have c := top 2; have d := top 3
      simp [Fin.sum_univ_succ] at large
      fin_cases h
      · change (U 0).card=3; omega
      · change (U 1).card=3; omega
      · change (U 2).card=3; omega
      · change (U 3).card=3; omega
    obtain ⟨h,k,ne,same⟩ := collision_color (fun h => columnColor (U h) (code h))
    obtain ⟨p,ov,hh,kk⟩ := choose33 (U h) (U k) (all3 h) (all3 k)
    let m := ov.val+1
    have ov3 : m=1 ∨ m=2 ∨ m=3 := by fin_cases ov <;> simp [m]
    let u (i : Fin 3) := atNat (ren p) i.val
    let v (j : Fin 3) := atNat (ren p) (birdB 3 m j.val)
    let left (i : Fin 3) := code h (u i)
    let right (j : Fin 3) := code k (v j)
    have hset (x : Fin 5) : x∈U h ↔ ∃ i, u i=x := by rw [hh]; simp [leftNames,u]
    have kset (x : Fin 5) : x∈U k ↔ ∃ j, v j=x := by rw [kk]; simp [rightNames,v,m]
    have cL := columnColor_real (U h) (code h) u hset
    have cR := columnColor_real (U k) (code k) v kset
    have equal : color (norm3 left).val=color (norm3 right).val :=
      cL.symm.trans ((congrArg Fin.val same).trans cR)
    apply incompatible_color m ov3 _ _ equal
    exact actual_minor pg start f g t others h k ne 3 m (Or.inl ⟨rfl,by omega,by omega⟩)
      p _ _ (left 0) (right 0) (fun i => free _ _ ((hset _).mpr ⟨i,rfl⟩))
      (fun j => free _ _ ((kset _).mpr ⟨j,rfl⟩)) (norm3_eq left) (norm3_eq right)

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Ordinary103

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

theorem unit_bit (d : Input) (v : Var) : test {v} d ↔ assignment d v = true := by
  cases h : assignment d v <;> simp [test,Finset.filter_singleton,h]

end PEqualNP.Outside.Astra178.Ordinary103

namespace PEqualNP.Outside.RectangleSearch

section Boxes

variable {H B : Type} [DecidableEq H] [DecidableEq B]

abbrev Box (H B : Type) := H → Finset B

def inside (G : Box H B) (d : H → B) := ∀ j, d j∈G j

end Boxes

section Programs

variable {X V : Type}

inductive Solves (allowed : (X → Prop) → Prop) (test : V → X → Prop) :
    List (X → Prop) → List V → Prop
  | done {gs} {vs} {G} (fromPool : G∈gs) (full : ∀ d, G d) : Solves allowed test gs vs
  | use {gs} {vs} {A C G : X → Prop} (v : V)
      (left : A∈gs) (right : C∈gs) (shape : allowed G)
      (yes : ∀ d, G d → test v d → A d) (no : ∀ d, G d → ¬test v d → C d)
      (later : Solves allowed test (G::gs) vs) : Solves allowed test gs (v::vs)

theorem fiber_in_pool {allowed : (X → Prop) → Prop} {test : V → X → Prop}
    {gs : List (X → Prop)} {vs : List V} (ok : Solves allowed test gs vs) (d : X) :
    ∃ A∈gs, ∀ e, (∀ v∈vs, test v e ↔ test v d) → A e := by
  induction ok with
  | done mem full => exact ⟨_,mem,fun e _ => full e⟩
  | @use gs vs A C G v left right shape yes no later ih =>
    obtain ⟨D,m,all⟩ := ih
    have cover (e) (same : ∀ q∈v::vs, test q e ↔ test q d) : D e :=
      all e (fun q h => same q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp m with rfl|old
    · by_cases hd : test v d
      · exact ⟨A,left,fun e sig => yes e (cover e sig) ((sig v (by simp)).mpr hd)⟩
      · exact ⟨C,right,fun e sig => no e (cover e sig) (fun he => hd ((sig v (by simp)).mp he))⟩
    · exact ⟨_,old,cover⟩

theorem enlarge_pool {allowed : (X → Prop) → Prop} {test : V → X → Prop}
    {gs : List (X → Prop)} {vs : List V} (ok : Solves allowed test gs vs) :
    ∀ hs : List (X → Prop), (∀ G∈gs, ∃ H∈hs, ∀ d, G d → H d) → Solves allowed test hs vs := by
  induction ok with
  | done mem full =>
    intro hs enlarge
    obtain ⟨H,old,cover⟩ := enlarge _ mem
    exact .done old (fun d => cover d (full d))
  | @use gs vs A C G v left right shape yes no later ih =>
    intro hs enlarge
    obtain ⟨A',am,ca⟩ := enlarge _ left
    obtain ⟨C',cm,cc⟩ := enlarge _ right
    apply Solves.use v am cm shape
      (fun d gd h => ca d (yes d gd h)) (fun d gd h => cc d (no d gd h))
    apply ih
    intro D m
    rcases List.mem_cons.mp m with rfl|old
    · exact ⟨_,by simp,fun _ h => h⟩
    · obtain ⟨K,k,sub⟩ := enlarge _ old
      exact ⟨K,List.mem_cons_of_mem _ k,sub⟩

theorem restrict_game {Y W : Type} (embed : Y → X) (project : V → Option W)
    {allowed : (X → Prop) → Prop} {smaller : (Y → Prop) → Prop}
    {test : V → X → Prop} {ask : W → Y → Prop}
    (shapes : ∀ G, allowed G → smaller (fun e => G (embed e)))
    (bit : ∀ v w, project v=some w → ∀ e, test v (embed e) ↔ ask w e)
    (fixed : ∀ v, project v=none → (∀ e, test v (embed e)) ∨ (∀ e, ¬test v (embed e)))
    {gs : List (X → Prop)} {vs : List V} (ok : Solves allowed test gs vs) :
    Solves smaller ask (gs.map fun G e => G (embed e)) (vs.filterMap project) := by
  induction ok with
  | done mem full =>
    exact .done (List.mem_map.mpr ⟨_,mem,rfl⟩) (fun e => full (embed e))
  | @use gs vs A C G v left right g yes no later ih =>
    let cut (D : X → Prop) : Y → Prop := fun e => D (embed e)
    have a : cut A∈gs.map cut := List.mem_map.mpr ⟨_,left,rfl⟩
    have c : cut C∈gs.map cut := List.mem_map.mpr ⟨_,right,rfl⟩
    change Solves smaller ask (cut G::gs.map cut) (vs.filterMap project) at ih
    cases eq : project v with
    | some w =>
      simp only [List.filterMap_cons,eq] 
      exact .use w a c (shapes _ g)
        (fun e gd hit => yes (embed e) gd ((bit v w eq e).mpr hit))
        (fun e gd miss => no (embed e) gd (fun hit => miss ((bit v w eq e).mp hit))) ih
    | none =>
      simp only [List.filterMap_cons,eq]
      apply enlarge_pool ih
      intro D m
      rcases List.mem_cons.mp m with rfl|old
      · rcases fixed v eq with allYes|allNo
        · exact ⟨cut A,a,fun e gd => yes (embed e) gd (allYes e)⟩
        · exact ⟨cut C,c,fun e gd => no (embed e) gd (allNo e)⟩
      · exact ⟨_,old,fun _ h => h⟩

end Programs

end PEqualNP.Outside.RectangleSearch

namespace PEqualNP.Outside.RectangleSearch

abbrev BigPoint := Fin 4 → Fin 5

abbrev LittlePoint := Fin 3 → Fin 4

abbrev BigCell := Fin 5 × Fin 4

abbrev LittleCell := Fin 4 × Fin 3

noncomputable def deleteIndex {n : Nat} [NeZero n] (p x : Fin (n+1)) : Fin n :=
  if h : x=p then 0 else Classical.choose (Fin.exists_succAbove_eq h)

private theorem restore_index {n : Nat} [NeZero n] {p x : Fin (n+1)} (h : x≠p) :
    p.succAbove (deleteIndex p x)=x := by
  simpa [deleteIndex,h] using Classical.choose_spec (Fin.exists_succAbove_eq h)

private theorem delete_insert {n : Nat} [NeZero n] (p : Fin (n+1)) (i : Fin n) :
    deleteIndex p (p.succAbove i)=i :=
  Fin.succAbove_right_injective (restore_index (Fin.succAbove_ne p i))

noncomputable def embedPoint (cut : BigCell) (d : LittlePoint) : BigPoint := fun j =>
  if j=cut.2 then cut.1 else cut.1.succAbove (d (deleteIndex cut.2 j))

private theorem at_other (c : BigCell) (d : LittlePoint) (j : Fin 3) :
    embedPoint c d (c.2.succAbove j)=c.1.succAbove (d j) := by
  simp [embedPoint,Fin.succAbove_ne,delete_insert]

noncomputable def projectCell (c v : BigCell) : Option LittleCell :=
  if v.1≠c.1 ∧ v.2≠c.2 then some (deleteIndex c.1 v.1,deleteIndex c.2 v.2) else none

def asks {H B : Type} (v : B×H) (d : H→B) : Prop := d v.2=v.1

def rect {H B : Type} [DecidableEq H] (G : (H→B)→Prop) : Prop :=
  ∀ a b, G a → G b → ∀ j, G (Function.update a j (b j))

def absent {H B : Type} (i : B) (d : H→B) : Prop := ∀ h, d h≠i

private theorem embed_update (c : BigCell) (a b : LittlePoint) (j : Fin 3) :
    embedPoint c (Function.update a j (b j)) =
    Function.update (embedPoint c a) (c.2.succAbove j) (embedPoint c b (c.2.succAbove j)) := by
  funext h
  by_cases same : h=c.2
  · subst h
    simp [embedPoint,Function.update_of_ne (Ne.symm (Fin.succAbove_ne c.2 j))]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq same
    by_cases kj : k=j
    · subst k
      simp [at_other]
    · have ne : c.2.succAbove k≠c.2.succAbove j := fun e => kj (Fin.succAbove_right_injective e)
      simp [at_other,Function.update_of_ne ne,Function.update_of_ne kj]

theorem project_length (c : BigCell) (vs : List BigCell) :
    (vs.filterMap (projectCell c)).length = (vs.filter fun v => decide (v.1≠c.1 ∧ v.2≠c.2)).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.1≠c.1 ∧ v.2≠c.2 <;> simp [projectCell,h,ih] at *

theorem restrict_missing (c : BigCell) (vs : List BigCell)
    (game : Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : BigPoint → Prop))) vs) :
    Solves rect asks (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint → Prop)))
      (vs.filterMap (projectCell c)) := by
  let em := embedPoint c
  have shapes (G : BigPoint→Prop) (ok : rect G) : rect (fun e => G (em e)) := by
    intro a b ga gb j
    change G (embedPoint c (Function.update a j (b j)))
    rw [embed_update]
    exact ok _ _ ga gb _
  have live (v : BigCell) (w : LittleCell) (eq : projectCell c v=some w) :
      ∀ d, asks v (em d) ↔ asks w d := by
    by_cases h : v.1≠c.1 ∧ v.2≠c.2
    · simp [projectCell,h] at eq
      subst w
      intro d
      change embedPoint c d v.2=v.1 ↔ _
      simp only [embedPoint,if_neg h.2,asks]
      conv_lhs => rhs; rw [←restore_index h.1]
      exact Fin.succAbove_right_inj
    · simp [projectCell,h] at eq
  have fixed (v : BigCell) (eq : projectCell c v=none) :
      (∀ d : LittlePoint, asks v (em d)) ∨ (∀ d : LittlePoint, ¬asks v (em d)) := by
    by_cases h : v.2=c.2
    · by_cases b : v.1=c.1
      · exact Or.inl (fun d => by simp [asks,em,embedPoint,h,b])
      · exact Or.inr (fun d => by simp [asks,em,embedPoint,h,Ne.symm b])
    · have b : v.1=c.1 := by by_contra nb; simp [projectCell,nb,h] at eq
      exact Or.inr (fun d => by simp [asks,em,embedPoint,h,b,Fin.succAbove_ne])
  apply enlarge_pool (restrict_game em (projectCell c) shapes live fixed game)
  intro G m
  obtain ⟨D,dm,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,ieq⟩ := List.mem_ofFn.mp dm
  subst D
  by_cases b : i=c.1
  · refine ⟨absent 0,List.mem_ofFn.mpr ⟨0,rfl⟩,?_⟩
    intro d impossible
    exact False.elim (impossible c.2 (by simp [em,embedPoint,b]))
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b
    refine ⟨absent k,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩
    intro d no j eq
    exact no (c.2.succAbove j) (by simp [em,at_other,eq])

end PEqualNP.Outside.RectangleSearch

namespace PEqualNP.Outside.RectRigidSmall

abbrev Bird := Fin 4

abbrev Hole := Fin 3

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

end PEqualNP.Outside.RectRigidSmall

namespace PEqualNP.Outside.SmallRigid

open PEqualNP.Outside.RectangleSearch

open PEqualNP.Outside.RectRigidSmall

private def onPair (h : Hole) (a b : Bird) (p : Point) : Prop :=
  (p h=a ∨ p h=b) ∧ (∀ k, k≠h → p k≠a ∧ p k≠b) ∧
    ∀ x, x≠a → x≠b → ∃ k, k≠h ∧ p k=x

private def flip (h : Hole) (a b : Bird) (p : Point) : Point :=
  Function.update p h (if p h=a then b else a)

private theorem pair_values (h : Hole) (a b : Bird) (p : Point) (ok : onPair h a b p) (ne : a≠b) :
    (p h=a ∧ flip h a b p h=b) ∨ (p h=b ∧ flip h a b p h=a) := by
  rcases ok.1 with e|e
  · exact Or.inl ⟨e,by simp [flip,e]⟩
  · exact Or.inr ⟨e,by simp [flip,e,Ne.symm ne]⟩

private theorem no_leaf (h : Hole) (a b : Bird) (p : Point) (ok : onPair h a b p) (ne : a≠b)
    (i : Bird) : ¬(leaf i p ∧ leaf i (flip h a b p)) := by
  rintro ⟨l,r⟩
  by_cases ia : i=a
  · subst i
    exact (pair_values h a b p ok ne).elim (fun m => l h m.1) (fun m => r h m.2)
  by_cases ib : i=b
  · subst i
    exact (pair_values h a b p ok ne).elim (fun m => r h m.2) (fun m => l h m.1)
  obtain ⟨j,_,e⟩ := ok.2.2 i ia ib
  exact l j e

private theorem five_in_four : ∀ a b z x y : Bird, a≠b → z≠a → z≠b → x≠y →
    a≠x → a≠y → b≠x → b≠y → z≠x → z≠y → False := by decide

private theorem third_hole : ∀ h k : Hole, ∃ j : Hole, j≠h ∧ j≠k := by decide

private theorem no_old_aligned (o : Hole→Bird) (v w : Cell) (p : Point)
    (privateP : onPair v.2 v.1 (o v.2) p) (vok : v.1≠o v.2) (wok : w.1≠o w.2) (ne : w≠v) :
    ¬(aligned o w p ∧ aligned o w (flip v.2 v.1 (o v.2) p)) := by
  rintro ⟨old,other⟩
  by_cases same : w.2=v.2
  · have nb : w.1≠v.1 := fun e => ne (Prod.ext e same)
    have no : w.1≠o v.2 := by simpa [same] using wok
    obtain ⟨j,nj,atj⟩ := privateP.2.2 w.1 nb no
    exact old j (by simpa [same] using nj) (Or.inl atj)
  · have h := old v.2 (Ne.symm same)
    have k := other v.2 (Ne.symm same)
    obtain ⟨j,jv,jw⟩ := third_hole v.2 w.2
    have third := privateP.2.1 j jv
    have out := old j jw
    have pair : ¬group o w v.1 ∧ ¬group o w (o v.2) := by
      rcases pair_values v.2 v.1 (o v.2) p privateP vok with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨l ▸ h,r ▸ k⟩
      · exact ⟨r ▸ k,l ▸ h⟩
    exact five_in_four _ _ _ _ _ vok third.1 third.2 wok
      (fun e => pair.1 (Or.inl e)) (fun e => pair.1 (Or.inr e))
      (fun e => pair.2 (Or.inl e)) (fun e => pair.2 (Or.inr e))
      (fun e => out (Or.inl e)) (fun e => out (Or.inr e))

private def pairPoint (h : Hole) (a z u : Bird) (first : Hole) : Point :=
  fun k => if k=h then a else if k=first then z else u

private theorem find_order : ∀ (a b x : Bird), a≠b → x≠a → x≠b →
    ∃ y : Bird, y≠a ∧ y≠b ∧ y≠x ∧ ∀ t : Bird, t≠a → t≠b → t=x ∨ t=y := by decide

private theorem outside_pair : ∀ a b : Bird, ∃z : Bird, z≠a ∧ z≠b := by decide

private theorem point_in_side (h : Hole) (a b : Bird) (ne : a≠b) (x : Bird) (side : x=a ∨ x=b)
    (k : Hole) (kh : k≠h) (z : Bird) (za : z≠a) (zb : z≠b) :
    ∃ p, onPair h a b p ∧ p h=x ∧ p k=z := by
  obtain ⟨u,ua,ub,_,covers⟩ := find_order a b z ne za zb
  obtain ⟨j,jh,jk⟩ := third_hole h k
  let p := pairPoint h x z u k
  have ph : p h=x := by simp [p,pairPoint]
  have pk : p k=z := by simp [p,pairPoint,kh]
  have pj : p j=u := by simp [p,pairPoint,jh,jk]
  refine ⟨p,⟨by simpa [ph] using side,?_,?_⟩,ph,pk⟩
  · intro t th
    by_cases eq : t=k
    · exact ⟨by simpa [eq,pk] using za,by simpa [eq,pk] using zb⟩
    · simpa [p,pairPoint,th,eq] using And.intro ua ub
  · intro t ta tb
    rcases covers t ta tb with e|e
    · exact ⟨k,kh,pk.trans e.symm⟩
    · exact ⟨j,jh,pj.trans e.symm⟩

private theorem mix_three (G : Point→Prop) (shape : rectangle G) (d : Point)
    (coords : ∀ k, ∃p, G p ∧ p k=d k) : G d := by
  obtain ⟨p,hp,p0⟩ := coords 0
  obtain ⟨q,hq,q1⟩ := coords 1
  obtain ⟨r,hr,r2⟩ := coords 2
  have m := shape _ _ (shape _ _ hp hq 1) hr 2
  have eq : Function.update (Function.update p 1 (q 1)) 2 (r 2)=d := by
    funext k
    fin_cases k <;> simp_all [Function.update]
  exact eq ▸ m

private theorem mandatory_of_private (o : Hole→Bird) (v : Cell) (vok : v.1≠o v.2)
    (G : Point→Prop) (shape : rectangle G) (all : ∀p, onPair v.2 v.1 (o v.2) p → G p) :
    ∀d, mandatory o v d → G d := by
  intro d good
  apply mix_three G shape d
  intro k
  by_cases same : k=v.2
  · obtain ⟨j,jh,_⟩ := third_hole v.2 v.2
    obtain ⟨z,za,zb⟩ := outside_pair v.1 (o v.2)
    obtain ⟨p,m,ph,_⟩ := point_in_side v.2 v.1 (o v.2) vok (d v.2) good.1 j jh z za zb
    exact ⟨p,all p m,by simpa [same] using ph⟩
  · have out := good.2 k same
    obtain ⟨p,m,_,pk⟩ := point_in_side v.2 v.1 (o v.2) vok v.1 (Or.inl rfl) k same (d k)
      (fun e => out (Or.inl e)) (fun e => out (Or.inr e))
    exact ⟨p,all p m,pk⟩

private def known (o : Hole→Bird) (vs : List Cell) (G : Point→Prop) : Prop :=
  (∃ i,∀ d, G d → leaf i d) ∨ ∃ w : Cell,w∉vs ∧ w.1≠o w.2 ∧ ∀d,G d → aligned o w d

private theorem tight_impossible (o : Hole→Bird) {vs : List Cell} {gs : List (Point→Prop)}
    (S : Solves rect asks gs vs) (nd : vs.Nodup) (legal : ∀v∈vs, v.1≠o v.2)
    (bounds : ∀G∈gs, known o vs G) : False := by
  induction S with
  | @done gs vs G mem all =>
    rcases bounds G mem with ⟨i,L⟩|⟨w,_,_,lim⟩
    · exact L _ (all (fun _ => i)) 0 rfl
    · obtain ⟨j,ne,_⟩ := third_hole w.2 w.2
      exact lim _ (all (fun _ => w.1)) j ne (Or.inl rfl)
  | @use gs vs A B G v left right shape yes no later ih =>
    have vmem : v∈v::vs := List.mem_cons_self ..
    have vok := legal v vmem
    have old (C) (hc : C∈gs) : targets o v C := by
      rcases bounds C hc with l|⟨w,absentW,wok,wbound⟩
      · exact Or.inl l
      · exact Or.inr ⟨w,fun e => absentW (e ▸ vmem),wok,wbound⟩
    have all (p) (priv : onPair v.2 v.1 (o v.2) p) : G p := by
      let q := flip v.2 v.1 (o v.2) p
      have sameTest (u) (um : u∈vs) : asks u q ↔ asks u p := by
        by_cases eq : u.2=v.2
        · have uv : u.1≠v.1 := fun e => (List.nodup_cons.mp nd).1 ((Prod.ext e eq) ▸ um)
          have uo : u.1≠o v.2 := by simpa [eq] using legal u (List.mem_cons_of_mem _ um)
          rcases pair_values v.2 v.1 (o v.2) p priv vok with ⟨l,r⟩|⟨l,r⟩ <;>
            simp [asks,eq,q,l,r,Ne.symm uv,Ne.symm uo]
        · simp [asks,q,flip,Function.update_of_ne eq]
      obtain ⟨D,mem,covers⟩ := fiber_in_pool later p
      have dp := covers p (fun _ _ => Iff.rfl)
      have dq := covers q sameTest
      rcases List.mem_cons.mp mem with rfl|dm
      · exact dp
      · rcases old D dm with ⟨i,dominates⟩|⟨w,ne,wok,dominates⟩
        · exact (no_leaf v.2 v.1 (o v.2) p priv vok i ⟨dominates _ dp,dominates _ dq⟩).elim
        · exact (no_old_aligned o v w p priv vok wok ne ⟨dominates _ dp,dominates _ dq⟩).elim
    have strong := rigid_gate o v G A B vok shape (mandatory_of_private o v vok G shape all)
      yes no (old _ left) (old _ right)
    apply ih (List.nodup_cons.mp nd).2 (fun u m => legal u (List.mem_cons_of_mem _ m))
    intro C cm
    rcases List.mem_cons.mp cm with rfl|cm
    · exact Or.inr ⟨v,(List.nodup_cons.mp nd).1,vok,strong⟩
    · rcases bounds C cm with l|⟨w,n,m,lim⟩
      · exact Or.inl l
      · exact Or.inr ⟨w,fun h => n (List.mem_cons_of_mem _ h),m,lim⟩

theorem tight_nine_impossible (o : Hole→Bird) (vs : List Cell)
    (S : Solves rect asks (List.ofFn (fun i : Bird => (absent i : Point→Prop))) vs)
    (nd : vs.Nodup) (legal : ∀v∈vs,v.1≠o v.2) : False := by
  apply tight_impossible o S nd legal
  intro G m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact Or.inl ⟨i,fun _ h => h⟩

end PEqualNP.Outside.SmallRigid

namespace PEqualNP.Outside.Small10

abbrev LittlePoint := Fin 3 → Fin 4

abbrev LittleCell := Fin 4 × Fin 3

def asks (v : LittleCell) (d : LittlePoint) : Prop := d v.2 = v.1

def rect (G : LittlePoint → Prop) : Prop :=
  ∀ a b, G a → G b → ∀ h, G (Function.update a h (b h))

def absent (i : Fin 4) (d : LittlePoint) : Prop := ∀ h, d h ≠ i

inductive Solves (allowed : (LittlePoint → Prop) → Prop) :
    List (LittlePoint → Prop) → List LittleCell → Prop
  | done {gs vs} {G} (fromPool : G ∈ gs) (full : ∀ d, G d) : Solves allowed gs vs
  | use {gs vs} {A C G : LittlePoint → Prop} (v : LittleCell)
      (left : A ∈ gs) (right : C ∈ gs) (shape : allowed G)
      (yes : ∀ d, G d → asks v d → A d)
      (no : ∀ d, G d → ¬asks v d → C d)
      (later : Solves allowed (G::gs) vs) : Solves allowed gs (v::vs)

theorem fiber_in_pool {allowed : (LittlePoint → Prop) → Prop}
    {gs : List (LittlePoint → Prop)} {vs : List LittleCell}
    (ok : Solves allowed gs vs) (d : LittlePoint) :
    ∃ A ∈ gs, ∀ e, (∀ v ∈ vs, asks v e ↔ asks v d) → A e := by
  induction ok with
  | done mem full => exact ⟨_,mem,fun e _ => full e⟩
  | @use gs vs A C G v left right shape yes no later ih =>
    obtain ⟨D,m,all⟩ := ih
    have cover (e) (same : ∀ q∈v::vs, asks q e ↔ asks q d) : D e :=
      all e (fun q h => same q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp m with rfl | old
    · by_cases hd : asks v d
      · exact ⟨A,left,fun e sig => yes e (cover e sig) ((sig v (by simp)).mpr hd)⟩
      · exact ⟨C,right,fun e sig => no e (cover e sig) (fun he => hd ((sig v (by simp)).mp he))⟩
    · exact ⟨_,old,cover⟩

private def onPair (h : Fin 3) (a b : Fin 4) (p : LittlePoint) : Prop :=
  (p h=a ∨ p h=b) ∧ (∀ k, k≠h → p k≠a ∧ p k≠b) ∧
    ∀ x, x≠a → x≠b → ∃ k, k≠h ∧ p k=x

private def flip (h : Fin 3) (a b : Fin 4) (p : LittlePoint) : LittlePoint :=
  Function.update p h (if p h=a then b else a)

private theorem pair_values (h : Fin 3) (a b : Fin 4) (p : LittlePoint)
    (ok : onPair h a b p) (ne : a≠b) :
    (p h=a ∧ flip h a b p h=b) ∨ (p h=b ∧ flip h a b p h=a) := by
  rcases ok.1 with e|e
  · exact Or.inl ⟨e,by simp [flip,e]⟩
  · exact Or.inr ⟨e,by simp [flip,e,Ne.symm ne]⟩

private theorem no_leaf (h : Fin 3) (a b : Fin 4) (p : LittlePoint)
    (ok : onPair h a b p) (ne : a≠b) (i : Fin 4) :
    ¬(absent i p ∧ absent i (flip h a b p)) := by
  rintro ⟨l,r⟩
  by_cases ia : i=a
  · subst i
    exact (pair_values h a b p ok ne).elim (fun m => l h m.1) (fun m => r h m.2)
  by_cases ib : i=b
  · subst i
    exact (pair_values h a b p ok ne).elim (fun m => r h m.2) (fun m => l h m.1)
  obtain ⟨j,_,e⟩ := ok.2.2 i ia ib
  exact l j e

private theorem third_hole : ∀ h k : Fin 3, ∃ j : Fin 3, j≠h ∧ j≠k := by decide

private theorem find_order : ∀ (a b x : Fin 4), a≠b → x≠a → x≠b →
    ∃ y : Fin 4, y≠a ∧ y≠b ∧ y≠x ∧ ∀ t : Fin 4, t≠a → t≠b → t=x ∨ t=y := by decide

private theorem outside_pair : ∀ a b : Fin 4, ∃z : Fin 4, z≠a ∧ z≠b := by decide

private def pairPoint (h : Fin 3) (a z u : Fin 4) (first : Fin 3) : LittlePoint :=
  fun k => if k=h then a else if k=first then z else u

private theorem point_in_side (h : Fin 3) (a b : Fin 4) (ne : a≠b) (x : Fin 4)
    (side : x=a ∨ x=b) (k : Fin 3) (kh : k≠h) (z : Fin 4) (za : z≠a) (zb : z≠b) :
    ∃ p, onPair h a b p ∧ p h=x ∧ p k=z := by
  obtain ⟨u,ua,ub,_,covers⟩ := find_order a b z ne za zb
  obtain ⟨j,jh,jk⟩ := third_hole h k
  let p := pairPoint h x z u k
  have ph : p h=x := by simp [p,pairPoint]
  have pk : p k=z := by simp [p,pairPoint,kh]
  have pj : p j=u := by simp [p,pairPoint,jh,jk]
  refine ⟨p,⟨by simpa [ph] using side,?_,?_⟩,ph,pk⟩
  · intro t th
    by_cases eq : t=k
    · exact ⟨by simpa [eq,pk] using za,by simpa [eq,pk] using zb⟩
    · simpa [p,pairPoint,th,eq] using And.intro ua ub
  · intro t ta tb
    rcases covers t ta tb with e|e
    · exact ⟨k,kh,pk.trans e.symm⟩
    · exact ⟨j,jh,pj.trans e.symm⟩

private theorem two_unqueried (Q : Finset (Fin 4)) (hc : Q.card≤2) :
    ∃ i j : Fin 4, i≠j ∧ i∉Q ∧ j∉Q := by
  revert Q hc
  decide

def askedBirds (vs : List LittleCell) (h : Fin 3) : Finset (Fin 4) :=
  ((vs.filter fun v => decide (v.2=h)).map Prod.fst).toFinset

def askedAt (vs : List LittleCell) (h : Fin 3) : Nat :=
  (vs.filter fun v => decide (v.2=h)).length

private theorem mem_askedBirds {vs : List LittleCell} {h : Fin 3} {q : LittleCell}
    (hq : q∈vs) (qh : q.2=h) : q.1∈askedBirds vs h := by
  have hf : q ∈ vs.filter (fun v => decide (v.2=h)) :=
    List.mem_filter.mpr ⟨hq, by simp [qh]⟩
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨q,hf,rfl⟩

theorem each_hole_three_distinct {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (h : Fin 3) : 3 ≤ (askedBirds vs h).card := by
  classical
  by_contra bad
  have small : (askedBirds vs h).card≤2 := by omega
  obtain ⟨i,j,hij,hi,hj⟩ := two_unqueried (askedBirds vs h) small
  obtain ⟨z,za,zb⟩ := outside_pair i j
  let k : Fin 3 := h.succAbove 0
  have kh : k≠h := Fin.succAbove_ne h 0
  obtain ⟨d,hpair,dh,dk⟩ := point_in_side h i j hij i (Or.inl rfl) k kh z za zb
  have same : ∀ q∈vs, asks q (flip h i j d) ↔ asks q d := by
    intro q hq
    by_cases qh : q.2=h
    · have qnoti : q.1≠i := by
        intro eq
        have : i∈askedBirds vs h := eq ▸ mem_askedBirds hq qh
        exact hi this
      have qnotj : q.1≠j := by
        intro eq
        have : j∈askedBirds vs h := eq ▸ mem_askedBirds hq qh
        exact hj this
      have hdFalse : ¬asks q (flip h i j d) := by
        simpa [asks,flip,qh,dh,Ne.symm hij] using (Ne.symm qnotj)
      have heFalse : ¬asks q d := by simpa [asks,qh,dh] using (Ne.symm qnoti)
      exact iff_of_false hdFalse heFalse
    · simp [asks,flip,Function.update_of_ne qh]
  obtain ⟨A,mem,cover⟩ := fiber_in_pool S d
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp mem
  subst A
  have Ad : absent k d := cover d (by intro q hq; rfl)
  have Ae : absent k (flip h i j d) := cover (flip h i j d) same
  exact no_leaf h i j d hpair hij k ⟨Ad,Ae⟩

theorem each_hole_three_queries {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (h : Fin 3) : 3 ≤ askedAt vs h := by
  have hc : (askedBirds vs h).card ≤ askedAt vs h := by
    classical
    unfold askedBirds askedAt
    calc
      _ ≤ (((vs.filter fun v => decide (v.2=h)).map Prod.fst).length) := List.toFinset_card_le _
      _ = _ := by simp
  exact (each_hole_three_distinct S h).trans hc

private theorem one_cell_count : ∀ v : LittleCell, (∑ h : Fin 3, if v.2=h then 1 else 0 : Nat)=1 := by
  intro v
  simp

private theorem sum_askedAt (vs : List LittleCell) :
    (∑ h : Fin 3, askedAt vs h) = vs.length := by
  induction vs with
  | nil => simp [askedAt]
  | cons v vs ih =>
    have split (h : Fin 3) : askedAt (v::vs) h = askedAt vs h + (if v.2=h then 1 else 0) := by
      by_cases eq : v.2=h <;> simp [askedAt,eq]
    rw [Finset.sum_congr rfl (fun h _ => split h),Finset.sum_add_distrib,ih]
    rw [one_cell_count v]
    simp

theorem nine_tight_counts {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (hle : vs.length≤9) :
    (∀ h, askedAt vs h=3) ∧ (∀ h, (askedBirds vs h).card=3) := by
  have h0 := each_hole_three_queries S (0 : Fin 3)
  have h1 := each_hole_three_queries S (1 : Fin 3)
  have h2 := each_hole_three_queries S (2 : Fin 3)
  have hsum : askedAt vs 0 + askedAt vs 1 + askedAt vs 2 = vs.length := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using sum_askedAt vs
  constructor
  · intro h
    fin_cases h <;> simp at * <;> omega
  · intro h
    have atEq : askedAt vs h=3 := by fin_cases h <;> simp at * <;> omega
    have lower := each_hole_three_distinct S h
    have upper : (askedBirds vs h).card≤askedAt vs h := by
      classical
      unfold askedBirds askedAt
      calc
        _ ≤ (((vs.filter fun v => decide (v.2=h)).map Prod.fst).length) := List.toFinset_card_le _
        _ = _ := by simp
    omega

private theorem askedBirds_eq_image (vs : List LittleCell) (h : Fin 3) :
    askedBirds vs h = (vs.toFinset.filter fun v => v.2=h).image Prod.fst := by
  classical
  ext b
  simp [askedBirds, List.mem_toFinset, List.mem_map, List.mem_filter]

private theorem cellsAt_card (Q : Finset LittleCell) (h : Fin 3) :
    (Q.filter fun v => v.2=h).card = ((Q.filter fun v => v.2=h).image Prod.fst).card := by
  classical
  symm
  apply Finset.card_image_iff.mpr
  intro a ha b hb eq
  apply Prod.ext
  · exact eq
  · exact (Finset.mem_filter.mp ha).2 |>.trans (Finset.mem_filter.mp hb).2.symm

private theorem partition_card (Q : Finset LittleCell) :
    (∑ h : Fin 3, (Q.filter fun v => v.2=h).card) = Q.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem query_set_card_ge_nine {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs) :
    9≤vs.toFinset.card := by
  classical
  have each (h : Fin 3) : 3≤(vs.toFinset.filter fun v => v.2=h).card := by
    rw [cellsAt_card, ← askedBirds_eq_image]
    exact each_hole_three_distinct S h
  have lower := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin 3 => (3:Nat))
    (g:=fun h => (vs.toFinset.filter fun v => v.2=h).card) (fun h _ => each h)
  rw [partition_card] at lower
  have count : (∑ _ : Fin 3, (3:Nat))=9 := by decide
  rw [count] at lower
  exact lower

private theorem dup_short {α : Type} [DecidableEq α] (xs : List α) (bad : ¬xs.Nodup) :
    xs.toFinset.card < xs.length := by
  induction xs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases m : x∈xs
    · have c := List.toFinset_card_le xs
      simpa [List.toFinset_cons,m] using Nat.lt_succ_of_le c
    · have n : ¬xs.Nodup := fun h => bad (List.nodup_cons.mpr ⟨m,h⟩)
      simpa [List.toFinset_cons,m] using Nat.succ_lt_succ (ih n)

theorem nine_nodup {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (hle : vs.length≤9) : vs.Nodup := by
  by_contra bad
  have low := query_set_card_ge_nine S
  have high : vs.toFinset.card≤vs.length := List.toFinset_card_le vs
  have strict := dup_short vs bad
  omega

private theorem missingBird_profile {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (hle : vs.length≤9) (h : Fin 3) :
    ∃ o : Fin 4, ∀ b, (b∈askedBirds vs h ↔ b≠o) := by
  classical
  have counts := nine_tight_counts S hle
  have qc : (askedBirds vs h).card=3 := counts.2 h
  let Q := askedBirds vs h
  have cardComp : ((Finset.univ : Finset (Fin 4)) \ Q).card=1 := by
    have c := Finset.card_sdiff_of_subset (Finset.subset_univ Q)
    have u : (Finset.univ : Finset (Fin 4)).card=4 := by decide
    rw [u,qc] at c
    omega
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp cardComp
  refine ⟨o,?_⟩
  intro b
  have oComp : o∈(Finset.univ : Finset (Fin 4))\Q := by rw [ho]; simp
  have onot : o∉Q := (Finset.mem_sdiff.mp oComp).2
  constructor
  · intro hb hbo
    exact onot (hbo ▸ hb)
  · intro hbo
    by_contra hb
    have comp : b∈(Finset.univ : Finset (Fin 4))\Q := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _, by simpa [Q] using hb⟩
    rw [ho] at comp
    have : b=o := Finset.mem_singleton.mp comp
    exact hbo this

theorem nine_inventory {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs)
    (hle : vs.length≤9) :
    vs.Nodup ∧ ∃ o : Fin 3→Fin 4, ∀ h b, ((b,h)∈vs ↔ b≠o h) := by
  classical
  refine ⟨nine_nodup S hle, ?_⟩
  have profile (h : Fin 3) := missingBird_profile S hle h
  let o : Fin 3→Fin 4 := fun h => Classical.choose (profile h)
  refine ⟨o,?_⟩
  intro h b
  have hp := Classical.choose_spec (profile h)
  have eqmem : ((b,h)∈vs) ↔ b∈askedBirds vs h := by
    rw [askedBirds_eq_image]
    simp
  rw [eqmem]
  exact hp b

end PEqualNP.Outside.Small10

namespace PEqualNP.Outside.SmallRigid

open PEqualNP.Outside.RectangleSearch

private theorem localInventory {gs : List (LittlePoint→Prop)} {vs : List LittleCell}
    (S : Solves rect asks gs vs) : Small10.Solves Small10.rect gs vs := by
  induction S with
  | done mem full => exact .done mem full
  | use v left right shape yes no later ih => exact .use v left right shape yes no ih

theorem ten_questions (vs : List LittleCell)
    (S : Solves rect asks (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs) :
    10≤vs.length := by
  by_contra! short
  obtain ⟨nd,o,profile⟩ := Small10.nine_inventory (localInventory S) (by omega)
  exact tight_nine_impossible o vs S nd (fun v m => (profile v.2 v.1).mp m)

end PEqualNP.Outside.SmallRigid

namespace PEqualNP.Outside.RestrictionBudgets

abbrev Cell := Fin 5 × Fin 4

def survives (c v : Cell) : Bool := decide (v.1≠c.1 ∧ v.2≠c.2)

def kept (vs : List Cell) (c : Cell) : Nat := (vs.filter (survives c)).length

def outsideHole (vs : List Cell) (h : Fin 4) : Nat :=
  (vs.filter fun v => decide (v.2≠h)).length

private theorem four_other_birds : ∀ b : Fin 5, (∑ a : Fin 5, if b≠a then 1 else 0 : Nat)=4 := by decide

private theorem three_other_holes : ∀ h : Fin 4, (∑ k : Fin 4, if h≠k then 1 else 0 : Nat)=3 := by decide

theorem bird_sum (vs : List Cell) (h : Fin 4) :
    (∑ b : Fin 5, kept vs (b,h))=4*outsideHole vs h := by
  induction vs with
  | nil => simp [kept,outsideHole]
  | cons v vs ih =>
    by_cases same : v.2=h
    · simpa [kept,survives,same,outsideHole] using ih
    · have split (b : Fin 5) : kept (v::vs) (b,h)=kept vs (b,h)+(if v.1≠b then 1 else 0) := by
        by_cases eq : v.1=b <;> simp [kept,survives,eq,same]
      rw [Finset.sum_congr rfl (fun b _ => split b),Finset.sum_add_distrib,ih,four_other_birds]
      simp [outsideHole,same,Nat.mul_succ]

theorem hole_sum (vs : List Cell) : (∑ h : Fin 4, outsideHole vs h)=3*vs.length := by
  induction vs with
  | nil => simp [outsideHole]
  | cons v vs ih =>
    have split (h : Fin 4) : outsideHole (v::vs) h=outsideHole vs h+(if v.2≠h then 1 else 0) := by
      by_cases eq : v.2=h <;> simp [outsideHole,eq]
    rw [Finset.sum_congr rfl (fun h _ => split h),Finset.sum_add_distrib,ih,three_other_holes]
    simp [Nat.mul_succ]

theorem eighteen_queries (vs : List Cell) (lower : ∀ c, 10≤kept vs c) : 18≤vs.length := by
  have row (h : Fin 4) : 13≤outsideHole vs h := by
    have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5)))
      (f:=fun _ => (10:Nat)) (g:=fun b => kept vs (b,h)) (fun b _ => lower (b,h))
    rw [bird_sum] at s
    have eq : (∑ _ : Fin 5, (10:Nat))=50 := by decide
    rw [eq] at s
    omega
  have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4)))
    (f:=fun _ => (13:Nat)) (g:=outsideHole vs) (fun h _ => row h)
  rw [hole_sum] at s
  have eq : (∑ _ : Fin 4, (13:Nat))=52 := by decide
  rw [eq] at s
  omega

end PEqualNP.Outside.RestrictionBudgets

namespace PEqualNP.Outside.Astra178.Ordinary103

open PEqualNP.ProofComplexity CollisionCount

open PEqualNP.Outside

private theorem compile_rect {t : List (Action Var)} (ht : Traced raw t) :
    (∀ e ∈ t, simple e) → (∀ C∈t.map Action.output, RectRigid.rectangle (bad C)) → ∃ gs vs, Program gs vs ∧ vs.length = total t cost ∧ (∀ G∈gs, RectRigid.rectangle (bad G)) ∧ ∀ C ∈ t.map Action.output, Avail gs C := by
  classical
  induction ht with
  | nil => exact fun _ _ => ⟨[],[],.nil,rfl,by simp,by simp⟩
  | @cons e t _ rule input ih =>
    intro hypoth rectangles
    obtain ⟨gs,vs,pg,ln,oldRect,old⟩ := ih (fun e he => hypoth e (List.mem_cons_of_mem _ he)) (fun C h => rectangles C (List.mem_cons_of_mem _ h))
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
      obtain ⟨v,hv⟩ := hypoth (.res C D f) (List.mem_cons_self ..)
      let G := C.erase (f,false) ∪ D.erase (f,true)
      by_cases zs : universal C ∨ universal D
      · refine ⟨gs,vs,pg,by simpa [total,cost,zs] using ln,oldRect,reuse G ?_⟩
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
        refine ⟨G::gs,v::vs,.query v pg ra rb (hv ▸ lft) (hv ▸ rgt),by simpa [total,cost,zs,Nat.add_comm] using congrArg Nat.succ ln,?_,?_⟩
        · intro U hu
          rcases List.mem_cons.mp hu with rfl|old
          · exact rectangles _ (List.mem_cons_self ..)
          · exact oldRect _ old
        · intro L h
          rcases List.mem_cons.mp h with eq|mem
          · exact ⟨G,Or.inr (List.mem_cons_self ..),by cases eq; exact fun _ h => h⟩
          · exact lift_avail (old _ mem)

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

theorem rectangular_restriction_game {t : List (Action Var)} (trace : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output)
    (sim : ∀ e∈t, simple e) (shape : ∀ C∈t.map Action.output, RectRigid.rectangle (bad C)) :
    ∃ vs : List Var, 85+total t Action.weakCost+vs.length≤t.length ∧
      Solves rect asks (List.ofFn (fun i : Fin 5 => (absent i : Input→Prop))) vs := by
  obtain ⟨gs,vs,pg,len,rects,available⟩ := compile_rect trace sim shape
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

theorem ordinary_from_ten {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : Guard)∈t.map Action.output) (small : total t Action.weakCost≤1) :
    103+total t Action.weakCost≤t.length :=
  one_weak_from_three_holes SmallRigid.ten_questions ht empty small

end PEqualNP.Outside.Astra178.Ordinary103

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount MultiCutTree

theorem three_items {α : Type} (l : List α) (len : l.length=3) :
    ∃ a b c, l=[a,b,c] := by
  cases l with
  | nil => simp at len
  | cons a as =>
    cases as with
    | nil => simp at len
    | cons b bs =>
      cases bs with
      | nil => simp at len
      | cons c cs =>
        have e : cs=[] := List.length_eq_zero_iff.mp (by simpa using len)
        exact ⟨a,b,c,by simp [e]⟩

theorem actual_short_103 {t : List (Action Var)} (ht : Traced raw t) (zero : (∅ : Guard)∈t.map Action.output)
    (short : t.length≤102) (weak : 2≤total t Action.weakCost)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+10) : False := by
  let fs := retained t
  have eq : nonUnitStep=nonUnit := by funext e; cases e <;> rfl
  have maxN := at_most_three_nonunit ht zero short stars
  rw [eq] at maxN
  obtain ⟨budget,limit⟩ := retained_size_facts ht zero
  change 85+total t Action.weakCost+fs.length≤t.length at budget
  change (otherForms fs).length≤total t nonUnit at limit
  by_cases one : (otherForms fs).length≤1
  · exact eliminate_one_retained ht zero short one weak
  have pay := weak_min_when_two ht zero short stars (by rw [eq]; omega)
  rw [eq] at pay
  obtain ⟨gs,pg,_,av⟩ := compileTracked ht
  obtain ⟨C,reg,miss⟩ := av ∅ zero
  have full (d : Input) : bad C d := miss d (by simp [bad,LinClauseSat])
  have cost := split_forms_cost fs
  by_cases two : (otherForms fs).length≤2
  · have success (d : Input) : ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i := by
      obtain ⟨i,hi⟩ := program_signature pg d C reg
      exact ⟨i,fun x sig => hi x sig (full x)⟩
    apply few_parity_list_impossible fs success two (by omega) <;> omega
  · obtain ⟨f,g,k,current⟩ := three_items (otherForms fs) (by omega)
    exact no_three_retained_board pg ⟨C,reg,full⟩ f g k current (by change (unitCells fs).card≤8; omega)

theorem finish_103_with_ordinary (π : List (LinClause Var)) (ref : IsLinRefutation (PHP 5 4) π)
    (ordinary : ∀ {t : List (Action Var)}, Traced raw t → (∅ : Guard)∈t.map Action.output →
      total t Action.weakCost≤1 → 103+total t Action.weakCost≤t.length) : 103≤π.length := by
  classical
  have deriv : IsLinDerivation (↑raw) π := raw_eq.symm ▸ ref.1
  obtain ⟨t,ht,rep⟩ := trace_exists deriv
  have zero : (∅ : Guard)∈t.map Action.output := rep.symm ▸ ref.2
  obtain ⟨u,hu,empty,unique,shorter⟩ := refuting_trace_with_unique_outputs ht zero
  let D := traced_to_indexed_dag hu empty
  have cover := php_trace_star_budget D unique (every_raw_axiom_active D essential)
  have base := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total u Action.weakCost≤u.length at base
  have lower : 103≤u.length := by
    by_contra! low
    by_cases small : total u Action.weakCost≤1
    · have := ordinary hu empty small
      omega
    · exact actual_short_103 hu empty (by omega) (by omega) (by omega)
  simpa only [←rep,List.length_map] using lower.trans shorter

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178

open PEqualNP.ProofComplexity

theorem php54_at_least_103 (π : List (LinClause Var)) (ref : IsLinRefutation (PHP 5 4) π) :
    103≤π.length :=
  Missing.finish_103_with_ordinary π ref (fun ht empty few => Ordinary103.ordinary_from_ten ht empty few)

end PEqualNP.Outside.Astra178


namespace PEqualNP.Outside.Astra178.MultiCut
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht)
theorem components_cost_bound_tight (mass weak borrowed bare allowance : Fin t.length → Nat)
    (bal : ∀ i∈D.nodes, mass i=weak i+
      ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈starCuts D then
        borrowed (D.slotTarget (i,s)) else mass (D.slotTarget (i,s)))
    (rootBare : bare D.root=0)
    (cap : ∀ j∈sharedNodes D, D.outdegree j*borrowed j+bare j≤allowance j) :
    (∑ i∈starCuts D, (mass i+bare i)) ≤ (∑ i∈D.nodes, weak i)+(∑ j∈sharedNodes D, allowance j) := by
  classical
  let K := starCuts D
  let port (j : Fin t.length) := if j∈K then borrowed j else 0
  let fee (i : Fin t.length) := ∑ s∈t[i.val].validSlots, port (D.slotTarget (i,s))
  have split : ∀ i∈D.nodes, mass i=(weak i+fee i)+
      ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈K then 0 else mass (D.slotTarget (i,s)) := by
    intro i hi
    rw [bal i hi,Nat.add_assoc]
    apply congrArg (weak i + ·)
    unfold fee
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases m : D.slotTarget (i,s)∈K <;> simp [port,m,K] at *
  have massEq := allCuts_mass D (K:=K) (starCuts_active D) (starCuts_unit D) mass
      (fun i => weak i+fee i) split
  have degree : (∑ i∈D.nodes, fee i) = ∑ j∈K, D.outdegree j*borrowed j := by
    change (∑ i∈D.nodes, ∑ s∈t[i.val].validSlots, port (D.slotTarget (i,s)))=_
    rw [weightedSlots D port]
    calc
      _ = ∑ j∈D.nodes, if j∈K then D.outdegree j*borrowed j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j∈K <;> simp [port,h]
      _ = ∑ j∈K, D.outdegree j*borrowed j := by
        rw [←Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter,and_iff_right_iff_imp]
        exact fun h => starCuts_active D h
  have rootNot : D.root∉sharedNodes D := fun h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have slotCap : (∑ j∈K, (D.outdegree j*borrowed j+bare j)) ≤ (∑ j∈sharedNodes D, allowance j) := by
    change (∑ j∈insert D.root (sharedNodes D), _)≤_
    rw [Finset.sum_insert rootNot,trace_dag_root_outdegree_zero,rootBare]
    simpa using Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib] at massEq slotCap ⊢
  rw [massEq,degree]
  change _+(∑ x∈K,bare x)≤_
  omega
end PEqualNP.Outside.Astra178.MultiCut
namespace PEqualNP.Outside.Astra178.MultiCutTree
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V))
theorem total_component_cost_tight (unique : (t.map Action.output).Nodup)
    (emptyOut : (∅ : LinClause V)∉K.image edgeClause) :
    (∑ i∈cuts D, (cost (fun C => decide (C∈K.image edgeClause)) (markedAt D K i)+
      bare (markedAt D K i))) ≤
      (∑ i∈D.nodes,(starVal (F:=F) (t:=t) K).localCost t[i.val])+(∑ j∈sharedNodes D, if line (t:=t) j∈K.image edgeClause then 1 else D.outdegree j) := by
  classical
  let v : PieceVal F t := starVal K
  have well (i : Fin t.length) (m : i∈D.nodes) := (full_good D K unique i m).1
  apply components_cost_bound_tight D _ _ (fun j => v.portal (line j)) _ _
  · exact fun i _ => v.component_balance D (cuts D) i
  · apply bare_of_missing K (pieceAt D D.root) (well _ (starCuts_active D (Finset.mem_insert_self ..)))
    change t[D.root.val].output∉_
    rw [D.rootEmpty]
    exact emptyOut
  · intro j hj
    have d : 1<D.outdegree j := (Finset.mem_filter.mp hj).2
    by_cases inside : line (t:=t) j∈K.image edgeClause
    · change D.outdegree j * (if line j∈K.image edgeClause then 0 else 1)+bare _≤_
      simp only [if_pos inside,Nat.mul_zero,Nat.zero_add]
      unfold bare
      split <;> omega
    · have b := bare_of_missing K (pieceAt D j)
          (well _ ((Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2)) inside
      change D.outdegree j * (if line j∈K.image edgeClause then 0 else 1)+bare _≤_
      simp only [if_neg inside,Nat.mul_one,b,Nat.add_zero,le_refl]

theorem forest_cost_closes_tight (unique : (t.map Action.output).Nodup)
    (emptyOut : (∅ : LinClause V)∉K.image edgeClause)
    (occ : ∀ E∈K, ∃ j∈D.nodes,t[j.val]=.ax (edgeClause E))
    (lower : Nat) (forest : ∀ ts : List (T V), (∀ p∈ts,legal F K p) →
      (∀ p∈ts,forced F p) → (∀ E∈K,∃ p∈ts,E∈MarkedCover.edges p) →
      lower ≤ (ts.map (rawWeakCount fun C => decide (C∈K.image edgeClause))).sum+
        (ts.map otherPortalCount).sum+(ts.map bare).sum) :
    lower ≤ (∑ i∈D.nodes,(starVal (F:=F) (t:=t) K).localCost t[i.val])+(∑ j∈sharedNodes D, if line (t:=t) j∈K.image edgeClause then 1 else D.outdegree j) := by
  classical
  let ts := (cuts D).toList.map (markedAt D K)
  have both : ∀ u∈ts,legal F K u ∧ forced F u := by
    intro u hu
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hu
    exact full_good D K unique i (starCuts_active D (Finset.mem_toList.mp m))
  have coverSum := forest ts (fun u m => (both u m).1) (fun u m => (both u m).2) (by
    intro E he
    obtain ⟨i,m,em⟩ := all_edges_somewhere D K unique occ E he
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr m,rfl⟩,em⟩)
  rw [list_cost_and_bare] at coverSum
  let v := starVal (F:=F) (t:=t) K
  have listSum := sum_list_nodes (cuts D) (fun i =>
    cost (fun C => decide (C∈K.image edgeClause)) (markedAt D K i)+bare (markedAt D K i))
  simp only [ts,List.map_map] at coverSum

  exact ((coverSum.trans_eq listSum).trans (total_component_cost_tight D K unique emptyOut))
end PEqualNP.Outside.Astra178.MultiCutTree
namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity CollisionCount MultiCutTree MarkedCover
theorem php_trace_star_tight {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    16≤(∑ i∈D.nodes,rawWeak (Astra178.edges.image encode) t[i.val])+
      (∑ j∈MultiCut.sharedNodes D, if (t[j.val].output)∈Astra178.edges.image encode then 1 else D.outdegree j) := by
  classical
  have absent : (∅ : LinClause Var)∉Astra178.edges.image edgeClause := by
    rintro h
    obtain ⟨E,m,eq⟩ := Finset.mem_image.mp h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    have pos : 0<(critEdge w).card := by rw [crit_edge_card]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have m : (({x} : Finset Var),false)∈edgeClause (critEdge w) :=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    change edgeClause (critEdge w)=∅ at eq
    rw [eq] at m
    exact Finset.notMem_empty _ m
  have eocc (E : Finset Var) (he : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))
  have budget := forest_cost_closes_tight D Astra178.edges unique absent eocc 16 php_forest_star_budget
  have same : (starVal (F:=raw) (t:=t) Astra178.edges).localCost=rawWeak (Astra178.edges.image encode) := by
    funext e
    cases e <;> rfl
  have cf : (edgeClause : Finset Var → LinClause Var) = encode := rfl
  simpa only [same,line,cf] using budget

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree
abbrev RawEdges := Astra178.edges.image (encode (V:=Var))
def rawResN : Action Var → Nat
  | .res C _ _ => if C ∈ RawEdges then 1 else 0
  | _ => 0

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem active_star_resolution_bound (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    16 + (∑ i∈D.nodes,rawResN t[i.val]) ≤ 40 + 2*dagReuseExcess D := by
  classical
  let mark (j : Fin t.length) : Nat := if t[j.val].output ∈ RawEdges then 1 else 0
  let fee (j : Fin t.length) := if t[j.val].output ∈ RawEdges then 1 else D.outdegree j
  have cover := php_trace_star_tight D unique occ
  change 16 ≤ (∑ i∈D.nodes,rawWeak RawEdges t[i.val]) + ∑ j∈sharedNodes D, fee j at cover
  have inputMark (i : Fin t.length) (s : InputSlot) (C) (hs : t[i.val].slotInput s=some C)
      (hc : C∈RawEdges) : mark (D.slotTarget (i,s))=1 := by
    have lineEq := (chosenParent_later ht i s hs).2
    change (if t[(chosenParent ht i s).val].output∈RawEdges then 1 else 0)=1
    simp [lineEq,hc]
  have localUse (i : Fin t.length) :
      rawWeak RawEdges t[i.val]+rawResN t[i.val] ≤
      ∑ s∈t[i.val].validSlots,mark (D.slotTarget (i,s)) := by
    cases eq : t[i.val] with
    | ax C => simp [rawWeak,rawResN,Action.validSlots]
    | weak C E =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .weak C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
    | res C E f =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .left C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
  have slots := (Finset.sum_le_sum (s:=D.nodes) (fun i _ => localUse i)).trans_eq (weightedSlots D mark)
  rw [Finset.sum_add_distrib] at slots
  have rootIn : D.root∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have skip : (∑ j∈sharedNodes D, fee j) =
      ∑ j∈D.nodes, if j∈sharedNodes D then fee j else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,h⟩
    · exact And.right
  have point (j : Fin t.length) (hj : j∈D.nodes) :
      D.outdegree j*mark j+(if j∈sharedNodes D then fee j else 0)
        ≤ mark j+2*(D.outdegree j-1) := by
    by_cases rawJ : t[j.val].output ∈ RawEdges
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_pos rawJ,if_pos cut,Nat.mul_one] <;> omega
      · simp only [mark,fee,if_pos rawJ,if_neg cut,Nat.mul_one] <;> omega
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_neg rawJ,if_pos cut,Nat.mul_zero] <;> omega
      · simp only [mark,fee,if_neg rawJ,if_neg cut,Nat.mul_zero] <;> omega
  have sum := Finset.sum_le_sum (s:=D.nodes) point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have erase := Finset.sum_erase_add D.nodes (fun j => D.outdegree j-1) rootIn
  rw [trace_dag_root_outdegree_zero] at erase
  have excess : (∑ j∈D.nodes,(D.outdegree j-1)) = dagReuseExcess D := by
    simpa [dagReuseExcess] using erase.symm
  have inj : Function.Injective (fun j : Fin t.length => t[j.val].output) := by
    intro x y same
    apply Fin.ext
    apply (unique.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  let X := D.nodes.filter fun j => t[j.val].output ∈ RawEdges
  have sub : X.image (fun j => t[j.val].output) ⊆ RawEdges := by
    intro C h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at num
  have size : RawEdges.card = 40 := (Finset.card_image_of_injective _ encode_inj).trans edges_card
  have count : (∑ j∈D.nodes,mark j) = X.card := by
    change (∑ j∈D.nodes, if t[j.val].output∈RawEdges then 1 else 0) = _
    rw [←Finset.sum_filter]
    simp [X]
  rw [count,excess] at sum
  rw [skip] at cover
  omega

end PEqualNP.Outside.Astra178.ExactStar

namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem active_global_payment :
    dagAxiomCount D + dagResolutionCount D + total t Action.weakCost + total t rawResN
      ≤ t.length + ∑ i∈D.nodes,rawResN t[i.val] := by
  classical
  have expand (f : Fin t.length → Nat) : D.nodes.sum f =
      ∑ i : Fin t.length, if i∈D.nodes then f i else 0 := by
    simp [TraceDAG.nodes,Finset.sum_filter]
  have one (i : Fin t.length) :
      (if i∈D.nodes then Action.axCost t[i.val] else 0) +
      (if i∈D.nodes then Action.resCost t[i.val] else 0) +
      Action.weakCost t[i.val] + rawResN t[i.val] ≤
      1+(if i∈D.nodes then rawResN t[i.val] else 0) := by
    by_cases active : i∈D.nodes <;> cases e : t[i.val] with
    | ax C => simp [active,Action.axCost,Action.resCost,Action.weakCost,rawResN]
    | weak C E => simp [active,Action.axCost,Action.resCost,Action.weakCost,rawResN]
    | res C E f => by_cases h : C∈RawEdges <;> simp [active,Action.axCost,Action.resCost,Action.weakCost,rawResN,h]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_add_distrib] at b
  simp only [dagAxiomCount,dagResolutionCount,total,full_cost_sum,expand]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using b

include D in
theorem full_star_resolution_length (unique : (t.map Action.output).Nodup) :
    154 + 2*total t Action.weakCost + total t rawResN ≤ 2*t.length := by
  have lo := axiom_count_lower D essential
  rw [raw_card] at lo
  have nodes := trace_dag_partition_counts D
  have slots := trace_dag_slot_count_named D
  have reuse := trace_dag_reuse_identity D
  have base := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at base
  have paid := active_global_payment D
  have star := active_star_resolution_bound D unique (every_raw_axiom_active D essential)
  omega

def noDirect (t : List (Action Var)) := 40 - (collect (resUse RawEdges) t).card

include D in
theorem full_star_net_length (unique : (t.map Action.output).Nodup) :
    194+2*total t Action.weakCost ≤ 2*t.length + noDirect t := by
  have resBound := collect_card_le (resUse RawEdges) t
  have eq : (fun e : Action Var => ((resUse RawEdges) e).card) = rawResN := by
    funext e
    cases e with
    | ax C => rfl
    | weak C E => rfl
    | res C E f => by_cases h : C∈RawEdges <;> simp [resUse,use,rawResN,h]
  rw [eq] at resBound
  have total := full_star_resolution_length D unique
  unfold noDirect
  omega

include D in
theorem at_least_107_net_ten (unique : (t.map Action.output).Nodup)
    (many : noDirect t + 10 ≤ total t Action.weakCost) : 107 ≤ t.length := by
  have bound := full_star_net_length D unique
  omega

include D in
theorem at_least_107_net_nine_and_raw (unique : (t.map Action.output).Nodup)
    (many : noDirect t + 9 ≤ total t Action.weakCost) (one : 1 ≤ noDirect t) :
    107 ≤ t.length := by
  have bound := full_star_net_length D unique
  omega

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree

def weakEdges : Action Var → Finset (LinClause Var)
  | .weak C D => use RawEdges (.weak C D)
  | _ => ∅

def outsideWeak : Action Var → Nat
  | .weak C _ => if C∈RawEdges then 0 else 1
  | _ => 0

theorem weak_partition (t : List (Action Var)) :
    total t (rawWeak RawEdges) + total t outsideWeak = total t Action.weakCost := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have one : rawWeak RawEdges e + outsideWeak e = e.weakCost := by
      cases e with
      | ax => rfl
      | res => rfl
      | weak C D => by_cases h : C∈RawEdges <;> simp [outsideWeak,rawWeak,Action.weakCost,h]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem no_direct_le_raw_weak {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var) ∈ t.map Action.output) :
    noDirect t ≤ total t (rawWeak RawEdges) := by
  have all := all_use Astra178.edges edges_sub_raw ht empty nonempty_edge essential
  have cover : RawEdges ⊆ collect (resUse RawEdges) t ∪ collect weakEdges t := by
    intro C key
    obtain ⟨e,me,hit⟩ := mem_collect.mp (all key)
    cases e with
    | ax A => simp [use] at hit
    | res A B f => exact Finset.mem_union_left _ (mem_collect.mpr ⟨_,me,hit⟩)
    | weak A B => exact Finset.mem_union_right _ (mem_collect.mpr ⟨_,me,hit⟩)
  have lower := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have size : RawEdges.card = 40 :=
    (Finset.card_image_of_injective _ encode_inj).trans edges_card
  rw [size] at lower
  have upper := collect_card_le weakEdges t
  have eq : (fun e => (weakEdges e).card) = rawWeak RawEdges := by
    funext e
    cases e with
    | ax => rfl
    | res => rfl
    | weak A B => by_cases h : A∈RawEdges <;> simp [weakEdges,use,rawWeak,h]
  rw [eq] at upper
  unfold noDirect
  omega

theorem canonical_weak_budget {t : List (Action Var)} (ht : Traced raw t)
    (empty : (∅ : LinClause Var) ∈ t.map Action.output) (unique : (t.map Action.output).Nodup) :
    194 + total t Action.weakCost + total t outsideWeak ≤ 2*t.length := by
  have bound := full_star_net_length (traced_to_indexed_dag ht empty) unique
  have rawBound := no_direct_le_raw_weak ht empty
  have partition := weak_partition t
  omega

/-- Every refutation of length at most 106 admits a no-longer refutation trace
with unique outputs. If it uses nine weakenings outside the collision axioms,
there are exactly nine weakenings in all and all forty collision axioms have
a direct resolution use. -/
theorem short_canonical_frontier {π : List (LinClause (Fin 5 × Fin 4))}
    (refutation : IsLinRefutation (PHP 5 4) π) (small : π.length ≤ 106) :
    ∃ t : List (Action Var), Traced raw t ∧ (∅ : LinClause Var)∈t.map Action.output ∧
      (t.map Action.output).Nodup ∧ t.length≤π.length ∧
      total t Action.weakCost + total t outsideWeak ≤ 18 ∧ total t outsideWeak ≤ 9 ∧
      (total t outsideWeak = 9 → total t Action.weakCost = 9 ∧ noDirect t=0) := by
  obtain ⟨u,der,rep⟩ := trace_exists (F:=raw) (raw_eq.symm ▸ refutation.1)
  have zero : (∅ : LinClause Var)∈u.map Action.output := rep.symm ▸ refutation.2
  obtain ⟨t,ht,empty,unique,shorter⟩ := refuting_trace_with_unique_outputs der zero
  have len : u.length=π.length := by simpa using congrArg List.length rep
  have count := canonical_weak_budget ht empty unique
  have partition := weak_partition t
  have q := no_direct_le_raw_weak ht empty
  exact ⟨t,ht,empty,unique,by omega,by omega,by omega,by omega⟩

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MarkedCover.TwoExit
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)} {ht : Traced F t}
private theorem res_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D Q : LinClause V}
    (res : IsLinResolvent C D Q) (satC : LinClauseSat a C) (satD : LinClauseSat a D) :
    LinClauseSat a Q := by
  obtain ⟨f,_,_,rfl⟩ := res
  obtain ⟨c,cm,good⟩ := satC
  obtain ⟨d,dm,valid⟩ := satD
  by_cases eq : c = (f,false)
  · subst c
    have keep : d ≠ (f,true) := by
      intro e
      subst d
      exact Bool.false_ne_true (good.mp (valid.mpr rfl))
    exact ⟨d,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep,dm⟩),valid⟩
  · exact ⟨c,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,cm⟩),good⟩

private theorem slot_pair_iff (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) :
    (i,s)∈D.slotSet ↔ i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simp [TraceDAG.slotSet]

private theorem slot_used_of_input (D : TraceDAG ht) (i : Fin t.length) (active : D.active i)
    (s : InputSlot) (C : LinClause V) (hs : t[i.val].slotInput s=some C) :
    validSlotUse D (chosenParent ht i s) i := by
  classical
  have ok : s∈t[i.val].validSlots := by
    cases e : t[i.val] <;> cases s <;> simp_all [Action.slotInput,Action.validSlots]
  exact ⟨s,(slot_pair_iff D i s).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,ok⟩,
    trace_dag_slotTarget_eq_parent D i s hs⟩

private theorem rawRule (ht : Traced F t) : ∀ e∈t, e.sound F := by
  induction ht with
  | nil => simp
  | @cons e t _ rule _ ih =>
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ rule) (ih v)

theorem actual_private_walk (D : TraceDAG ht) (source : Fin t.length) (C : LinClause V)
    (unique : ∀ j, D.active j → t[j.val]=.ax C → j=source)
    (a : V → Bool) (priv : privateAt F C a) :
    FalsePath.Walk (validSlotUse D) (fun i => D.active i ∧ ¬LinClauseSat a t[i.val].output) source D.root := by
  classical
  let bad (j : Fin t.length) := D.active j ∧ ¬LinClauseSat a t[j.val].output
  have walk (i : Fin t.length) (bi : bad i) (different : i≠source) : ∃ j,
      t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
    have route (s : InputSlot) (P : LinClause V) (hs : t[i.val].slotInput s=some P)
        (bp : ¬LinClauseSat a P) : ∃ j, t.length-j.val<t.length-i.val ∧ validSlotUse D j i ∧ bad j := by
      let j := chosenParent ht i s
      obtain ⟨lt,out⟩ := chosenParent_later ht i s hs
      have bounded := j.isLt
      have smaller : t.length-j.val<t.length-i.val := by change i.val<j.val at lt; omega
      exact ⟨j,smaller,slot_used_of_input D i bi.1 s P hs,
        D.parentActive i bi.1 s P hs,by simpa only [j,out] using bp⟩
    have rule := rawRule ht t[i.val] (List.getElem_mem _)
    obtain ⟨active,fail⟩ := bi
    cases e : t[i.val] with
    | ax B =>
      rw [e] at rule fail
      have ne : B≠C := by rintro rfl; exact different (unique i active e)
      exact (fail (priv B rule ne)).elim
    | weak B Q =>
      rw [e] at rule fail
      exact route .weak B (by simp [e,Action.slotInput]) (fun yes => fail (rule a yes))
    | res B Q f =>
      rw [e] at rule fail
      by_cases sb : LinClauseSat a B
      · apply route .right Q (by simp [e,Action.slotInput])
        intro sq
        exact fail (res_sound a ⟨f,rule.1,rule.2,rfl⟩ sb sq)
      · exact route .left B (by simp [e,Action.slotInput]) sb
  have empty : bad D.root := by
    refine ⟨D.rootActive,?_⟩
    rw [D.rootEmpty]
    simp [LinClauseSat]
  exact FalsePath.path_from_unique_source _ source walk D.root empty
theorem root_sink (D : TraceDAG ht) (i : Fin t.length) : ¬validSlotUse D D.root i := by
  classical
  rintro ⟨s,hm,eq⟩
  obtain ⟨ha,hs⟩ := (slot_pair_iff D i s).mp hm
  obtain ⟨P,hP⟩ := Action.slotInput_valid _ hs
  exact D.rootHasNoActiveParent i (Finset.mem_filter.mp ha).2 s P hP ((trace_dag_slotTarget_eq_parent D i s hP).symm.trans eq)

private theorem suffix {α : Type} {R : α → α → Prop} {bad : α → Prop} {a j z : α}
    (forced : FalsePath.Forced R a j) (walk : FalsePath.Walk R bad a z)
    (sink : ∀ v, ¬R z v) : FalsePath.Walk R bad j z := by
  induction forced with
  | done => exact walk
  | @step a b j e only rest ih =>
    cases walk with
    | nil _ => exact (sink _ e).elim
    | cons _ edge tail =>
      cases only _ edge
      exact ih tail

theorem actual_two_exit (D : TraceDAG ht) (source shared l r m n : Fin t.length) (C : LinClause V)
    (unique : ∀ j, D.active j → t[j.val]=.ax C → j=source)
    (past : FalsePath.Forced (validSlotUse D) source shared) (notRoot : shared ≠ D.root)
    (two : ∀ v,validSlotUse D shared v → v=l ∨ v=r)
    (lm : FalsePath.Forced (validSlotUse D) l m) (rn : FalsePath.Forced (validSlotUse D) r n)
    (a : V → Bool) (priv : privateAt F C a) :
    ¬LinClauseSat a t[m.val].output ∨ ¬LinClauseSat a t[n.val].output := by
  have walk := suffix past (actual_private_walk D source C unique a priv) (root_sink D)
  cases walk with
  | nil _ => exact (notRoot rfl).elim
  | cons _ edge tail =>
    rcases two _ edge with eq|eq
    · cases eq
      exact Or.inl (FalsePath.forced_mark_is_bad lm tail (root_sink D)).2
    · cases eq
      exact Or.inr (FalsePath.forced_mark_is_bad rn tail (root_sink D)).2

end PEqualNP.Outside.Astra178.MarkedCover.TwoExit

namespace PEqualNP.Outside.Astra178.MarkedCover.TwoExit
open PEqualNP.ProofComplexity

private def rot (i : Fin 5) (s : Fin 4) (v : Var) : Bool :=
  decide (v.1 ≠ i ∧ (v.1.val+(if v.1.val < i.val then 0 else 3)+s.val)%4 = v.2.val)

private instance (a : Var → Bool) (C : Clause Var) : Decidable (ClauseSat a C) := by
  unfold ClauseSat
  infer_instance

private theorem cast_sat (a : Var → Bool) (C : Clause Var) (hc : ClauseSat a C) :
    LinClauseSat a (linOfClause C) := by
  obtain ⟨l,hl,eq⟩ := hc
  refine ⟨_,Finset.mem_image.mpr ⟨l,hl,rfl⟩,?_⟩
  rcases l with ⟨v,s⟩
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases e : a v <;> cases s <;> simp_all

set_option maxRecDepth 10000 in
private theorem rot_sat : ∀ (i : Fin 5) (s : Fin 4),
    (∀ j : Fin 5, j≠i → ClauseSat (rot i s) (pigeon j)) ∧
    (∀ j k : Fin 5, ∀ h : Fin 4, j.val<k.val → ClauseSat (rot i s) (collision j k h)) := by decide

set_option maxRecDepth 10000 in
private theorem avoid_two : ∀ (i : Fin 5) (x y : Var),
    ∃ s : Fin 4, rot i s x = false ∧ rot i s y = false := by decide

theorem row_avoids_two (i : Fin 5) (x y : Var) :
    ∃ a, privateAt raw (linOfClause (pigeon i)) a ∧ a x=false ∧ a y=false := by
  obtain ⟨s,hx,hy⟩ := avoid_two i x y
  refine ⟨rot i s,?_,hx,hy⟩
  intro D hd ne
  rcases Finset.mem_union.mp hd with row|edge
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp row
    exact cast_sat _ _ ((rot_sat i s).1 j (by rintro rfl; exact ne rfl))
  · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp edge
    exact cast_sat _ _ ((rot_sat i s).2 j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))

theorem no_row_two_guarded_exits {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (source shared l r m n : Fin t.length) (i : Fin 5) (x y : Var)
    (unique : ∀ j, D.active j → t[j.val]=.ax (linOfClause (pigeon i)) → j=source)
    (past : FalsePath.Forced (validSlotUse D) source shared) (notRoot : shared ≠ D.root)
    (two : ∀ v,validSlotUse D shared v → v=l ∨ v=r)
    (lm : FalsePath.Forced (validSlotUse D) l m) (rn : FalsePath.Forced (validSlotUse D) r n)
    (mx : (({x} : Finset Var),false) ∈ t[m.val].output)
    (ny : (({y} : Finset Var),false) ∈ t[n.val].output) : False := by
  obtain ⟨a,priv,offX,offY⟩ := row_avoids_two i x y
  rcases actual_two_exit D source shared l r m n _ unique past notRoot two lm rn a priv with b|b
  · exact b ⟨_,mx,by simp [LinEqSat,Finset.filter_singleton,offX]⟩
  · exact b ⟨_,ny,by simp [LinEqSat,Finset.filter_singleton,offY]⟩

end PEqualNP.Outside.Astra178.MarkedCover.TwoExit

namespace PEqualNP.Outside.Astra178.MarkedCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def unmarkedPortals : T V → Nat
  | .edge _ _ | .other true _ => 0
  | .other false _ => 1
  | .weak _ t => unmarkedPortals t
  | .res _ left right => if (pending left).isSome then 0 else unmarkedPortals left + unmarkedPortals right

private theorem spare_pending {t : T V} {E : Finset V} (hp : pending t = some E) :
    unmarkedPortals t = 0 := by
  cases t with
  | edge fresh _ => cases fresh <;> rfl
  | other fresh _ => simp [pending] at hp
  | weak _ _ => simp [pending] at hp
  | res _ _ _ => simp [pending] at hp

private theorem right_clear {r : T V} {f : Finset V} (pos : (f,true) ∈ output r) :
    pending r = none := by
  cases r with
  | edge fresh E =>
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp pos
    exact False.elim (Bool.false_ne_true (congrArg Prod.snd eq))
  | other _ _ | weak _ _ | res _ _ _ => rfl

theorem component_cover_spare (raw : LinClause V → Bool) (t : T V) (ok : marks raw t)
    (root : pending t=none) :
    ∃ X : Finset V, X.card+unmarkedPortals t≤cost raw t ∧ covers X (edges t) := by
  induction t with
  | edge fr E =>
    obtain ⟨X,h,c⟩ := component_cover raw (.edge fr E) ok root
    exact ⟨X,by simpa [unmarkedPortals] using h,c⟩
  | other fr C =>
    exact ⟨∅,by cases fr <;> simp [cost,unmarkedPortals],by simp [covers,edges]⟩
  | weak C t ih =>
    cases h : pending t with
    | none =>
      obtain ⟨X,hx,c⟩ := ih ok h
      refine ⟨X,?_,c⟩
      change X.card+unmarkedPortals t≤cost raw t+_
      omega
    | some E =>
      obtain ⟨X,hx,c⟩ := component_cover raw (.weak C t) ok root
      exact ⟨X,by simpa only [unmarkedPortals,spare_pending h,Nat.add_zero] using hx,c⟩
  | res f l r il ir =>
    cases hp : pending l with
    | some E =>
      obtain ⟨X,hx,c⟩ := component_cover raw (.res f l r) ok root
      exact ⟨X,by simpa [unmarkedPortals,hp] using hx,c⟩
    | none =>
      obtain ⟨X,hx,cx⟩ := il ok.1 hp
      obtain ⟨Y,hy,cy⟩ := ir ok.2.1 (right_clear ok.2.2.1)
      refine ⟨X∪Y,?_,?_⟩
      · have b := Finset.card_union_le X Y
        simp only [unmarkedPortals,hp,Option.isSome_none,Bool.false_eq_true,if_false,cost]
        omega
      · intro E he
        rcases Finset.mem_union.mp he with hl|hr
        · obtain ⟨x,hx,ex⟩ := cx E hl
          exact ⟨x,Finset.mem_union_left _ hx,ex⟩
        · obtain ⟨y,hy,ey⟩ := cy E hr
          exact ⟨y,Finset.mem_union_right _ hy,ey⟩

theorem forest_cover_spare (raw : LinClause V → Bool) (ts : List (T V)) (ok : ∀ t∈ts,marks raw t) :
    ∃ X : Finset V, X.card+(ts.map unmarkedPortals).sum≤
      (ts.map fun t => cost raw t+bare t).sum ∧ ∀ t∈ts, covers X (edges t) := by
  induction ts with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨Y,hy,cy⟩ := ih (fun u m => ok u (List.mem_cons_of_mem _ m))
    have here := ok t (List.mem_cons_self ..)
    have step : ∃ X : Finset V, X.card+unmarkedPortals t≤cost raw t+bare t ∧ covers X (edges t) := by
      cases hp : pending t with
      | none =>
        obtain ⟨X,h,c⟩ := component_cover_spare raw t here hp
        exact ⟨X,by omega,c⟩
      | some E =>
        obtain ⟨X,h,c⟩ := forest_cover raw [t] (by simpa using here)
        refine ⟨X,?_,c t (by simp)⟩
        rw [spare_pending hp,Nat.add_zero,cost_split]
        simpa [Nat.add_assoc] using h
    obtain ⟨X,hx,cx⟩ := step
    refine ⟨X∪Y,?_,?_⟩
    · have c := Finset.card_union_le X Y
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro u hu e he
      rcases List.mem_cons.mp hu with rfl|m
      · obtain ⟨x,hx,xe⟩ := cx e he
        exact ⟨x,Finset.mem_union_left _ hx,xe⟩
      · obtain ⟨x,hx,xe⟩ := cy u m e he
        exact ⟨x,Finset.mem_union_right _ hx,xe⟩

end PEqualNP.Outside.Astra178.MarkedCover
namespace PEqualNP.Outside.Astra178
open PEqualNP.ProofComplexity CollisionCount MultiCutTree MarkedCover MultiCut
theorem php_forest_spare_budget (ts : List (T Var))
    (well : ∀ t∈ts, legal raw Astra178.edges t)
    (paths : ∀ t∈ts, forced raw t)
    (occurs : ∀ E∈Astra178.edges, ∃ t∈ts, E∈MarkedCover.edges t) :
    16+(ts.map unmarkedPortals).sum≤(ts.map fun p => cost isCollision p+bare p).sum := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  obtain ⟨X,count,hX⟩ := forest_cover_spare isCollision ts (fun t ht =>
    marks_of_forced raw Astra178.edges two edge_private_off row_private_off t (well t ht) (paths t ht))
  have all : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) X)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨t,ht,he⟩ := occurs (critEdge w) (crit_edge_mem_edges w)
    obtain ⟨x,hx,ex⟩ := hX t ht _ he
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2 ex hx
  have lb := crit_inventory_sharp X
  rw [all] at lb
  have n : 16≤X.card := by simpa using lb
  omega

theorem php_trace_spare_tight {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    16+(∑ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i))≤(∑ i∈D.nodes,rawWeak (Astra178.edges.image encode) t[i.val])+
      (∑ j∈MultiCut.sharedNodes D, if (t[j.val].output)∈Astra178.edges.image encode then 1 else D.outdegree j) := by
  classical
  have absent : (∅ : LinClause Var)∉Astra178.edges.image edgeClause := by
    rintro h
    obtain ⟨E,m,eq⟩ := Finset.mem_image.mp h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    have pos : 0<(critEdge w).card := by rw [crit_edge_card]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have m : (({x} : Finset Var),false)∈edgeClause (critEdge w) :=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    change edgeClause (critEdge w)=∅ at eq
    rw [eq] at m
    exact Finset.notMem_empty _ m
  have eocc (E : Finset Var) (he : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,he,rfl⟩))
  let ts := (cuts D).toList.map (markedAt D Astra178.edges)
  have both : ∀ u∈ts,legal raw Astra178.edges u ∧ forced raw u := by
    intro u hu
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hu
    exact full_good D Astra178.edges unique i (starCuts_active D (Finset.mem_toList.mp m))
  have cover := php_forest_spare_budget ts (fun u m => (both u m).1) (fun u m => (both u m).2) (by
    intro E he
    obtain ⟨i,m,em⟩ := all_edges_somewhere D Astra178.edges unique eocc E he
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr m,rfl⟩,em⟩)
  have wasteEq := sum_list_nodes (cuts D) (fun i => unmarkedPortals (markedAt D Astra178.edges i))
  have costEq := sum_list_nodes (cuts D) (fun i =>
    cost isCollision (markedAt D Astra178.edges i)+bare (markedAt D Astra178.edges i))
  change 16+_≤_ at cover
  simp only [ts,List.map_map] at cover
  have c : 16+(∑ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i))≤
      ∑ i∈cuts D,(cost isCollision (markedAt D Astra178.edges i)+bare (markedAt D Astra178.edges i)) := by
    rw [←wasteEq,←costEq]
    exact cover
  have budget := c.trans (total_component_cost_tight D Astra178.edges unique absent)
  have same : (starVal (F:=raw) (t:=t) Astra178.edges).localCost=rawWeak (Astra178.edges.image encode) := by
    funext e
    cases e <;> rfl
  have cf : (edgeClause : Finset Var → LinClause Var) = encode := rfl
  simpa only [same,line,cf] using budget

end PEqualNP.Outside.Astra178

namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem active_star_spare_bound (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    16 + (∑ i∈cuts D, MarkedCover.unmarkedPortals (markedAt D Astra178.edges i)) + (∑ i∈D.nodes,rawResN t[i.val]) + (∑ i∈D.nodes,(D.outdegree i-2)) ≤ 40 + 2*dagReuseExcess D := by
  classical
  let mark (j : Fin t.length) : Nat := if t[j.val].output ∈ RawEdges then 1 else 0
  let fee (j : Fin t.length) := if t[j.val].output ∈ RawEdges then 1 else D.outdegree j
  have cover := php_trace_spare_tight D unique occ
  change 16+(∑ i∈cuts D, MarkedCover.unmarkedPortals (markedAt D Astra178.edges i)) ≤ (∑ i∈D.nodes,rawWeak RawEdges t[i.val]) + ∑ j∈sharedNodes D, fee j at cover
  have inputMark (i : Fin t.length) (s : InputSlot) (C) (hs : t[i.val].slotInput s=some C)
      (hc : C∈RawEdges) : mark (D.slotTarget (i,s))=1 := by
    have lineEq := (chosenParent_later ht i s hs).2
    change (if t[(chosenParent ht i s).val].output∈RawEdges then 1 else 0)=1
    simp [lineEq,hc]
  have localUse (i : Fin t.length) :
      rawWeak RawEdges t[i.val]+rawResN t[i.val] ≤
      ∑ s∈t[i.val].validSlots,mark (D.slotTarget (i,s)) := by
    cases eq : t[i.val] with
    | ax C => simp [rawWeak,rawResN,Action.validSlots]
    | weak C E =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .weak C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
    | res C E f =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .left C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
  have slots := (Finset.sum_le_sum (s:=D.nodes) (fun i _ => localUse i)).trans_eq (weightedSlots D mark)
  rw [Finset.sum_add_distrib] at slots
  have rootIn : D.root∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have skip : (∑ j∈sharedNodes D, fee j) =
      ∑ j∈D.nodes, if j∈sharedNodes D then fee j else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,h⟩
    · exact And.right
  have point (j : Fin t.length) (hj : j∈D.nodes) :
      D.outdegree j*mark j+(if j∈sharedNodes D then fee j else 0)+(D.outdegree j-2)
        ≤ mark j+2*(D.outdegree j-1) := by
    by_cases rawJ : t[j.val].output ∈ RawEdges
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_pos rawJ,if_pos cut,Nat.mul_one] <;> omega
      · simp only [mark,fee,if_pos rawJ,if_neg cut,Nat.mul_one] <;> omega
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_neg rawJ,if_pos cut,Nat.mul_zero] <;> omega
      · simp only [mark,fee,if_neg rawJ,if_neg cut,Nat.mul_zero] <;> omega
  have sum := Finset.sum_le_sum (s:=D.nodes) point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have erase := Finset.sum_erase_add D.nodes (fun j => D.outdegree j-1) rootIn
  rw [trace_dag_root_outdegree_zero] at erase
  have excess : (∑ j∈D.nodes,(D.outdegree j-1)) = dagReuseExcess D := by
    simpa [dagReuseExcess] using erase.symm
  have inj : Function.Injective (fun j : Fin t.length => t[j.val].output) := by
    intro x y same
    apply Fin.ext
    apply (unique.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  let X := D.nodes.filter fun j => t[j.val].output ∈ RawEdges
  have sub : X.image (fun j => t[j.val].output) ⊆ RawEdges := by
    intro C h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at num
  have size : RawEdges.card = 40 := (Finset.card_image_of_injective _ encode_inj).trans edges_card
  have count : (∑ j∈D.nodes,mark j) = X.card := by
    change (∑ j∈D.nodes, if t[j.val].output∈RawEdges then 1 else 0) = _
    rw [←Finset.sum_filter]
    simp [X]
  rw [count,excess] at sum
  rw [skip] at cover
  omega

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem length_with_slack (unique : (t.map Action.output).Nodup) :
    194 + 2*total t Action.weakCost +
      (∑ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i)) +
      (∑ i∈D.nodes, (D.outdegree i-2)) ≤ 2*t.length + noDirect t := by
  classical
  have lo := axiom_count_lower D essential
  rw [raw_card] at lo
  have nodes := trace_dag_partition_counts D
  have slots := trace_dag_slot_count_named D
  have reuse := trace_dag_reuse_identity D
  have base := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at base
  have paid := active_global_payment D
  have star := active_star_spare_bound D unique (every_raw_axiom_active D essential)
  have r := collect_card_le (resUse RawEdges) t
  have eq : (fun e : Action Var => ((resUse RawEdges) e).card)=rawResN := by
    funext e
    cases e with
    | ax C => rfl
    | weak C E => rfl
    | res C E f => by_cases h : C∈RawEdges <;> simp [resUse,use,rawResN,h]
  rw [eq] at r
  unfold noDirect
  omega

theorem nine_outside_structure (unique : (t.map Action.output).Nodup)
    (short : t.length≤106) (nine : total t outsideWeak=9) :
    (∀ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i)=0) ∧
    (∀ i∈D.nodes, D.outdegree i≤2) := by
  classical
  have empty : (∅ : LinClause Var)∈t.map Action.output :=
    List.mem_map.mpr ⟨t[D.root.val],List.getElem_mem _,D.rootEmpty⟩
  have c := length_with_slack D unique
  have missing := no_direct_le_raw_weak ht empty
  have p := weak_partition t
  constructor
  · intro i hi
    have bound := Finset.single_le_sum
        (f:=fun j => unmarkedPortals (markedAt D Astra178.edges j))
        (fun j _ => Nat.zero_le _) hi
    omega
  · intro i hi
    have bound := Finset.single_le_sum (f:=fun j => D.outdegree j-2)
      (fun j _ => Nat.zero_le _) hi
    omega

end PEqualNP.Outside.Astra178.ExactStar

namespace PEqualNP.Outside.Astra178.MarkedCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def HasNeg (C : LinClause V) := ∃ x : V, (({x} : Finset V),false) ∈ C

theorem pending_keeps_neg {F : Finset (LinClause V)} {K : Finset (Finset V)}
    (two : ∀ E∈K,E.card=2) {f : Finset V} {l r : T V}
    (ok : legal F K (.res f l r)) (m : (pending l).isSome=true) :
    HasNeg (output (.res f l r)) := by
  cases l with
  | other b B => simp [pending] at m
  | weak C t => simp [pending] at m
  | res f l r => simp [pending] at m
  | edge b E =>
    cases b with
    | false => simp [pending] at m
    | true =>
      have mem : E∈K := ok.1
      obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (two E mem)
      have keep (z : V) (hz : z∈E) (diff : ({z} : Finset V)≠f) :
          (({z} : Finset V),false)∈output (.res f (.edge true E) r) :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => diff (congrArg Prod.fst e),
          Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩)
      by_cases ex : ({x} : Finset V)=f
      · exact ⟨y,keep y (eq ▸ by simp) (fun ey => ne (Finset.singleton_inj.mp (ex.trans ey.symm)))⟩
      · exact ⟨x,keep x (eq ▸ by simp) ex⟩

end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MultiCutTree.SpareWire
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (K : Finset (Finset V))

private theorem assemble_spare (two : ∀ E∈K,E.card=2) (i : Fin t.length) (e : Action V)
    (eq : e=t[i.val]) (sound : e.sound F)
    (child : ∀ s C, e.slotInput s=some C → Piece F t C)
    (ok : legal F K (marked K (assemble i e eq sound child)))
    (no : ¬HasNeg e.output) (s : InputSlot) (C) (hs : e.slotInput s=some C) :
    unmarkedPortals (marked K (child s C hs)) ≤
      unmarkedPortals (marked K (assemble i e eq sound child)) := by
  cases e with
  | ax A => cases s <;> simp [Action.slotInput] at hs
  | weak A B =>
    cases s with
    | left | right => simp [Action.slotInput] at hs
    | weak =>
      have eqC : A=C := Option.some.inj hs
      subst C
      exact Nat.le_refl _
  | res A B f =>
    let l := marked K (child .left A rfl)
    let r := marked K (child .right B rfl)
    have unfoldMarked : marked K (assemble i (.res A B f) eq sound child) = .res f l r := marked_fromRes K f (child .left A rfl) (child .right B rfl)
    have yes : legal F K (.res f l r) := by
      exact unfoldMarked ▸ ok
    have out : MarkedCover.output (.res f l r) = (Action.res A B f).output := by
      change (MarkedCover.output l).erase _ ∪ (MarkedCover.output r).erase _=_
      rw [show MarkedCover.output l=A from marked_out K _,show MarkedCover.output r=B from marked_out K _]
      rfl
    have clear : (pending l).isSome = false := by
      cases h : (pending l).isSome
      · rfl
      · exact (no (out ▸ pending_keeps_neg two yes h)).elim
    cases s with
    | weak => simp [Action.slotInput] at hs
    | left =>
      have eqC : A=C := Option.some.inj hs
      subst C
      rw [unfoldMarked]
      change unmarkedPortals l ≤ if (pending l).isSome then 0 else unmarkedPortals l+unmarkedPortals r
      rw [clear]
      simp
    | right =>
      have eqC : B=C := Option.some.inj hs
      subst C
      rw [unfoldMarked]
      change unmarkedPortals r ≤ if (pending l).isSome then 0 else unmarkedPortals l+unmarkedPortals r
      rw [clear]
      simp

private theorem spare_relabel {A B : LinClause V} (eq : A=B) (p : Piece F t A) :
    unmarkedPortals (marked K (relabel eq p)) = unmarkedPortals (marked K p) := by
  cases eq
  rfl

private theorem action_snd (hh : Traced F t) : ∀ e∈t, e.sound F := by
  induction hh with
  | nil => simp
  | @cons e t _ sound _ ih =>
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun h => h ▸ sound) (ih a)

theorem edge_carries (D : TraceDAG ht) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (i : Fin t.length) (hi : i∈D.nodes)
    (no : ¬HasNeg (line (t:=t) i)) (s : InputSlot) (C) (hs : t[i.val].slotInput s=some C) :
    (if D.slotTarget (i,s)∈cuts D then
        (if C∈K.image edgeClause then 0 else 1)
     else unmarkedPortals (markedAt D K (D.slotTarget (i,s)))) ≤
      unmarkedPortals (markedAt D K i) := by
  classical
  let childrenAt := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i childrenAt s C hs
  have cur : pieceAt D i = assemble i t[i.val] rfl (action_snd ht _ (List.getElem_mem _)) child := componentTree_eq ht _ _
  have ok := (full_good D K unique i hi).1
  change legal F K (marked K (pieceAt D i)) at ok
  rw [cur] at ok
  have le := assemble_spare K two i t[i.val] rfl (action_snd ht _ (List.getElem_mem _)) child ok no s C hs
  change _ ≤ unmarkedPortals (marked K (pieceAt D i))
  rw [cur]
  apply Eq.trans_le ?_ le
  change _ = unmarkedPortals (marked K (cutChild (cuts D) ht i childrenAt s C hs))
  rw [trace_dag_slotTarget_eq_parent D i s hs]
  by_cases cut : chosenParent ht i s ∈ cuts D
  · simp only [cutChild,dif_pos cut,spare_relabel,if_pos cut]
    change _ = unmarkedPortals (classifyLeaf K false (line (chosenParent ht i s)))
    have out := (chosenParent_later ht i s hs).2
    rcases classifyLeaf_spec K false (line (chosenParent ht i s)) with ⟨E,mem,eq,leaf⟩|⟨off,leaf⟩
    · have on : C∈K.image edgeClause := Finset.mem_image.mpr ⟨E,mem,eq.trans out⟩
      simp [on,leaf,unmarkedPortals]
    · have nope : C∉K.image edgeClause := out ▸ off
      simp [nope,leaf,unmarkedPortals]
  · simp only [cutChild,dif_neg cut,spare_relabel,if_neg cut]
    all_goals rfl

end PEqualNP.Outside.Astra178.MultiCutTree.SpareWire
namespace PEqualNP.Outside.Astra178.Restriction

open PEqualNP.ProofComplexity

abbrev Grid := Fin 3 × Fin 3
abbrev V := Fin 5 × Fin 4

/-- Columns 0 and 1 are filled by the selected rows. The other two occupants are fixed. -/
def assignment (rows : Fin 3 → Fin 5) (u v : Fin 5) (p : Grid) (z : V) : Bool :=
  if z.2=0 then decide (z.1=rows p.1) else if z.2=1 then decide (z.1=rows p.2)
  else if z.2=2 then decide (z.1=u) else decide (z.1=v)

def Separable (f : Grid → Bool) : Prop :=
  ∃ a b : Fin 3 → Bool, ∀ i j, f (i,j)=xor (a i) (b j)

private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sep_xor {f g : Grid → Bool} (hf : Separable f) (hg : Separable g) :
    Separable (fun p => xor (f p) (g p)) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨fun i => xor (a i) (c i),fun j => xor (b j) (d j),
    fun i j => by dsimp; rw [h,k,xor_four]⟩

theorem coordinate_separable (rows : Fin 3 → Fin 5) (u v : Fin 5) (z : V) :
    Separable (fun p => assignment rows u v p z) := by
  by_cases h : z.2=0
  · exact ⟨fun i => decide (z.1=rows i),fun _ => false,fun i j => by simp [assignment,h]⟩
  by_cases k : z.2=1
  · exact ⟨fun _ => false,fun j => decide (z.1=rows j),fun i j => by simp [assignment,h,k]⟩
  exact ⟨fun _ => if z.2=2 then decide (z.1=u) else decide (z.1=v),fun _ => false,
    fun i j => by simp [assignment,h,k]⟩

def oddAnswer (F : Finset V) (a : V → Bool) : Bool := decide (Odd ((F.filter fun v => a v=true).card))

private theorem even_odd (n : Nat) : decide (Even n) = !decide (Odd n) := by
  by_cases h : Odd n
  · have e := Nat.not_even_iff_odd.mpr h
    simp [h,e]
  · have e := Nat.not_odd_iff_even.mp h
    simp [h,e]

private theorem odd_insert {F : Finset V} {z : V} (hz : z∉F) (a : V → Bool) :
    oddAnswer (insert z F) a = xor (a z) (oddAnswer F a) := by
  cases h : a z with
  | false => simp [oddAnswer,Finset.filter_insert,h]
  | true =>
    have hf : z ∉ F.filter (fun v => a v=true) := fun k => hz (Finset.mem_filter.mp k).1
    simp [oddAnswer,Finset.filter_insert,h,hf,Nat.odd_add_one,even_odd]

theorem odd_separable (rows : Fin 3 → Fin 5) (u v : Fin 5) (F : Finset V) :
    Separable (fun p => oddAnswer F (assignment rows u v p)) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => false,fun _ => false,fun i j => by simp [oddAnswer]⟩
  | insert z F hz ih =>
    simpa only [odd_insert hz] using sep_xor (coordinate_separable rows u v z) ih

private theorem encode_bits (g : Fin 3 → Bool) : ∃ a : Fin 8,
    ∀ i : Fin 3, a.val.testBit i.val=g i := by
  have table : ∀ x y z : Bool, ∃ a : Fin 8,
    a.val.testBit 0=x ∧ a.val.testBit 1=y ∧ a.val.testBit 2=z := by decide
  obtain ⟨a,h₀,h₁,h₂⟩ := table (g 0) (g 1) (g 2)
  exact ⟨a,fun i => by fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂⟩

theorem packed_query (rows : Fin 3 → Fin 5) (u v : Fin 5) (F : Finset V) :
    ∃ a b : Fin 8, ∀ p : Grid, oddAnswer F (assignment rows u v p) =
      xor (a.val.testBit p.1.val) (b.val.testBit p.2.val) := by
  obtain ⟨g,k,h⟩ := odd_separable rows u v F
  obtain ⟨a,ha⟩ := encode_bits g
  obtain ⟨b,hb⟩ := encode_bits k
  exact ⟨a,b,fun ⟨i,j⟩ => by simpa only [ha,hb] using h i j⟩

private theorem complete_grid : ∀ (a b : Fin 8) (s : Bool),
    (∀ i j : Fin 3, i≠j → xor (a.val.testBit i.val) (b.val.testBit j.val)=s) →
    ∀ i j : Fin 3, xor (a.val.testBit i.val) (b.val.testBit j.val)=s := by decide

theorem full_grid_of_offdiag (rows : Fin 3 → Fin 5) (u v : Fin 5) (C : LinClause V)
    (h : ∀ i j : Fin 3, i≠j → ¬LinClauseSat (assignment rows u v (i,j)) C) :
    ∀ p : Grid, ¬LinClauseSat (assignment rows u v p) C := by
  rintro ⟨i,j⟩ ⟨q,hq,holds⟩
  obtain ⟨a,b,hab⟩ := packed_query rows u v q.1
  have flip : ∀ s t : Fin 3, s≠t → xor (a.val.testBit s.val) (b.val.testBit t.val)=!q.2 := by
    intro s t hst
    have e := h s t hst
    have hn : ¬LinEqSat (assignment rows u v (s,t)) q := fun k => e ⟨q,hq,k⟩
    rw [← hab (s,t)]
    change decide _ = _
    unfold LinEqSat at hn
    cases he : q.2 <;> simp_all
  have hv := complete_grid a b (!q.2) flip i j
  rw [← hab (i,j)] at hv
  unfold oddAnswer at hv
  unfold LinEqSat at holds
  cases he : q.2 <;> simp_all
  exact (Nat.not_even_iff_odd.mpr hv) holds

end PEqualNP.Outside.Astra178.Restriction

namespace PEqualNP.Outside.Astra178.RowGadget

abbrev Point := Fin 3 × Fin 3

def answer (a b : Fin 8) (p : Point) : Bool := xor (a.val.testBit p.1.val) (b.val.testBit p.2.val)

inductive Tree where
  | leaf (k : Option (Fin 3))
  | node (a b : Fin 8) (left right : Tree)

def run : Tree → Point → Option (Fin 3)
  | .leaf k, _ => k
  | .node a b l r, p => if answer a b p then run l p else run r p

def labels : Tree → Finset (Fin 3)
  | .leaf none => ∅
  | .leaf (some k) => {k}
  | .node _ _ l r => labels l ∪ labels r

def count : Tree → Nat
  | .leaf none => 0
  | .leaf (some _) => 1
  | .node _ _ l r => count l+count r

theorem labels_le (t : Tree) : (labels t).card≤count t := by
  induction t with
  | leaf k => cases k <;> simp [labels,count]
  | node a b l r il ir => exact (Finset.card_union_le _ _).trans (Nat.add_le_add il ir)

theorem run_mem {k : Fin 3} (t : Tree) (p : Point) (h : run t p=some k) : k∈labels t := by
  induction t with
  | leaf o => cases o <;> simp_all [labels,run]
  | node a b l r il ir =>
    cases e : answer a b p with
    | false => exact Finset.mem_union_right _ (ir (by simpa [run,e] using h))
    | true => exact Finset.mem_union_left _ (il (by simpa [run,e] using h))

def solves (t : Tree) := ∀ p : Point, ∃ k : Fin 3, run t p=some k ∧ k≠p.1 ∧ k≠p.2

private def localTest (a b : Fin 8) : Prop := ∀ A B : Finset (Fin 3),
    (∀ p : Point, ∃ k ∈ (if answer a b p then A else B), k≠p.1 ∧ k≠p.2) →
    (∀ p, answer a b p=true) ∨ (∀ p, answer a b p=false) ∨ 4≤A.card+B.card

private instance testDec (a b : Fin 8) : Decidable (localTest a b) := by unfold localTest; infer_instance

set_option maxRecDepth 10000 in
private theorem cell_00 : localTest 0 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_01 : localTest 0 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_02 : localTest 0 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_03 : localTest 0 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_04 : localTest 0 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_05 : localTest 0 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_06 : localTest 0 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_07 : localTest 0 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_10 : localTest 1 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_11 : localTest 1 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_12 : localTest 1 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_13 : localTest 1 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_14 : localTest 1 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_15 : localTest 1 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_16 : localTest 1 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_17 : localTest 1 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_20 : localTest 2 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_21 : localTest 2 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_22 : localTest 2 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_23 : localTest 2 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_24 : localTest 2 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_25 : localTest 2 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_26 : localTest 2 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_27 : localTest 2 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_30 : localTest 3 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_31 : localTest 3 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_32 : localTest 3 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_33 : localTest 3 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_34 : localTest 3 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_35 : localTest 3 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_36 : localTest 3 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_37 : localTest 3 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_40 : localTest 4 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_41 : localTest 4 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_42 : localTest 4 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_43 : localTest 4 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_44 : localTest 4 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_45 : localTest 4 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_46 : localTest 4 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_47 : localTest 4 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_50 : localTest 5 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_51 : localTest 5 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_52 : localTest 5 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_53 : localTest 5 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_54 : localTest 5 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_55 : localTest 5 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_56 : localTest 5 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_57 : localTest 5 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_60 : localTest 6 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_61 : localTest 6 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_62 : localTest 6 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_63 : localTest 6 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_64 : localTest 6 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_65 : localTest 6 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_66 : localTest 6 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_67 : localTest 6 7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_70 : localTest 7 0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_71 : localTest 7 1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_72 : localTest 7 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_73 : localTest 7 3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_74 : localTest 7 4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_75 : localTest 7 5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_76 : localTest 7 6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem cell_77 : localTest 7 7 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem table : ∀ a b, localTest a b := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact cell_00
  · exact cell_01
  · exact cell_02
  · exact cell_03
  · exact cell_04
  · exact cell_05
  · exact cell_06
  · exact cell_07
  · exact cell_10
  · exact cell_11
  · exact cell_12
  · exact cell_13
  · exact cell_14
  · exact cell_15
  · exact cell_16
  · exact cell_17
  · exact cell_20
  · exact cell_21
  · exact cell_22
  · exact cell_23
  · exact cell_24
  · exact cell_25
  · exact cell_26
  · exact cell_27
  · exact cell_30
  · exact cell_31
  · exact cell_32
  · exact cell_33
  · exact cell_34
  · exact cell_35
  · exact cell_36
  · exact cell_37
  · exact cell_40
  · exact cell_41
  · exact cell_42
  · exact cell_43
  · exact cell_44
  · exact cell_45
  · exact cell_46
  · exact cell_47
  · exact cell_50
  · exact cell_51
  · exact cell_52
  · exact cell_53
  · exact cell_54
  · exact cell_55
  · exact cell_56
  · exact cell_57
  · exact cell_60
  · exact cell_61
  · exact cell_62
  · exact cell_63
  · exact cell_64
  · exact cell_65
  · exact cell_66
  · exact cell_67
  · exact cell_70
  · exact cell_71
  · exact cell_72
  · exact cell_73
  · exact cell_74
  · exact cell_75
  · exact cell_76
  · exact cell_77

theorem four_row_leaves (t : Tree) (correct : solves t) : 4≤count t := by
  induction t with
  | leaf k =>
    cases k with
    | none => obtain ⟨v,e,_⟩ := correct (0,0); simp [run] at e
    | some k => obtain ⟨v,e,ne,_⟩ := correct (k,k); exact False.elim (ne (Option.some.inj e).symm)
  | node a b l r il ir =>
    have cover (p : Point) : ∃ k∈(if answer a b p then labels l else labels r), k≠p.1 ∧ k≠p.2 := by
      obtain ⟨k,h,i,j⟩ := correct p
      cases side : answer a b p with
      | false => exact ⟨k,by simpa [side] using run_mem r p (by simpa [run,side] using h),i,j⟩
      | true => exact ⟨k,by simpa [side] using run_mem l p (by simpa [run,side] using h),i,j⟩
    rcases table a b (labels l) (labels r) cover with left|right|enough
    · have child : solves l := by intro p; simpa [run,left p] using correct p
      exact (il child).trans (Nat.le_add_right _ _)
    · have child : solves r := by intro p; simpa [run,right p] using correct p
      exact (ir child).trans (Nat.le_add_left _ _)
    · exact enough.trans (Nat.add_le_add (labels_le l) (labels_le r))

end PEqualNP.Outside.Astra178.RowGadget
namespace PEqualNP.Outside.Astra178.GadgetTree

open PEqualNP.ProofComplexity
open Restriction

open MultiCutTree (output leaves valid)
abbrev DerivTree := MultiCutTree.DerivTree V

def cost (label : LinClause V → Option (Fin 3)) (t : DerivTree) : Nat :=
  ((leaves t).filterMap label).length

private theorem false_left (a : V → Bool) (f : Finset V) (C D : LinClause V)
    (h : ¬LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)))
    (yes : oddAnswer f a=true) : ¬LinClauseSat a C := by
  rintro ⟨q,hq,hs⟩
  by_cases e : q=(f,false)
  · subst q
    exact Bool.false_ne_true (hs.mp (of_decide_eq_true yes))
  · exact h ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hq⟩),hs⟩

private theorem false_right (a : V → Bool) (f : Finset V) (C D : LinClause V)
    (h : ¬LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)))
    (no : oddAnswer f a=false) : ¬LinClauseSat a D := by
  rintro ⟨q,hq,hs⟩
  by_cases e : q=(f,true)
  · subst q
    exact (of_decide_eq_false no) (hs.mpr rfl)
  · exact h ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hq⟩),hs⟩

/-- Specializing a resolution proof tree preserves its selected raw-leaf occurrences. -/
theorem project (rows : Fin 3 → Fin 5) (u v : Fin 5) (label : LinClause V → Option (Fin 3))
    (t : DerivTree) (ok : valid t) :
    ∃ d : RowGadget.Tree, RowGadget.count d=cost label t ∧ ∀ p : Grid,
      ¬LinClauseSat (assignment rows u v p) (output t) →
      ∃ C ∈ leaves t, RowGadget.run d p=label C ∧ ¬LinClauseSat (assignment rows u v p) C := by
  induction t with
  | ax C =>
    refine ⟨.leaf (label C),?_,fun p h => ⟨C,by simp [leaves],rfl,h⟩⟩
    cases e : label C <;> simp [RowGadget.count,cost,leaves,e]
  | weak D t ih =>
    obtain ⟨d,hd,hp⟩ := ih ok.1
    exact ⟨d,hd,fun p h => hp p (fun hs => h (ok.2 _ hs))⟩
  | res f l r il ir =>
    obtain ⟨d,hd,hp⟩ := il ok.1
    obtain ⟨e,he,hq⟩ := ir ok.2
    obtain ⟨a,b,hab⟩ := packed_query rows u v f
    refine ⟨.node a b d e,?_,?_⟩
    · simp [RowGadget.count,hd,he,cost,leaves]
    intro p h
    have ab : oddAnswer f (assignment rows u v p)=RowGadget.answer a b p := hab p
    cases q : RowGadget.answer a b p with
    | false =>
      obtain ⟨C,hC,j,k⟩ := hq p (false_right _ _ _ _ h (ab.trans q))
      exact ⟨C,List.mem_append_right _ hC,by simpa [RowGadget.run,q] using j,k⟩
    | true =>
      obtain ⟨C,hC,j,k⟩ := hp p (false_left _ _ _ _ h (ab.trans q))
      exact ⟨C,List.mem_append_left _ hC,by simpa [RowGadget.run,q] using j,k⟩

theorem four_leaves (rows : Fin 3 → Fin 5) (u v : Fin 5) (label : LinClause V → Option (Fin 3))
    (t : DerivTree) (ok : valid t)
    (root : ∀ p : Grid, ¬LinClauseSat (assignment rows u v p) (output t))
    (privateRows : ∀ C ∈ leaves t, ∀ p : Grid, ¬LinClauseSat (assignment rows u v p) C →
      ∃ k : Fin 3, label C=some k ∧ k≠p.1 ∧ k≠p.2) : 4≤cost label t := by
  obtain ⟨d,hd,hr⟩ := project rows u v label t ok
  rw [← hd]
  apply RowGadget.four_row_leaves
  intro p
  obtain ⟨C,hC,hv,hf⟩ := hr p (root p)
  obtain ⟨k,hk,hi,hj⟩ := privateRows C hC p hf
  exact ⟨k,hv.trans hk,hi,hj⟩

end PEqualNP.Outside.Astra178.GadgetTree

namespace PEqualNP.Outside.Astra178.GadgetTree

open PEqualNP.ProofComplexity
open Restriction

structure GridRows where
  row : Fin 3 → Fin 5
  spare₁ : Fin 5
  spare₂ : Fin 5
  inj : Function.Injective row
  cover : ∀ x : Fin 5, (∃ k, x=row k) ∨ x=spare₁ ∨ x=spare₂

def rowClause (x : Fin 5) : LinClause V := linOfClause (pigeon x)

private theorem lin_unit (a : V → Bool) (z : V) (b : Bool) :
    LinEqSat a (({z} : Finset V),b) ↔ a z=b := by
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases h : a z <;> cases b <;> simp

private theorem row_true {a : V → Bool} {x : Fin 5} {j : Fin 4} (h : a (x,j)=true) :
    LinClauseSat a (rowClause x) := by
  exact ⟨_,Finset.mem_image.mpr ⟨((x,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩,
    (lin_unit a (x,j) true).mpr h⟩

private theorem row_inj : Function.Injective rowClause := by
  intro x y h
  have hi : (({(x,0)} : Finset V),true) ∈ rowClause x :=
    Finset.mem_image.mpr ⟨((x,0),true),Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,rfl⟩
  rw [h] at hi
  obtain ⟨l,hl,e⟩ := Finset.mem_image.mp hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
  have coord : (y,k)=(x,0) := Finset.singleton_inj.mp (congrArg Prod.fst e)
  exact (congrArg Prod.fst coord).symm

private theorem collision_true (g : GridRows) (p : Grid) (x y : Fin 5) (j : Fin 4)
    (ne : x≠y) : LinClauseSat (assignment g.row g.spare₁ g.spare₂ p) (linOfClause (collision x y j)) := by
  let a := assignment g.row g.spare₁ g.spare₂ p
  have alt : a (x,j)=false ∨ a (y,j)=false := by
    have diff (k : Fin 5) : x≠k ∨ y≠k := by
      by_cases h : x=k
      · exact Or.inr (fun eq => ne (h.trans eq.symm))
      · exact Or.inl h
    fin_cases j
    · simpa [a,assignment] using diff (g.row p.1)
    · simpa [a,assignment] using diff (g.row p.2)
    · simpa [a,assignment] using diff g.spare₁
    · simpa [a,assignment] using diff g.spare₂
  rcases alt with hx|hy
  · exact ⟨_,Finset.mem_image.mpr ⟨((x,j),false),by simp [collision],rfl⟩,
      (lin_unit a (x,j) false).mpr hx⟩
  · exact ⟨_,Finset.mem_image.mpr ⟨((y,j),false),by simp [collision],rfl⟩,
      (lin_unit a (y,j) false).mpr hy⟩

theorem raw_bad (g : GridRows) (p : Grid) {C : LinClause V} (hc : C∈raw)
    (bad : ¬LinClauseSat (assignment g.row g.spare₁ g.spare₂ p) C) :
    ∃ k : Fin 3, C=rowClause (g.row k) ∧ k≠p.1 ∧ k≠p.2 := by
  rcases Finset.mem_union.mp hc with row|edge
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp row
    rcases g.cover x with ⟨k,rfl⟩|rfl|rfl
    · refine ⟨k,rfl,?_,?_⟩
      · rintro rfl
        exact bad (row_true (j:=0) (by simp [assignment]))
      · rintro rfl
        exact bad (row_true (j:=1) (by simp [assignment]))
    · exact (bad (row_true (j:=2) (by simp [assignment]))).elim
    · exact (bad (row_true (j:=3) (by simp [assignment]))).elim
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp edge
    have lt : e.1.1.val<e.1.2.val := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
    exact (bad (collision_true g p _ _ _ (by intro eq; rw [eq] at lt; omega))).elim

noncomputable def asLabel (g : GridRows) (C : LinClause V) : Option (Fin 3) := by
  classical
  exact if h : ∃ k, C=rowClause (g.row k) then some h.choose else none

theorem label_row (g : GridRows) (k : Fin 3) : asLabel g (rowClause (g.row k))=some k := by
  classical
  have h : ∃ i, rowClause (g.row k)=rowClause (g.row i) := ⟨k,rfl⟩
  rw [asLabel,dif_pos h]
  exact congrArg some (g.inj (row_inj h.choose_spec)).symm


end PEqualNP.Outside.Astra178.GadgetTree
namespace PEqualNP.Outside.Astra178.MultiCutTree.PortalOrigins
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)}
  {t : List (Action V)} {ht : Traced F t}
private theorem indexedSound (htrace : Traced F t) : ∀ e∈t, e.sound F := by
  induction htrace with
  | nil => simp
  | @cons e t _ sound _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun h => h ▸ sound) (ih a)

private theorem parent_small (htrace : Traced F t) (i : Fin t.length) (s : InputSlot) (C : LinClause V)
    (hs : (t[i.val]'i.isLt).slotInput s=some C) :
    measureAt (chosenParent htrace i s)<measureAt i := by
  have h₁ := (chosenParent_later htrace i s hs).1
  have h₂ := (chosenParent htrace i s).isLt
  unfold measureAt
  omega

theorem assemble_portal_tag_origin (i : Fin t.length) (e : Action V)
    (he : e=t[i.val]'i.isLt) (sound : e.sound F)
    (child : ∀ s C, e.slotInput s=some C → Piece F t C)
    (k : Fin t.length)
    (hk : Origin.portal k ∈ (assemble i e he sound child).tags) :
    ∃ s C hs, Origin.portal k ∈ (child s C hs).tags := by
  cases e with
  | ax A => simp [assemble,fromAxiom] at hk
  | weak A B =>
    refine ⟨InputSlot.weak,A,?_,?_⟩
    · rfl
    · simpa [assemble,fromWeak] using hk
  | res A B f =>
    simp [assemble,fromRes] at hk
    rcases hk with hk|hk
    · exact ⟨InputSlot.left,A,rfl,hk⟩
    · exact ⟨InputSlot.right,B,rfl,hk⟩

theorem componentTree_portalTags (D : TraceDAG ht) (K : Finset (Fin t.length))
    (i : Fin t.length) (hi : i∈D.nodes) :
    ∀ k, Origin.portal k ∈ (componentTree ht K i).tags → k∈K ∧ i.val<k.val := by
  classical
  induction hmeasure : measureAt i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rw [componentTree_eq ht K i]
    change ∀ k, Origin.portal k ∈
      (unfoldStep ht K i (fun j _ => componentTree ht K j)).tags → k∈K ∧ i.val<k.val
    unfold unfoldStep
    intro k hk
    have origin := assemble_portal_tag_origin i (t[i.val]'i.isLt) rfl
      (indexedSound ht (t[i.val]'i.isLt) (List.getElem_mem _))
      (fun s C hs => cutChild K ht i (fun j hlt => componentTree ht K j) s C hs) k hk
    obtain ⟨s,C,hs,hchild⟩ := origin
    rw [cutChild_tags] at hchild
    by_cases hcut : chosenParent ht i s ∈ K
    · simp [hcut] at hchild
      have eq : k=chosenParent ht i s := by simpa using hchild
      subst k
      have _edge := slotUse_parent D i hi s C hs
      exact ⟨hcut,(chosenParent_later ht i s hs).1⟩
    · simp [hcut] at hchild
      have hactive : D.active i := (Finset.mem_filter.mp hi).2
      have hparent : chosenParent ht i s ∈ D.nodes := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,D.parentActive i hactive s C hs⟩
      have ihj := ih (measureAt (chosenParent ht i s))
        (by rw [← hmeasure]; exact parent_small ht i s C hs)
        (chosenParent ht i s) hparent rfl k hchild
      exact ⟨ihj.1, Nat.lt_trans (chosenParent_later ht i s hs).1 ihj.2⟩


end PEqualNP.Outside.Astra178.MultiCutTree.PortalOrigins
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}

/-- The first cut reached from this source. Internal occurrences each have a single user slot. -/
inductive ToCut (D : TraceDAG ht) : Fin t.length → Fin t.length → Prop where
  | stop {i} (cut : i∈cuts D) : ToCut D i i
  | next {i j c} (outside : i∉cuts D) (degree : D.outdegree i=1)
      (edge : validSlotUse D i j) (tail : ToCut D j c) : ToCut D i c

theorem choose_owner (D : TraceDAG ht) (i : Fin t.length) (hi : i∈D.nodes) :
    ∃ c,ToCut D i c := by
  classical
  by_cases cut : i∈cuts D
  · exact ⟨i,.stop cut⟩
  have degree := starCuts_unit D i hi cut
  obtain ⟨⟨j,s⟩,slot,eq,_⟩ := uniqueConsumerSlot D degree
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  have earlier : j.val < i.val := by
    rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
    exact eq ▸ (chosenParent_later ht j s hs).1
  obtain ⟨c,tail⟩ := choose_owner D j info.1
  exact ⟨c,.next cut degree ⟨s,slot,eq⟩ tail⟩
termination_by i.val

theorem ToCut.forced {D : TraceDAG ht} {i c} (p : ToCut D i c) :
    FalsePath.Forced (validSlotUse D) i c := by
  induction p with
  | stop h => exact .done _
  | next out degree edge tail ih => exact .step edge (consumer_unique degree edge) ih

theorem ToCut.end_is_cut {D : TraceDAG ht} {i c} (p : ToCut D i c) : c∈cuts D := by
  induction p with
  | stop h => exact h
  | next out degree edge tail ih => exact ih

private theorem edge_lt {D : TraceDAG ht} {i j} (e : validSlotUse D i j) : j.val < i.val := by
  classical
  obtain ⟨s,slot,eq⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
  exact eq ▸ (chosenParent_later ht j s hs).1

private theorem walk_le {D : TraceDAG ht} {i j} {bad : Fin t.length → Prop}
    (w : FalsePath.Walk (validSlotUse D) bad i j) : j.val ≤ i.val := by
  induction w with
  | nil => exact le_refl _
  | cons h e tail ih => exact ih.trans (edge_lt e).le

/-- In the reversed trace index, any other cut reachable from this row is later in the proof. -/
theorem ToCut.before_other_cut {D : TraceDAG ht} {i c j} {bad : Fin t.length → Prop}
    (p : ToCut D i c) (w : FalsePath.Walk (validSlotUse D) bad i j) (cut : j∈cuts D) :
    j.val ≤ c.val := by
  induction p with
  | stop h => exact walk_le w
  | next out degree edge tail ih =>
    cases w with
    | nil => exact (out cut).elim
    | cons _ e rest =>
      cases consumer_unique degree edge _ e
      exact ih rest

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.AnyBadPath
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}
private theorem res_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D Q : LinClause V}
    (res : IsLinResolvent C D Q) (satC : LinClauseSat a C) (satD : LinClauseSat a D) :
    LinClauseSat a Q := by
  obtain ⟨f,_,_,rfl⟩ := res
  obtain ⟨c,cm,good⟩ := satC
  obtain ⟨d,dm,valid⟩ := satD
  by_cases eq : c = (f,false)
  · subst c
    have keep : d ≠ (f,true) := by
      intro e
      subst d
      exact Bool.false_ne_true (good.mp (valid.mpr rfl))
    exact ⟨d,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep,dm⟩),valid⟩
  · exact ⟨c,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,cm⟩),good⟩

private theorem slot_pair_iff (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) :
    (i,s)∈D.slotSet ↔ i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simp [TraceDAG.slotSet]

private theorem slot_used_of_input (D : TraceDAG ht) (i : Fin t.length) (active : D.active i)
    (s : InputSlot) (C : LinClause V) (hs : t[i.val].slotInput s=some C) :
    validSlotUse D (chosenParent ht i s) i := by
  classical
  have ok : s∈t[i.val].validSlots := by
    cases e : t[i.val] <;> cases s <;> simp_all [Action.slotInput,Action.validSlots]
  exact ⟨s,(slot_pair_iff D i s).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,ok⟩,
    trace_dag_slotTarget_eq_parent D i s hs⟩

private theorem rawRule (ht : Traced F t) : ∀ e∈t, e.sound F := by
  induction ht with
  | nil => simp
  | @cons e t _ rule _ ih =>
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ rule) (ih v)



theorem source_path (D : TraceDAG ht) (a : V → Bool) (i : Fin t.length)
    (act : D.active i) (fail : ¬LinClauseSat a t[i.val].output) :
    ∃ j C, t[j.val]=.ax C ∧ C∈F ∧ ¬LinClauseSat a C ∧
      FalsePath.Walk (validSlotUse D) (fun p => ¬LinClauseSat a t[p.val].output) j i := by
  classical
  have route (s : InputSlot) (P : LinClause V) (hs : t[i.val].slotInput s=some P)
      (bp : ¬LinClauseSat a P) :
      ∃ j C, t[j.val]=.ax C ∧ C∈F ∧ ¬LinClauseSat a C ∧
      FalsePath.Walk (validSlotUse D) (fun p => ¬LinClauseSat a t[p.val].output) j i := by
    let q := chosenParent ht i s
    obtain ⟨lt,out⟩ := chosenParent_later ht i s hs
    have earlier : t.length-q.val < t.length-i.val := by
      change i.val < q.val at lt
      have bd := q.isLt
      omega
    have badQ : ¬LinClauseSat a t[q.val].output := by simpa only [q,out] using bp
    obtain ⟨j,C,ax,mem,bad,path⟩ := source_path D a q (D.parentActive i act s P hs) badQ
    exact ⟨j,C,ax,mem,bad,path.extend (slot_used_of_input D i act s P hs) fail⟩
  have rule := rawRule ht t[i.val] (List.getElem_mem _)
  cases e : t[i.val] with
  | ax C => exact ⟨i,C,e,by simpa only [e,Action.sound] using rule,
      by simpa only [e,Action.output] using fail,.nil fail⟩
  | weak C B =>
    rw [e] at rule fail
    exact route .weak C (by simp [e,Action.slotInput]) (fun yes => fail (rule a yes))
  | res B Q f =>
    rw [e] at rule fail
    by_cases sb : LinClauseSat a B
    · apply route .right Q (by simp [e,Action.slotInput])
      exact fun sq => fail (res_sound a ⟨f,rule.1,rule.2,rfl⟩ sb sq)
    · exact route .left B (by simp [e,Action.slotInput]) sb
termination_by t.length-i.val
end PEqualNP.Outside.Astra178.MultiCutTree.AnyBadPath
namespace PEqualNP.Outside.Astra178.MultiCutTree.ComponentCount
open PEqualNP.ProofComplexity MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}

private def weight (k : Option (Fin 3)) : Nat := if k.isSome then 1 else 0
private def rowValue (label : LinClause V → Option (Fin 3)) : PieceVal F t where
  val p := ((leaves p.tree).filterMap label).length
  raw C := weight (label C)
  portal C := weight (label C)
  weakening _ _ := 0
  atRaw i C ha m := by cases e : label C <;> simp [fromAxiom,leaves,e,weight]
  atPortal i := by cases e : label (line (t:=t) i) <;> simp [fromPortal,leaves,e,weight]
  atWeak := by intro _ _ p h; simp [fromWeak,leaves]
  atRes := by intro _ _ f p q; simp [fromRes,leaves,List.filterMap_append]
  atRelabel := by intro _ _ h p; rfl

theorem component_grid_cost (D : TraceDAG ht) (nd : (t.map Action.output).Nodup)
    (c : Fin t.length) (hc : c∈cuts D)
    (label : LinClause V → Option (Fin 3)) (B : Finset (LinClause V))
    (covers : ∀ C, (label C).isSome=true → C∈B)
    (none : ∀ i∈cuts D,label (line (t:=t) i)=Option.none) :
    ((leaves (pieceAt D c).tree).filterMap label).length ≤ B.card := by
  classical
  let v : PieceVal F t := rowValue label
  let m := fun i => v.val (pieceAt D i)
  have mass := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
    (fun i => v.localCost t[i.val]) (by
      intro i hi
      have eq := v.component_balance D (cuts D) i
      refine eq.trans ?_
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      by_cases cut : D.slotTarget (i,s)∈cuts D
      · simp [cut,v,rowValue,weight,none _ cut]
      · simp [cut,m,pieceAt])
  have small := Finset.single_le_sum (f:=m) (fun i _ => Nat.zero_le _)
    hc
  rw [mass] at small
  let A := D.nodes.filter (fun i => t[i.val].output∈B)
  have each (i : Fin t.length) : v.localCost t[i.val] ≤ if t[i.val].output∈B then 1 else 0 := by
    cases e : t[i.val] with
    | ax C =>
      change weight (label C) ≤ if C∈B then 1 else 0
      cases h : label C with
      | none => simp [weight,h]
      | some k =>
        have mem := covers C (by simp [h])
        simp [weight,h,mem]
    | weak C B => exact Nat.zero_le _
    | res C B f => exact Nat.zero_le _
  have sum := Finset.sum_le_sum (s:=D.nodes) (fun i _ => each i)
  have num : (∑ i∈D.nodes, if t[i.val].output∈B then 1 else 0)=A.card := by
    rw [←Finset.sum_filter]; simp [A]
  rw [num] at sum
  have inj : Function.Injective (fun i : Fin t.length => t[i.val].output) := by
    intro x y same
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  have sub : A.image (fun i => t[i.val].output) ⊆ B := by
    intro C hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hi).2
  have n := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at n
  exact small.trans (sum.trans n)

end PEqualNP.Outside.Astra178.MultiCutTree.ComponentCount
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t}

private theorem cut_self {D : TraceDAG ht} {i c} (p : ToCut D i c) (cut : i∈cuts D) : i=c := by
  cases p with
  | stop => rfl
  | next out _ _ _ => exact (out cut).elim

private theorem diagonal_row (g : GridRows) (k : Fin 3) :
    LinClauseSat (Restriction.assignment g.row g.spare₁ g.spare₂ (k,k)) (rowClause (g.row k)) := by
  refine ⟨(({(g.row k,0)} : Finset Var),true),?_,?_⟩
  · exact Finset.mem_image.mpr ⟨((g.row k,0),true),Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,rfl⟩
  · simp [LinEqSat,Finset.filter_singleton,Restriction.assignment]

theorem three_fresh_impossible (D : TraceDAG ht) (unique : (t.map Action.output).Nodup)
    (g : GridRows) (c : Fin t.length) (src : Fin 3 → Fin t.length)
    (ax : ∀ k, t[(src k).val]=.ax (rowClause (g.row k)))
    (owns : ∀ k,ToCut D (src k) c) : False := by
  classical
  let a (p : Restriction.Grid) := Restriction.assignment g.row g.spare₁ g.spare₂ p
  have neg : ∀ p, ¬LinClauseSat (a p) (line (t:=t) c) := by
    apply Restriction.full_grid_of_offdiag
    intro x y diff
    have third : ∀ x y : Fin 3, x≠y → ∃ k,∀ l : Fin 3,l≠x → l≠y → l=k := by decide
    obtain ⟨k,hk⟩ := third x y diff
    apply actual_mark_false D (src k) c (rowClause (g.row k))
      (fun j _ => unique_axiom_occurrence unique (src k) _ (ax k) j) (owns k).forced
    intro B b ne
    by_contra fail
    obtain ⟨l,e,hx,hy⟩ := raw_bad g (x,y) b fail
    exact ne ((hk l hx hy) ▸ e)
  let B : Finset (LinClause Var) := Finset.univ.image (fun k : Fin 3 => rowClause (g.row k))
  have bound : B.card≤3 := (Finset.card_image_le).trans (by simp)
  have matched {C : LinClause Var} (yes : (asLabel g C).isSome=true) :
      ∃ k,C=rowClause (g.row k) := by
    by_contra miss
    simp [asLabel,miss] at yes
  have inj : Function.Injective (fun i : Fin t.length => t[i.val].output) := by
    intro x y same
    apply Fin.ext
    apply (unique.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  have none (i : Fin t.length) (hi : i∈cuts D) : asLabel g (line (t:=t) i)=Option.none := by
    cases e : asLabel g (line (t:=t) i) with
    | none => rfl
    | some j =>
      obtain ⟨k,eq⟩ := matched (C:=line (t:=t) i) (by simp [e])
      have same : i=src k := inj (eq.trans (by simp [ax k,Action.output]))
      have ic : i=c := same.trans (cut_self (owns k) (same ▸ hi))
      have eqC : line (t:=t) c=rowClause (g.row k) := ic ▸ eq
      exact (neg (k,k) (by rw [eqC]; exact diagonal_row g k)).elim
  have cut := (owns 0).end_is_cut
  have small := ComponentCount.component_grid_cost D unique c cut (asLabel g) B (by
    intro C m
    obtain ⟨k,e⟩ := matched m
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e.symm⟩) none
  let tree := pieceAt D c
  have large : 4≤GadgetTree.cost (asLabel g) tree.tree := by
    apply GadgetTree.four_leaves g.row g.spare₁ g.spare₂ (asLabel g) tree.tree tree.sound
    · intro p
      rw [tree.out]
      exact neg p
    · intro C mem p fail
      rw [tree.split] at mem
      obtain ⟨tag,hm,rfl⟩ := List.mem_map.mp mem
      cases tag with
      | raw i =>
        obtain ⟨A,ea,hr⟩ := tree.rawTags i hm
        have eq : originLine (line (t:=t)) (.raw i)=A := by simp [originLine,line,ea,Action.output]
        rw [eq] at fail ⊢
        obtain ⟨k,rfl,x,y⟩ := raw_bad g p hr fail
        exact ⟨k,label_row g k,x,y⟩
      | portal i =>
        have info := PortalOrigins.componentTree_portalTags D (cuts D) c (starCuts_active D cut) i hm
        have ai := (Finset.mem_filter.mp (starCuts_active D info.1)).2
        obtain ⟨j,C,ej,hc,hb,path⟩ := AnyBadPath.source_path D (a p) i ai fail
        obtain ⟨k,eq,_,_⟩ := raw_bad g p hc hb
        have same : j=src k := unique_axiom_occurrence unique (src k) _ (ax k) j (eq ▸ ej)
        have h := (owns k).before_other_cut (same ▸ path) info.1
        exact (Nat.not_le_of_lt info.2 h).elim
  change 4≤((leaves (pieceAt D c).tree).filterMap (asLabel g)).length at large
  omega

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
open PEqualNP.ProofComplexity MarkedCover MultiCut GadgetTree
private def tenRows (n : Fin 10) (i : Fin 3) : Fin 5 :=
  ([0,1,2,0,1,3,0,1,4,0,2,3,0,2,4,0,3,4,1,2,3,1,2,4,1,3,4,2,3,4] : List (Fin 5)).getD (3*n.val+i.val) 0
private def firstSpare (n : Fin 10) : Fin 5 := ([3,2,2,1,1,1,0,0,0,0] : List (Fin 5)).getD n.val 0
private def secondSpare (n : Fin 10) : Fin 5 := ([4,4,3,4,3,2,4,3,2,1] : List (Fin 5)).getD n.val 0

private def tenGrids (n : Fin 10) : GridRows where
  row := tenRows n
  spare₁ := firstSpare n
  spare₂ := secondSpare n
  inj := fun {a b} => (show ∀ n : Fin 10, ∀ a b : Fin 3, tenRows n a=tenRows n b → a=b by decide) n a b
  cover := (show ∀ (n : Fin 10) (x : Fin 5), (∃ k, x=tenRows n k) ∨
    x=firstSpare n ∨ x=secondSpare n by decide) n

private theorem choose_grid (S : Finset (Fin 5)) :
    ∃ g : GridRows, (∀ k, g.row k∈S) ∨ (∀ k, g.row k∉S) := by
  have tab : ∀ S : Finset (Fin 5), ∃ n : Fin 10,
      (∀ k, tenRows n k∈S) ∨ (∀ k, tenRows n k∉S) := by decide
  obtain ⟨n,h⟩ := tab S
  exact ⟨tenGrids n,h⟩


theorem two_owners {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
    (unique : (t.map Action.output).Nodup) (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    ∃ (src : Fin 5 → Fin t.length) (owner : Fin 5 → Fin t.length) (b d : Fin 5),
      (∀ k,t[(src k).val]=.ax (rowClause k)) ∧ (∀ k,ToCut D (src k) (owner k)) ∧
      owner b∈sharedNodes D ∧ owner d∈sharedNodes D ∧ owner b≠owner d := by
  classical
  have sources (k : Fin 5) : ∃ j∈D.nodes,t[j.val]=.ax (rowClause k) :=
    occ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  choose src active ax using sources
  choose owner owns using fun k => choose_owner D (src k) (active k)
  have shared (k : Fin 5) (nr : owner k≠D.root) : owner k∈sharedNodes D :=
    (Finset.mem_insert.mp (owns k).end_is_cut).resolve_left nr
  let S := Finset.univ.filter (fun k => owner k=D.root)
  obtain ⟨g,hg⟩ := choose_grid S
  rcases hg with all|all
  · exfalso
    apply three_fresh_impossible D unique g D.root (fun k => src (g.row k)) (fun k => ax _)
    intro k
    have eq := (Finset.mem_filter.mp (all k)).2
    exact eq ▸ owns (g.row k)
  · have nr (k : Fin 3) : owner (g.row k)≠D.root :=
      fun h => all k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_cases diff : ∃ k : Fin 3,owner (g.row 0)≠owner (g.row k)
    · obtain ⟨k,h⟩ := diff
      exact ⟨src,owner,g.row 0,g.row k,ax,owns,shared _ (nr 0),shared _ (nr k),h⟩
    · exfalso
      apply three_fresh_impossible D unique g (owner (g.row 0)) (fun k => src (g.row k)) (fun k => ax _)
      intro k
      have eq : owner (g.row k)=owner (g.row 0) := (not_not.mp (fun n => diff ⟨k,n⟩)).symm
      exact eq ▸ owns (g.row k)

end PEqualNP.Outside.Astra178.MultiCutTree.RowOwners
namespace PEqualNP.Outside.Astra178.MarkedCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def targetWaste (C : LinClause V) : T V → Nat
  | .edge _ _ | .other true _ => 0
  | .other false B => if B=C then 1 else 0
  | .weak _ t => targetWaste C t
  | .res _ l r => if (pending l).isSome then 0 else targetWaste C l+targetWaste C r

theorem targetWaste_pair (A B : LinClause V) (ne : A≠B) (t : T V) :
    targetWaste A t+targetWaste B t≤unmarkedPortals t := by
  induction t with
  | edge b E => simp [targetWaste,unmarkedPortals]
  | other b C =>
    cases b <;> by_cases ca : C=A <;> by_cases cb : C=B <;> simp_all [targetWaste,unmarkedPortals]
  | weak _ t ih => exact ih
  | res f l r ih jh =>
    simp only [targetWaste,unmarkedPortals]
    split <;> omega
end PEqualNP.Outside.Astra178.MarkedCover
namespace PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (K : Finset (Finset V)) (wanted : LinClause V)

private theorem assemble_spare (two : ∀ E∈K,E.card=2) (i : Fin t.length) (e : Action V)
    (eq : e=t[i.val]) (sound : e.sound F)
    (child : ∀ s C, e.slotInput s=some C → Piece F t C)
    (ok : legal F K (marked K (assemble i e eq sound child)))
    (no : ¬HasNeg e.output) (s : InputSlot) (C) (hs : e.slotInput s=some C) :
    targetWaste wanted (marked K (child s C hs)) ≤
      targetWaste wanted (marked K (assemble i e eq sound child)) := by
  cases e with
  | ax A => cases s <;> simp [Action.slotInput] at hs
  | weak A B =>
    cases s with
    | left | right => simp [Action.slotInput] at hs
    | weak =>
      have eqC : A=C := Option.some.inj hs
      subst C
      exact Nat.le_refl _
  | res A B f =>
    let l := marked K (child .left A rfl)
    let r := marked K (child .right B rfl)
    have unfoldMarked : marked K (assemble i (.res A B f) eq sound child) = .res f l r := marked_fromRes K f (child .left A rfl) (child .right B rfl)
    have yes : legal F K (.res f l r) := by
      exact unfoldMarked ▸ ok
    have out : MarkedCover.output (.res f l r) = (Action.res A B f).output := by
      change (MarkedCover.output l).erase _ ∪ (MarkedCover.output r).erase _=_
      rw [show MarkedCover.output l=A from marked_out K _,show MarkedCover.output r=B from marked_out K _]
      rfl
    have clear : (pending l).isSome = false := by
      cases h : (pending l).isSome
      · rfl
      · exact (no (out ▸ pending_keeps_neg two yes h)).elim
    cases s with
    | weak => simp [Action.slotInput] at hs
    | left =>
      have eqC : A=C := Option.some.inj hs
      subst C
      rw [unfoldMarked]
      change targetWaste wanted l ≤ if (pending l).isSome then 0 else targetWaste wanted l+targetWaste wanted r
      rw [clear]
      simp
    | right =>
      have eqC : B=C := Option.some.inj hs
      subst C
      rw [unfoldMarked]
      change targetWaste wanted r ≤ if (pending l).isSome then 0 else targetWaste wanted l+targetWaste wanted r
      rw [clear]
      simp

private theorem spare_relabel {A B : LinClause V} (eq : A=B) (p : Piece F t A) :
    targetWaste wanted (marked K (relabel eq p)) = targetWaste wanted (marked K p) := by
  cases eq
  rfl

private theorem action_snd (hh : Traced F t) : ∀ e∈t, e.sound F := by
  induction hh with
  | nil => simp
  | @cons e t _ sound _ ih =>
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun h => h ▸ sound) (ih a)

theorem edge_carries (D : TraceDAG ht) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (i : Fin t.length) (hi : i∈D.nodes)
    (no : ¬HasNeg (line (t:=t) i)) (s : InputSlot) (C) (hs : t[i.val].slotInput s=some C) :
    (if D.slotTarget (i,s)∈cuts D then
        (if C∈K.image edgeClause then 0 else (if C=wanted then 1 else 0))
     else targetWaste wanted (markedAt D K (D.slotTarget (i,s)))) ≤
      targetWaste wanted (markedAt D K i) := by
  classical
  let childrenAt := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i childrenAt s C hs
  have cur : pieceAt D i = assemble i t[i.val] rfl (action_snd ht _ (List.getElem_mem _)) child := componentTree_eq ht _ _
  have ok := (full_good D K unique i hi).1
  change legal F K (marked K (pieceAt D i)) at ok
  rw [cur] at ok
  have le := assemble_spare K wanted two i t[i.val] rfl (action_snd ht _ (List.getElem_mem _)) child ok no s C hs
  change _ ≤ targetWaste wanted (marked K (pieceAt D i))
  rw [cur]
  apply Eq.trans_le ?_ le
  change _ = targetWaste wanted (marked K (cutChild (cuts D) ht i childrenAt s C hs))
  rw [trace_dag_slotTarget_eq_parent D i s hs]
  by_cases cut : chosenParent ht i s ∈ cuts D
  · simp only [cutChild,dif_pos cut,spare_relabel,if_pos cut]
    change _ = targetWaste wanted (classifyLeaf K false (line (chosenParent ht i s)))
    have out := (chosenParent_later ht i s hs).2
    rcases classifyLeaf_spec K false (line (chosenParent ht i s)) with ⟨E,mem,eq,leaf⟩|⟨off,leaf⟩
    · have on : C∈K.image edgeClause := Finset.mem_image.mpr ⟨E,mem,eq.trans out⟩
      simp [on,leaf,targetWaste]
    · have nope : C∉K.image edgeClause := out ▸ off
      rw [leaf]
      simp only [if_neg nope,targetWaste]
      change _ = (if t[(chosenParent ht i s).val].output=wanted then 1 else 0)
      rw [out]
  · simp only [cutChild,dif_neg cut,spare_relabel,if_neg cut]
    all_goals rfl

end PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
namespace PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht) (K : Finset (Finset V)) (wanted : LinClause V)

private theorem slot_info {i : Fin t.length} {s : InputSlot} (h : (i,s)∈D.slotSet) :
    i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simpa [TraceDAG.slotSet] using h

theorem spare_reaches_neg (unique : (t.map Action.output).Nodup) (two : ∀ E∈K,E.card=2)
    (sat : ∀ i∈cuts D, targetWaste wanted (markedAt D K i)=0)
    (i : Fin t.length) (hi : i∈D.nodes) (pos : 0<targetWaste wanted (markedAt D K i)) :
    ∃ m, FalsePath.Forced (validSlotUse D) i m ∧ HasNeg (line (t:=t) m) := by
  classical
  have outside : i∉cuts D := by intro h; have := sat i h; omega
  have degree := starCuts_unit D i hi outside
  obtain ⟨⟨j,s⟩,slot,eq,_⟩ := uniqueConsumerSlot D degree
  have info := slot_info D slot
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  have edge : validSlotUse D i j := ⟨s,slot,eq⟩
  have only : ∀ v, validSlotUse D i v → v=j := consumer_unique degree edge
  by_cases there : HasNeg (line (t:=t) j)
  · exact ⟨j,.step edge only (.done j),there⟩
  · have carry := edge_carries K wanted D unique two j info.1 there s C hs
    rw [eq,if_neg outside] at carry
    have earlier : j.val < i.val := by
      rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
      exact eq ▸ (chosenParent_later ht j s hs).1
    obtain ⟨m,path,neg⟩ := spare_reaches_neg unique two sat j info.1 (pos.trans_le carry)
    exact ⟨m,.step edge only path,neg⟩
termination_by i.val

theorem cut_exit_reaches_neg (unique : (t.map Action.output).Nodup) (two : ∀ E∈K,E.card=2)
    (sat : ∀ i∈cuts D, targetWaste wanted (markedAt D K i)=0)
    {i j : Fin t.length} (cut : i∈cuts D) (matchW : line (t:=t) i=wanted) (other : line (t:=t) i∉K.image edgeClause)
    (edge : validSlotUse D i j) :
    ∃ m, FalsePath.Forced (validSlotUse D) j m ∧ HasNeg (line (t:=t) m) := by
  classical
  by_cases yes : HasNeg (line (t:=t) j)
  · exact ⟨j,.done j,yes⟩
  obtain ⟨s,slot,eq⟩ := edge
  have info := slot_info D slot
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  have same := eq
  rw [trace_dag_slotTarget_eq_parent D j s hs] at same
  have out : line (t:=t) i=C := same ▸ (chosenParent_later ht j s hs).2
  have carry := edge_carries K wanted D unique two j info.1 yes s C hs
  rw [eq,if_pos cut,if_neg (out ▸ other),if_pos (out.symm.trans matchW)] at carry
  exact spare_reaches_neg D K wanted unique two sat j info.1 carry

end PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
namespace PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem no_shared_row_path (unique : (t.map Action.output).Nodup)
    {j c : Fin t.length}
    (sat : ∀ i∈cuts D, targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)=0)
    {bird : Fin 5} (ax : t[j.val]=.ax (linOfClause (pigeon bird)))
    (past : FalsePath.Forced (validSlotUse D) j c)
    (shared : c∈sharedNodes D) (degree : D.outdegree c=2) : False := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  have one : ∀ k, D.active k → t[k.val]=.ax (linOfClause (pigeon bird)) → k=j :=
    fun k _ => unique_axiom_occurrence unique j _ ax k
  by_cases coll : line (t:=t) c∈Astra178.edges.image edgeClause
  · obtain ⟨E,mem,eq⟩ := Finset.mem_image.mp coll
    have nonempty : 0<E.card := by rw [two E mem]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp nonempty
    obtain ⟨a,hp,off,_⟩ := row_avoids_two bird x x
    have bad := actual_mark_false D j c _ one past a hp
    apply bad
    refine ⟨(({x} : Finset Var),false),?_,by simp [LinEqSat,Finset.filter_singleton,off]⟩
    change _∈line c
    rw [←eq]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  · let slots := D.slotSet.filter (fun p => D.slotTarget p=c)
    have sz : slots.card=2 := degree
    obtain ⟨l,r,_,both⟩ := Finset.card_eq_two.mp sz
    have used (p : Fin t.length × InputSlot) (hp : p∈slots) : validSlotUse D c p.1 :=
      ⟨p.2,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
    have le := used l (both ▸ by simp)
    have re := used r (both ▸ by simp)
    have cut : c∈cuts D := Finset.mem_insert_of_mem shared
    obtain ⟨m,lm,x,mx⟩ := cut_exit_reaches_neg D Astra178.edges (line c) unique two sat cut rfl coll le
    obtain ⟨n,rn,y,ny⟩ := cut_exit_reaches_neg D Astra178.edges (line c) unique two sat cut rfl coll re
    have nr : c≠D.root := (Finset.mem_erase.mp (Finset.mem_filter.mp shared).1).1
    apply no_row_two_guarded_exits D j c l.1 r.1 m n bird x y one past nr _ lm rn mx ny
    intro v hv
    obtain ⟨s,sm,eq⟩ := hv
    have here : (v,s)∈slots := Finset.mem_filter.mpr ⟨sm,eq⟩
    rw [both] at here
    rcases Finset.mem_insert.mp here with h|h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst (Finset.mem_singleton.mp h))

end PEqualNP.Outside.Astra178.MultiCutTree.TargetWire
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MultiCut MultiCutTree RowOwners GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem two_star_tokens (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    2≤(∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i))+
      (∑ i∈D.nodes,(D.outdegree i-2)) := by
  classical
  obtain ⟨src,owner,b,d,ax,owns,bs,ds,ne⟩ := two_owners D unique occ
  let spent (i : Fin t.length) := ∑ c∈cuts D,targetWaste (line (t:=t) i) (markedAt D Astra178.edges c)
  have fee (k : Fin 5) (s : owner k∈sharedNodes D) : 1≤spent (owner k)+(D.outdegree (owner k)-2) := by
    by_contra! tiny
    have aboveOne := (Finset.mem_filter.mp s).2
    have degree : D.outdegree (owner k)=2 := by omega
    apply TargetWire.no_shared_row_path D unique (j:=src k) (c:=owner k) _ (ax k) (owns k).forced s degree
    intro i hi
    have le := Finset.single_le_sum (f:=fun c => targetWaste (line (t:=t) (owner k)) (markedAt D Astra178.edges c))
      (fun j _ => Nat.zero_le _) hi
    change 1> (∑ c∈cuts D,targetWaste (line (t:=t) (owner k)) (markedAt D Astra178.edges c))+
      (D.outdegree (owner k)-2) at tiny
    omega
  have distinct : line (t:=t) (owner b)≠line (t:=t) (owner d) := by
    intro eq
    apply ne
    apply Fin.ext
    apply (unique.getElem_inj_iff (hi:=by simpa using (owner b).isLt) (hj:=by simpa using (owner d).isLt)).mp
    simpa only [List.getElem_map] using eq
  have weights : spent (owner b)+spent (owner d)≤∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i) := by
    dsimp only [spent]
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => targetWaste_pair _ _ distinct _)
  have bn := (Finset.mem_erase.mp (Finset.mem_filter.mp bs).1).2
  have dn := (Finset.mem_erase.mp (Finset.mem_filter.mp ds).1).2
  have inside : ({owner b,owner d} : Finset (Fin t.length)) ⊆ D.nodes := by
    intro i m
    rcases Finset.mem_insert.mp m with rfl|dm
    · exact bn
    · exact (Finset.mem_singleton.mp dm).symm ▸ dn
  have degrees := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => D.outdegree i-2) inside (fun _ _ _ => Nat.zero_le _)
  simp [ne] at degrees
  have one := fee b bs
  have two := fee d ds
  omega

include D in
theorem double_strict_length (unique : (t.map Action.output).Nodup) :
    196+2*total t Action.weakCost≤2*t.length+noDirect t := by
  have := length_with_slack D unique
  have := two_star_tokens D unique (every_raw_axiom_active D essential)
  omega

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover

theorem short_eight_equality {π : List (LinClause (Fin 5 × Fin 4))}
    (refutation : IsLinRefutation (PHP 5 4) π) (short : π.length≤106) :
    ∃ t : List (Action Var), Traced raw t ∧ (∅ : LinClause Var)∈t.map Action.output ∧
      (t.map Action.output).Nodup ∧ t.length≤π.length ∧
      total t Action.weakCost + total t outsideWeak ≤ 16 ∧ total t outsideWeak≤8 ∧
      (total t outsideWeak=8 → total t Action.weakCost=8 ∧ noDirect t=0 ∧ t.length=106) := by
  obtain ⟨t,tr,zero,un,len,_,_,_⟩ := short_canonical_frontier refutation short
  have bound := double_strict_length (traced_to_indexed_dag tr zero) un
  have no := no_direct_le_raw_weak tr zero
  have partition := weak_partition t
  exact ⟨t,tr,zero,un,len,by omega,by omega,by omega⟩

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (K : Finset (Finset V)) (A : LinClause V)

private noncomputable def tally {e : Action V} (child : ∀ s C,e.slotInput s=some C → Piece F t C) (s : InputSlot) :
    Nat := match h : e.slotInput s with
    | none => 0
    | some C => targetWaste A (marked K (child s C h))

private theorem assembled_total (two : ∀ E∈K,E.card=2) (i : Fin t.length) (e : Action V)
    (eq : e=t[i.val]) (sound : e.sound F)
    (child : ∀ s C,e.slotInput s=some C → Piece F t C)
    (ok : legal F K (marked K (assemble i e eq sound child)))
    (no : ¬HasNeg e.output) :
    targetWaste A (marked K (assemble i e eq sound child)) =
      ∑ s∈e.validSlots,tally K A child s := by
  cases e with
  | ax C =>
    change targetWaste A (classifyLeaf K true C)=_
    rcases classifyLeaf_spec K true C with ⟨E,mem,out,h⟩|⟨off,h⟩ <;>
      simp [h,targetWaste,Action.validSlots]
  | weak C B =>
    change targetWaste A (.weak B (marked K (child .weak C rfl)))=_
    simp [targetWaste,Action.validSlots,tally,Action.slotInput]
  | res C B f =>
    let l := marked K (child .left C rfl)
    let r := marked K (child .right B rfl)
    have eqM : marked K (assemble i (.res C B f) eq sound child)=.res f l r :=
      marked_fromRes K f (child .left C rfl) (child .right B rfl)
    have good : legal F K (.res f l r) := eqM ▸ ok
    have out : MarkedCover.output (.res f l r)=(Action.res C B f).output := by
      change (MarkedCover.output l).erase _ ∪ (MarkedCover.output r).erase _=_
      rw [show MarkedCover.output l=C from marked_out K _,show MarkedCover.output r=B from marked_out K _]
      rfl
    have clear : (pending l).isSome=false := by
      cases h : (pending l).isSome
      · rfl
      · exact (no (out ▸ pending_keeps_neg two good h)).elim
    rw [eqM]
    simp [targetWaste,clear,Action.validSlots,tally,Action.slotInput,l,r]

private theorem sound_at (h : Traced F t) : ∀ e∈t,e.sound F := by
  induction h with
  | nil => simp
  | @cons e t _ sound _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun eq => eq ▸ sound) (ih a)

theorem open_balance (D : TraceDAG ht) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (i : Fin t.length) (hi : i∈D.nodes) (no : ¬HasNeg (line (t:=t) i)) :
    targetWaste A (markedAt D K i)=∑ s∈t[i.val].validSlots,
      if D.slotTarget (i,s)∈cuts D then
        (if line (t:=t) (D.slotTarget (i,s))∈K.image edgeClause then 0
         else if line (t:=t) (D.slotTarget (i,s))=A then 1 else 0)
      else targetWaste A (markedAt D K (D.slotTarget (i,s))) := by
  classical
  let childrenAt := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i childrenAt s C hs
  have cur : pieceAt D i=assemble i t[i.val] rfl (sound_at ht _ (List.getElem_mem _)) child :=
    componentTree_eq ht _ _
  have ok := (full_good D K unique i hi).1
  change legal F K (marked K (pieceAt D i)) at ok
  rw [cur] at ok
  change targetWaste A (marked K (pieceAt D i))=_
  rw [cur,assembled_total K A two i _ _ _ child ok no]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ hs
  rw [trace_dag_slotTarget_eq_parent D i s hC]
  unfold tally
  split
  · rename_i h
    rw [hC] at h
    contradiction
  · rename_i B hB
    change targetWaste A (marked K (cutChild (cuts D) ht i childrenAt s B hB))=_
    by_cases cut : chosenParent ht i s∈cuts D
    · simp only [cutChild,dif_pos cut,if_pos cut]
      change targetWaste A (classifyLeaf K false (line (chosenParent ht i s)))=_
      rcases classifyLeaf_spec K false (line (chosenParent ht i s)) with ⟨E,mem,eq,h⟩|⟨off,h⟩
      · have on := Finset.mem_image.mpr ⟨E,mem,eq⟩
        simp [h,targetWaste,show line (chosenParent ht i s)∈K.image edgeClause from on]
      · simp [h,targetWaste,off]
    · simp only [cutChild,dif_neg cut,if_neg cut]
      rfl

end PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow
namespace PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} (D : TraceDAG ht)

inductive GuardBeforeCut (D : TraceDAG ht) : Fin t.length → Prop where
  | hit {i} (neg : HasNeg (line (t:=t) i)) : GuardBeforeCut D i
  | next {i j} (outside : i∉cuts D) (edge : validSlotUse D i j)
      (tail : GuardBeforeCut D j) : GuardBeforeCut D i

theorem guarded_exit (K : Finset (Finset V)) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (h : Fin t.length) (cutH : h∈cuts D)
    (other : line (t:=t) h∉K.image edgeClause)
    (short : (∑ i∈cuts D,targetWaste (line (t:=t) h) (markedAt D K i)) < D.outdegree h) :
    ∃ i, validSlotUse D h i ∧ GuardBeforeCut D i := by
  classical
  by_contra miss
  let weight (i : Fin t.length) := targetWaste (line (t:=t) h) (markedAt D K i)
  let m (i : Fin t.length) := if GuardBeforeCut D i then 0 else weight i
  let src (i : Fin t.length) := ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)=h then 1 else 0
  let total (i : Fin t.length) := src i + ∑ s∈t[i.val].validSlots,
    if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s))
  have le (i : Fin t.length) (ai : i∈D.nodes) : total i≤m i := by
    change (∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)=h then 1 else 0)+
      (∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s)))≤m i
    rw [←Finset.sum_add_distrib]
    by_cases g : GuardBeforeCut D i
    · rw [show m i=0 from if_pos g]
      apply Nat.le_of_eq
      apply Finset.sum_eq_zero
      intro s hs
      have slot : (i,s)∈D.slotSet := by simpa [TraceDAG.slotSet] using And.intro ai hs
      have e : validSlotUse D (D.slotTarget (i,s)) i := ⟨s,slot,rfl⟩
      have ne : D.slotTarget (i,s)≠h := fun eq => miss ⟨i,eq ▸ e,g⟩
      by_cases cut : D.slotTarget (i,s)∈cuts D
      · simp [ne,cut]
      · have bg := GuardBeforeCut.next cut e g
        simp [ne,cut,m,bg]
    · have bal := open_balance K (line (t:=t) h) D unique two i ai (fun neg => g (.hit neg))
      change _≤(if GuardBeforeCut D i then 0 else weight i)
      rw [if_neg g]
      change _≤targetWaste (line (t:=t) h) (markedAt D K i)
      rw [bal]
      apply Finset.sum_le_sum
      intro s hs
      by_cases eq : D.slotTarget (i,s)=h
      · simp [eq,cutH,other]
      · by_cases cut : D.slotTarget (i,s)∈cuts D
        · simp [eq,cut]
        · simp only [if_neg eq,if_neg cut,Nat.zero_add]
          unfold m
          split <;> simp_all [weight]
  have mass := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
    (fun i => src i+(m i-total i)) (by
      intro i ai
      have b := le i ai
      change m i=src i+(m i-total i)+_
      dsimp only [total] at b ⊢
      omega)
  have ge : (∑ i∈D.nodes,src i) ≤ ∑ i∈cuts D, m i := by
    rw [mass]
    exact Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
  have count := weightedSlots D (fun i => if i=h then 1 else 0)
  have ha := starCuts_active D cutH
  have num : (∑ i∈D.nodes,src i)=D.outdegree h := by
    trans ∑ i∈D.nodes,D.outdegree i*(if i=h then 1 else 0)
    · exact count
    · simp [mul_ite,ha]
  rw [num] at ge
  have cap : (∑ i∈cuts D,m i)≤∑ i∈cuts D,weight i := Finset.sum_le_sum (fun i _ => by
    dsimp only [m]; split <;> simp)
  exact (Nat.not_le_of_lt short) (ge.trans cap)

end PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow
namespace PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t} {D : TraceDAG ht}

private theorem child_active {i j : Fin t.length} (e : validSlotUse D i j) : j∈D.nodes := by
  classical
  obtain ⟨s,slot,_⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  exact info.1

/-- A guard before the first cut lies on every actual use path from the slot consumer to a cut. -/
theorem GuardBeforeCut.blocks {i : Fin t.length} (p : GuardBeforeCut D i) (ai : i∈D.nodes) :
    ∃ x : V,∀ a : V → Bool,a x=false → ∀ j∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun z => ¬LinClauseSat a (line (t:=t) z)) i j := by
  induction p with
  | @hit i neg =>
    obtain ⟨x,mem⟩ := neg
    refine ⟨x,?_⟩
    intro a off j cut walk
    exact walk.first ⟨_,mem,by simp [LinEqSat,Finset.filter_singleton,off]⟩
  | @next i j outside edge tail ih =>
    obtain ⟨x,block⟩ := ih (child_active edge)
    refine ⟨x,?_⟩
    intro a off c cut walk
    cases walk with
    | nil => exact outside cut
    | cons _ e rest =>
      cases consumer_unique (starCuts_unit D i ai outside) edge _ e
      exact block a off c cut rest

end PEqualNP.Outside.Astra178.MultiCutTree.OpenFlow

namespace PEqualNP.Outside.Astra178.MarkedCover.ThreeExit
open PEqualNP.ProofComplexity

private def rot (i : Fin 5) (s : Fin 4) (v : Var) : Bool :=
  decide (v.1 ≠ i ∧ (v.1.val+(if v.1.val < i.val then 0 else 3)+s.val)%4 = v.2.val)

private instance (a : Var → Bool) (C : Clause Var) : Decidable (ClauseSat a C) := by
  unfold ClauseSat
  infer_instance

private theorem cast_sat (a : Var → Bool) (C : Clause Var) (hc : ClauseSat a C) :
    LinClauseSat a (linOfClause C) := by
  obtain ⟨l,hl,eq⟩ := hc
  refine ⟨_,Finset.mem_image.mpr ⟨l,hl,rfl⟩,?_⟩
  rcases l with ⟨v,s⟩
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases e : a v <;> cases s <;> simp_all

set_option maxRecDepth 10000 in
private theorem rot_sat : ∀ (i : Fin 5) (s : Fin 4),
    (∀ j : Fin 5, j≠i → ClauseSat (rot i s) (pigeon j)) ∧
    (∀ j k : Fin 5, ∀ h : Fin 4, j.val<k.val → ClauseSat (rot i s) (collision j k h)) := by decide

set_option maxRecDepth 10000 in
private theorem only_one : ∀ (bird : Fin 5) (v : Var), ∃ s : Fin 4,
    ∀ t : Fin 4,t≠s → rot bird t v = false := by decide

theorem row_avoids_three (i : Fin 5) (x y z : Var) :
    ∃ a, privateAt raw (linOfClause (pigeon i)) a ∧ a x=false ∧ a y=false ∧ a z=false := by
  obtain ⟨u,hu⟩ := only_one i x
  obtain ⟨v,hv⟩ := only_one i y
  obtain ⟨w,hw⟩ := only_one i z
  have fourth : ∀ u v w : Fin 4, ∃ s : Fin 4,s≠u ∧ s≠v ∧ s≠w := by decide
  obtain ⟨s,su,sv,sw⟩ := fourth u v w
  refine ⟨rot i s,?_,hu s su,hv s sv,hw s sw⟩
  intro D hd ne
  rcases Finset.mem_union.mp hd with row|edge
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp row
    exact cast_sat _ _ ((rot_sat i s).1 j (by rintro rfl; exact ne rfl))
  · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp edge
    exact cast_sat _ _ ((rot_sat i s).2 j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))



theorem row_avoids_set (i : Fin 5) (S : Finset Var) (small : S.card≤3) :
    ∃ a, privateAt raw (linOfClause (pigeon i)) a ∧ ∀ x∈S,a x=false := by
  classical
  choose ban safe using only_one i
  have bd := (Finset.card_image_le (f:=ban) (s:=S)).trans small
  have outside : ∃ r : Fin 4,r∉S.image ban := by
    by_contra! all
    have eq : S.image ban=Finset.univ := Finset.eq_univ_iff_forall.mpr all
    rw [eq] at bd
    simp at bd
  obtain ⟨s,free⟩ := outside
  refine ⟨rot i s,?_,fun x hx => safe x s (fun e => free (Finset.mem_image.mpr ⟨x,hx,e.symm⟩))⟩
  intro D hd ne
  rcases Finset.mem_union.mp hd with row|edge
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp row
    exact cast_sat _ _ ((rot_sat i s).1 j (by rintro rfl; exact ne rfl))
  · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp edge
    exact cast_sat _ _ ((rot_sat i s).2 j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))

end PEqualNP.Outside.Astra178.MarkedCover.ThreeExit
namespace PEqualNP.Outside.Astra178.MarkedCover
open PEqualNP.ProofComplexity
variable {V I : Type} [DecidableEq V] [DecidableEq I]

theorem target_inventory (A : Finset I) (label : I → LinClause V)
    (inj : Function.Injective label) (tr : T V) :
    (∑ i∈A,targetWaste (label i) tr)≤unmarkedPortals tr := by
  classical
  induction tr with
  | edge b E => simp [targetWaste,unmarkedPortals]
  | other b C =>
    cases b with
    | true => simp [targetWaste,unmarkedPortals]
    | false =>
      simp only [targetWaste,unmarkedPortals]
      by_cases h : ∃ k∈A,C=label k
      · obtain ⟨k,kin,rfl⟩ := h
        have test (i : I) : label k=label i ↔ i=k :=
          ⟨fun e => (inj e).symm,fun e => e ▸ rfl⟩
        simp [test,kin]
      · have none (i : I) (m : i∈A) : C≠label i := fun e => h ⟨i,m,e⟩
        have zero := Finset.sum_eq_zero (s:=A) (f:=fun i => if C=label i then 1 else 0)
          (fun i m => if_neg (none i m))
        omega
  | weak B tr ih => exact ih
  | res f l r il ir =>
    by_cases x : (pending l).isSome=true
    · simp [targetWaste,unmarkedPortals,x]
    · simp only [targetWaste,unmarkedPortals,if_neg x,Finset.sum_add_distrib]
      omega
end PEqualNP.Outside.Astra178.MarkedCover

namespace PEqualNP.Outside.Astra178.MultiCutTree.OwnerInventory
open PEqualNP.ProofComplexity MarkedCover MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def paid (j : Fin t.length) := (∑ c∈cuts D,targetWaste (line (t:=t) j) (markedAt D Astra178.edges c))+
  (D.outdegree j-2)
noncomputable def slack := (∑ c∈cuts D,unmarkedPortals (markedAt D Astra178.edges c))+
  (∑ i∈D.nodes,(D.outdegree i-2))

theorem inventory (nd : (t.map Action.output).Nodup) (A : Finset (Fin t.length)) (sub : A⊆D.nodes) :
    (∑ j∈A,paid D j)≤slack D := by
  classical
  have inj : Function.Injective (fun i : Fin t.length => t[i.val].output) := by
    intro x y same
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  unfold paid slack
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=A) (t:=cuts D)]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum (fun i _ => target_inventory A _ inj _)
  · exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem two_exhaust (nd : (t.map Action.output).Nodup) (cap : slack D≤2)
    {b d : Fin t.length} (ba : b∈D.nodes) (da : d∈D.nodes) (ne : b≠d)
    (bp : 1≤paid D b) (dp : 1≤paid D d) :
    paid D b=1 ∧ paid D d=1 ∧ ∀ j∈D.nodes,j≠b → j≠d → paid D j=0 := by
  classical
  have pair := inventory D nd {b,d} (by
    intro i m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with e|e
    · exact e.symm ▸ ba
    · exact e.symm ▸ da)
  simp [ne] at pair
  refine ⟨by omega,by omega,?_⟩
  intro j ja jb jd
  have triple := inventory D nd {j,b,d} (by
    intro i m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with e|e|e
    · exact e.symm ▸ ja
    · exact e.symm ▸ ba
    · exact e.symm ▸ da)
  simp [ne,jb,jd] at triple
  omega

end PEqualNP.Outside.Astra178.MultiCutTree.OwnerInventory
namespace PEqualNP.Outside.Astra178.OwnerFork
variable {α : Type} {R S : α → α → Prop} {b : α → Prop}

theorem join {u v w : α} (p : FalsePath.Walk R b u v) (q : FalsePath.Walk R b v w) :
    FalsePath.Walk R b u w := by
  induction p with
  | nil => exact q
  | cons h e t ih => exact .cons h e (ih q)

theorem lift_prefix {u v w : α} (p : FalsePath.Walk R b u v) (q : FalsePath.Walk R b v w)
    (ok : ∀ {x y}, R x y → FalsePath.Walk R b y w → S x y) :
    FalsePath.Walk S (fun _ => True) u v := by
  induction p with
  | nil => exact .nil trivial
  | cons h e t ih => exact .cons trivial (ok e (join t q)) (ih q)

theorem decreasing_walk (rank : α → Nat) (ltEdge : ∀ {i j}, S i j → rank j < rank i)
    {u v} (p : FalsePath.Walk S b u v) : rank v ≤ rank u := by
  induction p with
  | nil => exact le_refl _
  | cons h e t ih => exact ih.trans (ltEdge e).le

theorem same_predecessor (rank : α → Nat) (ltEdge : ∀ {i j}, S i j → rank j < rank i)
    {u c l r v : α} (chain : FalsePath.Forced S u c)
    (left : FalsePath.Walk S (fun _ => True) u l) (el : S l v)
    (right : FalsePath.Walk S (fun _ => True) u r) (er : S r v)
    (before : rank c≤rank v) : l=r := by
  induction chain generalizing l r with
  | done i =>
    have d := decreasing_walk rank ltEdge left
    have e := ltEdge el
    omega
  | @step a z c e only t ih =>
    cases left with
    | nil =>
      cases right with
      | nil => rfl
      | cons _ e2 tail =>
        have eq := (only _ e2).trans (only _ el).symm
        cases eq
        have d := decreasing_walk rank ltEdge tail
        have f := ltEdge er
        omega
    | cons _ e1 p =>
      cases right with
      | nil =>
        have eq := (only _ e1).trans (only _ er).symm
        cases eq
        have d := decreasing_walk rank ltEdge p
        have f := ltEdge el
        omega
      | cons _ e2 q =>
        cases only _ e1
        cases only _ e2
        exact ih p el q er before

open RowGadget

private theorem encode_side (f : Fin 3 → Bool) :
    ∃ a : Fin 8, ∀ k : Fin 3,a.val.testBit k.val=f k := by
  have table : ∀ x y z : Bool, ∃ a : Fin 8,a.val.testBit 0=x ∧ a.val.testBit 1=y ∧ a.val.testBit 2=z := by decide
  obtain ⟨a,h0,h1,h2⟩ := table (f 0) (f 1) (f 2)
  exact ⟨a,fun k => by fin_cases k <;> assumption⟩

set_option maxRecDepth 10000 in
private theorem monochrome : ∀ a b c : Fin 8,
    (∀ p : Point, ∃ k : Fin 3,k≠p.1 ∧ k≠p.2 ∧ answer a b p=c.val.testBit k.val) →
    ∀ p : Point,answer a b p=answer a b (0,0) := by decide

theorem grid_fork (a b : Fin 8) (label : Point → Fin 3)
    (valid : ∀ p,label p≠p.1 ∧ label p≠p.2)
    (varies : ¬∀ p,answer a b p=answer a b (0,0)) :
    ∃ p q,answer a b p≠answer a b q ∧ label p=label q := by
  classical
  by_contra miss
  let side (k : Fin 3) := decide (∃ p,label p=k ∧ answer a b p=true)
  obtain ⟨c,enc⟩ := encode_side side
  apply varies (monochrome a b c ?_)
  intro p
  refine ⟨label p,(valid p).1,(valid p).2,?_⟩
  rw [enc]
  cases v : answer a b p with
  | true =>
    exact (decide_eq_true (show ∃ q,label q=label p ∧ answer a b q=true from ⟨p,rfl,v⟩)).symm
  | false =>
    have n : ¬∃ q,label q=label p ∧ answer a b q=true := by
      rintro ⟨q,l,w⟩
      exact miss ⟨p,q,by simp [v,w],l.symm⟩
    exact (decide_eq_false n).symm

end PEqualNP.Outside.Astra178.OwnerFork
namespace PEqualNP.Outside.Astra178.OwnerFork
open PEqualNP.ProofComplexity MarkedCover MultiCut MultiCutTree Restriction RowGadget
variable {V : Type} [DecidableEq V] {F : Finset (LinClause V)} {t : List (Action V)}
  {ht : Traced F t}
private theorem slot_pair_iff (D : TraceDAG ht) (i : Fin t.length) (s : InputSlot) :
    (i,s)∈D.slotSet ↔ i∈D.nodes ∧ s∈t[i.val].validSlots := by
  classical
  simp [TraceDAG.slotSet]

private theorem slot_used_of_input (D : TraceDAG ht) (i : Fin t.length) (active : D.active i)
    (s : InputSlot) (C : LinClause V) (hs : t[i.val].slotInput s=some C) :
    validSlotUse D (chosenParent ht i s) i := by
  classical
  have ok : s∈t[i.val].validSlots := by
    cases e : t[i.val] <;> cases s <;> simp_all [Action.slotInput,Action.validSlots]
  exact ⟨s,(slot_pair_iff D i s).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,ok⟩,
    trace_dag_slotTarget_eq_parent D i s hs⟩

private theorem rawRule (ht : Traced F t) : ∀ e∈t, e.sound F := by
  induction ht with
  | nil => simp
  | @cons e t _ rule _ ih =>
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ rule) (ih v)



private theorem false_left (a : Var → Bool) (f : Finset Var) (C D : LinClause Var)
    (h : ¬LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)))
    (yes : oddAnswer f a=true) : ¬LinClauseSat a C := by
  rintro ⟨q,hq,hs⟩
  by_cases e : q=(f,false)
  · subst q
    exact Bool.false_ne_true (hs.mp (of_decide_eq_true yes))
  · exact h ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hq⟩),hs⟩

private theorem false_right (a : Var → Bool) (f : Finset Var) (C D : LinClause Var)
    (h : ¬LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)))
    (no : oddAnswer f a=false) : ¬LinClauseSat a D := by
  rintro ⟨q,hq,hs⟩
  by_cases e : q=(f,true)
  · subst q
    exact (of_decide_eq_false no) (hs.mpr rfl)
  · exact h ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hq⟩),hs⟩

section
variable {tr : List (Action Var)} {trace : Traced raw tr} (D : TraceDAG trace)
    (nd : (tr.map Action.output).Nodup) (c : Fin tr.length)
    (a : Point → Var → Bool) (row : Fin 3 → Fin 5) (src : Fin 3 → Fin tr.length)
    (ax : ∀ k,tr[(src k).val]=.ax (linOfClause (pigeon (row k))))
    (rawBad : ∀ p C,C∈raw → ¬LinClauseSat (a p) C →
      ∃ k,C=linOfClause (pigeon (row k)) ∧ k≠p.1 ∧ k≠p.2)
    (rowAppears : ∀ k,∃ p,LinClauseSat (a p) (linOfClause (pigeon (row k))))
    (parity : ∀ f,∃ u v : Fin 8,∀ p,oddAnswer f (a p)=answer u v p)
    (R : Fin tr.length → Fin tr.length → Prop)
    (rank : ∀ {i j},R i j → j.val < i.val)
    (chain : ∀ k,FalsePath.Forced R (src k) c)
    (lift : ∀ p {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat (a p) (line (t:=tr) n)) j c → R i j)

include nd ax rawBad rowAppears parity rank chain lift in
theorem impossible_common (i : Fin tr.length) (act : D.active i)
    (common : ∀ p, FalsePath.Walk (validSlotUse D)
      (fun n => ¬LinClauseSat (a p) (line (t:=tr) n)) i c) : False := by
  classical
  have bad (p : Point) : ¬LinClauseSat (a p) tr[i.val].output := (common p).first
  have route (s : InputSlot) (B : LinClause Var) (hs : tr[i.val].slotInput s=some B)
      (all : ∀ p,¬LinClauseSat (a p) B) : False := by
    let j := chosenParent trace i s
    obtain ⟨lt,out⟩ := chosenParent_later trace i s hs
    have e := slot_used_of_input D i act s B hs
    have earlier : tr.length-j.val < tr.length-i.val := by
      have bd := j.isLt
      change i.val < j.val at lt
      omega
    apply impossible_common j (D.parentActive i act s B hs)
    intro p
    exact .cons (by simpa only [j,line,out] using all p) e (common p)
  have rule := rawRule trace tr[i.val] (List.getElem_mem _)
  cases eq : tr[i.val] with
  | ax C =>
    rw [eq] at rule
    obtain ⟨k,e,_,_⟩ := rawBad (0,0) C rule (by simpa only [eq,Action.output] using bad (0,0))
    obtain ⟨p,yes⟩ := rowAppears k
    apply bad p
    simpa only [eq,Action.output,e] using yes
  | weak B C =>
    rw [eq] at rule
    exact route .weak B (by simp [eq,Action.slotInput]) (fun p h =>
      bad p (by simpa only [eq,Action.output] using rule (a p) h))
  | res B C f =>
    rw [eq] at rule
    have neg (p : Point) : ¬LinClauseSat (a p) (B.erase (f,false) ∪ C.erase (f,true)) := by
      simpa only [eq,Action.output] using bad p
    obtain ⟨u,v,q⟩ := parity f
    have ls : tr[i.val].slotInput .left=some B := by simp [eq,Action.slotInput]
    have rs : tr[i.val].slotInput .right=some C := by simp [eq,Action.slotInput]
    by_cases fixed : ∀ p,answer u v p=answer u v (0,0)
    · cases bit : answer u v (0,0) with
      | false => exact route .right C rs (fun p => false_right _ _ _ _ (neg p) ((q p).trans ((fixed p).trans bit)))
      | true => exact route .left B ls (fun p => false_left _ _ _ _ (neg p) ((q p).trans ((fixed p).trans bit)))
    let l := chosenParent trace i .left
    let r := chosenParent trace i .right
    let next (p : Point) := if answer u v p then l else r
    have lout := (chosenParent_later trace i .left ls).2
    have rout := (chosenParent_later trace i .right rs).2
    have e (p : Point) : validSlotUse D (next p) i := by
      cases b : answer u v p
      · simpa [next,b,r] using slot_used_of_input D i act .right C rs
      · simpa [next,b,l] using slot_used_of_input D i act .left B ls
    have activeNext (p : Point) : D.active (next p) := by
      cases b : answer u v p
      · simpa [next,b,r] using D.parentActive i act .right C rs
      · simpa [next,b,l] using D.parentActive i act .left B ls
    have nbad (p : Point) : ¬LinClauseSat (a p) tr[(next p).val].output := by
      by_cases test : answer u v p=true
      · have b := test
        simpa [next,b,l,lout] using false_left _ _ _ _ (neg p) ((q p).trans b)
      · have b : answer u v p=false := Bool.eq_false_iff.mpr test
        simpa [next,b,r,rout] using false_right _ _ _ _ (neg p) ((q p).trans b)
    have lr : l≠r := by
      intro equal
      have outEq : B=C := lout.symm.trans ((congrArg (fun z : Fin tr.length => tr[z.val].output) equal).trans rout)
      obtain ⟨p,b⟩ : ∃ p : Point,answer u v p=true := by
        by_contra! none
        apply fixed
        intro p
        cases x : answer u v p <;> cases y : answer u v (0,0) <;> simp_all
      apply false_left _ _ _ _ (neg p) ((q p).trans b)
      refine ⟨(f,true),outEq.symm ▸ rule.2,?_⟩
      exact ⟨fun _ => rfl,fun _ => of_decide_eq_true ((q p).trans b)⟩
    have pick (p : Point) : ∃ k : Fin 3,k≠p.1 ∧ k≠p.2 ∧
        FalsePath.Walk R (fun _ => True) (src k) (next p) := by
      obtain ⟨j,A,ja,hA,bA,path⟩ := AnyBadPath.source_path D (a p) (next p) (activeNext p) (nbad p)
      obtain ⟨k,ec,hx,hy⟩ := rawBad p A hA bA
      have same := unique_axiom_occurrence nd (src k) _ (ax k) j (ec ▸ ja)
      have tail : FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat (a p) (line (t:=tr) n)) (next p) c := FalsePath.Walk.cons (nbad p) (e p) (common p)
      exact ⟨k,hx,hy,same ▸ lift_prefix path tail (fun {_ _} edge w => lift p edge w)⟩
    choose label hx hy paths using pick
    obtain ⟨p,q',different,same⟩ := grid_fork u v label (fun p => ⟨hx p,hy p⟩) fixed
    have dagLess {j k : Fin tr.length} (edge : validSlotUse D j k) : k.val < j.val := by
      obtain ⟨s,slot,ej⟩ := edge
      obtain ⟨_,mem⟩ := (slot_pair_iff D k s).mp slot
      obtain ⟨A,sm⟩ := Action.slotInput_valid _ mem
      rw [trace_dag_slotTarget_eq_parent D k s sm] at ej
      exact ej ▸ (chosenParent_later trace k s sm).1
    have ci : c.val ≤ i.val := decreasing_walk Fin.val dagLess (common p)
    have nxt := same_predecessor Fin.val rank (chain (label p))
      (paths p) (lift p (e p) (common p))
      (by rw [same]; exact paths q') (lift q' (e q') (common q')) ci
    cases x : answer u v p <;> cases y : answer u v q' <;> simp_all [next]
termination_by tr.length-i.val

end
end PEqualNP.Outside.Astra178.OwnerFork

namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity Restriction GadgetTree RowGadget
def board (g : GridRows) (perm : Equiv.Perm (Fin 4)) (p : Point) (z : Var) : Bool :=
  assignment g.row g.spare₁ g.spare₂ p (z.1,perm z.2)
private theorem even_odd (n : Nat) : decide (Even n) = !decide (Odd n) := by
  by_cases h : Odd n
  · have e := Nat.not_even_iff_odd.mpr h
    simp [h,e]
  · have e := Nat.not_odd_iff_even.mp h
    simp [h,e]

private theorem odd_insert {F : Finset V} {z : V} (hz : z∉F) (a : V → Bool) :
    oddAnswer (insert z F) a = xor (a z) (oddAnswer F a) := by
  cases h : a z with
  | false => simp [oddAnswer,Finset.filter_insert,h]
  | true =>
    have hf : z ∉ F.filter (fun v => a v=true) := fun k => hz (Finset.mem_filter.mp k).1
    simp [oddAnswer,Finset.filter_insert,h,hf,Nat.odd_add_one,even_odd]

private theorem encode_bits (g : Fin 3 → Bool) : ∃ a : Fin 8,
    ∀ i : Fin 3, a.val.testBit i.val=g i := by
  have table : ∀ x y z : Bool, ∃ a : Fin 8,
    a.val.testBit 0=x ∧ a.val.testBit 1=y ∧ a.val.testBit 2=z := by decide
  obtain ⟨a,h₀,h₁,h₂⟩ := table (g 0) (g 1) (g 2)
  exact ⟨a,fun i => by fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂⟩


theorem packed (g : GridRows) (perm : Equiv.Perm (Fin 4)) (f : Finset Var) :
    ∃ u v : Fin 8,∀ p,oddAnswer f (board g perm p)=answer u v p := by
  have sep : Separable (fun p => oddAnswer f (board g perm p)) := by
    induction f using Finset.induction_on with
    | empty => exact ⟨fun _ => false,fun _ => false,fun i j => by simp [oddAnswer]⟩
    | insert z f hz ih =>
      simpa only [odd_insert hz,board] using sep_xor (coordinate_separable g.row g.spare₁ g.spare₂ (z.1,perm z.2)) ih
  obtain ⟨f,g,h⟩ := sep
  obtain ⟨u,hu⟩ := encode_bits f
  obtain ⟨v,hv⟩ := encode_bits g
  exact ⟨u,v,fun ⟨i,j⟩ => by simpa only [answer,hu,hv] using h i j⟩
private theorem complete_grid : ∀ (a b : Fin 8) (s : Bool),
    (∀ i j : Fin 3, i≠j → xor (a.val.testBit i.val) (b.val.testBit j.val)=s) →
    ∀ i j : Fin 3, xor (a.val.testBit i.val) (b.val.testBit j.val)=s := by decide

theorem full_board (g : GridRows) (perm : Equiv.Perm (Fin 4)) (C : LinClause V)
    (h : ∀ i j : Fin 3, i≠j → ¬LinClauseSat (board g perm (i,j)) C) :
    ∀ p : Grid, ¬LinClauseSat (board g perm p) C := by
  rintro ⟨i,j⟩ ⟨q,hq,holds⟩
  obtain ⟨a,b,hab⟩ := packed g perm q.1
  simp only [answer] at hab
  have flip : ∀ s t : Fin 3, s≠t → xor (a.val.testBit s.val) (b.val.testBit t.val)=!q.2 := by
    intro s t hst
    have e := h s t hst
    have hn : ¬LinEqSat (board g perm (s,t)) q := fun k => e ⟨q,hq,k⟩
    rw [← hab (s,t)]
    change decide _ = _
    unfold LinEqSat at hn
    cases he : q.2 <;> simp_all
  have hv := complete_grid a b (!q.2) flip i j
  rw [← hab (i,j)] at hv
  unfold oddAnswer at hv
  unfold LinEqSat at holds
  cases he : q.2 <;> simp_all
  exact (Nat.not_even_iff_odd.mpr hv) holds

private theorem lin_unit (a : V → Bool) (z : V) (b : Bool) :
    LinEqSat a (({z} : Finset V),b) ↔ a z=b := by
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases h : a z <;> cases b <;> simp

private theorem row_true {a : V → Bool} {x : Fin 5} {j : Fin 4} (h : a (x,j)=true) :
    LinClauseSat a (rowClause x) := by
  exact ⟨_,Finset.mem_image.mpr ⟨((x,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩,
    (lin_unit a (x,j) true).mpr h⟩


theorem appears (g : GridRows) (perm : Equiv.Perm (Fin 4)) (k : Fin 3) :
    ∃ p, LinClauseSat (board g perm p) (linOfClause (pigeon (g.row k))) := by
  refine ⟨(k,k),row_true (j:=perm.symm 0) ?_⟩
  simp [board,assignment]

theorem raw_bad (g : GridRows) (perm : Equiv.Perm (Fin 4)) (p : Grid) (C : LinClause Var)
    (hc : C∈raw) (fail : ¬LinClauseSat (board g perm p) C) :
    ∃ k, C=linOfClause (pigeon (g.row k)) ∧ k≠p.1 ∧ k≠p.2 := by
  rcases Finset.mem_union.mp hc with row|edge
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp row
    rcases g.cover x with ⟨k,rfl⟩|rfl|rfl
    · refine ⟨k,rfl,?_,?_⟩
      · rintro rfl
        exact fail (row_true (j:=perm.symm 0) (by simp [board,assignment]))
      · rintro rfl
        exact fail (row_true (j:=perm.symm 1) (by simp [board,assignment]))
    · exact (fail (row_true (j:=perm.symm 2) (by simp [board,assignment]))).elim
    · exact (fail (row_true (j:=perm.symm 3) (by simp [board,assignment]))).elim
  · obtain ⟨⟨⟨x,y⟩,h⟩,he,rfl⟩ := Finset.mem_image.mp edge
    have lt : x.val < y.val := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
    have diff (k : Fin 5) : x≠k ∨ y≠k := by
      by_cases e : x=k
      · exact Or.inr (fun f => Nat.ne_of_lt lt (congrArg Fin.val (e.trans f.symm)))
      · exact Or.inl e
    have alt : board g perm p (x,h)=false ∨ board g perm p (y,h)=false := by
      by_cases h0 : perm h=0
      · simpa [board,assignment,h0] using diff (g.row p.1)
      by_cases h1 : perm h=1
      · simpa [board,assignment,h1] using diff (g.row p.2)
      by_cases h2 : perm h=2
      · simpa [board,assignment,h2] using diff g.spare₁
      · simpa [board,assignment,h0,h1,h2] using diff g.spare₂
    exfalso
    apply fail
    rcases alt with hx|hy
    · exact ⟨_,Finset.mem_image.mpr ⟨((x,h),false),by simp [collision],rfl⟩,(lin_unit _ _ false).mpr hx⟩
    · exact ⟨_,Finset.mem_image.mpr ⟨((y,h),false),by simp [collision],rfl⟩,(lin_unit _ _ false).mpr hy⟩

theorem perm_for_pin (g : GridRows) (distinct : g.spare₁≠g.spare₂) (x : Var) :
    ∃ perm : Equiv.Perm (Fin 4),∀ p,board g perm p x=false := by
  by_cases h : x.1=g.spare₁
  · refine ⟨Equiv.swap x.2 3,?_⟩
    intro p
    simp [board,assignment,h,distinct]
  · refine ⟨Equiv.swap x.2 2,?_⟩
    intro p
    simp [board,assignment,h]
end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem lift_bad {R : Fin t.length → Fin t.length → Prop} (a : Var → Bool) {i c}
    (walk : FalsePath.Walk (validSlotUse D) (fun j => D.active j ∧ ¬LinClauseSat a (line (t:=t) j)) i c)
    (admits : ∀ {u v},validSlotUse D u v →
      FalsePath.Walk (validSlotUse D) (fun j => ¬LinClauseSat a (line (t:=t) j)) v c → R u v) :
    FalsePath.Walk R (fun j => ¬LinClauseSat a (line (t:=t) j)) i c := by
  have weak {u v} (p : FalsePath.Walk (validSlotUse D) (fun j => D.active j ∧ ¬LinClauseSat a (line (t:=t) j)) u v) :
      FalsePath.Walk (validSlotUse D) (fun j => ¬LinClauseSat a (line (t:=t) j)) u v := by
    induction p with
    | nil h => exact .nil h.2
    | cons h e t ih => exact .cons h.2 e ih
  let bad := fun j => ¬LinClauseSat a (line (t:=t) j)
  have mapPath {u v} (p : FalsePath.Walk (validSlotUse D) bad u v)
      (tail : FalsePath.Walk (validSlotUse D) bad v c) : FalsePath.Walk R bad u v := by
    induction p with
    | nil h => exact .nil h
    | cons h e t ih => exact .cons h (admits e (OwnerFork.join t tail)) (ih tail)
  have last {u v} (p : FalsePath.Walk (validSlotUse D) bad u v) : bad v := by
    induction p with
    | nil h => exact h
    | cons h e t ih => exact ih
  have w := weak walk
  exact mapPath w (.nil (last w))

theorem three_pinned_owners (unique : (t.map Action.output).Nodup)
    (g : GridRows) (pin : Var) (spares : g.spare₁≠g.spare₂)
    (src : Fin 3 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause (g.row k)))
    (c : Fin t.length) (cc : c∈cuts D)
    (R : Fin t.length → Fin t.length → Prop)
    (sub : ∀ {i j},R i j → validSlotUse D i j)
    (keep : ∀ a : Var → Bool,a pin=false → ∀ {v},v∈cuts D →
      ∀ {i j},validSlotUse D i j →
        FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j v → R i j)
    (chain : ∀ k,FalsePath.Forced R (src k) c) : False := by
  classical
  obtain ⟨perm,off⟩ := perm_for_pin g spares pin
  let a := board g perm
  have rootIsCut : D.root∈cuts D := Finset.mem_insert_self ..
  have nc : ∀ p, ¬LinClauseSat (a p) (line (t:=t) c) := by
    apply full_board g perm
    intro x y xy
    have third : ∀ x y : Fin 3, x≠y → ∃ k,∀ l : Fin 3,l≠x → l≠y → l=k := by decide
    obtain ⟨k,hk⟩ := third x y xy
    have privateRow : privateAt raw (rowClause (g.row k)) (a (x,y)) := by
      intro C m ne
      by_contra fail
      obtain ⟨l,eq,lx,ly⟩ := Pinned.raw_bad g perm (x,y) C m fail
      exact ne ((hk l lx ly) ▸ eq)
    have w := actual_private_walk D (src k) (rowClause (g.row k))
      (fun i _ => unique_axiom_occurrence unique (src k) _ (ax k) i) (a (x,y)) privateRow
    have wr : FalsePath.Walk R (fun j => ¬LinClauseSat (a (x,y)) (line (t:=t) j)) (src k) D.root := lift_bad D (a (x,y)) w (fun {_ _} e p => keep _ (off _) rootIsCut e p)
    exact FalsePath.forced_mark_is_bad (R:=R) (bad:=fun j => ¬LinClauseSat (a (x,y)) (line (t:=t) j)) (chain k) wr (fun v e => root_sink D v (sub e))
  have rank {i j : Fin t.length} (e : R i j) : j.val < i.val := by
    obtain ⟨s,slot,eq⟩ := sub e
    have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
    obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
    rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
    exact eq ▸ (chosenParent_later ht j s hs).1
  have ac := (Finset.mem_filter.mp (starCuts_active D cc)).2
  exact impossible_common D unique c a g.row src ax (Pinned.raw_bad g perm) (appears g perm)
    (packed g perm) R rank chain (fun p {_ _} e w => keep _ (off p) cc e w)
    c ac (fun p => .nil (nc p))

private def tenRows (n : Fin 10) (i : Fin 3) : Fin 5 :=
  ([0,1,2,0,1,3,0,1,4,0,2,3,0,2,4,0,3,4,1,2,3,1,2,4,1,3,4,2,3,4] : List (Fin 5)).getD (3*n.val+i.val) 0
private def firstSpare (n : Fin 10) : Fin 5 := ([3,2,2,1,1,1,0,0,0,0] : List (Fin 5)).getD n.val 0
private def secondSpare (n : Fin 10) : Fin 5 := ([4,4,3,4,3,2,4,3,2,1] : List (Fin 5)).getD n.val 0

private def tenGrids (n : Fin 10) : GridRows where
  row := tenRows n
  spare₁ := firstSpare n
  spare₂ := secondSpare n
  inj := fun {a b} => (show ∀ n : Fin 10, ∀ a b : Fin 3, tenRows n a=tenRows n b → a=b by decide) n a b
  cover := (show ∀ (n : Fin 10) (x : Fin 5), (∃ k, x=tenRows n k) ∨
    x=firstSpare n ∨ x=secondSpare n by decide) n

theorem choose_grid_distinct (S : Finset (Fin 5)) :
    ∃ g : GridRows, g.spare₁≠g.spare₂ ∧ ((∀ k, g.row k∈S) ∨ (∀ k, g.row k∉S)) := by
  have tab : ∀ S : Finset (Fin 5), ∃ n : Fin 10,
      (∀ k, tenRows n k∈S) ∨ (∀ k, tenRows n k∉S) := by decide
  obtain ⟨n,h⟩ := tab S
  have distinct : ∀ k : Fin 10,firstSpare k≠secondSpare k := by decide
  exact ⟨tenGrids n,distinct n,h⟩


end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def allowed (h z i j : Fin t.length) : Prop := validSlotUse D i j ∧ ¬(i=h ∧ j=z)

private theorem data_of_use {i j : Fin t.length} (e : validSlotUse D i j) :
    j∈D.nodes ∧ j.val < i.val := by
  classical
  obtain ⟨s,sm,eq⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using sm
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
  exact ⟨info.1,eq ▸ (chosenParent_later ht j s hs).1⟩

theorem some_boundary (h z i : Fin t.length) :
    ∃ c,FalsePath.Forced (allowed D h z) i c ∧
      ((∀ j,¬allowed D h z c j) ∨ (∃ l r,allowed D h z c l ∧ allowed D h z c r ∧ l≠r)) := by
  classical
  by_cases existsUse : ∃ j,allowed D h z i j
  · obtain ⟨j,e⟩ := existsUse
    by_cases one : ∀ k,allowed D h z i k → k=j
    · have earlier := (data_of_use D e.1).2
      obtain ⟨c,tail,stop⟩ := some_boundary h z j
      exact ⟨c,.step e one tail,stop⟩
    · push_neg at one
      obtain ⟨k,kp,ne⟩ := one
      exact ⟨i,.done _,Or.inr ⟨k,j,kp,e,ne⟩⟩
  · exact ⟨i,.done _,Or.inl (fun j m => existsUse ⟨j,m⟩)⟩
termination_by i.val

theorem uses_of_two {h : Fin t.length} (degree : D.outdegree h=2) :
    ∃ l r : Fin t.length,∀ j,validSlotUse D h j → j=l ∨ j=r := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=h)
  have n : slots.card=2 := degree
  obtain ⟨u,v,_,eq⟩ := Finset.card_eq_two.mp n
  refine ⟨u.1,v.1,?_⟩
  intro j m
  obtain ⟨s,hs,es⟩ := m
  have mem : (j,s)∈slots := Finset.mem_filter.mpr ⟨hs,es⟩
  rw [eq] at mem
  rcases Finset.mem_insert.mp mem with e|e
  · exact Or.inl (congrArg Prod.fst e)
  · exact Or.inr (congrArg Prod.fst (Finset.mem_singleton.mp e))

theorem fork_ne_blocked {h z c l r : Fin t.length} (degree : D.outdegree h=2)
    (blocked : validSlotUse D h z) (el : allowed D h z c l) (er : allowed D h z c r) (ne : l≠r) :
    c≠h := by
  rintro rfl
  obtain ⟨u,v,which⟩ := uses_of_two D degree
  have lz : l≠z := fun e => el.2 ⟨rfl,e⟩
  have rz : r≠z := fun e => er.2 ⟨rfl,e⟩
  rcases which z blocked with eq|eq <;>
    rcases which l el.1 with e|e <;> rcases which r er.1 with f|f <;> grind

theorem fork_shared {c l r : Fin t.length} (el : validSlotUse D c l)
    (er : validSlotUse D c r) (ne : l≠r) : c∈sharedNodes D := by
  classical
  obtain ⟨s,sm,eq⟩ := el
  have ai : D.slotTarget (l,s)∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_dag_slotTarget_active D sm⟩
  rw [eq] at ai
  by_contra notShared
  have nr : c≠D.root := by
    intro e
    exact root_sink D l ⟨s,sm,eq.trans e⟩
  have d := nonshared_degree_one D ai nr notShared
  exact ne ((consumer_unique d (show validSlotUse D c l from ⟨s,sm,eq⟩) r er).symm)

end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit MultiCut MultiCutTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem guarded_suffix {α : Type} {R : α → α → Prop} {b : α → Prop} {s h z : α}
    (p : FalsePath.Forced R s h) (w : FalsePath.Walk R b s z) (sink : ∀ x,¬R z x) :
    FalsePath.Walk R b h z := by
  induction p with
  | done => exact w
  | step e only tail ih =>
    cases w with
    | nil => exact (sink _ e).elim
    | cons _ use next => cases only _ use; exact ih next

private theorem map_walk {α : Type} {R S : α → α → Prop} {b : α → Prop} {s h : α}
    (p : FalsePath.Walk R b s h) (sub : ∀ {x y},R x y → S x y) : FalsePath.Walk S b s h := by
  induction p with
  | nil q => exact .nil q
  | cons q e tail ih => exact .cons q (sub e) ih

theorem guarded_owner_impossible (nd : (t.map Action.output).Nodup) (src h : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird)))
    (sh : h∈sharedNodes D) (R : Fin t.length → Fin t.length → Prop)
    (sub : ∀ {i j},R i j → validSlotUse D i j) (past : FalsePath.Forced R src h)
    (pins : Finset Var) (small : pins.card+D.outdegree h≤3)
    (keep : ∀ a : Var → Bool,(∀ x∈pins,a x=false) →
      ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (allGuarded : ∀ j,validSlotUse D h j → ∃ m, FalsePath.Forced (validSlotUse D) j m ∧ HasNeg (line (t:=t) m)) :
    False := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=h)
  have used (p : {p // p∈slots}) : validSlotUse D h p.val.1 :=
    ⟨p.val.2,(Finset.mem_filter.mp p.property).1,(Finset.mem_filter.mp p.property).2⟩
  have chooseGuard (p : {p // p∈slots}) : ∃ (m : Fin t.length) (x : Var),
      FalsePath.Forced (validSlotUse D) p.val.1 m ∧ (({x} : Finset Var),false)∈line (t:=t) m := by
    obtain ⟨m,path,x,neg⟩ := allGuarded _ (used p)
    exact ⟨m,x,path,neg⟩
  choose m x paths contains using chooseGuard
  let B := slots.attach.image x
  have bc : B.card≤D.outdegree h := by
    have n := Finset.card_image_le (s:=slots.attach) (f:=x)
    simpa [B,slots,TraceDAG.outdegree] using n
  have bound : (pins∪B).card≤3 := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨a,priv,off⟩ := row_avoids_set bird (pins∪B) bound
  have w := actual_private_walk D src (linOfClause (pigeon bird))
    (fun j _ => unique_axiom_occurrence nd src _ ax j) a priv
  have lifted : FalsePath.Walk R (fun i => ¬LinClauseSat a (line (t:=t) i)) src D.root := lift_bad D a w (fun {_ _} e tail => keep a (fun x hx => off x (Finset.mem_union_left _ hx)) e tail)
  have tail := guarded_suffix (b:=fun i => ¬LinClauseSat a (line (t:=t) i)) past lifted (fun j e => root_sink D j (sub e))
  cases tail with
  | nil =>
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).1 rfl
  | cons _ e rest =>
    obtain ⟨s,slot,eq⟩ := sub e
    let p : {p // p∈slots} := ⟨(_,s),Finset.mem_filter.mpr ⟨slot,eq⟩⟩
    have bad := FalsePath.forced_mark_is_bad (bad:=fun i => ¬LinClauseSat a (line (t:=t) i)) (paths p) (map_walk rest sub) (root_sink D)
    have which : x p∈B := Finset.mem_image.mpr ⟨p,Finset.mem_attach ..,rfl⟩
    have falseX := off (x p) (Finset.mem_union_right _ which)
    exact bad ⟨_,contains p,by simp [LinEqSat,Finset.filter_singleton,falseX]⟩


theorem collision_owner_impossible (nd : (t.map Action.output).Nodup) (src c : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird)))
    (R : Fin t.length → Fin t.length → Prop) (sub : ∀ {i j},R i j → validSlotUse D i j)
    (past : FalsePath.Forced R src c) (pins : Finset Var) (cap : pins.card≤2)
    (keep : ∀ a : Var → Bool,(∀ x∈pins,a x=false) → ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (coll : line (t:=t) c∈Astra178.edges.image edgeClause) : False := by
  classical
  obtain ⟨E,eE,eq⟩ := Finset.mem_image.mp coll
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp eE
  have pos : 0<(critEdge w).card := by rw [crit_edge_card]; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  have bound : (insert x pins).card≤3 := (Finset.card_insert_le ..).trans (by omega)
  obtain ⟨a,priv,off⟩ := row_avoids_set bird (insert x pins) bound
  have act := actual_private_walk D src (linOfClause (pigeon bird))
    (fun j _ => unique_axiom_occurrence nd src _ ax j) a priv
  have walk : FalsePath.Walk R (fun j => ¬LinClauseSat a (line (t:=t) j)) src D.root :=
    lift_bad D a act (fun {_ _} e tail => keep a (fun k hk => off k (Finset.mem_insert_of_mem hk)) e tail)
  have bad := FalsePath.forced_mark_is_bad (R:=R) (bad:=fun j => ¬LinClauseSat a (line (t:=t) j))
    past walk (fun v edge => root_sink D v (sub edge))
  apply bad
  rw [←eq]
  exact ⟨(({x} : Finset Var),false),Finset.mem_image.mpr ⟨x,hx,rfl⟩,by
    simp [LinEqSat,Finset.filter_singleton,off x (Finset.mem_insert_self ..)]⟩

theorem free_owner_impossible (nd : (t.map Action.output).Nodup) (src c : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird))) (sh : c∈sharedNodes D)
    (R : Fin t.length → Fin t.length → Prop) (sub : ∀ {i j},R i j → validSlotUse D i j)
    (past : FalsePath.Forced R src c) (pins : Finset Var) (cap : pins.card≤1)
    (small : pins.card+D.outdegree c≤3)
    (keep : ∀ a : Var → Bool,(∀ x∈pins,a x=false) → ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (zero : ∀ i∈cuts D,targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)=0) : False := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  have other := fun collision => collision_owner_impossible D nd src c bird ax R sub past pins
    (by omega) keep collision
  apply guarded_owner_impossible D nd src c bird ax sh R sub past pins small keep
  intro j e
  exact TargetWire.cut_exit_reaches_neg D Astra178.edges (line c) nd two zero
    (Finset.mem_insert_of_mem sh) rfl other e
end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.ThreeExit
  MultiCut MultiCutTree MultiCutTree.OwnerInventory MultiCutTree.RowOwners OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem three_star_tokens (nd : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) : 3≤slack D := by
  classical
  by_contra! tiny
  have cap : slack D≤2 := by omega
  obtain ⟨src,owner,b,d,ax,owns,shB,shD,ne⟩ := two_owners D nd occ
  let weight (j c : Fin t.length) := targetWaste (line (t:=t) j) (markedAt D Astra178.edges c)
  have bounded (j c : Fin t.length) (hc : c∈cuts D) : weight j c ≤ ∑ i∈cuts D,weight j i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hc
  have fee (k : Fin 5) (sh : owner k∈sharedNodes D) : 1≤paid D (owner k) := by
    by_contra! small
    change (∑ c∈cuts D,weight (owner k) c)+(D.outdegree (owner k)-2)<1 at small
    have above := (Finset.mem_filter.mp sh).2
    have degree : D.outdegree (owner k)=2 := by omega
    apply TargetWire.no_shared_row_path D nd (j:=src k) (c:=owner k) _ (ax k) (owns k).forced sh degree
    intro c hc
    have n := bounded (owner k) c hc
    change weight (owner k) c=0
    omega
  have actB := (Finset.mem_erase.mp (Finset.mem_filter.mp shB).1).2
  have actD := (Finset.mem_erase.mp (Finset.mem_filter.mp shD).1).2
  obtain ⟨oneB,oneD,others⟩ := two_exhaust D nd cap actB actD ne (fee _ shB) (fee _ shD)
  change (∑ c∈cuts D,weight (owner b) c)+(D.outdegree (owner b)-2)=1 at oneB
  have above := (Finset.mem_filter.mp shB).2
  have degree : D.outdegree (owner b)=2 := by
    by_contra notTwo
    apply free_owner_impossible D nd (src b) (owner b) b (ax b) shB (validSlotUse D)
      (fun {_ _} e => e) (owns b).forced ∅ (by simp) (by simp; omega) (fun _ _ {_ _} e _ => e)
    intro c hc
    have n := bounded (owner b) c hc
    change weight (owner b) c=0
    omega
  have other : line (t:=t) (owner b)∉Astra178.edges.image edgeClause :=
    collision_owner_impossible D nd (src b) (owner b) b (ax b) (validSlotUse D)
      (fun {_ _} e => e) (owns b).forced ∅ (by simp) (fun _ _ {_ _} e _ => e)
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  obtain ⟨z,blocked,guard⟩ := OpenFlow.guarded_exit D Astra178.edges nd two (owner b)
    (owns b).end_is_cut other (by change (∑ c∈cuts D,weight (owner b) c) < D.outdegree (owner b); omega)
  obtain ⟨pin,blocks⟩ := guard.blocks (by
    obtain ⟨s,sm,eq⟩ := blocked
    have info : z∈D.nodes ∧ s∈t[z.val].validSlots := by simpa [TraceDAG.slotSet] using sm
    exact info.1)
  let R := allowed D (owner b) z
  have sub {i j} (e : R i j) : validSlotUse D i j := e.1
  have keep (a : Var → Bool) (off : a pin=false) {v} (cut : v∈cuts D) {i j}
      (e : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D)
        (fun n => ¬LinClauseSat a (line (t:=t) n)) j v) : R i j := by
    refine ⟨e,?_⟩
    rintro ⟨_,rfl⟩
    exact blocks a off v cut w
  have rt : D.root∈cuts D := Finset.mem_insert_self ..
  have ownerOf (k : Fin 5) : ∃ c,FalsePath.Forced R (src k) c ∧ (c=D.root ∨ c=owner d) := by
    obtain ⟨c,path,sink|fork⟩ := some_boundary D (owner b) z (src k)
    · obtain ⟨a,priv,off⟩ := row_avoids_set k {pin} (by simp)
      have w := actual_private_walk D (src k) (rowClause k)
        (fun j _ => unique_axiom_occurrence nd (src k) _ (ax k) j) a priv
      have wp : FalsePath.Walk R (fun i => ¬LinClauseSat a (line (t:=t) i)) (src k) D.root :=
        lift_bad D a w (fun {_ _} e p => keep a (off pin (by simp)) rt e p)
      have tail := guarded_suffix (b:=fun i => ¬LinClauseSat a (line (t:=t) i)) path wp (fun i e => root_sink D i (sub e))
      refine ⟨c,path,Or.inl ?_⟩
      cases tail with
      | nil => rfl
      | cons _ e next => exact (sink _ e).elim
    · obtain ⟨l,r,el,er,lr⟩ := fork
      have sh := fork_shared D (sub el) (sub er) lr
      by_cases cd : c=owner d
      · exact ⟨c,path,Or.inr cd⟩
      · have cb := fork_ne_blocked D degree blocked el er lr
        have ci := (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).2
        have zero := others c ci cb cd
        change (∑ n∈cuts D,weight c n)+(D.outdegree c-2)=0 at zero
        exfalso
        apply free_owner_impossible D nd (src k) c k (ax k) sh R sub path {pin} (by simp)
          (by simp; omega) (fun a off {_ _} e p => keep a (off pin (by simp)) rt e p)
        intro i m
        have n := bounded c i m
        change weight c i=0
        omega
  choose owner' paths alternatives using ownerOf
  let S := Finset.univ.filter (fun b => owner' b=D.root)
  obtain ⟨g,diff,low|high⟩ := choose_grid_distinct S
  · apply three_pinned_owners D nd g pin diff (fun k => src (g.row k)) (fun k => ax _) D.root rt R sub keep
    intro k
    exact (Finset.mem_filter.mp (low k)).2 ▸ paths (g.row k)
  · apply three_pinned_owners D nd g pin diff (fun k => src (g.row k)) (fun k => ax _)
      (owner d) (owns d).end_is_cut R sub keep
    intro k
    have n : owner' (g.row k)≠D.root := fun eq => high k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    exact (Or.resolve_left (alternatives _) n) ▸ paths (g.row k)

include D in
theorem triple_strict_length (nd : (t.map Action.output).Nodup) :
    197+2*total t Action.weakCost≤2*t.length+noDirect t := by
  have low := three_star_tokens D nd (every_raw_axiom_active D essential)
  unfold slack at low
  have up := length_with_slack D nd
  omega
end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover

theorem short_seven_frontier {π : List (LinClause (Fin 5 × Fin 4))}
    (refutation : IsLinRefutation (PHP 5 4) π) (short : π.length ≤ 106) :
    ∃ t : List (Action Var), Traced raw t ∧ (∅ : LinClause Var) ∈ t.map Action.output ∧
      (t.map Action.output).Nodup ∧ t.length ≤ π.length ∧
      total t Action.weakCost + total t outsideWeak ≤ 15 ∧ total t outsideWeak ≤ 7 ∧
      (total t outsideWeak = 7 → t.length = 106 ∧
        ((total t Action.weakCost = 7 ∧ noDirect t = 0) ∨
         (total t Action.weakCost = 8 ∧ noDirect t = 1))) := by
  obtain ⟨t,tr,zero,un,len,_,_,_⟩ := short_canonical_frontier refutation short
  have bound := triple_strict_length (traced_to_indexed_dag tr zero) un
  have no := no_direct_le_raw_weak tr zero
  have partition := weak_partition t
  exact ⟨t,tr,zero,un,len,by omega,by omega,by omega⟩

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def forestCost : Nat := ∑ i∈cuts D,
  (cost isCollision (markedAt D Astra178.edges i)+bare (markedAt D Astra178.edges i))

theorem actual_cost_funded (unique : (t.map Action.output).Nodup) :
    forestCost D ≤ (∑ i∈D.nodes,rawWeak RawEdges t[i.val]) +
      (∑ j∈sharedNodes D, if t[j.val].output∈RawEdges then 1 else D.outdegree j) := by
  classical
  have absent : (∅ : LinClause Var)∉Astra178.edges.image edgeClause := by
    rintro h
    obtain ⟨E,m,eq⟩ := Finset.mem_image.mp h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    have pos : 0<(critEdge w).card := by rw [crit_edge_card]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have m : (({x} : Finset Var),false)∈edgeClause (critEdge w) :=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    change edgeClause (critEdge w)=∅ at eq
    rw [eq] at m
    exact Finset.notMem_empty _ m
  have budget := total_component_cost_tight D Astra178.edges unique absent
  have same : (starVal (F:=raw) (t:=t) Astra178.edges).localCost=rawWeak (Astra178.edges.image encode) := by
    funext e
    cases e <;> rfl
  have cf : (edgeClause : Finset Var → LinClause Var) = encode := rfl
  change forestCost D ≤ _ at budget
  simpa only [RawEdges,same,line,cf] using budget

theorem active_cost_bound (unique : (t.map Action.output).Nodup) :
    forestCost D + (∑ i∈D.nodes,rawResN t[i.val]) + (∑ i∈D.nodes,(D.outdegree i-2)) ≤
      40 + 2*dagReuseExcess D := by
  classical
  let mark (j : Fin t.length) : Nat := if t[j.val].output ∈ RawEdges then 1 else 0
  let fee (j : Fin t.length) := if t[j.val].output ∈ RawEdges then 1 else D.outdegree j
  have cover := actual_cost_funded D unique
  change forestCost D ≤ (∑ i∈D.nodes,rawWeak RawEdges t[i.val]) + ∑ j∈sharedNodes D, fee j at cover
  have inputMark (i : Fin t.length) (s : InputSlot) (C) (hs : t[i.val].slotInput s=some C)
      (hc : C∈RawEdges) : mark (D.slotTarget (i,s))=1 := by
    have lineEq := (chosenParent_later ht i s hs).2
    change (if t[(chosenParent ht i s).val].output∈RawEdges then 1 else 0)=1
    simp [lineEq,hc]
  have localUse (i : Fin t.length) :
      rawWeak RawEdges t[i.val]+rawResN t[i.val] ≤
      ∑ s∈t[i.val].validSlots,mark (D.slotTarget (i,s)) := by
    cases eq : t[i.val] with
    | ax C => simp [rawWeak,rawResN,Action.validSlots]
    | weak C E =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .weak C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
    | res C E f =>
      by_cases h : C∈RawEdges
      · have m := inputMark i .left C (by simp [eq,Action.slotInput]) h
        simp [rawWeak,rawResN,Action.validSlots,h,m]
      · simp [rawWeak,rawResN,h]
  have slots := (Finset.sum_le_sum (s:=D.nodes) (fun i _ => localUse i)).trans_eq (weightedSlots D mark)
  rw [Finset.sum_add_distrib] at slots
  have rootIn : D.root∈D.nodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.rootActive⟩
  have skip : (∑ j∈sharedNodes D, fee j) =
      ∑ j∈D.nodes, if j∈sharedNodes D then fee j else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,h⟩
    · exact And.right
  have point (j : Fin t.length) (hj : j∈D.nodes) :
      D.outdegree j*mark j+(if j∈sharedNodes D then fee j else 0)+(D.outdegree j-2)
        ≤ mark j+2*(D.outdegree j-1) := by
    by_cases rawJ : t[j.val].output ∈ RawEdges
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_pos rawJ,if_pos cut,Nat.mul_one] <;> omega
      · simp only [mark,fee,if_pos rawJ,if_neg cut,Nat.mul_one] <;> omega
    · by_cases cut : j∈sharedNodes D
      · have d := (Finset.mem_filter.mp cut).2
        simp only [mark,fee,if_neg rawJ,if_pos cut,Nat.mul_zero] <;> omega
      · simp only [mark,fee,if_neg rawJ,if_neg cut,Nat.mul_zero] <;> omega
  have sum := Finset.sum_le_sum (s:=D.nodes) point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have erase := Finset.sum_erase_add D.nodes (fun j => D.outdegree j-1) rootIn
  rw [trace_dag_root_outdegree_zero] at erase
  have excess : (∑ j∈D.nodes,(D.outdegree j-1)) = dagReuseExcess D := by
    simpa [dagReuseExcess] using erase.symm
  have inj : Function.Injective (fun j : Fin t.length => t[j.val].output) := by
    intro x y same
    apply Fin.ext
    apply (unique.getElem_inj_iff (hi:=by simpa using x.isLt) (hj:=by simpa using y.isLt)).mp
    simpa only [List.getElem_map] using same
  let X := D.nodes.filter fun j => t[j.val].output ∈ RawEdges
  have sub : X.image (fun j => t[j.val].output) ⊆ RawEdges := by
    intro C h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at num
  have size : RawEdges.card = 40 := (Finset.card_image_of_injective _ encode_inj).trans edges_card
  have count : (∑ j∈D.nodes,mark j) = X.card := by
    change (∑ j∈D.nodes, if t[j.val].output∈RawEdges then 1 else 0) = _
    rw [←Finset.sum_filter]
    simp [X]
  rw [count,excess] at sum
  rw [skip] at cover
  omega


theorem length_with_cost (unique : (t.map Action.output).Nodup) :
    178 + 2*total t Action.weakCost + forestCost D +
      (∑ i∈D.nodes,(D.outdegree i-2)) ≤ 2*t.length+noDirect t := by
  classical
  have lo := axiom_count_lower D essential
  rw [raw_card] at lo
  have nodes := trace_dag_partition_counts D
  have slots := trace_dag_slot_count_named D
  have reuse := trace_dag_reuse_identity D
  have base := canonical_full_budget D essential raw_card
  change 89+dagReuseExcess D+total t Action.weakCost≤t.length at base
  have paid := active_global_payment D
  have star := active_cost_bound D unique
  have r := collect_card_le (resUse RawEdges) t
  have eq : (fun e : Action Var => ((resUse RawEdges) e).card)=rawResN := by
    funext e
    cases e with
    | ax C => rfl
    | weak C E => rfl
    | res C E f => by_cases h : C∈RawEdges <;> simp [resUse,use,rawResN,h]
  rw [eq] at r
  unfold noDirect
  omega


theorem tight_forest_cost (unique : (t.map Action.output).Nodup)
    (short : t.length≤106) (eight : total t Action.weakCost=8) (missing : noDirect t≤1) :
    forestCost D ≤ 16 + ∑ i∈cuts D, unmarkedPortals (markedAt D Astra178.edges i) := by
  have hi := length_with_cost D unique
  have lo := three_star_tokens D unique (every_raw_axiom_active D essential)
  unfold MultiCutTree.OwnerInventory.slack at lo
  omega

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MarkedCover.FourGuards
open PEqualNP.ProofComplexity
private def codes : List Nat := [228, 180, 216, 120, 156, 108, 225, 177, 201, 57, 141, 45, 210, 114, 198, 54, 78, 30, 147, 99, 135, 39, 75, 27]
private def board (i : Fin 5) (s : Fin 24) (v : Var) : Bool :=
  let j := if v.1.val < i.val then v.1.val else v.1.val-1
  decide (v.1≠i ∧ ((codes.getD s.val 0)/(4^j))%4=v.2.val)
private instance (a : Var → Bool) (C : Clause Var) : Decidable (ClauseSat a C) := by
  unfold ClauseSat
  infer_instance

private theorem cast_sat (a : Var → Bool) (C : Clause Var) (hc : ClauseSat a C) :
    LinClauseSat a (linOfClause C) := by
  obtain ⟨l,hl,eq⟩ := hc
  refine ⟨_,Finset.mem_image.mpr ⟨l,hl,rfl⟩,?_⟩
  rcases l with ⟨v,s⟩
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases e : a v <;> cases s <;> simp_all


set_option maxRecDepth 10000 in
private theorem perm_sat : ∀ (i : Fin 5) (s : Fin 24),
    (∀ j : Fin 5, j≠i → ClauseSat (board i s) (pigeon j)) ∧
    (∀ j k : Fin 5, ∀ h : Fin 4,j.val < k.val → ClauseSat (board i s) (collision j k h)) := by decide
private def hits (i : Fin 5) (v : Var) := Finset.univ.filter (fun s : Fin 24 => board i s v=true)
set_option maxRecDepth 10000 in
private theorem six : ∀ i v,(hits i v).card≤6 := by decide
set_option maxRecDepth 10000 in
private theorem pair : ∀ (i : Fin 5) (x y : Var), x.1≠y.1 → x.2≠y.2 → ((hits i x)∪(hits i y)).card<12 := by
  intro i x y xb xh
  by_cases xi : x.1=i
  · have e : (hits i x)=∅ := by ext s; simp [hits,board,xi]
    rw [e,Finset.empty_union]; have := six i y; omega
  by_cases yi : y.1=i
  · have e : (hits i y)=∅ := by ext s; simp [hits,board,yi]
    rw [e,Finset.union_empty]; have := six i x; omega
  have together : ∀ (i : Fin 5) (x y : Var), x.1≠i → y.1≠i → x.1≠y.1 → x.2≠y.2 →
      ∃ s : Fin 24, board i s x=true ∧ board i s y=true := by decide
  obtain ⟨s,bx,by'⟩ := together i x y xi yi xb xh
  have h : s ∈ hits i x ∩ hits i y := by simp [hits,bx,by']
  have positive := Finset.card_pos.mpr ⟨s,h⟩
  have eq := Finset.card_union_add_card_inter (hits i x) (hits i y)
  have a := six i x
  have b := six i y
  omega

theorem row_avoids_four_skew (i : Fin 5) (x y z w : Var) (birds : x.1≠y.1) (holes : x.2≠y.2) :
    ∃ a, privateAt raw (linOfClause (pigeon i)) a ∧ a x=false ∧ a y=false ∧ a z=false ∧ a w=false := by
  classical
  let U := ((hits i x∪hits i y)∪hits i z)∪hits i w
  have cap : U.card<24 := by
    have n := pair i x y birds holes
    have k := Finset.card_union_le (hits i x∪hits i y) (hits i z)
    have l := Finset.card_union_le ((hits i x∪hits i y)∪hits i z) (hits i w)
    have f := six i z
    have g := six i w
    dsimp only [U]
    omega
  obtain ⟨s,none⟩ : ∃ s : Fin 24,s∉U := by
    by_contra! all
    have eq : U=Finset.univ := Finset.eq_univ_iff_forall.mpr all
    rw [eq] at cap
    simp at cap
  have off : board i s x=false ∧ board i s y=false ∧ board i s z=false ∧ board i s w=false := by
    simpa [U,hits,not_or,and_assoc] using none
  refine ⟨board i s,?_,off⟩
  intro D hd ne
  rcases Finset.mem_union.mp hd with row|edge
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp row
    exact cast_sat _ _ ((perm_sat i s).1 j (by rintro rfl; exact ne rfl))
  · obtain ⟨⟨⟨j,k⟩,h⟩,mem,rfl⟩ := Finset.mem_image.mp edge
    exact cast_sat _ _ ((perm_sat i s).2 j k h ((Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2))


end PEqualNP.Outside.Astra178.MarkedCover.FourGuards
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
theorem three_on_board (unique : (t.map Action.output).Nodup)
    (g : GridRows) (perm : Equiv.Perm (Fin 4))
    (eligible : (Var → Bool) → Prop) (off : ∀ p,eligible (board g perm p))
    (src : Fin 3 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause (g.row k)))
    (c : Fin t.length) (cc : c∈cuts D)
    (R : Fin t.length → Fin t.length → Prop)
    (sub : ∀ {i j},R i j → validSlotUse D i j)
    (keep : ∀ a : Var → Bool,eligible a → ∀ {v},v∈cuts D →
      ∀ {i j},validSlotUse D i j →
        FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j v → R i j)
    (chain : ∀ k,FalsePath.Forced R (src k) c) : False := by
  classical
  let a := board g perm
  have rootIsCut : D.root∈cuts D := Finset.mem_insert_self ..
  have nc : ∀ p, ¬LinClauseSat (a p) (line (t:=t) c) := by
    apply full_board g perm
    intro x y xy
    have third : ∀ x y : Fin 3, x≠y → ∃ k,∀ l : Fin 3,l≠x → l≠y → l=k := by decide
    obtain ⟨k,hk⟩ := third x y xy
    have privateRow : privateAt raw (rowClause (g.row k)) (a (x,y)) := by
      intro C m ne
      by_contra fail
      obtain ⟨l,eq,lx,ly⟩ := Pinned.raw_bad g perm (x,y) C m fail
      exact ne ((hk l lx ly) ▸ eq)
    have w := actual_private_walk D (src k) (rowClause (g.row k))
      (fun i _ => unique_axiom_occurrence unique (src k) _ (ax k) i) (a (x,y)) privateRow
    have wr : FalsePath.Walk R (fun j => ¬LinClauseSat (a (x,y)) (line (t:=t) j)) (src k) D.root := lift_bad D (a (x,y)) w (fun {_ _} e p => keep _ (off _) rootIsCut e p)
    exact FalsePath.forced_mark_is_bad (R:=R) (bad:=fun j => ¬LinClauseSat (a (x,y)) (line (t:=t) j)) (chain k) wr (fun v e => root_sink D v (sub e))
  have rank {i j : Fin t.length} (e : R i j) : j.val < i.val := by
    obtain ⟨s,slot,eq⟩ := sub e
    have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
    obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
    rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
    exact eq ▸ (chosenParent_later ht j s hs).1
  have ac := (Finset.mem_filter.mp (starCuts_active D cc)).2
  exact impossible_common D unique c a g.row src ax (Pinned.raw_bad g perm) (appears g perm)
    (packed g perm) R rank chain (fun p {_ _} e w => keep _ (off p) cc e w)
    c ac (fun p => .nil (nc p))


end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
private theorem mapEligibleWalk {α : Type} {R S : α → α → Prop} {b : α → Prop} {s h : α}
    (p : FalsePath.Walk R b s h) (sub : ∀ {x y},R x y → S x y) : FalsePath.Walk S b s h := by
  induction p with
  | nil q => exact .nil q
  | cons q e tail ih => exact .cons q (sub e) ih

theorem guarded_owner_domain (nd : (t.map Action.output).Nodup) (src h : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird)))
    (sh : h∈sharedNodes D) (R : Fin t.length → Fin t.length → Prop)
    (sub : ∀ {i j},R i j → validSlotUse D i j) (past : FalsePath.Forced R src h)
    (eligible : (Var → Bool) → Prop)
    (avoid : ∀ S : Finset Var, S.card≤D.outdegree h → ∃ a,privateAt raw (linOfClause (pigeon bird)) a ∧
      eligible a ∧ ∀ x∈S,a x=false)
    (keep : ∀ a : Var → Bool,eligible a →
      ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (allGuarded : ∀ j,validSlotUse D h j → ∃ m, FalsePath.Forced (validSlotUse D) j m ∧ HasNeg (line (t:=t) m)) :
    False := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=h)
  have used (p : {p // p∈slots}) : validSlotUse D h p.val.1 :=
    ⟨p.val.2,(Finset.mem_filter.mp p.property).1,(Finset.mem_filter.mp p.property).2⟩
  have chooseGuard (p : {p // p∈slots}) : ∃ (m : Fin t.length) (x : Var),
      FalsePath.Forced (validSlotUse D) p.val.1 m ∧ (({x} : Finset Var),false)∈line (t:=t) m := by
    obtain ⟨m,path,x,neg⟩ := allGuarded _ (used p)
    exact ⟨m,x,path,neg⟩
  choose m x paths contains using chooseGuard
  let B := slots.attach.image x
  have bc : B.card≤D.outdegree h := by
    have n := Finset.card_image_le (s:=slots.attach) (f:=x)
    simpa [B,slots,TraceDAG.outdegree] using n
  obtain ⟨a,priv,domain,off⟩ := avoid B bc
  have w := actual_private_walk D src (linOfClause (pigeon bird))
    (fun j _ => unique_axiom_occurrence nd src _ ax j) a priv
  have lifted : FalsePath.Walk R (fun i => ¬LinClauseSat a (line (t:=t) i)) src D.root := lift_bad D a w (fun {_ _} e tail => keep a domain e tail)
  have tail := guarded_suffix (b:=fun i => ¬LinClauseSat a (line (t:=t) i)) past lifted (fun j e => root_sink D j (sub e))
  cases tail with
  | nil =>
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).1 rfl
  | cons _ e rest =>
    obtain ⟨s,slot,eq⟩ := sub e
    let p : {p // p∈slots} := ⟨(_,s),Finset.mem_filter.mpr ⟨slot,eq⟩⟩
    have bad := FalsePath.forced_mark_is_bad (bad:=fun i => ¬LinClauseSat a (line (t:=t) i)) (paths p) (mapEligibleWalk rest sub) (root_sink D)
    have which : x p∈B := Finset.mem_image.mpr ⟨p,Finset.mem_attach ..,rfl⟩
    have falseX := off (x p) which
    exact bad ⟨_,contains p,by simp [LinEqSat,Finset.filter_singleton,falseX]⟩


theorem free_owner_domain (nd : (t.map Action.output).Nodup) (src c : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird))) (sh : c∈sharedNodes D)
    (R : Fin t.length → Fin t.length → Prop) (sub : ∀ {i j},R i j → validSlotUse D i j)
    (past : FalsePath.Forced R src c) (eligible : (Var → Bool) → Prop)
    (avoid : ∀ S : Finset Var,S.card≤D.outdegree c → ∃ a,privateAt raw (linOfClause (pigeon bird)) a ∧
      eligible a ∧ ∀ x∈S,a x=false)
    (keep : ∀ a : Var → Bool,eligible a → ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (zero : ∀ i∈cuts D,targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)=0) : False := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  by_cases coll : line (t:=t) c∈Astra178.edges.image edgeClause
  · obtain ⟨E,eE,eq⟩ := Finset.mem_image.mp coll
    have pos : 0<E.card := by rw [two E eE]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have deg := (Finset.mem_filter.mp sh).2
    obtain ⟨a,priv,eligibleA,off⟩ := avoid {x} (by simp; omega)
    have act := actual_private_walk D src (linOfClause (pigeon bird))
      (fun j _ => unique_axiom_occurrence nd src _ ax j) a priv
    have walk : FalsePath.Walk R (fun j => ¬LinClauseSat a (line (t:=t) j)) src D.root :=
      lift_bad D a act (fun {_ _} e tail => keep a eligibleA e tail)
    have bad := FalsePath.forced_mark_is_bad (R:=R) (bad:=fun j => ¬LinClauseSat a (line (t:=t) j))
      past walk (fun v edge => root_sink D v (sub edge))
    apply bad
    rw [←eq]
    exact ⟨(({x} : Finset Var),false),Finset.mem_image.mpr ⟨x,hx,rfl⟩,by
      simp [LinEqSat,Finset.filter_singleton,off x (by simp)]⟩
  · apply guarded_owner_domain D nd src c bird ax sh R sub past eligible avoid keep
    intro j e
    exact TargetWire.cut_exit_reaches_neg D Astra178.edges (line c) nd two zero
      (Finset.mem_insert_of_mem sh) rfl coll e

end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
private theorem actual_use_info {i j : Fin t.length} (e : validSlotUse D i j) :
    j∈D.nodes ∧ j.val < i.val := by
  classical
  obtain ⟨s,sm,eq⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using sm
  obtain ⟨C,hs⟩ := Action.slotInput_valid _ info.2
  rw [trace_dag_slotTarget_eq_parent D j s hs] at eq
  exact ⟨info.1,eq ▸ (chosenParent_later ht j s hs).1⟩

theorem domain_boundary (R : Fin t.length → Fin t.length → Prop) (sub : ∀ {i j},R i j → validSlotUse D i j) (i : Fin t.length) :
    ∃ c,FalsePath.Forced R i c ∧
      ((∀ j,¬R c j) ∨ (∃ l r,R c l ∧ R c r ∧ l≠r)) := by
  classical
  by_cases existsUse : ∃ j,R i j
  · obtain ⟨j,e⟩ := existsUse
    by_cases one : ∀ k,R i k → k=j
    · have earlier := (actual_use_info D (sub e)).2
      obtain ⟨c,tail,stop⟩ := domain_boundary R sub j
      exact ⟨c,.step e one tail,stop⟩
    · push_neg at one
      obtain ⟨k,kp,ne⟩ := one
      exact ⟨i,.done _,Or.inr ⟨k,j,kp,e,ne⟩⟩
  · exact ⟨i,.done _,Or.inl (fun j m => existsUse ⟨j,m⟩)⟩
termination_by i.val


theorem needs_second_fork (nd : (t.map Action.output).Nodup)
    (src : Fin 5 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause k))
    (j : Fin t.length) (cutJ : j∈cuts D) (eligible : (Var→Bool)→Prop)
    (privateAll : ∀ k,∃ a,privateAt raw (rowClause k) a ∧ eligible a)
    (boards : ∀ g : GridRows,g.spare₁≠g.spare₂ → ∃ perm,∀ p,eligible (board g perm p))
    (R : Fin t.length → Fin t.length → Prop) (sub : ∀ {u v},R u v → validSlotUse D u v)
    (keep : ∀ a : Var → Bool,eligible a → ∀ {c},c∈cuts D → ∀ {u v},validSlotUse D u v →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) v c → R u v) :
    ∃ (k : Fin 5) (c l r : Fin t.length),c≠j ∧ FalsePath.Forced R (src k) c ∧ R c l ∧ R c r ∧ l≠r := by
  classical
  by_contra absent
  have rt : D.root∈cuts D := Finset.mem_insert_self ..
  have ownerOf (k : Fin 5) : ∃ c,FalsePath.Forced R (src k) c ∧ (c=D.root ∨ c=j) := by
    obtain ⟨c,path,sink|fork⟩ := domain_boundary D R sub (src k)
    · obtain ⟨a,priv,dom⟩ := privateAll k
      have w := actual_private_walk D (src k) (rowClause k)
        (fun v _ => unique_axiom_occurrence nd (src k) _ (ax k) v) a priv
      have wp : FalsePath.Walk R (fun i => ¬LinClauseSat a (line (t:=t) i)) (src k) D.root :=
        lift_bad D a w (fun {_ _} e p => keep a dom rt e p)
      have tail := guarded_suffix (b:=fun i => ¬LinClauseSat a (line (t:=t) i)) path wp
        (fun v e => root_sink D v (sub e))
      refine ⟨c,path,Or.inl ?_⟩
      cases tail with
      | nil => rfl
      | cons _ e next => exact (sink _ e).elim
    · obtain ⟨l,r,el,er,ne⟩ := fork
      by_cases cj : c=j
      · exact ⟨c,path,Or.inr cj⟩
      · exact (absent ⟨k,c,l,r,cj,path,el,er,ne⟩).elim
  choose owner paths alternatives using ownerOf
  let S := Finset.univ.filter (fun k => owner k=D.root)
  obtain ⟨g,diff,low|high⟩ := choose_grid_distinct S
  · obtain ⟨perm,dom⟩ := boards g diff
    apply three_on_board D nd g perm eligible dom (fun k => src (g.row k)) (fun k => ax _) D.root rt R sub keep
    intro k
    exact (Finset.mem_filter.mp (low k)).2 ▸ paths (g.row k)
  · obtain ⟨perm,dom⟩ := boards g diff
    apply three_on_board D nd g perm eligible dom (fun k => src (g.row k)) (fun k => ax _) j cutJ R sub keep
    intro k
    have n : owner (g.row k)≠D.root := fun eq => high k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    exact (Or.resolve_left (alternatives _) n) ▸ paths (g.row k)
end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.FourGuards MultiCut MultiCutTree Restriction GadgetTree

private theorem send_holes (a b u v : Fin 4) (ab : a≠b) (uv : u≠v) :
    ∃ perm : Equiv.Perm (Fin 4),perm a=u ∧ perm b=v := by
  let f := Equiv.swap a u
  have fa : f a=u := Equiv.swap_apply_left _ _
  have fb : f b≠u := fun e => ab (f.injective (fa.trans e.symm))
  let g := Equiv.swap (f b) v
  have gu : g u=u := by simp [g,Equiv.swap_apply_def,Ne.symm fb,uv]
  exact ⟨f.trans g,by simpa only [Equiv.trans_apply,fa] using gu,Equiv.swap_apply_left _ _⟩

theorem board_avoids_pair (g : GridRows) (distinct : g.spare₁≠g.spare₂) (x y : Var)
    (birds : x.1≠y.1) (holes : x.2≠y.2) :
    ∃ perm : Equiv.Perm (Fin 4), ∀ p,board g perm p x=false ∧ board g perm p y=false := by
  by_cases fit : x.1≠g.spare₁ ∧ y.1≠g.spare₂
  · obtain ⟨perm,hx,hy⟩ := send_holes x.2 y.2 2 3 holes (by decide)
    exact ⟨perm,fun p => by simp [board,assignment,hx,hy,fit.1,fit.2]⟩
  · have fit' : x.1≠g.spare₂ ∧ y.1≠g.spare₁ := by grind
    obtain ⟨perm,hx,hy⟩ := send_holes x.2 y.2 3 2 holes (by decide)
    exact ⟨perm,fun p => by simp [board,assignment,hx,hy,fit'.1,fit'.2]⟩

theorem private_pair_plus_two (bird : Fin 5) (x y : Var) (birds : x.1≠y.1) (holes : x.2≠y.2)
    (S : Finset Var) (small : S.card≤2) :
    ∃ a,privateAt raw (linOfClause (pigeon bird)) a ∧ (a x=false ∧ a y=false) ∧ ∀ v∈S,a v=false := by
  classical
  have pad : ∃ z w : Var,∀ v∈S,v=z ∨ v=w := by
    by_cases empty : S=∅
    · exact ⟨x,x,by simp [empty]⟩
    obtain ⟨z,zs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    by_cases alt : ∃ w∈S,w≠z
    · obtain ⟨w,ws,wz⟩ := alt
      refine ⟨z,w,?_⟩
      intro v vs
      by_contra! miss
      have sub : ({v,w,z} : Finset Var)⊆S := by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with e|e|e
        · exact e.symm ▸ vs
        · exact e.symm ▸ ws
        · exact e.symm ▸ zs
      have sz := Finset.card_le_card sub
      simp [miss.1,miss.2,wz] at sz
      omega
    · exact ⟨z,z,fun v vs => Or.inl (not_not.mp (fun n => alt ⟨v,vs,n⟩))⟩
  obtain ⟨z,w,inside⟩ := pad
  obtain ⟨a,priv,hx,hy,hz,hw⟩ := row_avoids_four_skew bird x y z w birds holes
  exact ⟨a,priv,⟨hx,hy⟩,fun v m => (inside v m).elim (fun e => e.symm ▸ hz) (fun e => e.symm ▸ hw)⟩

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem two_skew_funded_exits (nd : (t.map Action.output).Nodup)
    (src : Fin 5 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause k))
    (h₁ z₁ h₂ z₂ last : Fin t.length) (cut : last∈cuts D)
    (d₁ : D.outdegree h₁=2) (d₂ : D.outdegree h₂=2)
    (first : validSlotUse D h₁ z₁) (second : validSlotUse D h₂ z₂)
    (x y : Var) (birds : x.1≠y.1) (holes : x.2≠y.2)
    (bx : ∀ a : Var → Bool,a x=false → ∀ c∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) z₁ c)
    (by' : ∀ a : Var → Bool,a y=false → ∀ c∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) z₂ c)
    (free : ∀ c∈sharedNodes D,c≠h₁ → c≠h₂ → c≠last →
      D.outdegree c=2 ∧ ∀ i∈cuts D,targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)=0) : False := by
  classical
  let P (a : Var → Bool) := a x=false ∧ a y=false
  let R (i j : Fin t.length) := allowed D h₁ z₁ i j ∧ allowed D h₂ z₂ i j
  have sub {i j} (e : R i j) := e.1.1
  have keep (a : Var → Bool) (yes : P a) {c} (cc : c∈cuts D) {i j}
      (e : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D)
        (fun n => ¬LinClauseSat a (line (t:=t) n)) j c) : R i j := by
    refine ⟨⟨e,?_⟩,⟨e,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact bx a yes.1 c cc w
    · rintro ⟨_,rfl⟩
      exact by' a yes.2 c cc w
  have privateAll (k : Fin 5) : ∃ a,privateAt raw (rowClause k) a ∧ P a := by
    obtain ⟨a,h,p,_⟩ := private_pair_plus_two k x y birds holes ∅ (by simp)
    exact ⟨a,h,p⟩
  obtain ⟨k,c,l,r,notLast,path,el,er,ne⟩ := needs_second_fork D nd src ax last cut P privateAll
    (fun g diff => board_avoids_pair g diff x y birds holes) R sub keep
  have sh := fork_shared D (sub el) (sub er) ne
  have hn₁ := fork_ne_blocked D d₁ first el.1 er.1 ne
  have hn₂ := fork_ne_blocked D d₂ second el.2 er.2 ne
  obtain ⟨deg,zero⟩ := free c sh hn₁ hn₂ notLast
  apply free_owner_domain D nd (src k) c k (ax k) sh R sub path P _ (fun a yes => keep a yes (Finset.mem_insert_self ..)) zero
  intro S small
  exact private_pair_plus_two k x y birds holes S (deg ▸ small)

end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.MarkedCover.Grants
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
private theorem source_legal {F : Finset (LinClause V)} {K : Finset (Finset V)}
    (t : T V) (h : legal F K t) :
    (∀ E∈edges t, E∈K) ∧ ∀ C∈otherLeaves t, C∈F ∧ C∉K.image edgeClause := by
  induction t with
  | edge b E => cases b <;> simp_all [edges,otherLeaves,legal]
  | other b C => cases b <;> simp_all [edges,otherLeaves,legal]
  | weak C t ih => exact ih h
  | res f l r il ir =>
    obtain ⟨ea,oa⟩ := il h.1
    obtain ⟨eb,ob⟩ := ir h.2.1
    exact ⟨fun E he => (Finset.mem_union.mp he).elim (ea E) (eb E),
      fun C hc => (Finset.mem_union.mp hc).elim (oa C) (ob C)⟩

private theorem negative_true (a : V → Bool) (C : LinClause V) (z : V)
    (bad : ¬LinClauseSat a C) (mem : (({z} : Finset V),false)∈C) : a z=true := by
  cases h : a z with
  | true => rfl
  | false =>
    apply False.elim (bad ⟨_,mem,?_⟩)
    unfold LinEqSat
    simp [Finset.filter_singleton,h]

private theorem pending_inv {t : T V} {E : Finset V} (h : pending t=some E) : t=.edge true E := by
  cases t with
  | edge b F => cases b <;> simp_all [pending]
  | other b C => simp [pending] at h
  | weak C t => simp [pending] at h
  | res f l r => simp [pending] at h

theorem joint_center {f : Finset Var} {l r : T Var} {E : Finset Var} (p : pending l=some E)
    (ok : legal raw Astra178.edges (.res f l r)) (paths : forced raw (.res f l r)) :
    ∃ z : Var, (({z} : Finset Var),false)∈output (.res f l r) ∧ ∀ B∈edges (.res f l r),z∈B := by
  obtain rfl := pending_inv p
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  have hE : E∈Astra178.edges := ok.1
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (two E hE)
  have retained : ∃ z∈E, (({z} : Finset Var),false)∈output (.res f (.edge true E) r) := by
    have keep (z : Var) (hz : z∈E) (neq : ({z} : Finset Var)≠f) :
        (({z} : Finset Var),false)∈output (.res f (.edge true E) r) := by
      apply Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩)
      exact fun e => neq (congrArg Prod.fst e)
    by_cases same : ({x} : Finset Var)=f
    · have yn : ({y} : Finset Var)≠f := fun h => ne (Finset.singleton_inj.mp (same.trans h.symm))
      exact ⟨y,eq ▸ by simp,keep y (eq ▸ by simp) yn⟩
    · exact ⟨x,eq ▸ by simp,keep x (eq ▸ by simp) same⟩
  obtain ⟨z,hz,inOutput⟩ := retained
  let node := T.res f (.edge true E) r
  have force (C : LinClause Var) (hc : C∈sources node) (a : Var → Bool) (ha : privateAt raw C a) :
      a z=true := negative_true a _ z (paths.2.2 E rfl C hc a ha) inOutput
  obtain ⟨edgeOK,rowOK⟩ := source_legal node ok
  refine ⟨z,inOutput,?_⟩
  intro B hb
  by_contra off
  obtain ⟨a,p,absent⟩ := edge_private_off B (edgeOK B hb) z off
  exact Bool.false_ne_true (absent.symm.trans (force (edgeClause B) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B,hb,rfl⟩)) a p))


structure Group where
  center : Var
  users : List (LinClause Var)
  charge : Nat
  nonempty : 1≤charge
  capacity : users.length≤charge

def supports (gs : List Group) (H : LinClause Var) (G : Finset Var) :=
  ∀ g∈gs,H∈g.users → g.center∈G

def users : T Var → List (LinClause Var)
  | .other false C => [C]
  | .edge _ _ | .other true _ => []
  | .weak _ t => users t
  | .res _ l r => users l++users r

def allows (G : Finset Var) (C : LinClause Var) : Prop :=
  ∃ z∈G, (({z} : Finset Var),false)∈C
instance (G : Finset Var) (C : LinClause Var) : Decidable (allows G C) := by unfold allows; infer_instance

def residual (H : LinClause Var) (G : Finset Var) : T Var → Nat
  | .other false C => if C=H then 1 else 0
  | .edge _ _ | .other true _ => 0
  | .weak _ t => residual H G t
  | .res f l r => if allows G (output (.res f l r)) then 0 else residual H G l+residual H G r

private theorem no_user (H : LinClause Var) (G : Finset Var) (t : T Var) (absent : H∉users t) :
    residual H G t=0 := by
  induction t with
  | edge a E => rfl
  | other b C => cases b <;> simp_all [residual,users,eq_comm]
  | weak C t ih => exact ih absent
  | res f l r il ir =>
    have noL : H∉users l := fun h => absent (List.mem_append_left _ h)
    have noR : H∉users r := fun h => absent (List.mem_append_right _ h)
    simp [residual,il noL,ir noR]

private theorem users_budget (t : T Var) : (users t).length≤cost isCollision t := by
  induction t with
  | edge b E => exact le_refl _
  | other b C => cases b <;> exact le_refl _
  | weak C t ih => change _≤cost isCollision t+_; exact ih.trans (Nat.le_add_right ..)
  | res f l r il ir => simp only [users,List.length_append,cost]; omega

def Plan (t : T Var) (gs : List Group) :=
  (gs.map Group.charge).sum+unmarkedPortals t≤cost isCollision t+bare t ∧
  (∀ E∈edges t,∃ g∈gs,g.center∈E) ∧
  ∀ H G,supports gs H G → residual H G t≤targetWaste H t

theorem make_plan (t : T Var) (legalT : legal raw Astra178.edges t) (paths : forced raw t) :
    ∃ gs,Plan t gs := by
  classical
  have two (E : Finset Var) (he : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
    exact crit_edge_card w
  have marked (q : T Var) (hq : legal raw Astra178.edges q) (pf : forced raw q) :=
    marks_of_forced raw Astra178.edges two edge_private_off row_private_off q hq pf
  induction t with
  | edge fresh E =>
    cases fresh with
    | false => exact ⟨[],by simp [Plan,unmarkedPortals,cost,bare,pending,edges,residual,targetWaste]⟩
    | true =>
      have c : 0<E.card := by rw [two E legalT]; decide
      obtain ⟨x,hx⟩ := Finset.card_pos.mp c
      let g : Group := ⟨x,[],1,le_refl _,by simp⟩
      refine ⟨[g],?_,?_,?_⟩
      · simp [g,cost,unmarkedPortals,bare,pending]
      · simpa [edges,g] using hx
      · intro H G hs; exact le_refl _
  | other fresh C =>
    cases fresh <;> exact ⟨[],by simp [Plan,unmarkedPortals,cost,bare,pending,edges,residual,targetWaste]⟩
  | weak C u ih =>
    obtain ⟨gs,charge,cover,guards⟩ := ih legalT paths
    refine ⟨gs,?_,cover,guards⟩
    change _+unmarkedPortals u≤cost isCollision u+(if isCollision (output u) then 1 else 0)+0
    cases hp : pending u with
    | none =>
      simp [bare,hp] at charge
      omega
    | some E =>
      obtain rfl := pending_inv hp
      have on : isCollision (edgeClause E)=true := (marked (.edge true E) legalT paths).1
      simpa [on,output,bare,pending] using charge
  | res f l r il ir =>
    cases hp : pending l with
    | some E =>
      obtain ⟨x,neg,all⟩ := joint_center hp legalT paths
      let node := T.res f l r
      have covered := component_cover isCollision node (marked node legalT paths) rfl
      obtain ⟨X,hi,cX⟩ := covered
      have edgeE : E∈edges node := by
        obtain rfl := pending_inv hp
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      obtain ⟨a,aX,_⟩ := cX _ edgeE
      have nz := Finset.card_pos.mpr ⟨a,aX⟩
      let g : Group := ⟨x,users node,cost isCollision node,by omega,users_budget node⟩
      refine ⟨[g],?_,?_,?_⟩
      · have zero : unmarkedPortals (.res f l r)=0 := by simp [unmarkedPortals,hp]
        simp [g,zero,bare,pending,node]
      · intro B hb; exact ⟨g,by simp,all B hb⟩
      · intro H G grant
        by_cases user : H∈users node
        · have mem := grant g (by simp) user
          have live : allows G (output node) := ⟨x,mem,neg⟩
          simp [residual,show allows G (output (.res f l r)) from live]
        · exact (no_user H G node user).le.trans (Nat.zero_le _)
    | none =>
      have right : pending r=none := by
        cases h : pending r with
        | none => rfl
        | some E =>
          obtain rfl := pending_inv h
          obtain ⟨x,_,eq⟩ := Finset.mem_image.mp legalT.2.2
          exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
      obtain ⟨ls,lc,le,lg⟩ := il legalT.1 paths.1
      obtain ⟨rs,rc,re,rg⟩ := ir legalT.2.1 paths.2.1
      refine ⟨ls++rs,?_,?_,?_⟩
      · simp [bare,hp] at lc
        simp [bare,right] at rc
        have flow : unmarkedPortals (.res f l r)=unmarkedPortals l+unmarkedPortals r := by
          simp [unmarkedPortals,hp]
        simp [bare,pending,flow,cost]
        omega
      · intro E h
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨b,m,x⟩ := le E h
          exact ⟨b,List.mem_append_left _ m,x⟩
        · obtain ⟨b,m,x⟩ := re E h
          exact ⟨b,List.mem_append_right _ m,x⟩
      · intro H G covers
        have a := lg H G (fun g m => covers g (List.mem_append_left _ m))
        have b := rg H G (fun g m => covers g (List.mem_append_right _ m))
        simp only [residual,targetWaste,hp,Option.isSome_none,Bool.false_eq_true,if_false]
        split <;> omega

end PEqualNP.Outside.Astra178.MarkedCover.Grants
namespace PEqualNP.Outside.Astra178.MarkedCover.Grants
open PEqualNP.ProofComplexity

theorem forest_plan (ts : List (T Var)) (ok : ∀ t∈ts,legal raw Astra178.edges t ∧ forced raw t) :
    ∃ gs : List Group,
      (gs.map Group.charge).sum+(ts.map unmarkedPortals).sum≤
        (ts.map fun t => cost isCollision t+bare t).sum ∧
      (∀ t∈ts,∀ E∈edges t,∃ g∈gs,g.center∈E) ∧
      (∀ H G,supports gs H G → ∀ t∈ts,residual H G t≤targetWaste H t) := by
  induction ts with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨A,aCost,aEdges,aGrants⟩ := make_plan t (ok t (by simp)).1 (ok t (by simp)).2
    obtain ⟨B,bCost,bEdges,bGrants⟩ := ih (fun u m => ok u (List.mem_cons_of_mem _ m))
    refine ⟨A++B,?_,?_,?_⟩
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      omega
    · intro u um E Em
      rcases List.mem_cons.mp um with eq|tail
      · obtain ⟨g,m,hit⟩ := aEdges E (eq ▸ Em)
        exact ⟨g,List.mem_append_left _ m,hit⟩
      · obtain ⟨g,m,hit⟩ := bEdges u tail E Em
        exact ⟨g,List.mem_append_right _ m,hit⟩
    · intro H G grants u um
      rcases List.mem_cons.mp um with rfl|tail
      · exact aGrants H G (fun q m => grants q (List.mem_append_left _ m))
      · exact bGrants H G (fun q m => grants q (List.mem_append_right _ m)) u tail

private theorem costs_at_least (gs : List Group) : gs.length≤(gs.map Group.charge).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := g.nonempty
    omega

private theorem cheap (gs : List Group) (tight : (gs.map Group.charge).sum≤gs.length) :
    ∀ g∈gs,g.charge=1 := by
  induction gs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at tight
    have low := costs_at_least bs
    have one := b.nonempty
    intro g m
    rcases List.mem_cons.mp m with rfl|tail
    · omega
    · exact ih (by omega) g tail

private theorem dup_short {α : Type} [DecidableEq α] (xs : List α) (bad : ¬xs.Nodup) :
    xs.toFinset.card < xs.length := by
  induction xs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases m : x∈xs
    · have c := List.toFinset_card_le xs
      simpa [List.toFinset_cons,m] using Nat.lt_succ_of_le c
    · have n : ¬xs.Nodup := fun h => bad (List.nodup_cons.mpr ⟨m,h⟩)
      simpa [List.toFinset_cons,m] using Nat.succ_lt_succ (ih n)

private theorem same_group (gs : List Group) (nd : (gs.map Group.center).Nodup)
    {a b : Group} (am : a∈gs) (bm : b∈gs) (eq : a.center=b.center) : a=b := by
  induction gs with
  | nil => simp at am
  | cons g gs ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp am with rfl|ai <;> rcases List.mem_cons.mp bm with rfl|bi
    · rfl
    · exact (outside (List.mem_map.mpr ⟨b,bi,eq.symm⟩)).elim
    · exact (outside (List.mem_map.mpr ⟨a,ai,eq⟩)).elim
    · exact ih tail ai bi

def assigned (gs : List Group) (H : LinClause Var) :=
  ((gs.filter (fun g => H∈g.users)).map Group.center).toFinset

private theorem unrelated (gs : List Group) (nd : (gs.map Group.center).Nodup)
    (low : ∀ g∈gs,g.charge=1) {A B : LinClause Var} (ne : A≠B) :
    Disjoint (assigned gs A) (assigned gs B) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x xa xb
  obtain ⟨a,am,ae⟩ := List.mem_map.mp (List.mem_toFinset.mp xa)
  obtain ⟨b,bm,be⟩ := List.mem_map.mp (List.mem_toFinset.mp xb)
  obtain ⟨aa,au⟩ := List.mem_filter.mp am
  obtain ⟨bb,bu⟩ := List.mem_filter.mp bm
  have same := same_group gs nd aa bb (ae.trans be.symm)
  subst b
  have len := a.capacity.trans_eq (low a aa)
  have ha : A∈a.users := of_decide_eq_true au
  have hb : B∈a.users := of_decide_eq_true bu
  cases e : a.users with
  | nil => simp [e] at ha
  | cons h hs =>
    rw [e,List.length_cons] at len
    have z : hs.length=0 := by omega
    have he : hs=[] := List.length_eq_zero_iff.mp z
    simp [e,he] at ha hb
    exact ne (ha.trans hb.symm)

private theorem at_least_sixteen (X : Finset Var)
    (all : ∀ w : Crit,∃ z∈X,z∈critEdge w) : 16≤X.card := by
  classical
  have no : (Finset.univ.filter fun w : Crit => Disjoint (critEdge w) X)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w m
    obtain ⟨z,zx,ze⟩ := all w
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp m).2 ze zx
  have low := crit_inventory_sharp X
  simpa [no] using low

private theorem omitted_at_each_hole (X : Finset Var) (card : X.card=16)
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

theorem saturated_forest (ts : List (T Var)) (ok : ∀ t∈ts,legal raw Astra178.edges t ∧ forced raw t)
    (all : ∀ w : Crit,∃ t∈ts,critEdge w∈edges t)
    (tight : (ts.map fun t => cost isCollision t+bare t).sum≤16+(ts.map unmarkedPortals).sum) :
    ∃ (X : Finset Var) (G : LinClause Var → Finset Var),
      (∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X) ∧
      (∀ H,G H⊆X) ∧ (∀ A B,A≠B → Disjoint (G A) (G B)) ∧
      ∀ H t,t∈ts → residual H (G H) t≤targetWaste H t := by
  classical
  obtain ⟨gs,charge,cov,control⟩ := forest_plan ts ok
  let X := (gs.map Group.center).toFinset
  have hits (w : Crit) : ∃ z∈X,z∈critEdge w := by
    obtain ⟨t,m,e⟩ := all w
    obtain ⟨g,gmem,ge⟩ := cov t m _ e
    exact ⟨g.center,List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,gmem,rfl⟩),ge⟩
  have low := at_least_sixteen X hits
  have length : X.card≤gs.length := by simpa [X] using List.toFinset_card_le (gs.map Group.center)
  have fees := costs_at_least gs
  have nd : (gs.map Group.center).Nodup := by
    by_contra duplicate
    have strict := dup_short _ duplicate
    change X.card<_ at strict
    simp only [List.length_map] at strict
    omega
  have one := cheap gs (by omega)
  refine ⟨X,assigned gs,omitted_at_each_hole X (by omega) hits,?_,fun A B ne => unrelated gs nd one ne,?_⟩
  · intro H x hx
    obtain ⟨g,gm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,(List.mem_filter.mp gm).1,eq⟩)
  · intro H
    apply control H (assigned gs H)
    intro g gm user
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨gm,decide_eq_true user⟩,rfl⟩)

end PEqualNP.Outside.Astra178.MarkedCover.Grants
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut
variable {F : Finset (LinClause Var)} {t : List (Action Var)}
  {ht : Traced F t} (K : Finset (Finset Var)) (A : LinClause Var) (G : Finset Var)

private noncomputable def tally {e : Action Var} (child : ∀ s C,e.slotInput s=some C → Piece F t C) (s : InputSlot) :
    Nat := match h : e.slotInput s with
    | none => 0
    | some C => Grants.residual A G (marked K (child s C h))

private theorem assembled_total (two : ∀ E∈K,E.card=2) (i : Fin t.length) (e : Action Var)
    (eq : e=t[i.val]) (sound : e.sound F)
    (child : ∀ s C,e.slotInput s=some C → Piece F t C)
    (ok : legal F K (marked K (assemble i e eq sound child)))
    (no : ¬allows G e.output) :
    Grants.residual A G (marked K (assemble i e eq sound child)) =
      ∑ s∈e.validSlots,tally K A G child s := by
  cases e with
  | ax C =>
    change Grants.residual A G (classifyLeaf K true C)=_
    rcases classifyLeaf_spec K true C with ⟨E,mem,out,h⟩|⟨off,h⟩ <;>
      simp [h,Grants.residual,Action.validSlots]
  | weak C B =>
    change Grants.residual A G (.weak B (marked K (child .weak C rfl)))=_
    simp [Grants.residual,Action.validSlots,tally,Action.slotInput]
  | res C B f =>
    let l := marked K (child .left C rfl)
    let r := marked K (child .right B rfl)
    have eqM : marked K (assemble i (.res C B f) eq sound child)=.res f l r :=
      marked_fromRes K f (child .left C rfl) (child .right B rfl)
    have good : legal F K (.res f l r) := eqM ▸ ok
    have out : MarkedCover.output (.res f l r)=(Action.res C B f).output := by
      change (MarkedCover.output l).erase _ ∪ (MarkedCover.output r).erase _=_
      rw [show MarkedCover.output l=C from marked_out K _,show MarkedCover.output r=B from marked_out K _]
      rfl
    have clear : ¬allows G (MarkedCover.output (.res f l r)) := fun h => no (out ▸ h)
    rw [eqM]
    simp [Grants.residual,clear,Action.validSlots,tally,Action.slotInput,l,r]

private theorem sound_at (h : Traced F t) : ∀ e∈t,e.sound F := by
  induction h with
  | nil => simp
  | @cons e t _ sound _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun eq => eq ▸ sound) (ih a)

theorem open_balance (D : TraceDAG ht) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (i : Fin t.length) (hi : i∈D.nodes) (no : ¬allows G (line (t:=t) i)) :
    Grants.residual A G (markedAt D K i)=∑ s∈t[i.val].validSlots,
      if D.slotTarget (i,s)∈cuts D then
        (if line (t:=t) (D.slotTarget (i,s))∈K.image edgeClause then 0
         else if line (t:=t) (D.slotTarget (i,s))=A then 1 else 0)
      else Grants.residual A G (markedAt D K (D.slotTarget (i,s))) := by
  classical
  let childrenAt := fun (j : Fin t.length) (_ : measureAt j < measureAt i) => componentTree ht (cuts D) j
  let child := fun s C (hs : t[i.val].slotInput s=some C) => cutChild (cuts D) ht i childrenAt s C hs
  have cur : pieceAt D i=assemble i t[i.val] rfl (sound_at ht _ (List.getElem_mem _)) child :=
    componentTree_eq ht _ _
  have ok := (full_good D K unique i hi).1
  change legal F K (marked K (pieceAt D i)) at ok
  rw [cur] at ok
  change Grants.residual A G (marked K (pieceAt D i))=_
  rw [cur,assembled_total K A G two i _ _ _ child ok no]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨C,hC⟩ := Action.slotInput_valid _ hs
  rw [trace_dag_slotTarget_eq_parent D i s hC]
  unfold tally
  split
  · rename_i h
    rw [hC] at h
    contradiction
  · rename_i B hB
    change Grants.residual A G (marked K (cutChild (cuts D) ht i childrenAt s B hB))=_
    by_cases cut : chosenParent ht i s∈cuts D
    · simp only [cutChild,dif_pos cut,if_pos cut]
      change Grants.residual A G (classifyLeaf K false (line (chosenParent ht i s)))=_
      rcases classifyLeaf_spec K false (line (chosenParent ht i s)) with ⟨E,mem,eq,h⟩|⟨off,h⟩
      · have on := Finset.mem_image.mpr ⟨E,mem,eq⟩
        simp [h,Grants.residual,show line (chosenParent ht i s)∈K.image edgeClause from on]
      · simp [h,Grants.residual,off]
    · simp only [cutChild,dif_neg cut,if_neg cut]
      rfl

end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut
variable {F : Finset (LinClause Var)} {t : List (Action Var)}
  {ht : Traced F t} (D : TraceDAG ht)

inductive GuardBeforeSet (D : TraceDAG ht) (G : Finset Var) : Fin t.length → Prop where
  | hit {i} (neg : allows G (line (t:=t) i)) : GuardBeforeSet D G i
  | next {i j} (outside : i∉cuts D) (edge : validSlotUse D i j)
      (tail : GuardBeforeSet D G j) : GuardBeforeSet D G i

theorem uncovered_charge (K : Finset (Finset Var)) (G : Finset Var) (unique : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (h : Fin t.length) (cutH : h∈cuts D)
    (other : line (t:=t) h∉K.image edgeClause)
    (P : Fin t.length → Prop) [DecidablePred P]
    (absent : ∀ i,P i → validSlotUse D h i → ¬GuardBeforeSet D G i) :
    (∑ i∈D.nodes,∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)=h ∧ P i then 1 else 0) ≤
      ∑ i∈cuts D,residual (line (t:=t) h) G (markedAt D K i) := by
  classical
  let weight (i : Fin t.length) := residual (line (t:=t) h) G (markedAt D K i)
  let m (i : Fin t.length) := if GuardBeforeSet D G i then 0 else weight i
  let src (i : Fin t.length) := ∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)=h ∧ P i then 1 else 0
  let total (i : Fin t.length) := src i + ∑ s∈t[i.val].validSlots,
    if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s))
  have le (i : Fin t.length) (ai : i∈D.nodes) : total i≤m i := by
    change (∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)=h ∧ P i then 1 else 0)+
      (∑ s∈t[i.val].validSlots, if D.slotTarget (i,s)∈cuts D then 0 else m (D.slotTarget (i,s)))≤m i
    rw [←Finset.sum_add_distrib]
    by_cases g : GuardBeforeSet D G i
    · rw [show m i=0 from if_pos g]
      apply Nat.le_of_eq
      apply Finset.sum_eq_zero
      intro s hs
      have slot : (i,s)∈D.slotSet := by simpa [TraceDAG.slotSet] using And.intro ai hs
      have e : validSlotUse D (D.slotTarget (i,s)) i := ⟨s,slot,rfl⟩
      have ne : ¬(D.slotTarget (i,s)=h ∧ P i) := fun eh => absent i eh.2 (eh.1 ▸ e) g
      by_cases cut : D.slotTarget (i,s)∈cuts D
      · simp [ne,cut]
      · have bg := GuardBeforeSet.next cut e g
        simp [ne,cut,m,bg]
    · have bal := open_balance K (line (t:=t) h) G D unique two i ai (fun neg => g (.hit neg))
      change _≤(if GuardBeforeSet D G i then 0 else weight i)
      rw [if_neg g]
      change _≤residual (line (t:=t) h) G (markedAt D K i)
      rw [bal]
      apply Finset.sum_le_sum
      intro s hs
      by_cases eq : D.slotTarget (i,s)=h
      · by_cases pin : P i <;> simp [eq,cutH,other,pin]
      · by_cases cut : D.slotTarget (i,s)∈cuts D
        · simp [eq,cut]
        · simp only [eq,false_and,if_false,if_neg cut,Nat.zero_add]
          unfold m
          split <;> simp_all [weight]
  have mass := allCuts_mass D (K:=cuts D) (starCuts_active D) (starCuts_unit D) m
    (fun i => src i+(m i-total i)) (by
      intro i ai
      have b := le i ai
      change m i=src i+(m i-total i)+_
      dsimp only [total] at b ⊢
      omega)
  have ge : (∑ i∈D.nodes,src i) ≤ ∑ i∈cuts D, m i := by
    rw [mass]
    exact Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
  have cap : (∑ i∈cuts D,m i)≤∑ i∈cuts D,weight i := Finset.sum_le_sum (fun i _ => by
    dsimp only [m]; split <;> simp)
  exact ge.trans cap

theorem some_guarded (K : Finset (Finset Var)) (G : Finset Var) (nd : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (h : Fin t.length) (cutH : h∈cuts D) (other : line (t:=t) h∉K.image edgeClause)
    (short : (∑ c∈cuts D,residual (line (t:=t) h) G (markedAt D K c)) < D.outdegree h) :
    ∃ i,validSlotUse D h i ∧ GuardBeforeSet D G i := by
  classical
  by_contra miss
  have charge := uncovered_charge D K G nd two h cutH other (fun _ => True)
    (fun i _ e g => miss ⟨i,e,g⟩)
  simp only [and_true] at charge
  have count := weightedSlots D (fun i => if i=h then 1 else 0)
  rw [count] at charge
  have active := starCuts_active D cutH
  simp [mul_ite,active] at charge
  omega

theorem all_guarded (K : Finset (Finset Var)) (G : Finset Var) (nd : (t.map Action.output).Nodup)
    (two : ∀ E∈K,E.card=2) (h : Fin t.length) (cutH : h∈cuts D) (other : line (t:=t) h∉K.image edgeClause)
    (zero : ∀ c∈cuts D,residual (line (t:=t) h) G (markedAt D K c)=0) :
    ∀ i,validSlotUse D h i → GuardBeforeSet D G i := by
  classical
  intro i e
  by_contra miss
  have charge := uncovered_charge D K G nd two h cutH other (fun j => j=i)
    (fun j eq _ => eq.symm ▸ miss)
  rw [Finset.sum_eq_zero zero] at charge
  obtain ⟨s,slot,eq⟩ := e
  have info : i∈D.nodes ∧ s∈t[i.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  have one := Finset.single_le_sum (f:=fun q : InputSlot => if D.slotTarget (i,q)=h ∧ i=i then 1 else 0)
    (fun _ _ => Nat.zero_le _) info.2
  have all := Finset.single_le_sum (f:=fun j : Fin t.length =>
    ∑ q∈t[j.val].validSlots, if D.slotTarget (j,q)=h ∧ j=i then 1 else 0) (fun _ _ => Nat.zero_le _) info.1
  rw [if_pos ⟨eq,rfl⟩] at one
  omega
end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut
variable {F : Finset (LinClause Var)} {t : List (Action Var)}
  {ht : Traced F t} {D : TraceDAG ht}

private theorem child_active {i j : Fin t.length} (e : validSlotUse D i j) : j∈D.nodes := by
  classical
  obtain ⟨s,slot,_⟩ := e
  have info : j∈D.nodes ∧ s∈t[j.val].validSlots := by simpa [TraceDAG.slotSet] using slot
  exact info.1

/-- A guard before the first cut lies on every actual use path from the slot consumer to a cut. -/
theorem GuardBeforeSet.blocks {G : Finset Var} {i : Fin t.length} (p : GuardBeforeSet D G i) (ai : i∈D.nodes) :
    ∃ x∈G,∀ a : Var → Bool,a x=false → ∀ j∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun z => ¬LinClauseSat a (line (t:=t) z)) i j := by
  induction p with
  | @hit i neg =>
    obtain ⟨x,allowed,mem⟩ := neg
    refine ⟨x,allowed,?_⟩
    intro a off j cut walk
    exact walk.first ⟨_,mem,by simp [LinEqSat,Finset.filter_singleton,off]⟩
  | @next i j outside edge tail ih =>
    obtain ⟨x,allowed,block⟩ := ih (child_active edge)
    refine ⟨x,allowed,?_⟩
    intro a off c cut walk
    cases walk with
    | nil => exact outside cut
    | cons _ e rest =>
      cases consumer_unique (starCuts_unit D i ai outside) edge _ e
      exact block a off c cut rest


theorem GuardBeforeSet.mark {G : Finset Var} {i : Fin t.length}
    (p : GuardBeforeSet D G i) (ai : i∈D.nodes) :
    ∃ m x, x∈G ∧ FalsePath.Forced (validSlotUse D) i m ∧
      (({x} : Finset Var),false)∈line (t:=t) m := by
  induction p with
  | @hit i neg =>
    obtain ⟨x,hx,nx⟩ := neg
    exact ⟨i,x,hx,.done _,nx⟩
  | @next i j outside edge tail ih =>
    obtain ⟨m,x,hx,path,nx⟩ := ih (child_active edge)
    exact ⟨m,x,hx,.step edge (consumer_unique (starCuts_unit D i ai outside) edge) path,nx⟩

end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem trace_grant_sets (unique : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C)
    (tight : (∑ j∈cuts D,(cost isCollision (markedAt D Astra178.edges j)+
      bare (markedAt D Astra178.edges j)))≤16+∑ j∈cuts D,unmarkedPortals (markedAt D Astra178.edges j)) :
    ∃ (X : Finset Var) (G : LinClause Var → Finset Var),
      (∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X) ∧
      (∀ H,G H⊆X) ∧ (∀ A B,A≠B → Disjoint (G A) (G B)) ∧
      ∀ H j,j∈cuts D → residual H (G H) (markedAt D Astra178.edges j)≤
        targetWaste H (markedAt D Astra178.edges j) := by
  classical
  let ts := (cuts D).toList.map (markedAt D Astra178.edges)
  have good : ∀ p∈ts,legal raw Astra178.edges p ∧ forced raw p := by
    intro p pm
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp pm
    exact full_good D _ unique j (starCuts_active D (Finset.mem_toList.mp jm))
  have eocc (E : Finset Var) (m : E∈Astra178.edges) := occ (edgeClause E)
    (edges_sub_raw (Finset.mem_image.mpr ⟨E,m,rfl⟩))
  have all (w : Crit) : ∃ p∈ts,critEdge w∈MarkedCover.edges p := by
    obtain ⟨j,jm,em⟩ := all_edges_somewhere D Astra178.edges unique eocc _ (crit_edge_mem_edges w)
    exact ⟨_,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr jm,rfl⟩,em⟩
  have le : (ts.map fun p => cost isCollision p+bare p).sum≤16+(ts.map unmarkedPortals).sum := by
    simp only [ts,List.map_map,Function.comp_def,sum_list_nodes]
    exact tight
  obtain ⟨X,G,holes,inside,disjoint,control⟩ := saturated_forest ts good all le
  exact ⟨X,G,holes,inside,disjoint,fun H j m =>
    control H _ (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr m,rfl⟩)⟩

end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open Restriction GadgetTree RowGadget

private def classOf (g : GridRows) (b : Fin 5) : Fin 3 :=
  if b=g.spare₁ then 1 else if b=g.spare₂ then 2 else 0

private def safeSpot (c : Fin 3) (h : Fin 4) : Prop :=
  if h=2 then c≠1 else if h=3 then c≠2 else c≠0

private instance (c : Fin 3) (h : Fin 4) : Decidable (safeSpot c h) := by
  unfold safeSpot
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem spare_diff (g : GridRows) (b : Fin 3) :
    g.row b≠g.spare₁ ∧ g.row b≠g.spare₂ := by
  have table : ∀ a b c u v : Fin 5,
      (∀ w,w=a ∨ w=b ∨ w=c ∨ w=u ∨ w=v) →
      ((a≠u ∧ a≠v) ∧ (b≠u ∧ b≠v) ∧ (c≠u ∧ c≠v)) := by decide
  have avoid := table (g.row 0) (g.row 1) (g.row 2) g.spare₁ g.spare₂ (by
    intro w
    rcases g.cover w with ⟨k,e⟩|e|e
    · fin_cases k
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e))))
  fin_cases b
  · exact avoid.1
  · exact avoid.2.1
  · exact avoid.2.2

private theorem safe_zero (g : GridRows) (sp : g.spare₁≠g.spare₂)
    (f : Equiv.Perm (Fin 4)) (p : Point) (x : Var)
    (yes : safeSpot (classOf g x.1) (f x.2)) : board g f p x=false := by
  have a := spare_diff g p.1
  have b := spare_diff g p.2
  have au := Ne.symm a.1
  have av := Ne.symm a.2
  have bu := Ne.symm b.1
  have bv := Ne.symm b.2
  have which : f x.2=0 ∨ f x.2=1 ∨ f x.2=2 ∨ f x.2=3 := by omega
  rcases which with h|h|h|h <;>
    by_cases u : x.1=g.spare₁ <;> by_cases v : x.1=g.spare₂ <;>
    simp_all [board,assignment,classOf,safeSpot]

theorem board_avoids_any_pair (g : GridRows) (sp : g.spare₁≠g.spare₂) (x y : Var) :
    ∃ f : Equiv.Perm (Fin 4),∀ p,board g f p x=false ∧ board g f p y=false := by
  by_cases same : x.2=y.2
  · have both : ∀ a b : Fin 3,∃ h : Fin 4,safeSpot a h ∧ safeSpot b h := by decide
    obtain ⟨h,xa,ya⟩ := both (classOf g x.1) (classOf g y.1)
    let f := Equiv.swap x.2 h
    have fx : f x.2=h := Equiv.swap_apply_left _ _
    have fy : f y.2=h := same ▸ fx
    exact ⟨f,fun p => ⟨safe_zero g sp f p x (fx.symm ▸ xa),safe_zero g sp f p y (fy.symm ▸ ya)⟩⟩
  · have apart : ∀ a b : Fin 3,∃ h k : Fin 4,h≠k ∧ safeSpot a h ∧ safeSpot b k := by decide
    obtain ⟨h,k,ne,xa,ya⟩ := apart (classOf g x.1) (classOf g y.1)
    let s := Equiv.swap x.2 h
    have hx : s x.2=h := Equiv.swap_apply_left _ _
    have hy : s y.2≠h := fun e => same (s.injective (hx.trans e.symm))
    let f := s.trans (Equiv.swap (s y.2) k)
    have fx : f x.2=h := by simp [f,hx,Equiv.swap_apply_def,Ne.symm hy,ne]
    have fy : f y.2=k := Equiv.swap_apply_left _ _
    exact ⟨f,fun p => ⟨safe_zero g sp f p x (fx.symm ▸ xa),safe_zero g sp f p y (fy.symm ▸ ya)⟩⟩

end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MultiCut MultiCutTree RowGadget Restriction GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)
private theorem mapColoredWalk {α : Type} {R S : α → α → Prop} {b : α → Prop} {s h : α}
    (p : FalsePath.Walk R b s h) (sub : ∀ {x y},R x y → S x y) : FalsePath.Walk S b s h := by
  induction p with
  | nil q => exact .nil q
  | cons q e tail ih => exact .cons q (sub e) ih

theorem guarded_owner_colored (nd : (t.map Action.output).Nodup) (src h : Fin t.length)
    (bird : Fin 5) (ax : t[src.val]=.ax (linOfClause (pigeon bird)))
    (sh : h∈sharedNodes D) (R : Fin t.length → Fin t.length → Prop)
    (sub : ∀ {i j},R i j → validSlotUse D i j) (past : FalsePath.Forced R src h)
    (eligible : (Var → Bool) → Prop)
    (colors : Finset Var) (avoid : ∀ S : Finset Var, S⊆colors → S.card≤D.outdegree h → ∃ a,privateAt raw (linOfClause (pigeon bird)) a ∧
      eligible a ∧ ∀ x∈S,a x=false)
    (keep : ∀ a : Var → Bool,eligible a →
      ∀ {i j},validSlotUse D i j →
      FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root → R i j)
    (allGuarded : ∀ j,validSlotUse D h j → ∃ m x, x∈colors ∧ FalsePath.Forced (validSlotUse D) j m ∧ (({x} : Finset Var),false)∈line (t:=t) m) :
    False := by
  classical
  let slots := D.slotSet.filter (fun p => D.slotTarget p=h)
  have used (p : {p // p∈slots}) : validSlotUse D h p.val.1 :=
    ⟨p.val.2,(Finset.mem_filter.mp p.property).1,(Finset.mem_filter.mp p.property).2⟩
  have chooseGuard (p : {p // p∈slots}) : ∃ (m : Fin t.length) (x : Var),
      x∈colors ∧ FalsePath.Forced (validSlotUse D) p.val.1 m ∧ (({x} : Finset Var),false)∈line (t:=t) m := by
    obtain ⟨m,x,col,path,neg⟩ := allGuarded _ (used p)
    exact ⟨m,x,col,path,neg⟩
  choose m x col paths contains using chooseGuard
  let B := slots.attach.image x
  have bc : B.card≤D.outdegree h := by
    have n := Finset.card_image_le (s:=slots.attach) (f:=x)
    simpa [B,slots,TraceDAG.outdegree] using n
  obtain ⟨a,priv,domain,off⟩ := avoid B (by
    intro v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact col p) bc
  have w := actual_private_walk D src (linOfClause (pigeon bird))
    (fun j _ => unique_axiom_occurrence nd src _ ax j) a priv
  have lifted : FalsePath.Walk R (fun i => ¬LinClauseSat a (line (t:=t) i)) src D.root := lift_bad D a w (fun {_ _} e tail => keep a domain e tail)
  have tail := guarded_suffix (b:=fun i => ¬LinClauseSat a (line (t:=t) i)) past lifted (fun j e => root_sink D j (sub e))
  cases tail with
  | nil =>
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp sh).1).1 rfl
  | cons _ e rest =>
    obtain ⟨s,slot,eq⟩ := sub e
    let p : {p // p∈slots} := ⟨(_,s),Finset.mem_filter.mpr ⟨slot,eq⟩⟩
    have bad := FalsePath.forced_mark_is_bad (bad:=fun i => ¬LinClauseSat a (line (t:=t) i)) (paths p) (mapColoredWalk rest sub) (root_sink D)
    have which : x p∈B := Finset.mem_image.mpr ⟨p,Finset.mem_attach ..,rfl⟩
    have falseX := off (x p) which
    exact bad ⟨_,contains p,by simp [LinEqSat,Finset.filter_singleton,falseX]⟩



end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.MarkedCover.FourGuards
open PEqualNP.ProofComplexity

def skewCells (a b : Var) : Prop := a.1≠b.1 ∧ a.2≠b.2

theorem rook_clique (S : Finset Var) (u : Var) (hu : u∈S)
    (no : ∀ a∈S,∀ b∈S,¬skewCells a b) :
    (∀ a∈S,a.1=u.1) ∨ (∀ a∈S,a.2=u.2) := by
  classical
  by_cases first : ∀ a∈S,a.1=u.1
  · exact Or.inl first
  push_neg at first
  obtain ⟨v,hv,vn⟩ := first
  have vh : v.2=u.2 := by by_contra bad; exact no v hv u hu ⟨vn,bad⟩
  right
  intro a ha
  by_contra h
  have ar : a.1=u.1 := by by_contra bad; exact no a ha u hu ⟨bad,h⟩
  exact no a ha v hv ⟨fun e => vn (e.symm.trans ar),fun e => h (e.trans vh)⟩

theorem avoids_four_with_skew (k : Fin 5) (S : Finset Var) (small : S.card≤4)
    (x y : Var) (hx : x∈S) (hy : y∈S) (sk : skewCells x y) :
    ∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ ∀ v∈S,a v=false := by
  classical
  have ne : x≠y := fun e => sk.1 (congrArg Prod.fst e)
  let T := (S.erase x).erase y
  have ys : y∈S.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have cap : T.card≤2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem ys,Finset.card_erase_of_mem hx]
    omega
  obtain ⟨a,priv,⟨offx,offy⟩,off⟩ :=
    OwnerFork.Pinned.private_pair_plus_two k x y sk.1 sk.2 T cap
  refine ⟨a,priv,?_⟩
  intro v hv
  by_cases vx : v=x
  · simpa only [vx] using offx
  by_cases vy : v=y
  · simpa only [vy] using offy
  exact off v (Finset.mem_erase.mpr ⟨vy,Finset.mem_erase.mpr ⟨vx,hv⟩⟩)

theorem four_blocker_is_full_line (k : Fin 5) (S : Finset Var) (small : S.card≤4)
    (u : Var) (m : u∈S)
    (block : ¬∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ ∀ v∈S,a v=false) :
    S.card=4 ∧ ((∀ a∈S,a.1=u.1) ∨ (∀ a∈S,a.2=u.2)) := by
  refine ⟨?_,rook_clique S u m (fun x hx y hy s => block (avoids_four_with_skew k S small x y hx hy s))⟩
  by_contra n
  exact block (ThreeExit.row_avoids_set k S (by omega))

end PEqualNP.Outside.Astra178.MarkedCover.FourGuards
namespace PEqualNP.Outside.Astra178.MarkedCover.FourGuards
open PEqualNP.ProofComplexity

theorem lines_at_most_four (X : Finset Var) (missing : ∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X)
    (S : Finset Var) (sub : S⊆X) (u : Var)
    (same : (∀ a∈S,a.1=u.1) ∨ (∀ a∈S,a.2=u.2)) : S.card≤4 := by
  classical
  rcases same with row|hole
  · let f := fun a : Var => a.2
    have inj : Set.InjOn f (S : Set Var) := by
      intro a ha b hb e
      exact Prod.ext ((row a ha).trans (row b hb).symm) e
    rw [←Finset.card_image_of_injOn inj]
    simpa using (Finset.card_le_univ (S.image f))
  · obtain ⟨b,absent⟩ := missing u.2
    let f := fun a : Var => a.1
    have inj : Set.InjOn f (S : Set Var) := by
      intro a ha c hc e
      exact Prod.ext e ((hole a ha).trans (hole c hc).symm)
    have subset : S.image f ⊆ (Finset.univ : Finset (Fin 5)).erase b := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      intro eq
      have same : a=(b,u.2) := Prod.ext eq (hole a ha)
      exact absent (same ▸ sub ha)
    rw [←Finset.card_image_of_injOn inj]
    simpa using Finset.card_le_card subset

theorem outside_collinear_forces_private (k : Fin 5) (X S : Finset Var)
    (missing : ∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X) (inside : S⊆X) (small : S.card≤4)
    (u : Var) (hu : u∈S) (z : Var) (zx : z∈X) (outside : z∉S)
    (covers : ((∀ a∈S,a.1=u.1) → z.1=u.1) ∧ ((∀ a∈S,a.2=u.2) → z.2=u.2)) :
    ∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ ∀ v∈S,a v=false := by
  classical
  by_contra blocked
  obtain ⟨four,same⟩ := four_blocker_is_full_line k S small u hu blocked
  have plus : (insert z S)⊆X := Finset.insert_subset zx inside
  have bound := lines_at_most_four X missing (insert z S) plus u (by
    rcases same with row|hole
    · left
      intro a m
      rcases Finset.mem_insert.mp m with rfl|t
      · exact covers.1 row
      · exact row a t
    · right
      intro a m
      rcases Finset.mem_insert.mp m with rfl|t
      · exact covers.2 hole
      · exact hole a t)
  simp [outside,four] at bound

end PEqualNP.Outside.Astra178.MarkedCover.FourGuards
namespace PEqualNP.Outside.Astra178.MarkedCover.FourGuards
open PEqualNP.ProofComplexity

def pairWorks (X : Finset Var) (x y z : Var) : Prop :=
  ∀ k : Fin 5,∀ B : Finset Var,B⊆X → z∉B → B.card≤2 →
    ∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ (a x=false ∧ a y=false) ∧ ∀ v∈B,a v=false

private theorem works_of_skew (X : Finset Var) (x y z : Var) (sk : skewCells x y) :
    pairWorks X x y z := fun k B _ _ => OwnerFork.Pinned.private_pair_plus_two k x y sk.1 sk.2 B

theorem three_centers_choice (X : Finset Var) (missing : ∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X)
    (x y z : Var) (xm : x∈X) (ym : y∈X) (zm : z∈X)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    pairWorks X x y z ∨ pairWorks X x z y ∨ pairWorks X y z x := by
  classical
  by_cases s₁ : skewCells x y
  · exact Or.inl (works_of_skew _ _ _ _ s₁)
  by_cases s₂ : skewCells x z
  · exact Or.inr (Or.inl (works_of_skew _ _ _ _ s₂))
  by_cases s₃ : skewCells y z
  · exact Or.inr (Or.inr (works_of_skew _ _ _ _ s₃))
  left
  intro k B sub out small
  let S := insert x (insert y B)
  have cap := Finset.card_insert_le x (insert y B)
  have cap' := Finset.card_insert_le y B
  have xin : x∈S := Finset.mem_insert_self ..
  have yin : y∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have outside : z∉S := by simp [S,Ne.symm xz,Ne.symm yz,out]
  have avoid := outside_collinear_forces_private k X S missing
    (Finset.insert_subset xm (Finset.insert_subset ym sub)) (by dsimp only [S]; omega)
    x xin z zm outside (by
      constructor
      · intro same
        have a := same y yin
        have b : y.2≠x.2 := fun eq => xy (Prod.ext a eq).symm
        by_contra bad
        have c : x.2=z.2 := by by_contra! d; exact s₂ ⟨Ne.symm bad,d⟩
        exact s₃ ⟨fun e => bad (e.symm.trans a),fun e => b (e.trans c.symm)⟩
      · intro same
        have a := same y yin
        have b : y.1≠x.1 := fun eq => xy (Prod.ext eq a).symm
        by_contra bad
        have c : x.1=z.1 := by by_contra! d; exact s₂ ⟨d,Ne.symm bad⟩
        exact s₃ ⟨fun e => b (e.trans c.symm),fun e => bad (e.symm.trans a)⟩)
  obtain ⟨a,priv,off⟩ := avoid
  exact ⟨a,priv,⟨off x xin,off y yin⟩,fun v m => off v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))⟩

end PEqualNP.Outside.Astra178.MarkedCover.FourGuards
namespace PEqualNP.Outside.Astra178.MarkedCover.FourGuards
open PEqualNP.ProofComplexity

def twoLines (u : Var) (S : Finset Var) : Prop :=
  (∀ a∈S,a.1=u.1) ∨ (∀ a∈S,a.2=u.2)

private theorem union_lines (B : Finset Var) (x y u v : Var)
    (um : u∈B) (vm : v∈B) (diff : u≠v)
    (first : twoLines u (insert x B)) (second : twoLines u (insert y B)) :
    twoLines u (insert x (insert y B)) := by
  have vx : v∈insert x B := Finset.mem_insert_of_mem vm
  have vy : v∈insert y B := Finset.mem_insert_of_mem vm
  rcases first with xr|xh <;> rcases second with yr|yh
  · left
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact xr _ (Finset.mem_insert_self ..)
    · exact yr _ m
  · exact (diff (Prod.ext (xr v vx) (yh v vy)).symm).elim
  · exact (diff (Prod.ext (yr v vy) (xh v vx)).symm).elim
  · right
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact xh _ (Finset.mem_insert_self ..)
    · exact yh _ m

theorem three_guards_one_pin (X B : Finset Var) (missing : ∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X)
    (sub : B⊆X) (small : B.card≤3) (x y : Var) (xy : x≠y)
    (xm : x∈X) (ym : y∈X) (xo : x∉B) (yo : y∉B) :
    (∀ k : Fin 5,∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ a x=false ∧ ∀ v∈B,a v=false) ∨
    (∀ k : Fin 5,∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ a y=false ∧ ∀ v∈B,a v=false) := by
  classical
  by_contra bad
  have fail (z : Var) (no : ¬∀ k : Fin 5,∃ a,privateAt raw (linOfClause (pigeon k)) a ∧
      a z=false ∧ ∀ v∈B,a v=false) :
      ∃ k : Fin 5,¬∃ a,privateAt raw (linOfClause (pigeon k)) a ∧ ∀ v∈insert z B,a v=false := by
    apply Classical.byContradiction
    intro none
    apply no
    intro k
    have existsA := not_not.mp (fun n => none ⟨k,n⟩)
    obtain ⟨a,priv,off⟩ := existsA
    exact ⟨a,priv,off _ (Finset.mem_insert_self ..),fun v m => off v (Finset.mem_insert_of_mem m)⟩
  obtain ⟨kx,noX⟩ := fail x (fun yes => bad (Or.inl yes))
  obtain ⟨ky,noY⟩ := fail y (fun yes => bad (Or.inr yes))
  have size : B.card=3 := by
    by_contra n
    exact noX (ThreeExit.row_avoids_set kx _ (by rw [Finset.card_insert_of_notMem xo]; omega))
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (show 1<B.card by omega)
  obtain ⟨_,lx⟩ := four_blocker_is_full_line kx _ (by rw [Finset.card_insert_of_notMem xo]; omega)
    u (Finset.mem_insert_of_mem um) noX
  obtain ⟨_,ly⟩ := four_blocker_is_full_line ky _ (by rw [Finset.card_insert_of_notMem yo]; omega)
    u (Finset.mem_insert_of_mem um) noY
  have bound := lines_at_most_four X missing _ (Finset.insert_subset xm (Finset.insert_subset ym sub)) u
    (union_lines B x y u v um vm uv lx ly)
  simp [xy,xo,yo,size] at bound

end PEqualNP.Outside.Astra178.MarkedCover.FourGuards
namespace PEqualNP.Outside.Astra178.OwnerFork.Pinned
open PEqualNP.ProofComplexity MarkedCover MarkedCover.TwoExit MarkedCover.FourGuards MultiCut MultiCutTree Restriction GadgetTree

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem two_colored_funded_exits (nd : (t.map Action.output).Nodup)
    (src : Fin 5 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause k))
    (h₁ z₁ h₂ z₂ last : Fin t.length) (cut : last∈cuts D)
    (d₁ : D.outdegree h₁=2) (d₂ : D.outdegree h₂=2)
    (first : validSlotUse D h₁ z₁) (second : validSlotUse D h₂ z₂)
    (X : Finset Var) (x y z : Var) (fit : pairWorks X x y z)
    (bx : ∀ a : Var → Bool,a x=false → ∀ c∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) z₁ c)
    (by' : ∀ a : Var → Bool,a y=false → ∀ c∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) z₂ c)
    (free : ∀ c∈sharedNodes D,c≠h₁ → c≠h₂ → c≠last →
      D.outdegree c=2 ∧ (line (t:=t) c∈Astra178.edges.image edgeClause ∨
        ∃ G : Finset Var,G⊆X ∧ z∉G ∧ ∀ j,validSlotUse D c j →
          ∃ m v,v∈G ∧ FalsePath.Forced (validSlotUse D) j m ∧ (({v} : Finset Var),false)∈line (t:=t) m)) : False := by
  classical
  let P (a : Var → Bool) := a x=false ∧ a y=false
  let R (i j : Fin t.length) := allowed D h₁ z₁ i j ∧ allowed D h₂ z₂ i j
  have sub {i j} (e : R i j) := e.1.1
  have keep (a : Var → Bool) (yes : P a) {c} (cc : c∈cuts D) {i j}
      (e : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D)
        (fun n => ¬LinClauseSat a (line (t:=t) n)) j c) : R i j := by
    refine ⟨⟨e,?_⟩,⟨e,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact bx a yes.1 c cc w
    · rintro ⟨_,rfl⟩
      exact by' a yes.2 c cc w
  have privateAll (k : Fin 5) : ∃ a,privateAt raw (rowClause k) a ∧ P a := by
    obtain ⟨a,h,p,_⟩ := fit k ∅ (by simp) (by simp) (by simp)
    exact ⟨a,h,p⟩
  obtain ⟨k,c,l,r,notLast,path,el,er,ne⟩ := needs_second_fork D nd src ax last cut P privateAll
    (fun g diff => board_avoids_any_pair g diff x y) R sub keep
  have sh := fork_shared D (sub el) (sub er) ne
  have hn₁ := fork_ne_blocked D d₁ first el.1 er.1 ne
  have hn₂ := fork_ne_blocked D d₂ second el.2 er.2 ne
  obtain ⟨deg,coll|colored⟩ := free c sh hn₁ hn₂ notLast
  · obtain ⟨E,em,eq⟩ := Finset.mem_image.mp coll
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp em
    obtain ⟨u,m⟩ := Finset.card_pos.mp (show 0<(critEdge w).card by rw [crit_edge_card]; decide)
    obtain ⟨a,priv,ox,oy,ou⟩ := MarkedCover.ThreeExit.row_avoids_three k x y u
    have walk := actual_private_walk D (src k) (rowClause k)
      (fun j _ => unique_axiom_occurrence nd (src k) _ (ax k) j) a priv
    have restricted : FalsePath.Walk R (fun n => ¬LinClauseSat a (line (t:=t) n)) (src k) D.root :=
      lift_bad D a walk (fun {_ _} e tail => keep a ⟨ox,oy⟩ (Finset.mem_insert_self ..) e tail)
    have bad := FalsePath.forced_mark_is_bad (bad:=fun n => ¬LinClauseSat a (line (t:=t) n))
      path restricted (fun j e => root_sink D j (sub e))
    apply bad
    rw [←eq]
    exact ⟨(({u} : Finset Var),false),Finset.mem_image.mpr ⟨u,m,rfl⟩,by
      simp [LinEqSat,Finset.filter_singleton,ou]⟩
  · obtain ⟨G,subset,out,guard⟩ := colored
    apply guarded_owner_colored D nd (src k) c k (ax k) sh R sub path P G _
      (fun a yes => keep a yes (Finset.mem_insert_self ..)) guard
    intro B sb card
    exact fit k B (sb.trans subset) (fun h => out (sb h)) (deg ▸ card)

end PEqualNP.Outside.Astra178.OwnerFork.Pinned
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit MultiCut MultiCutTree
  MultiCutTree.OwnerInventory MultiCutTree.RowOwners OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem third_paid_from_guard (nd : (t.map Action.output).Nodup)
    (src : Fin 5 → Fin t.length) (ax : ∀ k,t[(src k).val]=.ax (rowClause k))
    (h z last : Fin t.length) (lastCut : last∈cuts D)
    (degree : D.outdegree h=2) (used : validSlotUse D h z) (pin : Var)
    (blocks : ∀ a : Var → Bool,a pin=false → ∀ c∈cuts D,
      ¬FalsePath.Walk (validSlotUse D) (fun n => ¬LinClauseSat a (line (t:=t) n)) z c) :
    ∃ c∈sharedNodes D,c≠h ∧ c≠last ∧ line (t:=t) c∉Astra178.edges.image edgeClause ∧ 0<paid D c := by
  classical
  let P := fun a : Var→Bool => a pin=false
  let R := allowed D h z
  have sub {i j} (e : R i j) := e.1
  have keep (a : Var → Bool) (off : P a) {v} (cut : v∈cuts D) {i j}
      (e : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D)
        (fun n => ¬LinClauseSat a (line (t:=t) n)) j v) : R i j := by
    refine ⟨e,?_⟩
    rintro ⟨_,rfl⟩
    exact blocks a off v cut w
  have priv (k : Fin 5) : ∃ a,privateAt raw (rowClause k) a ∧ P a := by
    obtain ⟨a,m,off⟩ := row_avoids_set k {pin} (by simp)
    exact ⟨a,m,off pin (by simp)⟩
  obtain ⟨k,c,l,r,cl,path,el,er,lr⟩ := needs_second_fork D nd src ax last lastCut P priv
    (fun g diff => perm_for_pin g diff pin) R sub keep
  have sh := fork_shared D (sub el) (sub er) lr
  have ch := fork_ne_blocked D degree used el er lr
  have rootCut : D.root∈cuts D := Finset.mem_insert_self ..
  have keep' (a : Var → Bool) (off : ∀ x∈({pin} : Finset Var),a x=false)
      {i j} (e : validSlotUse D i j) (w : FalsePath.Walk (validSlotUse D)
        (fun n => ¬LinClauseSat a (line (t:=t) n)) j D.root) : R i j :=
    keep a (off pin (by simp)) rootCut e w
  refine ⟨c,sh,ch,cl,collision_owner_impossible D nd (src k) c k (ax k) R sub path {pin}
      (by simp) (fun _ off {_ _} e w => keep' _ off e w),?_⟩
  by_contra! zero
  unfold paid at zero
  have deg := (Finset.mem_filter.mp sh).2
  apply free_owner_impossible D nd (src k) c k (ax k) sh R sub path {pin} (by simp)
    (by simp; omega) (fun _ off {_ _} e w => keep' _ off e w)
  intro i m
  have n := Finset.single_le_sum (f:=fun v => targetWaste (line (t:=t) c) (markedAt D Astra178.edges v))
    (fun _ _ => Nat.zero_le _) m
  omega

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit MultiCut MultiCutTree
  MultiCutTree.OwnerInventory MultiCutTree.RowOwners OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem owner_funded (nd : (t.map Action.output).Nodup) (k : Fin 5) (s h : Fin t.length)
    (ax : t[s.val]=.ax (rowClause k)) (path : ToCut D s h) (sh : h∈sharedNodes D) :
    line (t:=t) h∉Astra178.edges.image edgeClause ∧ 1≤paid D h ∧
      (paid D h=1 → D.outdegree h=2 ∧ ∃ z,validSlotUse D h z ∧ ∃ x : Var,∀ a : Var → Bool,
        a x=false → ∀ c∈cuts D,¬FalsePath.Walk (validSlotUse D)
          (fun n => ¬LinClauseSat a (line (t:=t) n)) z c) := by
  classical
  have nonraw := collision_owner_impossible D nd s h k ax (validSlotUse D)
    (fun {_ _} e => e) path.forced ∅ (by simp) (fun _ _ {_ _} e _ => e)
  have above := (Finset.mem_filter.mp sh).2
  have n (c) (m : c∈cuts D) := Finset.single_le_sum
    (f:=fun v => targetWaste (line (t:=t) h) (markedAt D Astra178.edges v)) (fun _ _ => Nat.zero_le _) m
  have forbid (deg : D.outdegree h≤3) (sum0 :
      (∑ c∈cuts D,targetWaste (line (t:=t) h) (markedAt D Astra178.edges c))=0) : False := by
    apply free_owner_impossible D nd s h k ax sh (validSlotUse D) (fun {_ _} e => e) path.forced ∅
      (by simp) (by simpa using deg) (fun _ _ {_ _} e _ => e)
    intro c m
    have low := n c m
    omega
  refine ⟨nonraw,?_,?_⟩
  · by_contra! tiny
    unfold paid at tiny
    exact forbid (by omega) (by omega)
  · intro one
    unfold paid at one
    have two : D.outdegree h=2 := by
      by_contra wrong
      exact forbid (by omega) (by omega)
    have pair (E : Finset Var) (m : E∈Astra178.edges) : E.card=2 := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
      exact crit_edge_card w
    obtain ⟨z,used,g⟩ := OpenFlow.guarded_exit D Astra178.edges nd pair h path.end_is_cut nonraw (by omega)
    have active : z∈D.nodes := by
      obtain ⟨slot,sm,_⟩ := used
      exact (show z∈D.nodes ∧ slot∈t[z.val].validSlots by simpa [TraceDAG.slotSet] using sm).1
    exact ⟨two,z,used,g.blocks active⟩

theorem three_nonraw_producers (nd : (t.map Action.output).Nodup) (cap : slack D≤3)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) :
    ∃ b d e : Fin t.length,b∈sharedNodes D ∧ d∈sharedNodes D ∧ e∈sharedNodes D ∧
      b≠d ∧ e≠b ∧ e≠d ∧
      (line (t:=t) b∉Astra178.edges.image edgeClause ∧ 0<paid D b ∧ (paid D b=1 → D.outdegree b=2)) ∧
      (line (t:=t) d∉Astra178.edges.image edgeClause ∧ 0<paid D d ∧ (paid D d=1 → D.outdegree d=2)) ∧
      (line (t:=t) e∉Astra178.edges.image edgeClause ∧ 0<paid D e) := by
  classical
  obtain ⟨src,owner,b,d,ax,owns,sb,sd,bd⟩ := two_owners D nd occ
  obtain ⟨nb,bp,bg⟩ := owner_funded D nd b _ _ (ax b) (owns b) sb
  obtain ⟨nd',dp,dg⟩ := owner_funded D nd d _ _ (ax d) (owns d) sd
  have active (j : Fin t.length) (m : j∈sharedNodes D) := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have pay := inventory D nd {owner b,owner d} (by
    intro i m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact active _ sb
    · exact (Finset.mem_singleton.mp m).symm ▸ active _ sd)
  simp [bd] at pay
  have third : ∃ c∈sharedNodes D,c≠owner b ∧ c≠owner d ∧
      line (t:=t) c∉Astra178.edges.image edgeClause ∧ 0<paid D c := by
    by_cases cheap : paid D (owner b)=1
    · obtain ⟨two,z,use,x,block⟩ := bg cheap
      exact third_paid_from_guard D nd src ax _ z _ (owns d).end_is_cut two use x block
    · obtain ⟨two,z,use,x,block⟩ := dg (by omega)
      obtain ⟨c,sh,a,b,nonraw,cost⟩ := third_paid_from_guard D nd src ax _ z _ (owns b).end_is_cut two use x block
      exact ⟨c,sh,b,a,nonraw,cost⟩
  obtain ⟨e,se,eb,ed,ne,ep⟩ := third
  exact ⟨_,_,_,sb,sd,se,bd,eb,ed,⟨nb,bp,fun h => (bg h).1⟩,⟨nd',dp,fun h => (dg h).1⟩,ne,ep⟩

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
open PEqualNP.ProofComplexity MarkedCover MarkedCover.Grants MultiCut OwnerInventory
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

def certified (G : Fin t.length → Finset Var) (c : Fin t.length) : Prop :=
  ∀ j,validSlotUse D c j → ∃ m x,x∈G c ∧ FalsePath.Forced (validSlotUse D) j m ∧
    (({x} : Finset Var),false)∈line (t:=t) m

structure PinExit (D : TraceDAG ht) (G : Fin t.length → Finset Var) (c : Fin t.length) where
  node : Fin t.length
  cell : Var
  member : cell∈G c
  use : validSlotUse D c node
  degree : D.outdegree c=2
  blocks : ∀ a : Var→Bool,a cell=false → ∀ j∈cuts D,
    ¬FalsePath.Walk (validSlotUse D) (fun i => ¬LinClauseSat a (line (t:=t) i)) node j

structure PaidAssignment (D : TraceDAG ht) (X : Finset Var) (G : Fin t.length → Finset Var) : Prop where
  inside : ∀ c,G c⊆X
  disjoint : ∀ {u v},u≠v → Disjoint (G u) (G v)
  missing : ∀ h : Fin 4,∃ b : Fin 5,(b,h)∉X
  pin : ∀ c∈sharedNodes D,line (t:=t) c∉Astra178.edges.image edgeClause →
    paid D c=1 → D.outdegree c=2 → Nonempty (PinExit D G c)
  guards : ∀ c∈sharedNodes D,line (t:=t) c∉Astra178.edges.image edgeClause →
    paid D c=D.outdegree c-2 → certified D G c

theorem certified_paid_assignment (nd : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C)
    (tight : (∑ j∈cuts D,(cost isCollision (markedAt D Astra178.edges j)+bare (markedAt D Astra178.edges j)))≤
      16+∑ j∈cuts D,unmarkedPortals (markedAt D Astra178.edges j)) :
    ∃ X G,PaidAssignment D X G := by
  classical
  obtain ⟨X,G,miss,subset,disjoint,control⟩ := trace_grant_sets D nd occ tight
  let gs (i : Fin t.length) := G (line (t:=t) i)
  have inj : Function.Injective (fun i : Fin t.length => line (t:=t) i) := by
    intro a b eq
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi:=by simpa using a.isLt) (hj:=by simpa using b.isLt)).mp
    simpa only [line,List.getElem_map] using eq
  have two (E : Finset Var) (m : E∈Astra178.edges) : E.card=2 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    exact crit_edge_card w
  have act {c j} (e : validSlotUse D c j) : j∈D.nodes := by
    obtain ⟨s,sm,_⟩ := e
    exact (show j∈D.nodes ∧ s∈t[j.val].validSlots by simpa [TraceDAG.slotSet] using sm).1
  refine ⟨X,gs,⟨fun i => subset _,fun h => disjoint _ _ (fun e => h (inj e)),miss,?_,?_⟩⟩
  · intro c shared nonraw fee degree
    have total := Finset.sum_le_sum (fun j (m : j∈cuts D) => control (line (t:=t) c) j m)
    unfold paid at fee
    obtain ⟨j,uj,p⟩ := some_guarded D Astra178.edges (gs c) nd two c
      (Finset.mem_insert_of_mem shared) nonraw (by dsimp [gs]; omega)
    obtain ⟨x,xm,b⟩ := p.blocks (act uj)
    exact ⟨⟨j,x,xm,uj,degree,b⟩⟩
  · intro c shared nonraw fee j use
    have zero (v) (hv : v∈cuts D) :
        residual (line (t:=t) c) (gs c) (markedAt D Astra178.edges v)=0 := by
      have l := control (line (t:=t) c) v hv
      have b := Finset.single_le_sum
        (f:=fun i => targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)) (fun _ _ => Nat.zero_le _) hv
      unfold paid at fee
      dsimp [gs]
      omega
    exact (all_guarded D Astra178.edges (gs c) nd two c (Finset.mem_insert_of_mem shared) nonraw zero j use).mark (act use)

end PEqualNP.Outside.Astra178.MultiCutTree.GrantFlow
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MarkedCover.FourGuards MultiCut MultiCutTree
  MultiCutTree.OwnerInventory MultiCutTree.GrantFlow OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem cheap_exit_triple {X G} (plan : PaidAssignment D X G)
    (nd : (t.map Action.output).Nodup) (src : Fin 5→Fin t.length)
    (ax : ∀ k,t[(src k).val]=.ax (rowClause k)) {b d e : Fin t.length}
    (bc : b∈cuts D) (dc : d∈cuts D) (ec : e∈cuts D)
    (bd : b≠d) (be : b≠e) (de : d≠e)
    (pb : PinExit D G b) (pd : PinExit D G d) (pe : PinExit D G e)
    (free : ∀ c∈sharedNodes D,c≠b → c≠d → c≠e → paid D c=0) : False := by
  classical
  have diff {u v : Fin t.length} (pu : PinExit D G u) (pv : PinExit D G v) (ne : u≠v) :
      pu.cell≠pv.cell := by
    intro eq
    exact Finset.disjoint_left.mp (plan.disjoint ne) pu.member (eq.symm ▸ pv.member)
  have run {h₁ h₂ h₃ : Fin t.length} (p₁ : PinExit D G h₁) (p₂ : PinExit D G h₂)
      (p₃ : PinExit D G h₃) (cut : h₃∈cuts D) (fit : pairWorks X p₁.cell p₂.cell p₃.cell)
      (others : ∀ c∈sharedNodes D,c≠h₁ → c≠h₂ → c≠h₃ → paid D c=0) : False := by
    apply two_colored_funded_exits D nd src ax h₁ p₁.node h₂ p₂.node h₃ cut
      p₁.degree p₂.degree p₁.use p₂.use X p₁.cell p₂.cell p₃.cell fit p₁.blocks p₂.blocks
    intro c shared c₁ c₂ c₃
    have zero := others c shared c₁ c₂ c₃
    have greater := (Finset.mem_filter.mp shared).2
    have degree : D.outdegree c=2 := by unfold paid at zero; omega
    refine ⟨degree,?_⟩
    by_cases rawEdge : line (t:=t) c∈Astra178.edges.image edgeClause
    · exact Or.inl rawEdge
    right
    refine ⟨G c,plan.inside c,fun m => Finset.disjoint_left.mp (plan.disjoint c₃) m p₃.member,?_⟩
    exact plan.guards c shared rawEdge (by omega)
  obtain h|h|h := three_centers_choice X plan.missing pb.cell pd.cell pe.cell
    (plan.inside b pb.member) (plan.inside d pd.member) (plan.inside e pe.member)
    (diff pb pd bd) (diff pb pe be) (diff pd pe de)
  · exact run pb pd pe ec h free
  · exact run pb pe pd dc h (fun c sh cb ce cd => free c sh cb cd ce)
  · exact run pd pe pb bc h (fun c sh cd ce cb => free c sh cb cd ce)

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity MarkedCover MarkedCover.ThreeExit MarkedCover.FourGuards MultiCut MultiCutTree
  MultiCutTree.OwnerInventory MultiCutTree.GrantFlow OwnerFork.Pinned GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

private theorem select_guard_cells {G} {j : Fin t.length} (all : certified D G j) :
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

theorem two_cheap_one_three {X G} (plan : PaidAssignment D X G)
    (nd : (t.map Action.output).Nodup) (src : Fin 5→Fin t.length)
    (ax : ∀ k,t[(src k).val]=.ax (rowClause k)) {b d e : Fin t.length}
    (bc : b∈cuts D) (dc : d∈cuts D) (shE : e∈sharedNodes D)
    (bd : b≠d) (be : b≠e) (de : d≠e)
    (pb : PinExit D G b) (pd : PinExit D G d)
    (three : D.outdegree e=3) (ge : certified D G e)
    (free : ∀ c∈sharedNodes D,c≠b → c≠d → c≠e → paid D c=0) : False := by
  classical
  obtain ⟨B,subset,card,guards⟩ := select_guard_cells D ge
  have run {first last : Fin t.length} (p : PinExit D G first) (lastCut : last∈cuts D)
      (safe : ∀ k : Fin 5,∃ a,privateAt raw (rowClause k) a ∧ a p.cell=false ∧ ∀ v∈B,a v=false)
      (others : ∀ c∈sharedNodes D,c≠first → c≠last → c≠e → paid D c=0) : False := by
    let R := allowed D first p.node
    let P := fun a : Var→Bool => a p.cell=false
    have sub {i j} (a : R i j) := a.1
    have keep (a : Var→Bool) (off : P a) {v} (cut : v∈cuts D) {i j}
        (aij : validSlotUse D i j) (walk : FalsePath.Walk (validSlotUse D)
          (fun n => ¬LinClauseSat a (line (t:=t) n)) j v) : R i j := by
      refine ⟨aij,?_⟩
      rintro ⟨_,rfl⟩
      exact p.blocks a off v cut walk
    have privateAll (k : Fin 5) : ∃ a,privateAt raw (rowClause k) a ∧ P a := by
      obtain ⟨a,priv,off,_⟩ := safe k
      exact ⟨a,priv,off⟩
    obtain ⟨k,c,l,r,ne,path,el,er,lr⟩ := needs_second_fork D nd src ax last lastCut P privateAll
      (fun g h => perm_for_pin g h p.cell) R sub keep
    have sh := fork_shared D (sub el) (sub er) lr
    have nf := fork_ne_blocked D p.degree p.use el er lr
    have rootCut : D.root∈cuts D := Finset.mem_insert_self ..
    by_cases ce : c=e
    · subst c
      apply guarded_owner_colored D nd (src k) e k (ax k) sh R sub path P B _
        (fun a off => keep a off rootCut) guards
      intro S sb _
      obtain ⟨a,priv,off,bs⟩ := safe k
      exact ⟨a,priv,off,fun s m => bs s (sb m)⟩
    · have zero := others c sh nf ne ce
      unfold paid at zero
      have deg := (Finset.mem_filter.mp sh).2
      apply free_owner_impossible D nd (src k) c k (ax k) sh R sub path {p.cell} (by simp)
        (by simp; omega) (fun a off {_ _} u w => keep a (off _ (by simp)) rootCut u w)
      intro v hv
      have n := Finset.single_le_sum
        (f:=fun i => targetWaste (line (t:=t) c) (markedAt D Astra178.edges i)) (fun _ _ => Nat.zero_le _) hv
      omega
  have diff : pb.cell≠pd.cell := fun eq => Finset.disjoint_left.mp (plan.disjoint bd) pb.member (eq.symm ▸ pd.member)
  obtain chooseB|chooseD := three_guards_one_pin X B plan.missing (subset.trans (plan.inside e))
    (by omega) pb.cell pd.cell diff (plan.inside _ pb.member) (plan.inside _ pd.member)
    (fun m => Finset.disjoint_left.mp (plan.disjoint be) pb.member (subset m))
    (fun m => Finset.disjoint_left.mp (plan.disjoint de) pd.member (subset m))
  · exact run pb dc chooseB free
  · exact run pd bc chooseD (fun c sh cd cb ce => free c sh cb cd ce)

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MarkedCover MultiCut MultiCutTree MultiCutTree.OwnerInventory
  MultiCutTree.GrantFlow GadgetTree
variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

theorem tight_three_impossible {X G} (plan : PaidAssignment D X G) (nd : (t.map Action.output).Nodup)
    (occ : ∀ C∈raw,∃ j∈D.nodes,t[j.val]=.ax C) (cap : slack D≤3) : False := by
  classical
  obtain ⟨b,d,e,sb,sd,se,bd,eb,ed,⟨nb,bp,db⟩,⟨nn,dp,dd⟩,ne,ep⟩ := three_nonraw_producers D nd cap occ
  have nodes (s : Finset (Fin t.length)) (sub : s⊆sharedNodes D) : s⊆D.nodes := by
    intro i m
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (sub m)).1).2
  have tri := inventory D nd _ (nodes {e,b,d} (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> assumption))
  simp [eb,ed,bd] at tri
  have fb : paid D b=1 := by omega
  have fd : paid D d=1 := by omega
  have fe : paid D e=1 := by omega
  have others (c) (m : c∈sharedNodes D) (cb : c≠b) (cd : c≠d) (ce : c≠e) : paid D c=0 := by
    have all := inventory D nd _ (nodes {c,e,b,d} (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> assumption))
    simp [cb,cd,ce,eb,ed,bd] at all
    omega
  obtain ⟨pb⟩ := plan.pin b sb nb fb (db fb)
  obtain ⟨pd⟩ := plan.pin d sd nn fd (dd fd)
  have sources (k : Fin 5) : ∃ j∈D.nodes,t[j.val]=.ax (rowClause k) :=
    occ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  choose src act ax using sources
  have cut {j} (m : j∈sharedNodes D) : j∈cuts D := Finset.mem_insert_of_mem m
  by_cases two : D.outdegree e=2
  · obtain ⟨pe⟩ := plan.pin e se ne fe two
    exact cheap_exit_triple D plan nd src ax (cut sb) (cut sd) (cut se) bd eb.symm ed.symm pb pd pe others
  · have above := (Finset.mem_filter.mp se).2
    have three : D.outdegree e=3 := by unfold paid at fe; omega
    exact two_cheap_one_three D plan nd src ax (cut sb) (cut sd) se bd eb.symm ed.symm pb pd three
      (plan.guards e se ne (by omega)) others

include D in
theorem no_eight_one (nd : (t.map Action.output).Nodup)
    (short : t.length≤106) (eight : total t Action.weakCost=8) (one : noDirect t≤1) : False := by
  have occ := every_raw_axiom_active D essential
  have tight := tight_forest_cost D nd short eight one
  obtain ⟨X,G,plan⟩ := certified_paid_assignment D nd occ tight
  apply tight_three_impossible D plan nd occ
  have n := ExactStar.length_with_slack D nd
  unfold slack
  omega


include D in
theorem fourth_amortized_length (nd : (t.map Action.output).Nodup) :
    198+2*total t Action.weakCost≤2*t.length+noDirect t := by
  classical
  by_contra! small
  have occ := every_raw_axiom_active D essential
  have cost := length_with_cost D nd
  have base := length_with_slack D nd
  have low := three_star_tokens D nd occ
  have cap : slack D≤3 := by unfold slack; omega
  have tight : forestCost D≤16+∑ i∈cuts D,unmarkedPortals (markedAt D Astra178.edges i) := by
    unfold slack at low
    omega
  obtain ⟨X,G,plan⟩ := certified_paid_assignment D nd occ tight
  exact tight_three_impossible D plan nd occ cap

end PEqualNP.Outside.Astra178.ExactStar
namespace PEqualNP.Outside.Astra178.ExactStar
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree MarkedCover

theorem short_seven_exact {π : List (LinClause (Fin 5 × Fin 4))}
    (refutation : IsLinRefutation (PHP 5 4) π) (short : π.length ≤ 106) :
    ∃ t : List (Action Var), Traced raw t ∧ (∅ : LinClause Var) ∈ t.map Action.output ∧
      (t.map Action.output).Nodup ∧ t.length ≤ π.length ∧
      total t Action.weakCost + total t outsideWeak ≤ 14 ∧ total t outsideWeak ≤ 7 ∧
      (total t outsideWeak = 7 → t.length = 106 ∧ total t Action.weakCost = 7 ∧ noDirect t = 0) := by
  obtain ⟨t,tr,zero,un,len,_,_,_⟩ := short_canonical_frontier refutation short
  have bound := fourth_amortized_length (traced_to_indexed_dag tr zero) un
  have no := no_direct_le_raw_weak tr zero
  have partition := weak_partition t
  exact ⟨t,tr,zero,un,len,by omega,by omega,by omega⟩

end PEqualNP.Outside.Astra178.ExactStar

namespace PEqualNP.Outside.Astra178.CollisionCount

open PEqualNP.ProofComplexity

theorem pivot_budget_104 {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤103)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+12)
    (nonzero : 3≤total t nonUnitStep) :
    let n := total t nonUnitStep
    let W := total t Action.weakCost
    n≤6 ∧ n+2≤W ∧ (5≤n → n+3≤W) := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  change 2*total t Action.weakCost≤total t (rawWeak K)+12 at stars
  have partition := weak_partition K t
  have few : total t Action.weakCost≤total t (rawWeak K)+6 := by omega
  have count := trace_103_charge ht zero few
  change 101+total t nonUnitStep+total t (noNegWeak K) ≤ t.length+total t (overlap K R T) at count
  obtain ⟨e,he,has⟩ : ∃ e∈t, overlap K R T e≠0 := by
    by_contra! all
    have nil : total t (overlap K R T)=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact all a ha
    omega
  have get : ∃ w, Disjoint (critEdge w) T ∧ encode (critEdge w)∉R := by
    cases e with
    | ax _ => simp [overlap] at has
    | res _ _ _ => simp [overlap] at has
    | weak C D =>
      by_cases h : C∈K ∧ C∉R ∧ unseenEdge T C
      · obtain ⟨w,e,dis⟩ := h.2.2
        exact ⟨w,dis,e ▸ h.2.1⟩
      · simp [overlap,h] at has
  obtain ⟨w,dis,never⟩ := get
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have need := rows98 edges edges_sub_raw x y ne (critEdge w) pair (crit_edge_mem_edges w)
      (variant w) (variant_on w) raw_no_nonsingleton (variant_sole w) (variant_outside w) ht zero dis never
  change 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K) at need
  have overlapBound (l : List (Action Var)) : total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have per : overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => simp [overlap,rawWeak]
        | res _ _ _ => simp [overlap,rawWeak]
        | weak C D =>
          by_cases key : C∈K <;> by_cases old : C∈R <;> by_cases un : unseenEdge T C <;>
            simp [overlap,rawWeak,key,old,un]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have capped := overlapBound t
  by_cases special : total t Action.weakCost=total t (rawWeak K)+2 ∧ total t (noNegWeak K)=2
  · have stronger := two_empty_inputs_budget ht zero special.1 special.2
    dsimp only
    omega
  · dsimp only
    omega

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.Missing

open PEqualNP.ProofComplexity CollisionCount

theorem eliminate_one_low_cost {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (small : (retained t).length≤15)
    (limit : (otherForms (retained t)).length≤1) : False := by
  let fs := retained t
  obtain ⟨gs,pg,_,av⟩ := compileTracked ht
  obtain ⟨C,reg,miss⟩ := av ∅ zero
  have full (d : Input) : bad C d := miss d (by simp [bad,LinClauseSat])
  change fs.length≤15 at small
  have success (d : Input) : ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i := by
    obtain ⟨i,hi⟩ := program_signature pg d C reg
    exact ⟨i,fun x eq => hi x eq (full x)⟩
  have cost := split_forms_cost fs
  by_cases none : otherForms fs=[]
  · have balance := pure_list_cost fs none success
    omega
  · have one : (otherForms fs).length=1 := by
      change (otherForms fs).length≤1 at limit
      have pos := List.length_pos_iff.mpr none
      omega
    obtain ⟨f,only⟩ := List.length_eq_one_iff.mp one
    apply board_after_restriction fs gs pg ⟨C,reg,full⟩ f only small
    intro fiber
    obtain ⟨d,hit⟩ := from_badFiber _ _ _ fiber
    obtain ⟨i,serve⟩ := success d
    obtain ⟨x,h,present,units,equal,_⟩ := hit i
    apply serve x (split_forms_signature fs x d units ?_) h present
    intro q mem
    have eq : q=f := List.mem_singleton.mp (only ▸ mem)
    exact eq ▸ equal

theorem spectrum_104 {t : List (Action Var)} (ht : Traced raw t) (zero : (∅ : Guard)∈t.map Action.output)
    (short : t.length≤103) (weak : 3≤total t Action.weakCost)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+12) :
    let k := (otherForms (retained t)).length
    let W := total t Action.weakCost
    2≤k ∧ k≤6 ∧ (k=2 → W≤5) ∧ (k=3 → 5≤W ∧ W≤6) ∧ (4≤k → k+2≤W) ∧ (5≤k → k+3≤W) := by
  let fs := retained t
  let k := (otherForms fs).length
  change 2≤k ∧ k≤6 ∧ (k=2 → total t Action.weakCost≤5) ∧
    (k=3 → 5≤total t Action.weakCost ∧ total t Action.weakCost≤6) ∧
    (4≤k → k+2≤total t Action.weakCost) ∧ (5≤k → k+3≤total t Action.weakCost)
  obtain ⟨budget,limit⟩ := retained_size_facts ht zero
  change 85+total t Action.weakCost+fs.length≤t.length at budget
  change k≤total t nonUnit at limit
  have eq : nonUnitStep=nonUnit := by funext e; cases e <;> rfl
  have one : 2≤k := by
    by_contra! few
    exact eliminate_one_low_cost ht zero (by change fs.length≤15;omega) (by change k≤1;omega)
  have count (h : 3≤k) := pivot_budget_104 ht zero short stars (by rw [eq]; omega)
  obtain ⟨gs,pg,_,av⟩ := compileTracked ht
  obtain ⟨C,reg,miss⟩ := av ∅ zero
  have full (d : Input) : bad C d := miss d (by simp [bad,LinClauseSat])
  have cost := split_forms_cost fs
  change (unitCells fs).card+k≤fs.length at cost
  have two (h : k=2) : total t Action.weakCost≤5 := by
    by_contra! large
    have success (d : Input) : ∃ i : Fin 5, ∀ x : Input, (∀ f∈fs, test f x ↔ test f d) → ∀ h, x h≠i := by
      obtain ⟨i,ok⟩ := program_signature pg d C reg
      exact ⟨i,fun x same => ok x same (full x)⟩
    apply few_parity_list_impossible fs success (by change k≤2;omega) (by omega) <;> omega
  have three (h : k=3) : total t Action.weakCost≤6 := by
    by_contra! large
    obtain ⟨f,g,q,only⟩ := three_items (otherForms fs) h
    exact no_three_retained_board pg ⟨C,reg,full⟩ f g q only (by change (unitCells fs).card≤8; omega)
  by_cases low : k≤2
  · exact ⟨one,by omega,two,by omega,by omega,by omega⟩
  · obtain ⟨n,pay,pay'⟩ := count (by omega)
    have boundN : total t nonUnit≤6 := by simpa only [eq] using n
    have minCost : total t nonUnit+2≤total t Action.weakCost := by simpa only [eq] using pay
    have extra : 5≤total t nonUnit → total t nonUnit+3≤total t Action.weakCost := by simpa only [eq] using pay'
    exact ⟨one,limit.trans boundN,two,fun h => ⟨by omega,three h⟩,
      fun _ => by omega,fun h => by have needed := extra (h.trans limit); omega⟩

end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity
theorem pivot_budget_eight {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) (short : t.length≤103)
    (stars : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+8)
    (nonzero : 3≤total t nonUnitStep) :
    let n := total t nonUnitStep
    let W := total t Action.weakCost
    let C := total t (rawWeak (edges.image encode))
    n≤4 ∧ 5≤W ∧ W≤6 ∧ W-C=2 ∧
      (n=4 → 6≤W ∧ W-C=2) ∧ (W-C=3 → W=6 ∧ n=3) := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  change 2*total t Action.weakCost≤total t (rawWeak K)+8 at stars
  have partition := weak_partition K t
  have few : total t Action.weakCost≤total t (rawWeak K)+6 := by omega
  have count := trace_103_charge ht zero few
  change 101+total t nonUnitStep+total t (noNegWeak K) ≤ t.length+total t (overlap K R T) at count
  obtain ⟨e,he,has⟩ : ∃ e∈t, overlap K R T e≠0 := by
    by_contra! all
    have nil : total t (overlap K R T)=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact all a ha
    omega
  have get : ∃ w, Disjoint (critEdge w) T ∧ encode (critEdge w)∉R := by
    cases e with
    | ax _ => simp [overlap] at has
    | res _ _ _ => simp [overlap] at has
    | weak C D =>
      by_cases h : C∈K ∧ C∉R ∧ unseenEdge T C
      · obtain ⟨w,e,dis⟩ := h.2.2
        exact ⟨w,dis,e ▸ h.2.1⟩
      · simp [overlap,h] at has
  obtain ⟨w,dis,never⟩ := get
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have need := rows98 edges edges_sub_raw x y ne (critEdge w) pair (crit_edge_mem_edges w)
      (variant w) (variant_on w) raw_no_nonsingleton (variant_sole w) (variant_outside w) ht zero dis never
  change 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K) at need
  have overlapBound (l : List (Action Var)) : total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have per : overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => simp [overlap,rawWeak]
        | res _ _ _ => simp [overlap,rawWeak]
        | weak C D =>
          by_cases key : C∈K <;> by_cases old : C∈R <;> by_cases un : unseenEdge T C <;>
            simp [overlap,rawWeak,key,old,un]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega

  have arithmetic (n W C z y x L : Nat) (par : C+z+y=W) (nc : 3≤n) (cap : L≤103)
      (star : 2*W≤C+8) (row : 6+C≤W+2*z) (spend : 101+n+z≤L+x) (upper : x≤C)
      (twice : W=C+2 → z=2 → 99+n≤L) :
      n≤4 ∧ 5≤W ∧ W≤6 ∧ W-C=2 ∧
        (n=4 → 6≤W ∧ W-C=2) ∧ (W-C=3 → W=6 ∧ n=3) := by
    by_cases both : W=C+2 ∧ z=2
    · have cut := twice both.1 both.2
      omega
    · omega
  exact arithmetic _ _ _ _ _ _ _ partition nonzero short stars need count (overlapBound t)
    (fun a b => two_empty_inputs_budget ht zero a b)

end PEqualNP.Outside.Astra178.CollisionCount
namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

theorem spectrum_fourth_103 {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (weak : 3≤total t Action.weakCost) :
    let k := (otherForms (retained t)).length
    let W := total t Action.weakCost
    let E := total t ExactStar.outsideWeak
    (k=2 ∧ W≤5) ∨ (k=3 ∧ 5≤W ∧ W≤6 ∧ E=2) ∨
      (k=4 ∧ W=6 ∧ E=2) := by
  let W := total t Action.weakCost
  let C := total t (rawWeak (edges.image encode))
  let E := total t ExactStar.outsideWeak
  let k := (otherForms (retained t)).length
  let n := total t nonUnitStep
  have s := ExactStar.fourth_amortized_length (traced_to_indexed_dag ht zero) nd
  have q := ExactStar.no_direct_le_raw_weak ht zero
  have parts := ExactStar.weak_partition t
  change 198+2*W≤2*t.length+ExactStar.noDirect t at s
  change ExactStar.noDirect t≤C at q
  change C+E=W at parts
  have stars : 2*W≤C+8 := by omega
  have spec := spectrum_104 ht zero short weak (by change 2*W≤C+12;omega)
  change 2≤k ∧ k≤6 ∧ (k=2 → W≤5) ∧ (k=3 → 5≤W ∧ W≤6) ∧
    (4≤k → k+2≤W) ∧ (5≤k → k+3≤W) at spec
  change (k=2 ∧ W≤5) ∨ (k=3 ∧ 5≤W ∧ W≤6 ∧ E=2) ∨
    (k=4 ∧ W=6 ∧ E=2)
  by_cases two : k=2
  · exact Or.inl ⟨two,spec.2.2.1 two⟩
  have cost := (retained_size_facts ht zero).2
  have eq : nonUnitStep=nonUnit := by funext a; cases a <;> rfl
  change k≤total t nonUnit at cost
  rw [←eq] at cost
  change k≤n at cost
  have refined := pivot_budget_eight ht zero short stars (by change 3≤n;omega)
  change n≤4 ∧ 5≤W ∧ W≤6 ∧ W-C=2 ∧
    (n=4 → 6≤W ∧ W-C=2) ∧ (W-C=3 → W=6 ∧ n=3) at refined
  omega
end PEqualNP.Outside.Astra178.Missing
#print axioms PEqualNP.Outside.Astra178.Missing.spectrum_fourth_103



namespace PEqualNP.Outside.Astra178.CollisionCount
open PEqualNP.ProofComplexity
theorem overlap_rows {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : LinClause Var)∈t.map Action.output) :
    let K := edges.image encode
    let T := collect (star K) t
    let R := collect (resUse K) t
    let x := total t (overlap K R T)
    x≤total t (rawWeak K) ∧ (0<x → 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K)) := by
  classical
  let K := edges.image encode
  let T := collect (star K) t
  let R := collect (resUse K) t
  have overlapBound (l : List (Action Var)) : total l (overlap K R T)≤total l (rawWeak K) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have per : overlap K R T e≤rawWeak K e := by
        cases e with
        | ax _ => simp [overlap,rawWeak]
        | res _ _ _ => simp [overlap,rawWeak]
        | weak C D =>
          by_cases key : C∈K <;> by_cases old : C∈R <;> by_cases un : unseenEdge T C <;>
            simp [overlap,rawWeak,key,old,un]
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega

  refine ⟨overlapBound t,?_⟩
  intro positive
  change 0<total t (overlap K R T) at positive
  obtain ⟨e,he,has⟩ : ∃ e∈t, overlap K R T e≠0 := by
    by_contra! all
    have nil : total t (overlap K R T)=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact all a ha
    omega
  have get : ∃ w, Disjoint (critEdge w) T ∧ encode (critEdge w)∉R := by
    cases e with
    | ax _ => simp [overlap] at has
    | res _ _ _ => simp [overlap] at has
    | weak C D =>
      by_cases h : C∈K ∧ C∉R ∧ unseenEdge T C
      · obtain ⟨w,e,dis⟩ := h.2.2
        exact ⟨w,dis,e ▸ h.2.1⟩
      · simp [overlap,h] at has
  obtain ⟨w,dis,never⟩ := get
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (crit_edge_card w)
  have need := rows98 edges edges_sub_raw x y ne (critEdge w) pair (crit_edge_mem_edges w)
      (variant w) (variant_on w) raw_no_nonsingleton (variant_sole w) (variant_outside w) ht zero dis never
  change 6+total t (rawWeak K)≤total t Action.weakCost+2*total t (noNegWeak K) at need
  exact need

end PEqualNP.Outside.Astra178.CollisionCount

namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

noncomputable def unitAt : Action Var → Finset Var
  | .res C D f => by classical exact if ¬(universal C ∨ universal D) ∧ f.card=1 then f else ∅
  | _ => ∅

theorem unitAt_star (e : Action Var) : unitAt e⊆CollisionCount.star (edges.image encode) e := by
  classical
  cases e with
  | ax C => simp [unitAt,CollisionCount.star]
  | weak C D => simp [unitAt]
  | res C D f =>
    by_cases keep : ¬(universal C ∨ universal D) ∧ f.card=1
    · have out : C∉edges.image encode := fun h => keep.1 (Or.inl (coll_true h))
      simp [unitAt,CollisionCount.star,keep,keep.2,out]
    · simp only [unitAt,if_neg keep,Finset.empty_subset]

theorem unit_occurrences (t : List (Action Var)) :
    ((retained t).filter (fun f => decide (f.card=1))).length=total t (fun e => (unitAt e).card) ∧
      unitCells (retained t)=collect unitAt t := by
  classical
  induction t with
  | nil => simp [retained,total,unitCells,collect]
  | cons e t ih =>
    cases e with
    | ax C => simpa [retained,total,unitAt,collect] using ih
    | weak C D => simpa [retained,total,unitAt,collect] using ih
    | res C D f =>
      by_cases un : universal C ∨ universal D <;> by_cases one : f.card=1 <;>
        simp [retained,total,unitAt,un,one,collect,unitCells,List.filter_cons] at ih ⊢ <;>
        simp_all [Nat.add_comm] <;> tauto

theorem smaller_repetitions {A X : Type} [DecidableEq X] (a b : A → Finset X)
    (sub : ∀ e, a e⊆b e) (t : List A) :
    total t (fun e => (a e).card)+(collect b t).card≤total t (fun e => (b e).card)+(collect a t).card := by
  induction t with
  | nil => simp [total,collect]
  | cons e t ih =>
    have incl : collect a t⊆collect b t := by
      intro v h
      obtain ⟨x,m,part⟩ := mem_collect.mp h
      exact mem_collect.mpr ⟨x,m,sub x part⟩
    have si := Finset.card_le_card (Finset.inter_subset_inter (sub e) incl)
    have aa := Finset.card_union_add_card_inter (a e) (collect a t)
    have bb := Finset.card_union_add_card_inter (b e) (collect b t)
    simp only [collect,total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem read_once_except_one {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (short : t.length≤103)
    (count : 2≤total t nonUnitStep) (whenTwo : total t nonUnitStep=2 → total t Action.weakCost≤5)
    (budget : 2*total t Action.weakCost≤total t (rawWeak (edges.image encode))+8) :
    let singles := ((retained t).filter (fun f => decide (f.card=1))).length
    let cells := (unitCells (retained t)).card
    let n := total t nonUnitStep
    let W := total t Action.weakCost
    singles≤cells+1 ∧ (cells<singles → (n=2 ∧ W=5) ∨ (n=3 ∧ W=6)) := by
  let K := edges.image encode
  let n := total t nonUnitStep
  let W := total t Action.weakCost
  let C := total t (rawWeak K)
  let z := total t (noNegWeak K)
  let T := collect (CollisionCount.star K) t
  let R := collect (resUse K) t
  let x := total t (overlap K R T)
  have par := CollisionCount.weak_partition K t
  have few : W≤C+6 := by change 2*W≤C+8 at budget; change C+z+_=W at par; omega
  have bound := CollisionCount.charge_with_repetitions ht zero few
  have rep := smaller_repetitions unitAt (CollisionCount.star K) unitAt_star t
  obtain ⟨ss,cs⟩ := unit_occurrences t
  change 101+n+z+total t (fun e => (CollisionCount.star K e).card)≤t.length+x+T.card at bound
  change total t (fun e => (unitAt e).card)+T.card≤_+_ at rep
  have row := CollisionCount.overlap_rows ht zero
  change x≤C ∧ (0<x → 6+C≤W+2*z) at row
  change C+z+_=W at par
  change 2*W≤C+8 at budget
  change 2≤n at count
  change n=2 → W≤5 at whenTwo
  dsimp only
  rw [ss,cs]
  by_cases live : x=0
  · omega
  · have more := row.2 (by omega)
    by_cases two : n=2
    · have small := whenTwo two
      omega
    · omega

#print axioms read_once_except_one
end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount

theorem read_once_103 {t : List (Action Var)} (ht : Traced raw t)
    (zero : (∅ : Guard)∈t.map Action.output) (nd : (t.map Action.output).Nodup)
    (short : t.length≤103) (weak : 3≤total t Action.weakCost) :
    let singles := ((retained t).filter (fun f => decide (f.card=1))).length
    let cells := (unitCells (retained t)).card
    let n := total t nonUnitStep
    let W := total t Action.weakCost
    singles≤cells+1 ∧ (cells<singles → (n=2 ∧ W=5) ∨ (n=3 ∧ W=6)) := by
  let n := total t nonUnitStep
  let k := (otherForms (retained t)).length
  let W := total t Action.weakCost
  let C := total t (rawWeak (edges.image encode))
  have shape := spectrum_fourth_103 ht zero nd short weak
  have order := (retained_size_facts ht zero).2
  have eq : nonUnitStep=nonUnit := by funext e;cases e <;> rfl
  change k≤total t nonUnit at order
  rw [←eq] at order
  change k≤n at order
  change (k=2 ∧ W≤5) ∨ (k=3 ∧ 5≤W ∧ W≤6 ∧ _) ∨ (k=4 ∧ W=6 ∧ _) at shape
  have lower := ExactStar.fourth_amortized_length (traced_to_indexed_dag ht zero) nd
  have no := ExactStar.no_direct_le_raw_weak ht zero
  change 198+2*W≤2*t.length+ExactStar.noDirect t at lower
  change ExactStar.noDirect t≤C at no
  exact read_once_except_one ht zero short (by change 2≤n;omega)
    (by change n=2 → W≤5;omega) (by change 2*W≤C+8;omega)

#print axioms read_once_103
end PEqualNP.Outside.Astra178.Missing

namespace PEqualNP.Outside.Astra178.Missing
open PEqualNP.ProofComplexity CollisionCount MultiCut MultiCutTree

noncomputable def universalAxiom : Action Var → Nat
  | .ax C => weight C
  | _ => 0

noncomputable def universalBirth (e : Action Var) : Nat :=
  weight e.output + paid e - ((e.inputs.map weight).sum + universalAxiom e)

theorem birth_balance (e : Action Var) (sound : e.sound raw) :
    (e.inputs.map weight).sum+universalAxiom e+universalBirth e=weight e.output+paid e := by
  unfold universalBirth
  apply Nat.add_sub_of_le
  cases e with
  | ax C => simp [Action.inputs,Action.output,universalAxiom,paid]
  | weak C E => simpa [Action.inputs,Action.output,universalAxiom,paid] using weight_weak sound
  | res C E f => simpa [Action.inputs,universalAxiom] using weight_res sound

variable {t : List (Action Var)} {ht : Traced raw t} (D : TraceDAG ht)

noncomputable def universalReuse : Nat :=
  ∑ j∈D.nodes, (D.outdegree j-1)*weight t[j.val].output

noncomputable def universalBirths : Nat := ∑ i∈D.nodes,universalBirth t[i.val]

private theorem slot_weights (i : Fin t.length) :
    (∑ s∈t[i.val].validSlots,weight t[(D.slotTarget (i,s)).val].output)=(t[i.val].inputs.map weight).sum := by
  have slots : (∑ s∈t[i.val].validSlots,weight t[(D.slotTarget (i,s)).val].output)=
      ∑ s∈t[i.val].validSlots,weight ((t[i.val].slotInput s).getD ∅) := by
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨C,hC⟩ := Action.slotInput_valid _ hs
    rw [hC]
    exact congrArg weight (chosenParent_later ht i s hC).2
  rw [slots]
  have lr : InputSlot.left≠InputSlot.right := by decide
  cases e : t[i.val] <;> simp [Action.inputs,Action.slotInput,Action.validSlots,lr]

private theorem universal_axiom_count : 40≤∑ i∈D.nodes,universalAxiom t[i.val] := by
  classical
  let A := D.nodes.filter fun i => universalAxiom t[i.val]=1
  have cover : collisions ⊆ A.image (fun j => t[j.val].output) := by
    intro C mem
    obtain ⟨j,hj,eq⟩ := every_raw_axiom_active D essential C (edges_sub_raw mem)
    have z : universal C := coll_true mem
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,?_⟩
    · simp [eq,universalAxiom,weight,z]
    · simp [eq,Action.output]
  have m := (Finset.card_le_card cover).trans Finset.card_image_le
  have card : collisions.card=40 := (Finset.card_image_of_injective edges encode_inj).trans edges_card
  have total : A.card≤∑ i∈D.nodes,universalAxiom t[i.val] := by
    change (D.nodes.filter _).card≤_
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  omega

theorem universal_flow : 40+universalReuse D+universalBirths D≤total t paid := by
  classical
  let w (j : Fin t.length) := weight t[j.val].output
  have root_zero : w D.root=0 := by
    have empty : ¬universal (∅ : Guard) := by
      intro contra
      simpa [LinClauseSat] using contra (fun _ => 0)
    simp [w,D.rootEmpty,weight,empty]
  have weights (i : Fin t.length) (hi : i∈D.nodes) :
      D.outdegree i * w i = w i + (D.outdegree i-1)*w i := by
    by_cases root : i=D.root
    · subst i; simp [root_zero]
    · have pos := trace_dag_nonroot_outdegree_pos D hi root
      calc
        _ = (1+(D.outdegree i-1))*w i := by congr 1; omega
        _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have split := Finset.sum_congr (s₁:=D.nodes) rfl weights
  rw [Finset.sum_add_distrib] at split
  have wire := weightedSlots D w
  rw [split] at wire
  have nodes (i : Fin t.length) (_ : i∈D.nodes) :
      (∑ s∈t[i.val].validSlots,w (D.slotTarget (i,s)))+
        universalAxiom t[i.val]+universalBirth t[i.val]=w i+paid t[i.val] := by
    change (∑ s∈t[i.val].validSlots,weight t[(D.slotTarget (i,s)).val].output)+_+_= _
    rw [slot_weights]
    exact birth_balance _ (CollisionCount.rulesOf ht _ (List.getElem_mem _))
  have sums := Finset.sum_congr (s₁:=D.nodes) rfl nodes
  simp only [Finset.sum_add_distrib] at sums
  have forty := universal_axiom_count D
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : Fin t.length => paid t[i.val])
    (Finset.subset_univ D.nodes) (fun _ _ _ => Nat.zero_le _)
  change 40+(∑ j∈D.nodes,(D.outdegree j-1)*w j)+(∑ i∈D.nodes,universalBirth t[i.val])≤(t.map paid).sum
  rw [full_cost_sum]
  omega

theorem retained_with_universal_flow :
    85+total t Action.weakCost+(retained t).length+universalReuse D+universalBirths D≤t.length := by
  have zero : (∅ : Guard)∈t.map Action.output := by
    rw [←D.rootEmpty]
    exact List.mem_map_of_mem (f:=Action.output) (List.getElem_mem _)
  have rawAx := (Finset.card_le_card (all_ax ht zero essential)).trans (collect_card_le axSet t)
  rw [raw_card] at rawAx
  have balance := charge t
  have len := (retained_counts t).1
  have flow := universal_flow D
  omega

#print axioms retained_with_universal_flow
end PEqualNP.Outside.Astra178.Missing
