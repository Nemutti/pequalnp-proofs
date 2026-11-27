-- 
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace PEqualNP.Outside.RectangleSearch

section Boxes
variable {H B : Type} [DecidableEq H] [DecidableEq B]

abbrev Box (H B : Type) := H → Finset B
def inside (G : Box H B) (d : H → B) := ∀ j, d j∈G j
def grows (h : H) (b : B) (A C : Box H B) : Box H B := fun j =>
  if j=h then insert b (C j) else A j∩C j

theorem maximal_gate (h : H) (b : B) (G A C : Box H B)
    (yes : ∀ d, inside G d → d h=b → inside A d)
    (no : ∀ d, inside G d → d h≠b → inside C d)
    (usesYes : ∃ d, inside G d ∧ d h=b)
    (usesNo : ∃ d, inside G d ∧ d h≠b) :
    b∈A h ∧ (∀ d, inside G d → inside (grows h b A C) d) := by
  obtain ⟨y,gy,yb⟩ := usesYes
  obtain ⟨n,gn,nb⟩ := usesNo
  have ay : b∈A h := yb ▸ yes y gy yb h
  refine ⟨ay,?_⟩
  intro d gd j
  by_cases jh : j=h
  · subst j
    by_cases db : d h=b
    · simp [grows,db]
    · simpa [grows,db] using no d gd db h
  · have move (u : H → B) (gu : inside G u) : inside G (Function.update d h (u h)) := by
      intro k
      by_cases kh : k=h
      · simpa [kh] using gu h
      · simpa [Function.update_of_ne kh] using gd k
    have a := yes (Function.update d h (y h)) (move y gy) (by simpa using yb) j
    have c := no (Function.update d h (n h)) (move n gn) (by simpa using nb) j
    simpa [grows,jh,Function.update_of_ne jh] using And.intro a c

theorem grows_is_valid (h : H) (b : B) (A C : Box H B) (has : b∈A h) (d : H → B)
    (inG : inside (grows h b A C) d) :
    (d h=b → inside A d) ∧ (d h≠b → inside C d) := by
  constructor
  · intro bit j
    by_cases eq : j=h
    · simpa [eq,bit] using has
    · exact (Finset.mem_inter.mp (by simpa [grows,eq] using inG j)).1
  · intro bit j
    by_cases eq : j=h
    · subst j
      simpa [grows,bit] using inG h
    · exact (Finset.mem_inter.mp (by simpa [grows,eq] using inG j)).2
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

#print axioms maximal_gate
#print axioms grows_is_valid
#print axioms fiber_in_pool
#print axioms restrict_game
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

#print axioms restrict_missing
#print axioms project_length
end PEqualNP.Outside.RectangleSearch
namespace PEqualNP.Outside.RectangleSearch
abbrev OrdinaryPoint := Fin 3 → Fin 4
abbrev OrdinaryQuery := Fin 4 × Fin 3

def ordinaryAsk (q : OrdinaryQuery) (d : OrdinaryPoint) : Prop := d q.2 = q.1

def Rectangular (G : OrdinaryPoint → Prop) : Prop :=
  ∀ d, (∀ h, ∃ e, G e ∧ e h = d h) → G d

end PEqualNP.Outside.RectangleSearch

/-!
Finite ordinary-rectangle backward checker for three holes and four birds.

Boxes are products of three finite bird sets. `grow q yes no` is the least box
containing the two child boxes subject to the queried coordinate being answered
by `yes` on the positive slice and by `no` on the negative slice. The Boolean
recurrence tries every pair of current child boxes and consumes the head query
of the fixed schedule.

`Solves` is the corresponding normal-form semantic derivation relation.
The theorem `solves_checker_complete` proves the semantic-to-executable
direction for every fixed query schedule. No subsumption pruning is used.
-/

namespace PEqualNP.Outside.OrdinaryProfileChecker

abbrev Bird := Fin 4
abbrev Hole := Fin 3
abbrev Query := Bird × Hole
abbrev Point := Hole → Bird
abbrev Box := Hole → Finset Bird
abbrev Pool := Finset Box

def inside (G : Box) (d : Point) : Prop := ∀ h, d h ∈ G h

def fullBox : Box := fun _ => Finset.univ

def grow (q : Query) (yes no : Box) : Box := fun h =>
  if h = q.2 then insert q.1 (no h) else yes h ∩ no h

theorem grow_yes_slice (q : Query) (yes no : Box)
    (positive : q.1 ∈ yes q.2) (d : Point)
    (insideParent : inside (grow q yes no) d)
    (answerYes : d q.2 = q.1) : inside yes d := by
  intro h
  by_cases same : h = q.2
  · subst h
    simpa [inside, grow, answerYes] using positive
  · have mem := insideParent h
    have both : d h ∈ yes h ∩ no h := by simpa [grow, same] using mem
    exact (Finset.mem_inter.mp both).1

theorem grow_no_slice (q : Query) (yes no : Box) (d : Point)
    (insideParent : inside (grow q yes no) d)
    (answerNo : d q.2 ≠ q.1) : inside no d := by
  intro h
  by_cases same : h = q.2
  · subst h
    have mem := insideParent q.2
    have : d q.2 ∈ insert q.1 (no q.2) := by simpa [grow] using mem
    simpa [answerNo] using this
  · have mem := insideParent h
    have both : d h ∈ yes h ∩ no h := by simpa [grow, same] using mem
    exact (Finset.mem_inter.mp both).2

inductive Solves : Pool → List Query → Prop where
  | done {pool : Pool} {qs : List Query}
      (full : fullBox ∈ pool) : Solves pool qs
  | skip {pool : Pool} {qs : List Query} (q : Query) (later : Solves pool qs) :
      Solves pool (q :: qs)
  | use {pool : Pool} {qs : List Query} (q : Query) (yes no : Box)
      (yesMem : yes ∈ pool) (noMem : no ∈ pool)
      (positive : q.1 ∈ yes q.2)
      (yesCorrect : ∀ d, inside (grow q yes no) d →
        d q.2 = q.1 → inside yes d)
      (noCorrect : ∀ d, inside (grow q yes no) d →
        d q.2 ≠ q.1 → inside no d)
      (later : Solves (insert (grow q yes no) pool) qs) :
      Solves pool (q :: qs)

def check : Nat → List Query → Pool → Bool
  | 0, _, pool => decide (fullBox ∈ pool)
  | n + 1, qs, pool =>
      if fullBox ∈ pool then true else
        match qs with
        | [] => false
        | q :: rest =>
            check n rest pool || decide (∃ yes ∈ pool, ∃ no ∈ pool,
              q.1 ∈ yes q.2 ∧ check n rest (insert (grow q yes no) pool) = true)

theorem solves_checker_complete {pool : Pool} {qs : List Query}
    (proof : Solves pool qs) : check qs.length qs pool = true := by
  induction proof with
  | @done pool qs full =>
      cases qs <;> simp [check, full]
  | @skip pool qs q later ih =>
      by_cases full : fullBox ∈ pool <;> simp [check, full, ih]
  | @use pool qs q yes no yesMem noMem positive yesCorrect noCorrect later ih =>
      by_cases full : fullBox ∈ pool
      · simp [check, full]
      · simp only [List.length_cons, check, if_neg full, Bool.or_eq_true,
          decide_eq_true_eq]
        exact Or.inr ⟨yes,yesMem,no,noMem,positive,ih⟩

theorem check_empty_schedule_iff_full (pool : Pool) :
    check 0 [] pool = true ↔ fullBox ∈ pool := by
  simp [check]

end PEqualNP.Outside.OrdinaryProfileChecker
/-!
Transfer from the ordinary predicate-guard `RectangleSearch.Solves` relation to
the finite-box checker.  Intended to be concatenated after
`OrdinaryProfileChecker.lean` and `OrdinaryRectangleForwardBridge.lean`.
-/

namespace PEqualNP.Outside.OrdinaryProfileTransfer

open PEqualNP.Outside.RectangleSearch (OrdinaryPoint OrdinaryQuery ordinaryAsk Rectangular)
open PEqualNP.Outside.OrdinaryProfileChecker

noncomputable def boxOf (G : OrdinaryPoint → Prop) : Box := by
  classical
  exact fun h => Finset.univ.filter fun b => ∃ d, G d ∧ d h = b

theorem mem_boxOf {G : OrdinaryPoint → Prop} (h : Hole) (b : Bird) :
    b ∈ boxOf G h ↔ ∃ d, G d ∧ d h = b := by
  simp [boxOf]

theorem predicate_inside_boxOf {G : OrdinaryPoint → Prop}
    (shape : Rectangular G) (d : OrdinaryPoint) :
    G d ↔ inside (boxOf G) d := by
  constructor
  · intro hd h
    exact (mem_boxOf h (d h)).2 ⟨d,hd,rfl⟩
  · intro cells
    apply shape d
    intro h
    obtain ⟨e,he,eq⟩ := (mem_boxOf h (d h)).1 (cells h)
    exact ⟨e,he,eq⟩

def Covers (gs : List (OrdinaryPoint → Prop)) (pool : Pool) : Prop :=
  ∀ G ∈ gs, ∃ B ∈ pool, ∀ d, G d → inside B d

noncomputable def guardPool (gs : List (OrdinaryPoint → Prop)) : Pool := by
  classical
  exact gs.toFinset.image boxOf

theorem guardPool_covers (gs : List (OrdinaryPoint → Prop))
    (shapes : ∀ G ∈ gs, Rectangular G) : Covers gs (guardPool gs) := by
  classical
  intro G hG
  refine ⟨boxOf G, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨G,List.mem_toFinset.mpr hG,rfl⟩
  · intro d hd
    exact (predicate_inside_boxOf (shapes G hG) d).mp hd

theorem parent_in_grow {G A C : OrdinaryPoint → Prop} {q : OrdinaryQuery}
    (shape : Rectangular G)
    (yes : ∀ d, G d → ordinaryAsk q d → A d)
    (no : ∀ d, G d → ¬ ordinaryAsk q d → C d)
    (positive : ∃ d, G d ∧ ordinaryAsk q d)
    (negative : ∃ d, G d ∧ ¬ ordinaryAsk q d)
    (AB CB : Box)
    (yesBox : ∀ d, A d → inside AB d)
    (noBox : ∀ d, C d → inside CB d) :
    ∀ d, G d → inside (grow q AB CB) d := by
  have eqv := predicate_inside_boxOf shape
  obtain ⟨yp,ypG,ypQ⟩ := positive
  obtain ⟨np,npG,npQ⟩ := negative
  have result := RectangleSearch.maximal_gate q.2 q.1 (boxOf G) AB CB
    (fun d hd v => yesBox d (yes d ((eqv d).mpr hd) v))
    (fun d hd v => noBox d (no d ((eqv d).mpr hd) v))
    ⟨yp,(eqv yp).mp ypG,ypQ⟩ ⟨np,(eqv np).mp npG,npQ⟩
  exact fun d hd => result.2 d ((eqv d).mp hd)

theorem predicateSolves_transfer
    {gs : List (OrdinaryPoint → Prop)} {qs : List OrdinaryQuery}
    (proof : RectangleSearch.Solves Rectangular ordinaryAsk gs qs) :
    ∀ pool, Covers gs pool → OrdinaryProfileChecker.Solves pool qs := by
  classical
  induction proof with
  | done mem full =>
      intro pool covers
      obtain ⟨B,hB,cover⟩ := covers _ mem
      have eq : B=fullBox := by
        funext h
        apply Finset.ext
        intro b
        constructor
        · intro _
          simp [fullBox]
        · intro _
          let d : OrdinaryPoint := Function.update (fun _ => (0 : Bird)) h b
          have all := cover d (full d)
          simpa [d] using all h
      exact .done (eq ▸ hB)
  | @use gs qs A C G q left right shape yes no later ih =>
      intro pool covers
      obtain ⟨AB,abMem,abCovers⟩ := covers A left
      obtain ⟨CB,cbMem,cbCovers⟩ := covers C right
      by_cases positive : ∃ d, G d ∧ ordinaryAsk q d
      · by_cases negative : ∃ d, G d ∧ ¬ ordinaryAsk q d
        · have qmem : q.1 ∈ AB q.2 := by
            obtain ⟨d,hd,hq⟩ := positive
            have insideD := abCovers d (yes d hd hq)
            change d q.2 = q.1 at hq
            simpa [hq] using insideD q.2
          let parent := grow q AB CB
          have parentCovers : ∀ d, G d → inside parent d :=
            parent_in_grow shape yes no positive negative AB CB abCovers cbCovers
          have nextCovers : Covers (G::gs) (insert parent pool) := by
            intro D hD
            rcases List.mem_cons.mp hD with rfl|old
            · exact ⟨parent,by simp [parent],parentCovers⟩
            · obtain ⟨B,hB,hcover⟩ := covers D old
              exact ⟨B,Finset.mem_insert_of_mem hB,hcover⟩
          have laterBox : OrdinaryProfileChecker.Solves (insert parent pool) qs :=
            ih _ nextCovers
          exact .use q AB CB abMem cbMem qmem
            (grow_yes_slice q AB CB qmem) (grow_no_slice q AB CB) laterBox
        · have allYes : ∀ d, G d → ordinaryAsk q d := by
            intro d hd
            by_contra hq
            exact negative ⟨d,hd,hq⟩
          have nextCovers : Covers (G::gs) pool := by
            intro D hD
            rcases List.mem_cons.mp hD with rfl|old
            · exact ⟨AB,abMem,fun d hd => abCovers d (yes d hd (allYes d hd))⟩
            · exact covers D old
          exact .skip q (ih pool nextCovers)
      · have allNo : ∀ d, G d → ¬ ordinaryAsk q d := by
          intro d hd hq
          exact positive ⟨d,hd,hq⟩
        have nextCovers : Covers (G::gs) pool := by
          intro D hD
          rcases List.mem_cons.mp hD with rfl|old
          · exact ⟨CB,cbMem,fun d hd => cbCovers d (no d hd (allNo d hd))⟩
          · exact covers D old
        exact .skip q (ih pool nextCovers)

theorem boxSolves_of_predicateSolves
    {gs : List (OrdinaryPoint → Prop)} {qs : List OrdinaryQuery}
    (proof : RectangleSearch.Solves Rectangular ordinaryAsk gs qs)
    (shapes : ∀ G ∈ gs, Rectangular G) :
    OrdinaryProfileChecker.Solves (guardPool gs) qs :=
  predicateSolves_transfer proof (guardPool gs) (guardPool_covers gs shapes)

end PEqualNP.Outside.OrdinaryProfileTransfer
namespace PEqualNP.Outside.OrdinaryProfileTransfer
open PEqualNP.Outside.RectangleSearch (OrdinaryPoint OrdinaryQuery Rectangular ordinaryAsk rect asks absent)
open PEqualNP.Outside.OrdinaryProfileChecker

private theorem update_closed_rectangular {G : OrdinaryPoint → Prop} (closed : rect G) :
    Rectangular G := by
  intro d coords
  obtain ⟨a,ha,ea⟩ := coords 0
  obtain ⟨b,hb,eb⟩ := coords 1
  obtain ⟨c,hc,ec⟩ := coords 2
  have first := closed a b ha hb 1
  have last := closed _ c first hc 2
  have eq : Function.update (Function.update a 1 (b 1)) 2 (c 2)=d := by
    funext j
    fin_cases j <;> simp [ea,eb,ec]
  exact eq ▸ last

private theorem convert_actual {gs : List (OrdinaryPoint → Prop)} {qs : List OrdinaryQuery}
    (s : RectangleSearch.Solves rect asks gs qs) :
    RectangleSearch.Solves Rectangular ordinaryAsk gs qs := by
  induction s with
  | done m f => exact .done m f
  | use v l r sh yes no later ih => exact .use v l r (update_closed_rectangular sh) yes no ih

def finiteLeaves : Pool :=
  (Finset.univ : Finset Bird).image (fun b => (fun _ : Hole => Finset.univ.erase b : Box))

theorem concrete_rectangle_solves {qs : List OrdinaryQuery}
    (s : RectangleSearch.Solves rect asks (List.ofFn (fun i : Fin 4 => (absent i : OrdinaryPoint→Prop))) qs) :
    Solves finiteLeaves qs := by
  apply predicateSolves_transfer (convert_actual s) finiteLeaves
  intro G mem
  obtain ⟨b,eq⟩ := List.mem_ofFn.mp mem
  refine ⟨fun _ => Finset.univ.erase b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,?_⟩
  intro d good h
  have missing : absent b d := eq.symm ▸ good
  exact Finset.mem_erase.mpr ⟨missing h,Finset.mem_univ _⟩

theorem concrete_rectangle_check {qs : List OrdinaryQuery}
    (s : RectangleSearch.Solves rect asks (List.ofFn (fun i : Fin 4 => (absent i : OrdinaryPoint→Prop))) qs) :
    check qs.length qs finiteLeaves = true := solves_checker_complete (concrete_rectangle_solves s)

#print axioms concrete_rectangle_check
end PEqualNP.Outside.OrdinaryProfileTransfer
/-!
Proof-object interface for finite refutations of `OrdinaryProfileChecker.check`.

An external search may emit a `Refutes qs pool` term (or a shared DAG encoding
that is expanded into such a term). The kernel theorem below checks every
skip branch and every legal pair of child boxes. It uses no SAT axiom and no
native evaluator.
-/

namespace PEqualNP.Outside.OrdinaryProfileCertificate

open PEqualNP.Outside.OrdinaryProfileChecker

inductive Refutes : List Query → Pool → Prop where
  | empty {pool : Pool} (notFull : fullBox ∉ pool) : Refutes [] pool
  | step {pool : Pool} {q : Query} {rest : List Query}
      (notFull : fullBox ∉ pool)
      (skipBranch : Refutes rest pool)
      (useBranches : ∀ yes, yes ∈ pool → ∀ no, no ∈ pool →
        q.1 ∈ yes q.2 →
        Refutes rest (insert (grow q yes no) pool)) :
      Refutes (q :: rest) pool

theorem refutes_checker_false {qs : List Query} {pool : Pool}
    (certificate : Refutes qs pool) : check qs.length qs pool = false := by
  induction certificate with
  | empty notFull =>
      simp [check, notFull]
  | @step pool q rest notFull skipBranch useBranches ihSkip ihUse =>
      have noUse : ¬ ∃ yes, yes ∈ pool ∧ ∃ no, no ∈ pool ∧
          q.1 ∈ yes q.2 ∧
          check rest.length rest (insert (grow q yes no) pool) = true := by
        rintro ⟨yes,hy,no,hn,hpos,win⟩
        have lose := ihUse yes hy no hn hpos
        rw [lose] at win
        cases win
      simp [check, notFull, ihSkip, noUse]

theorem refuted_pool_has_no_solves {qs : List Query} {pool : Pool}
    (certificate : Refutes qs pool) : ¬ Solves pool qs := by
  intro proof
  have wins := solves_checker_complete proof
  rw [refutes_checker_false certificate] at wins
  cases wins

end PEqualNP.Outside.OrdinaryProfileCertificate
namespace PEqualNP.Outside.OrdinaryStockSearch
open OrdinaryProfileChecker

abbrev Stock := Query → Nat
def supplies (r : Stock) (qs : List Query) : Prop := ∀ q, qs.count q ≤ r q
def spend (r : Stock) (q : Query) : Stock := fun v => if v=q then r v-1 else r v
def covers (bs : List Box) (pool : Pool) : Prop :=
  ∀ a∈pool, ∃ b∈bs, a≤b

def fiber (r : Stock) (d : Point) : Box := fun h =>
  Finset.univ.filter fun v => ∀ j : Bird, 0<r (j,h) → (v=j ↔ d h=j)

def viable (r : Stock) (bs : List Box) : Prop :=
  ∀ d : Point, ∃ b∈bs, fiber r d≤b

instance (r : Stock) (bs : List Box) : Decidable (viable r bs) := by
  unfold viable
  infer_instance

private theorem pool_fiber {qs : List Query} {pool : Pool} (proof : Solves pool qs) (d : Point) :
    ∃ b∈pool, ∀ e, (∀ q∈qs, e q.2=q.1 ↔ d q.2=q.1) → inside b e := by
  induction proof with
  | done full => exact ⟨_,full,by simp [inside,fullBox]⟩
  | skip q later ih =>
    obtain ⟨b,m,all⟩ := ih
    exact ⟨b,m,fun e sig => all e (fun v hv => sig v (List.mem_cons_of_mem _ hv))⟩
  | @use pool qs q A B memA memB pos yes no later ih =>
    obtain ⟨b,m,all⟩ := ih
    have restrict (e : Point) (sig : ∀ v∈q::qs, e v.2=v.1 ↔ d v.2=v.1) :
        inside b e := all e (fun v hv => sig v (List.mem_cons_of_mem _ hv))
    rcases Finset.mem_insert.mp m with eq|old
    · subst b
      by_cases bit : d q.2=q.1
      · exact ⟨A,memA,fun e sig => yes e (restrict e sig) ((sig q (by simp)).mpr bit)⟩
      · exact ⟨B,memB,fun e sig => no e (restrict e sig) (fun v => bit ((sig q (by simp)).mp v))⟩
    · exact ⟨b,old,restrict⟩

theorem viable_of_solves {qs : List Query} {pool : Pool} (proof : Solves pool qs)
    {r : Stock} {bs : List Box} (enough : supplies r qs) (dom : covers bs pool) : viable r bs := by
  intro d
  obtain ⟨a,m,all⟩ := pool_fiber proof d
  obtain ⟨b,bm,ab⟩ := dom a m
  refine ⟨b,bm,?_⟩
  intro h v hv
  have same := (Finset.mem_filter.mp hv).2
  let e := Function.update d h v
  have sig (q : Query) (hq : q∈qs) : e q.2=q.1 ↔ d q.2=q.1 := by
    rcases q with ⟨j,k⟩
    by_cases eq : k=h
    · subst k
      have stock : 0<r (j,h) := (List.count_pos_iff.mpr hq).trans_le (enough (j,h))
      simpa [e] using same j stock
    · simp [e,Function.update_of_ne eq]
  have hit := (all e sig) h
  exact ab h (by simpa [e] using hit)

def add (b : Box) (bs : List Box) : List Box := b :: bs.filter fun a => ¬a≤b

private theorem preserves {a b : Box} {bs : List Box} (m : a∈bs) :
    ∃ c∈add b bs, a≤c := by
  by_cases le : a≤b
  · exact ⟨b,by simp [add],le⟩
  · exact ⟨a,by simp [add,m,le],le_rfl⟩

private theorem grow_le (q : Query) {a b x y : Box} (ax : a≤x) (by' : b≤y) :
    grow q a b ≤ grow q x y := by
  intro h
  by_cases eq : h=q.2
  · simpa [grow,eq] using Finset.insert_subset_insert q.1 (by' h)
  · simpa [grow,eq] using Finset.inter_subset_inter (ax h) (by' h)

def candidates (q : Query) (bs : List Box) : List Box :=
  bs.flatMap fun a => if q.1∈a q.2 then bs.map (grow q a) else []

def queries : List Query := (List.finRange 4).flatMap fun b =>
  (List.finRange 3).map fun h => (b,h)

private theorem all_queries (q : Query) : q∈queries := by
  rcases q with ⟨b,h⟩
  simp [queries]

def search : Nat → Stock → List Box → Bool
  | 0, _, bs => decide (fullBox∈bs)
  | n+1, r, bs =>
      decide (fullBox∈bs) || (decide (viable r bs) && queries.any fun q =>
        decide (0<r q) && (candidates q bs).any fun b =>
          decide (¬∃ a∈bs, b≤a) && search n (spend r q) (add b bs))

private theorem tail_supply {q : Query} {qs : List Query} {r : Stock} (h : supplies r (q::qs)) :
    supplies r qs ∧ 0<r q ∧ supplies (spend r q) qs := by
  have head := h q
  simp only [List.count_cons_self] at head
  refine ⟨?_,by omega,?_⟩ <;> intro v <;> by_cases eq : v=q
  · subst v; omega
  · simpa [List.count_cons,eq,Ne.symm eq] using h v
  · subst v; simp [spend]; omega
  · simpa [spend,List.count_cons,eq,Ne.symm eq] using h v

theorem search_complete {qs : List Query} {pool : Pool} (proof : Solves pool qs) :
    ∀ n r bs, qs.length ≤ n → supplies r qs → covers bs pool → search n r bs=true := by
  induction proof with
  | done full =>
    intro n r bs size enough dom
    obtain ⟨a,m,top⟩ := dom fullBox full
    have eq : a=fullBox := le_antisymm (fun h => Finset.subset_univ _) top
    subst a
    cases n <;> simp [search,m]
  | skip q later ih =>
    intro n r bs size enough dom
    exact ih n r bs (by simpa using (Nat.le_succ _).trans size) (tail_supply enough).1 dom
  | @use pool qs q a b am bm pos yes no later ih =>
    intro n r bs size enough dom
    obtain ⟨tail,available,remaining⟩ := tail_supply enough
    obtain ⟨x,xm,ax⟩ := dom a am
    obtain ⟨y,ym,by'⟩ := dom b bm
    let out := grow q x y
    have sub : grow q a b ≤ out := grow_le q ax by'
    by_cases old : ∃ c∈bs, out≤c
    · obtain ⟨c,cm,oc⟩ := old
      apply ih n r bs (by simpa using (Nat.le_succ _).trans size) tail
      intro z zm
      rcases Finset.mem_insert.mp zm with eq|m
      · exact ⟨c,cm,eq ▸ sub.trans oc⟩
      · exact dom z m
    · cases n with
      | zero => simp at size
      | succ n =>
        have nextDom : covers (add out bs) (insert (grow q a b) pool) := by
          intro z zm
          rcases Finset.mem_insert.mp zm with eq|m
          · exact ⟨out,by simp [add],eq ▸ sub⟩
          · obtain ⟨w,wm,zw⟩ := dom z m
            obtain ⟨c,cm,wc⟩ := preserves (b:=out) wm
            exact ⟨c,cm,zw.trans wc⟩
        have child := ih n _ _ (by simpa using size) remaining nextDom
        have live := viable_of_solves (Solves.use q a b am bm pos yes no later) enough dom
        have output : out∈candidates q bs := by
          apply List.mem_flatMap.mpr
          refine ⟨x,xm,?_⟩
          rw [if_pos (ax q.2 pos)]
          exact List.mem_map.mpr ⟨y,ym,rfl⟩
        simp only [search,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
        exact Or.inr ⟨live,q,all_queries q,available,out,output,old,child⟩

#print axioms search_complete
end PEqualNP.Outside.OrdinaryStockSearch
namespace PEqualNP.Outside.OrdinaryStockSearch
open OrdinaryProfileChecker OrdinaryProfileTransfer
open RectangleSearch (OrdinaryQuery OrdinaryPoint absent asks rect)

def initial : List Box := List.ofFn (fun b : Bird => (fun _ : Hole => Finset.univ.erase b : Box))

theorem concrete_stock_search {qs : List OrdinaryQuery} {r : Stock} {fuel : Nat}
    (s : RectangleSearch.Solves rect asks (List.ofFn (fun i : Fin 4 => (absent i : OrdinaryPoint→Prop))) qs)
    (enough : supplies r qs) (size : qs.length ≤ fuel) : search fuel r initial=true := by
  apply search_complete (concrete_rectangle_solves s) fuel r initial size enough
  intro a mem
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,le_rfl⟩

#print axioms concrete_stock_search
end PEqualNP.Outside.OrdinaryStockSearch
namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock supplies spend search fiber viable)

abbrev Mask := BitVec 4
def colors (m : Mask) : Finset Bird := Finset.univ.filter fun b => m.getLsbD b.val
def unit (b : Bird) : Mask := (1 : Mask) <<< b.val
def maskOf (s : Bird → Bool) : Mask :=
  (if s 0 then 1 else 0) ||| (if s 1 then 2 else 0) |||
  (if s 2 then 4 else 0) ||| (if s 3 then 8 else 0)

private theorem maskOf_spec (s : Bird → Bool) (b : Bird) :
    b∈colors (maskOf s) ↔ s b=true := by revert s b; decide
private theorem and_colors : ∀ a b : Mask, colors (a &&& b)=colors a∩colors b := by decide
private theorem unit_colors : ∀ a : Mask, ∀ b : Bird, colors (a ||| unit b)=insert b (colors a) := by decide
private theorem single_colors : ∀ b : Bird, colors (unit b)={b} := by decide
private theorem mask_le : ∀ a b : Mask, (a &&& b == a) = decide (colors a⊆colors b) := by decide
private theorem colors_injective : Function.Injective colors := by
  have h : ∀ a b : Mask, colors a=colors b → a=b := by decide
  exact fun _ _ => h _ _

structure Packed where
  a : Mask
  b : Mask
  c : Mask
  deriving DecidableEq

def row (v : Packed) : Hole → Mask := ![v.a,v.b,v.c]
def box (v : Packed) : Box := fun h => colors (row v h)
def tab (s : Hole → Mask) : Packed := ⟨s 0,s 1,s 2⟩
private theorem row_tab (s : Hole → Mask) (h : Hole) : row (tab s) h=s h := by fin_cases h <;> rfl
private theorem box_injective : Function.Injective box := by
  intro a b eq
  have h (i : Hole) := colors_injective (congrFun eq i)
  cases a; cases b
  congr 1
  · exact h 0
  · exact h 1
  · exact h 2

def subset (a b : Packed) : Bool :=
  (a.a &&& b.a == a.a) && (a.b &&& b.b == a.b) && (a.c &&& b.c == a.c)
private theorem subset_iff (u v : Packed) : subset u v=true ↔ box u≤box v := by
  simp only [subset,mask_le,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ h
    fin_cases h <;> assumption
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

def top : Packed := ⟨15,15,15⟩
private theorem box_top : box top=fullBox := by
  funext h
  fin_cases h <;> decide

def gate (q : Query) (y n : Packed) : Packed := tab fun h =>
  if h=q.2 then row n h ||| unit q.1 else row y h &&& row n h
private theorem box_gate (q : Query) (y n : Packed) : box (gate q y n)=grow q (box y) (box n) := by
  funext h
  change colors (row (tab _) h) = _
  rw [row_tab]
  by_cases eq : h=q.2
  · simp only [eq,ite_true,grow,unit_colors,box]
  · simp only [eq,ite_false,grow,and_colors,box]

def rowFiber (r : Stock) (h : Hole) (j : Bird) : Mask :=
  if 0<r (j,h) then unit j else maskOf (fun b => decide (r (b,h)=0))
private theorem fiber_row (r : Stock) (d : Point) (h : Hole) :
    colors (rowFiber r h (d h))=fiber r d h := by
  ext b
  by_cases pos : 0<r (d h,h)
  · simp only [rowFiber,if_pos pos,single_colors,Finset.mem_singleton]
    constructor
    · intro e; subst b; simp [fiber]
    · intro hg
      exact ((Finset.mem_filter.mp hg).2 _ pos).mpr rfl
  · simp only [rowFiber,if_neg pos,maskOf_spec,decide_eq_true_eq]
    constructor
    · intro zero
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun j active => ⟨?_,?_⟩⟩
      · rintro rfl; omega
      · rintro rfl; omega
    · intro hg
      by_contra! active
      have positive := Nat.pos_of_ne_zero active
      have eq := ((Finset.mem_filter.mp hg).2 b positive).mp rfl
      exact pos (eq ▸ positive)

def pieces (r : Stock) (h : Hole) := ((List.finRange 4).map (rowFiber r h)).eraseDups
def fiberBoxes (r : Stock) : List Packed := (pieces r 0).flatMap fun a =>
  (pieces r 1).flatMap fun b => (pieces r 2).map fun c => ⟨a,b,c⟩

private theorem fiberBox_rep {r : Stock} {b : Packed} (m : b∈fiberBoxes r) :
    ∃ d : Point, box b=fiber r d := by
  obtain ⟨a,ma,rest⟩ := List.mem_flatMap.mp m
  obtain ⟨v,mv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp rest
  have rep (h : Hole) (s : Mask) (m : s∈pieces r h) : ∃ j, rowFiber r h j=s := by
    simpa [pieces] using m
  obtain ⟨i,rfl⟩ := rep _ _ ma
  obtain ⟨j,rfl⟩ := rep _ _ mv
  obtain ⟨k,rfl⟩ := rep _ _ mw
  let d : Point := ![i,j,k]
  refine ⟨d,?_⟩
  funext h
  rw [←fiber_row r d h]
  fin_cases h <;> rfl

def possible (r : Stock) (bs : List Packed) : Bool :=
  (fiberBoxes r).all fun f => bs.any (subset f)

private theorem possible_of_viable {r : Stock} {bs : List Packed}
    (feasible : viable r (bs.map box)) : possible r bs=true := by
  apply List.all_eq_true.mpr
  intro f m
  obtain ⟨d,eq⟩ := fiberBox_rep m
  obtain ⟨b,mem,sub⟩ := feasible d
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp mem
  exact List.any_eq_true.mpr ⟨u,um,(subset_iff _ _).mpr (eq ▸ sub)⟩

def add (b : Packed) (bs : List Packed) := b :: bs.filter fun a => !(subset a b)
private theorem decoded_add (b : Packed) (bs : List Packed) :
    (add b bs).map box = OrdinaryStockSearch.add (box b) (bs.map box) := by
  simp only [add,OrdinaryStockSearch.add,List.map_cons,List.filter_map]
  congr 2
  apply List.filter_congr
  intro a _
  by_cases h : box a≤box b
  · simp [Function.comp_def,h,(subset_iff _ _).mpr h]
  · have zero : subset a b=false := Bool.eq_false_iff.mpr (fun v => h ((subset_iff _ _).mp v))
    simp [Function.comp_def,h,zero]

def outputs (q : Query) (bs : List Packed) : List Packed := bs.flatMap fun y =>
  if (row y q.2).getLsbD q.1.val then bs.map (gate q y) else []

private theorem output_rep {q : Query} {bs : List Packed} {v : Box}
    (m : v∈OrdinaryStockSearch.candidates q (bs.map box)) : ∃ b∈outputs q bs, box b=v := by
  obtain ⟨y,ym,vm⟩ := List.mem_flatMap.mp m
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp ym
  split at vm
  next pos =>
    obtain ⟨n,nm,rfl⟩ := List.mem_map.mp vm
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp nm
    have bit : (row a q.2).getLsbD q.1.val=true := (Finset.mem_filter.mp pos).2
    refine ⟨gate q a b, List.mem_flatMap.mpr ⟨a,am,?_⟩,box_gate ..⟩
    rw [if_pos bit]
    exact List.mem_map.mpr ⟨b,bm,rfl⟩
  next => simp_all

def run : Nat → Stock → List Packed → Bool
  | 0, _, bs => decide (top∈bs)
  | n+1, r, bs =>
    decide (top∈bs) || (possible r bs && OrdinaryStockSearch.queries.any fun q =>
      decide (0<r q) && (outputs q bs).any fun b =>
        !(bs.any (subset b)) && run n (spend r q) (add b bs))

theorem run_of_search (n : Nat) : ∀ r bs, search n r (bs.map box)=true → run n r bs=true := by
  have full {bs : List Packed} (m : fullBox∈bs.map box) : top∈bs := by
    obtain ⟨v,vm,eq⟩ := List.mem_map.mp m
    exact box_injective (eq.trans box_top.symm) ▸ vm
  induction n with
  | zero =>
    intro r bs win
    exact decide_eq_true (full (of_decide_eq_true win))
  | succ n ih =>
    intro r bs win
    simp only [search,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at win
    simp only [run,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true']
    rcases win with fin|⟨live,q,qm,stock,g,gm,fresh,tail⟩
    · exact Or.inl (full fin)
    · obtain ⟨b,bm,rfl⟩ := output_rep gm
      refine Or.inr ⟨possible_of_viable live,q,qm,stock,b,bm,?_,?_⟩
      · apply Bool.eq_false_iff.mpr
        intro seen
        obtain ⟨v,vm,sub⟩ := List.any_eq_true.mp seen
        exact fresh ⟨box v,List.mem_map.mpr ⟨v,vm,rfl⟩,(subset_iff _ _).mp sub⟩
      · exact ih _ _ (decoded_add b bs ▸ tail)

def initial : List Packed := (List.finRange 4).map fun bird : Bird =>
  let m := ~~~(unit bird)
  ⟨m,m,m⟩

theorem initial_boxes : initial.map box=OrdinaryStockSearch.initial := by
  have eq : ∀ b : Bird, colors (~~~(unit b))=Finset.univ.erase b := by decide
  have leaf (b : Bird) : box ⟨~~~(unit b),~~~(unit b),~~~(unit b)⟩ =
      fun _ : Hole => Finset.univ.erase b := by
    funext h
    fin_cases h <;> exact eq b
  simp [initial,OrdinaryStockSearch.initial,List.finRange,leaf]

theorem concrete_run {qs : List RectangleSearch.OrdinaryQuery} {r : Stock} {n : Nat}
    (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks
      (List.ofFn (fun i : Fin 4 => (RectangleSearch.absent i : RectangleSearch.OrdinaryPoint→Prop))) qs)
    (enough : supplies r qs) (size : qs.length≤n) : run n r initial=true := by
  apply run_of_search
  rw [initial_boxes]
  exact OrdinaryStockSearch.concrete_stock_search s enough size

#print axioms run_of_search
#print axioms concrete_run
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock supplies spend fiber covers)

def keepMax (b : Packed) (bs : List Packed) : List Packed :=
  if bs.any (subset b) then bs else add b bs

private theorem add_preserves {a b : Packed} {bs : List Packed} (m : a∈bs) :
    ∃ c∈add b bs, box a≤box c := by
  by_cases sub : subset a b=true
  · exact ⟨b,by simp [add],(subset_iff _ _).mp sub⟩
  · exact ⟨a,by simp [add,m,sub],le_rfl⟩

private theorem kept (a b : Packed) (bs : List Packed) (origin : a=b ∨ a∈bs) :
    ∃ c∈keepMax b bs, box a≤box c := by
  unfold keepMax
  split
  next h =>
    rcases origin with rfl|m
    · obtain ⟨c,mc,sub⟩ := List.any_eq_true.mp h
      exact ⟨c,mc,(subset_iff _ _).mp sub⟩
    · exact ⟨a,m,le_rfl⟩
  next =>
    rcases origin with rfl|m
    · exact ⟨a,by simp [add],le_rfl⟩
    · exact add_preserves m

def maxima (ls : List Packed) := ls.foldr keepMax []

private theorem maxima_cover {a : Packed} {ls : List Packed} (h : a∈ls) :
    ∃ b∈maxima ls, box a≤box b := by
  induction ls with
  | nil => simp at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with e|m
    · exact kept a c (maxima cs) (Or.inl e)
    · obtain ⟨b,bm,ab⟩ := ih m
      obtain ⟨z,zm,bz⟩ := kept b c (maxima cs) (Or.inr bm)
      exact ⟨z,zm,ab.trans bz⟩

def need (r : Stock) (bs : List Packed) : Packed :=
  ((fiberBoxes r).filter fun f =>
    (f.a ||| f.b ||| f.c == 15) && !(bs.any (subset f))).foldr
      (fun f x => ⟨f.a ||| x.a, f.b ||| x.b, f.c ||| x.c⟩) ⟨0,0,0⟩

private theorem mask_join : ∀ a b c : Mask,
    (a &&& c == a) = true → (b &&& c == b) = true →
      ((a ||| b) &&& c == (a ||| b)) = true := by decide

private theorem need_le {r : Stock} {b : Packed} {bs : List Packed}
    (live : OrdinaryStockSearch.viable r ((add b bs).map box)) : subset (need r bs) b=true := by
  let ls := (fiberBoxes r).filter fun f =>
    (f.a ||| f.b ||| f.c == 15) && !(bs.any (subset f))
  have every (f : Packed) (m : f∈ls) : subset f b=true := by
    obtain ⟨fm,miss⟩ := List.mem_filter.mp m
    obtain ⟨d,eq⟩ := fiberBox_rep fm
    obtain ⟨v,vm,fv⟩ := live d
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp vm
    have cmp := (subset_iff f z).mpr (eq ▸ fv)
    rcases List.mem_cons.mp zm with e|old
    · exact e ▸ cmp
    · have hit := List.any_eq_true.mpr ⟨z,(List.mem_filter.mp old).1,cmp⟩
      simp [hit] at miss
  have foldOk (xs : List Packed) (all : ∀ f∈xs, subset f b=true) :
      subset (xs.foldr (fun f x => ⟨f.a ||| x.a, f.b ||| x.b, f.c ||| x.c⟩)
        (⟨0,0,0⟩ : Packed)) b=true := by
    induction xs with
    | nil => simp [subset]
    | cons f fs ih =>
      have head := all f (List.mem_cons_self ..)
      have tail := ih (fun x m => all x (List.mem_cons_of_mem _ m))
      simp only [List.foldr_cons,subset,Bool.and_eq_true] at head tail ⊢
      exact ⟨⟨mask_join _ _ _ head.1.1 tail.1.1,mask_join _ _ _ head.1.2 tail.1.2⟩,
        mask_join _ _ _ head.2 tail.2⟩
  exact foldOk ls every

def boxCode (b : Packed) : Nat := b.a.toNat + 16 * b.b.toNat + 256 * b.c.toNat
def place (b : Packed) : List Packed → List Packed
  | [] => [b]
  | x::xs => if boxCode b≤boxCode x then b::x::xs else x::place b xs
def sortPool (bs : List Packed) := bs.foldr place []

private theorem mem_place (a b : Packed) (bs : List Packed) :
    a∈place b bs ↔ a=b ∨ a∈bs := by
  induction bs with
  | nil => simp [place]
  | cons x xs ih =>
    by_cases first : boxCode b≤boxCode x
    · simp [place,first]
    · simp [place,first,ih,or_left_comm]
private theorem mem_sort (a : Packed) (bs : List Packed) : a∈sortPool bs ↔ a∈bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    change a∈place x (sortPool xs) ↔ a∈x::xs
    simp [mem_place,ih]

private theorem covers_sort {bs : List Packed} {pool : Pool} (dom : covers (bs.map box) pool) :
    covers ((sortPool bs).map box) pool := by
  intro a am
  obtain ⟨d,dm,ad⟩ := dom a am
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp dm
  exact ⟨box b,List.mem_map.mpr ⟨b,(mem_sort b bs).mpr bm,rfl⟩,ad⟩

def fast : Nat → Stock → List Packed → Bool
  | 0, _, bs => decide (top∈bs)
  | n+1, r, bs => decide (top∈bs) || OrdinaryStockSearch.queries.any fun q =>
    decide (0<r q) &&
      let next := spend r q
      let required := need next bs
      let options := (outputs q bs).filter fun b => subset required b && !(bs.any (subset b))
      (maxima options).any fun b => fast n next (sortPool (add b bs))

theorem fast_complete {qs : List Query} {pool : Pool} (win : Solves pool qs) :
    ∀ n r bs, qs.length≤n → supplies r qs → covers (bs.map box) pool → fast n r bs=true := by
  induction win with
  | done full =>
    intro n r bs size enough dom
    obtain ⟨c,m,sub⟩ := dom fullBox full
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp m
    have eq := box_injective ((le_antisymm (fun h => Finset.subset_univ _) sub).trans box_top.symm)
    subst b
    cases n <;> simp [fast,bm]
  | skip q later ih =>
    intro n r bs size enough dom
    exact ih n r bs (by simpa using (Nat.le_succ _).trans size)
      (OrdinaryStockSearch.tail_supply enough).1 dom
  | @use pool qs q a b am bm pos yes no later ih =>
    intro n r bs size enough dom
    obtain ⟨tail,available,remaining⟩ := OrdinaryStockSearch.tail_supply enough
    obtain ⟨u,mu,au⟩ := dom a am
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp mu
    obtain ⟨v,mv,bv⟩ := dom b bm
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp mv
    let z := gate q x y
    have sub : grow q a b≤box z := by
      rw [show box z=grow q (box x) (box y) from box_gate ..]
      exact OrdinaryStockSearch.grow_le q au bv
    by_cases old : (bs.any (subset z))=true
    · obtain ⟨w,wm,zw⟩ := List.any_eq_true.mp old
      apply ih n r bs (by simpa using (Nat.le_succ _).trans size) tail
      intro c hc
      rcases Finset.mem_insert.mp hc with eq|m
      · exact ⟨box w,List.mem_map.mpr ⟨w,wm,rfl⟩,eq ▸ sub.trans ((subset_iff _ _).mp zw)⟩
      · exact dom c m
    · cases n with
      | zero => simp at size
      | succ n =>
        have extend (w : Packed) (le : box z≤box w) :
            covers ((add w bs).map box) (insert (grow q a b) pool) := by
          intro c hc
          rcases Finset.mem_insert.mp hc with eq|m
          · exact ⟨box w,List.mem_map.mpr ⟨w,by simp [add],rfl⟩,eq ▸ sub.trans le⟩
          · obtain ⟨d,dm,cd⟩ := dom c m
            obtain ⟨e,em,rfl⟩ := List.mem_map.mp dm
            obtain ⟨f,fm,ef⟩ := add_preserves (b:=w) em
            exact ⟨box f,List.mem_map.mpr ⟨f,fm,rfl⟩,cd.trans ef⟩
        have needOk := need_le (OrdinaryStockSearch.viable_of_solves later remaining (extend z le_rfl))
        have on : (row x q.2).getLsbD q.1.val=true := (Finset.mem_filter.mp (au q.2 pos)).2
        have zm : z∈outputs q bs := List.mem_flatMap.mpr ⟨x,xm,by
          rw [if_pos on]; exact List.mem_map.mpr ⟨y,ym,rfl⟩⟩
        have accept : z ∈ (outputs q bs).filter (fun k =>
          subset (need (spend r q) bs) k && !(bs.any (subset k))) :=
          List.mem_filter.mpr ⟨zm,by simp [needOk,old]⟩
        obtain ⟨w,wm,le⟩ := maxima_cover accept
        have sol := ih n _ _ (by simpa using size) remaining (covers_sort (extend w le))
        simp only [fast,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
        exact Or.inr ⟨q,OrdinaryStockSearch.all_queries q,available,w,wm,sol⟩

theorem concrete_fast {qs : List Query} {r : Stock} {n : Nat}
    (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks
      (List.ofFn (fun i : Fin 4 => (RectangleSearch.absent i : RectangleSearch.OrdinaryPoint→Prop))) qs)
    (enough : supplies r qs) (size : qs.length≤n) : fast n r initial=true := by
  apply fast_complete (OrdinaryProfileTransfer.concrete_rectangle_solves s) n r initial size enough
  rw [initial_boxes]
  intro a mem
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,le_rfl⟩

#print axioms concrete_fast
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock spend)

def unpack (x : Nat) : Packed := ⟨BitVec.ofNat 4 x,
  BitVec.ofNat 4 (x >>> 4), BitVec.ofNat 4 (x >>> 8)⟩

abbrev Move := Query × Packed

def checkMoves (r : Stock) (bs : List Packed) (table : List Move) : Bool :=
  !(bs.contains top) && OrdinaryStockSearch.queries.all fun q =>
    if 0<r q then
      let required := need (spend r q) bs
      let options := (outputs q bs).filter fun b => subset required b && !(bs.any (subset b))
      (maxima options).all fun b => decide ((q,b)∈table)
    else true

theorem replay {r : Stock} {bs : List Packed} {table : List Move} (n : Nat)
    (checked : checkMoves r bs table=true)
    (children : ∀ m∈table, fast n (spend r m.1) (sortPool (add m.2 bs))=false) :
    fast (n+1) r bs=false := by
  apply Bool.eq_false_iff.mpr
  intro win
  simp only [fast,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at win
  simp only [checkMoves,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at checked
  rcases win with topMem|⟨q,qm,avail,b,bm,sol⟩
  · simpa [topMem] using checked.1
  · have h := checked.2 q qm
    rw [if_pos avail] at h
    have inTable := of_decide_eq_true (List.all_eq_true.mp h b bm)
    have lose := children (q,b) inTable
    simp only at lose
    exact Bool.false_ne_true (lose ▸ sol)

#print axioms replay
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch.CompactReplay
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock spend)

structure Edge where
  q : Nat
  out : Nat
  child : Nat
  deriving Inhabited

structure Entry where
  fuel : Nat
  code : Nat
  boxes : List Nat
  edges : List Edge
  deriving Inhabited

def stock (a : Entry) (q : Query) : Nat :=
  (a.code >>> (2*(4*q.2.val+q.1.val))) % 4
def pool (a : Entry) : List Packed := a.boxes.map unpack
def move (e : Edge) : Move := ((Fin.ofNat 4 (e.q%4),Fin.ofNat 3 (e.q/4)),unpack e.out)
def entry (xs : Array Entry) (i : Nat) := xs[i]?.getD default

def childOK (xs : Array Entry) (i : Nat) (e : Edge) : Bool :=
  let a := entry xs i
  let b := entry xs e.child
  let m := move e
  decide (e.child < i) && decide (b.fuel+1=a.fuel) &&
    decide (∀ q, spend (stock a) m.1 q=stock b q) &&
    decide (sortPool (add m.2 (pool a))=pool b)

def ok (xs : Array Entry) (i : Nat) : Bool :=
  let a := entry xs i
  if a.fuel=0 then decide (top∉pool a)
  else checkMoves (stock a) (pool a) (a.edges.map move) && a.edges.all (childOK xs i)

theorem from_table {xs : Array Entry} (i : Nat) (all : ∀ j, j ≤ i → ok xs j=true) :
    fast (entry xs i).fuel (stock (entry xs i)) (pool (entry xs i))=false := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let a := entry xs i
    change fast a.fuel (stock a) (pool a)=false
    have checked := all i le_rfl
    change (if a.fuel=0 then decide (top∉pool a)
      else checkMoves (stock a) (pool a) (a.edges.map move) && a.edges.all (childOK xs i))=true at checked
    cases size : a.fuel with
    | zero =>
      simp only [size,ite_true,decide_eq_true_eq] at checked
      simp [fast,checked]
    | succ n =>
      simp only [size,Nat.succ_ne_zero,ite_false,Bool.and_eq_true,List.all_eq_true] at checked
      apply replay n checked.1
      intro m hm
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp hm
      have valid := checked.2 e em
      simp only [childOK,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨⟨lower,len⟩,st⟩,ps⟩ := valid
      have fuel : (entry xs e.child).fuel = n := by change _+1=a.fuel at len; omega
      have dead := ih e.child lower (fun j hj => all j (hj.trans (Nat.le_of_lt lower)))
      rw [fuel] at dead
      rw [funext st,ps]
      exact dead

#print axioms from_table

theorem checked_join (P : Nat → Prop) (s n m : Nat)
    (left : ∀ x : Fin n, P (s+x.val)) (right : ∀ x : Fin m, P ((s+n)+x.val)) :
    ∀ x : Fin (n+m), P (s+x.val) := by
  intro x
  by_cases first : x.val < n
  · exact left ⟨x.val,first⟩
  · have bound := x.isLt
    have proof := right ⟨x.val-n,by omega⟩
    change P ((s+n)+(x.val-n)) at proof
    have eq : (s+n)+(x.val-n)=s+x.val := by omega
    rwa [eq] at proof

end PEqualNP.Outside.OrdinaryPackedSearch.CompactReplay

namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock spend)

private theorem maxima_subset {b : Packed} (ls : List Packed) (m : b∈maxima ls) : b∈ls := by
  induction ls with
  | nil => exact m
  | cons x xs ih =>
    change b∈keepMax x (maxima xs) at m
    unfold keepMax at m
    split at m
    next => exact List.mem_cons_of_mem _ (ih m)
    next =>
      rcases List.mem_cons.mp m with eq|old
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp old).1)

def join (a b : Packed) : Packed := ⟨a.a ||| b.a,a.b ||| b.b,a.c ||| b.c⟩
def bot : Packed := ⟨0,0,0⟩
private theorem subset_join_l (a b : Packed) : box a≤box (join a b) := by
  have bit : ∀ x y : Mask, (x &&& (x ||| y) == x)=true := by decide
  apply (subset_iff _ _).mp
  simp [subset,join,bit]
private theorem subset_join_r (a b : Packed) : box b≤box (join a b) := by
  have bit : ∀ x y : Mask, (y &&& (x ||| y) == y)=true := by decide
  apply (subset_iff _ _).mp
  simp [subset,join,bit]
private theorem join_subset {a b c : Packed} (ac : box a≤box c) (bc : box b≤box c) :
    box (join a b)≤box c := by
  have x := (subset_iff _ _).mpr ac
  have y := (subset_iff _ _).mpr bc
  apply (subset_iff _ _).mp
  simp only [subset,Bool.and_eq_true,join] at x y ⊢
  exact ⟨⟨mask_join _ _ _ x.1.1 y.1.1,mask_join _ _ _ x.1.2 y.1.2⟩,mask_join _ _ _ x.2 y.2⟩

def probe (r : Stock) (x : Nat) : Packed :=
  ⟨rowFiber r 0 (Fin.ofNat 4 x), rowFiber r 1 (Fin.ofNat 4 (x/4)),
    rowFiber r 2 (Fin.ofNat 4 (x/16))⟩

private theorem probe_mem (r : Stock) (x : Nat) : probe r x∈fiberBoxes r := by
  have one (h : Hole) (b : Bird) : rowFiber r h b∈pieces r h := by
    simp [pieces]
  apply List.mem_flatMap.mpr
  refine ⟨_,one 0 _,List.mem_flatMap.mpr ⟨_,one 1 _,List.mem_map.mpr ⟨_,one 2 _,rfl⟩⟩⟩

def requiredFiber (bs : List Packed) (f : Packed) :=
  (f.a ||| f.b ||| f.c == 15) && !(bs.any (subset f))
def witnessNeed (r : Stock) (bs : List Packed) (hints : List Nat) : Packed :=
  ((hints.map (probe r)).filter (requiredFiber bs)).foldr join bot

private theorem witness_le {r : Stock} {bs : List Packed} (hints : List Nat) :
    box (witnessNeed r bs hints)≤box (need r bs) := by
  let ls := (fiberBoxes r).filter (requiredFiber bs)
  have full : need r bs=ls.foldr join bot := rfl
  have take {f : Packed} (as : List Packed) (m : f∈as) : box f≤box (as.foldr join bot) := by
    induction as with
    | nil => simp at m
    | cons g gs ih =>
      rcases List.mem_cons.mp m with eq|mem
      · exact eq ▸ subset_join_l g _
      · exact (ih mem).trans (subset_join_r g _)
  have inside (f : Packed) (m : f∈(hints.map (probe r)).filter (requiredFiber bs)) :
      box f≤box (need r bs) := by
    obtain ⟨fm,req⟩ := List.mem_filter.mp m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp fm
    rw [full]
    exact take ls (List.mem_filter.mpr ⟨probe_mem r x,req⟩)
  have up (as : List Packed) (mem : ∀ a∈as,box a≤box (need r bs)) :
      box (as.foldr join bot)≤box (need r bs) := by
    induction as with
    | nil => apply (subset_iff _ _).mp; simp [subset,bot]
    | cons a as ih =>
      exact join_subset (mem _ (List.mem_cons_self ..)) (ih fun x m => mem x (List.mem_cons_of_mem _ m))
  exact up _ inside

def quickMoves (r : Stock) (bs : List Packed) (hints : Query→List Nat) (table : List Move) :=
  !(bs.contains top) && OrdinaryStockSearch.queries.all fun q =>
    if 0<r q then
      let w := witnessNeed (spend r q) bs (hints q)
      (outputs q bs).all fun b => !(subset w b) || bs.any (subset b) || decide ((q,b)∈table)
    else true

theorem check_of_quick {r : Stock} {bs : List Packed} {hints : Query→List Nat} {table : List Move}
    (quick : quickMoves r bs hints table=true) : checkMoves r bs table=true := by
  simp only [quickMoves,Bool.and_eq_true,List.all_eq_true] at quick
  simp only [checkMoves,Bool.and_eq_true,List.all_eq_true]
  refine ⟨quick.1,?_⟩
  intro q qm
  have qh := quick.2 q qm
  by_cases has : 0<r q
  · simp only [if_pos has,List.all_eq_true] at qh ⊢
    intro b bm
    obtain ⟨origin,both⟩ := List.mem_filter.mp (maxima_subset _ bm)
    simp only [Bool.and_eq_true] at both
    have req := both
    have weak := (subset_iff _ _).mpr ((witness_le (hints q)).trans ((subset_iff _ _).mp req.1))
    have fresh : bs.any (subset b)=false := by simpa using req.2
    simpa [weak,fresh] using qh b origin
  · simp [has]

#print axioms check_of_quick
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch.CompactReplay
open OrdinaryProfileChecker

def decodeHints : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | n+1, c+1 => c%64 :: decodeHints n (c/64)

def quickOK (xs : Array Entry) (hs : Array (List Nat)) (i : Nat) : Bool :=
  let a := entry xs i
  let row := hs[i]?.getD []
  let hints (q : Query) := decodeHints 12 (row.getD (4*q.2.val+q.1.val) 0)
  if a.fuel=0 then decide (top∉pool a)
  else quickMoves (stock a) (pool a) hints (a.edges.map move) && a.edges.all (childOK xs i)

theorem ok_of_hints {xs : Array Entry} {hs : Array (List Nat)} {i : Nat}
    (good : quickOK xs hs i=true) : ok xs i=true := by
  unfold quickOK at good
  unfold ok
  dsimp only at good ⊢
  split
  next zero => simpa only [zero,ite_true] using good
  next nz =>
    simp only [nz,ite_false,Bool.and_eq_true] at good ⊢
    exact ⟨check_of_quick good.1,good.2⟩

#print axioms ok_of_hints
end PEqualNP.Outside.OrdinaryPackedSearch.CompactReplay

namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock spend supplies)

private theorem finish_top {n : Nat} {r : Stock} {bs : List Packed} {p : Pool}
    (into : ∀ b∈bs,box b∈p) (has : top∈bs) :
    ∃ qs : List Query, qs.length≤n ∧ supplies r qs ∧ Solves p qs := by
  refine ⟨[],Nat.zero_le _,fun _ => Nat.zero_le _,.done ?_⟩
  exact box_top ▸ into top has

private theorem cons_supply {r : Stock} {q : Query} {qs : List Query}
    (positive : 0<r q) (rest : supplies (spend r q) qs) : supplies r (q::qs) := by
  intro v
  have lower := rest v
  by_cases same : v=q
  · subst v
    simp only [List.count_cons_self]
    simp [spend] at lower
    omega
  · simpa [spend,List.count_cons,same,Ne.symm same] using lower

theorem fast_witness (n : Nat) : ∀ (r : Stock) (bs : List Packed) (p : Pool),
    (∀ b∈bs,box b∈p) → fast n r bs=true →
      ∃ qs : List Query, qs.length≤n ∧ supplies r qs ∧ Solves p qs := by
  classical
  induction n with
  | zero =>
    intro r bs p into win
    exact finish_top into (of_decide_eq_true win)
  | succ n ih =>
    intro r bs p into win
    simp only [fast,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at win
    rcases win with done|⟨q,_,avail,b,allowed,child⟩
    · exact finish_top into done
    have output := (List.mem_filter.mp (maxima_subset _ allowed)).1
    obtain ⟨y,ym,other⟩ := List.mem_flatMap.mp output
    split at other
    next yes =>
      obtain ⟨z,zm,rfl⟩ := List.mem_map.mp other
      have pos : q.1 ∈ box y q.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
      have next (c : Packed) (m : c∈sortPool (add (gate q y z) bs)) :
          box c∈insert (grow q (box y) (box z)) p := by
        rcases List.mem_cons.mp ((mem_sort c _).mp m) with eq|old
        · exact Finset.mem_insert.mpr (Or.inl (eq ▸ box_gate q y z))
        · exact Finset.mem_insert_of_mem (into c (List.mem_filter.mp old).1)
      obtain ⟨qs,len,stock,proof⟩ := ih _ _ _ next child
      exact ⟨q::qs,Nat.succ_le_succ len,cons_supply avail stock,
        .use q _ _ (into _ ym) (into _ zm) pos (grow_yes_slice _ _ _ pos)
          (grow_no_slice _ _ _) proof⟩
    next no => simp at other

theorem fast_mono {n m : Nat} {r s : Stock} {bs cs : List Packed}
    (fuel : n≤m) (extra : ∀ q,r q≤s q)
    (dom : ∀ b∈bs, ∃ c∈cs,subset b c=true) (win : fast n r bs=true) :
    fast m s cs=true := by
  classical
  let p := (bs.map box).toFinset
  obtain ⟨qs,len,stock,proof⟩ := fast_witness n r bs p (fun b h =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,h,rfl⟩)) win
  apply fast_complete proof m s cs (len.trans fuel) (fun q => (stock q).trans (extra q))
  intro a ha
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨c,cm,wide⟩ := dom b bm
  exact ⟨_,List.mem_map.mpr ⟨c,cm,rfl⟩,(subset_iff b c).mp wide⟩

#print axioms fast_mono
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock supplies)

def renamed (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (a : Box) : Box :=
  fun h => (a (hp.symm h)).map bp.toEmbedding
def queryEquiv (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) : Equiv.Perm Query :=
  bp.prodCongr hp
def renamedPool (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (p : Pool) : Pool :=
  p.image (renamed hp bp)

private theorem mem_renamed (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (a : Box) (h : Hole) (b : Bird) : b∈renamed hp bp a h ↔ bp.symm b∈a (hp.symm h) := by
  constructor
  · rintro m
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp m
    have key : v=bp.symm b := bp.injective (eq.trans (bp.apply_symm_apply b).symm)
    exact key ▸ hv
  · intro m
    exact Finset.mem_map.mpr ⟨_,m,bp.apply_symm_apply b⟩

private theorem map_grow (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (q : Query) (a b : Box) : renamed hp bp (grow q a b) =
    grow (queryEquiv hp bp q) (renamed hp bp a) (renamed hp bp b) := by
  funext h
  ext d
  by_cases same : h=hp q.2
  · subst h
    simp [mem_renamed,queryEquiv,grow,Equiv.symm_apply_eq]
  · have off : hp.symm h≠q.2 := fun e => same (by rw [←e,hp.apply_symm_apply])
    simp [mem_renamed,queryEquiv,grow,same,off]

theorem transport (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) {p : Pool} {qs : List Query}
    (s : Solves p qs) : Solves (renamedPool hp bp p) (qs.map (queryEquiv hp bp)) := by
  induction s with
  | done full =>
    apply Solves.done
    refine Finset.mem_image.mpr ⟨fullBox,full,?_⟩
    funext h
    ext b
    simp [mem_renamed,fullBox]
  | skip q later ih => exact .skip _ ih
  | use q a b ma mb pos _ _ later ih =>
    have pa : renamed hp bp a∈renamedPool hp bp _ := Finset.mem_image_of_mem _ ma
    have pb : renamed hp bp b∈renamedPool hp bp _ := Finset.mem_image_of_mem _ mb
    have positive : (queryEquiv hp bp q).1∈renamed hp bp a (queryEquiv hp bp q).2 := by
      simpa [mem_renamed,queryEquiv] using pos
    apply Solves.use _ _ _ pa pb positive (grow_yes_slice _ _ _ positive) (grow_no_slice _ _ _)
    simpa only [renamedPool,Finset.image_insert,map_grow] using ih

private theorem count_equiv {A : Type} [DecidableEq A] (e : Equiv.Perm A) (q : A) (xs : List A) :
    (xs.map e).count q=xs.count (e.symm q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih]
    by_cases hit : e x=q
    · have old : x=e.symm q := e.injective (hit.trans (e.apply_symm_apply q).symm)
      simp [hit,old]
    · have off : x≠e.symm q := fun h => hit (h ▸ e.apply_symm_apply q)
      simp [hit,off]

theorem fast_renamed (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    {n m : Nat} {r s : Stock} {bs cs : List Packed}
    (fuel : n≤m) (enough : ∀ q, r q≤s (queryEquiv hp bp q))
    (cover : ∀ b∈bs, ∃ c∈cs,renamed hp bp (box b)≤box c)
    (win : fast n r bs=true) : fast m s cs=true := by
  classical
  let p := (bs.map box).toFinset
  obtain ⟨qs,len,stock,proof⟩ := fast_witness n r bs p (fun b h =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,h,rfl⟩)) win
  apply fast_complete (transport hp bp proof) m s cs (by simpa using len.trans fuel)
  · intro q
    rw [count_equiv]
    exact (stock _).trans (by simpa using enough ((queryEquiv hp bp).symm q))
  · intro a ha
    obtain ⟨b,bm,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp bm)
    obtain ⟨c,cm,wide⟩ := cover v vm
    exact ⟨_,List.mem_map.mpr ⟨c,cm,rfl⟩,wide⟩

#print axioms fast_renamed
end PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism

namespace PEqualNP.Outside.OrdinaryPackedSearch
open OrdinaryProfileChecker
open OrdinaryStockSearch (Stock spend)

def coversMove (q : Query) (b : Packed) (m : Move) : Bool :=
  decide (m.1=q) && subset b m.2

def quickCover (r : Stock) (bs : List Packed) (hints : Query → List Nat) (table : List Move) : Bool :=
  !(bs.contains top) && OrdinaryStockSearch.queries.all fun q =>
    if 0<r q then
      let w := witnessNeed (spend r q) bs (hints q)
      (outputs q bs).all fun b => !(subset w b) || bs.any (subset b) || table.any (coversMove q b)
    else true

private theorem larger_next {b c : Packed} {bs : List Packed} (le : subset b c=true)
    (x : Packed) (mem : x∈sortPool (add b bs)) :
    ∃ y∈sortPool (add c bs), subset x y=true := by
  rcases List.mem_cons.mp ((mem_sort x _).mp mem) with eq|old
  · exact ⟨c,(mem_sort _ _).mpr (List.mem_cons_self ..),eq ▸ le⟩
  · obtain ⟨z,zm,xz⟩ := add_preserves (b:=c) (List.mem_filter.mp old).1
    exact ⟨z,(mem_sort _ _).mpr zm,(subset_iff x z).mpr xz⟩

theorem replay_cover {r : Stock} {bs : List Packed} {hints : Query → List Nat} {table : List Move}
    (n : Nat) (checked : quickCover r bs hints table=true)
    (children : ∀ m∈table, fast n (spend r m.1) (sortPool (add m.2 bs))=false) :
    fast (n+1) r bs=false := by
  apply Bool.eq_false_iff.mpr
  intro win
  simp only [fast,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at win
  simp only [quickCover,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at checked
  rcases win with full|⟨q,qm,pos,b,bm,tail⟩
  · simpa [full] using checked.1
  · obtain ⟨output,ok⟩ := List.mem_filter.mp (maxima_subset _ bm)
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    have matchNeed := (subset_iff _ _).mpr ((witness_le (hints q)).trans ((subset_iff _ _).mp ok.1))
    have row := checked.2 q qm
    rw [if_pos pos] at row
    have which := List.all_eq_true.mp row b output
    simp only [matchNeed,ok.2,Bool.not_true,Bool.false_or,List.any_eq_true] at which
    obtain ⟨⟨q',c⟩,present,can⟩ := which
    obtain ⟨eq,included⟩ := (by simpa [coversMove] using can : q'=q ∧ subset b c=true)
    subst q'
    have wider := fast_mono le_rfl (fun _ => le_rfl) (larger_next included) tail
    have no := children (q,c) present
    exact Bool.false_ne_true (no ▸ wider)

#print axioms replay_cover
end PEqualNP.Outside.OrdinaryPackedSearch

namespace PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism
open OrdinaryProfileChecker
def birdOfNat (n : Nat) : Bird := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
def holeOfNat (n : Nat) : Hole := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private def holePermTable : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def birdPermTable : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

private def holeInvTable : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[2,0,1],[1,2,0],[2,1,0]]

private def birdInvTable : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,3,1,2],[0,2,3,1],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[2,0,1,3],[3,0,1,2],[2,0,3,1],[3,0,2,1],
   [1,2,0,3],[1,3,0,2],[2,1,0,3],[3,1,0,2],[2,3,0,1],[3,2,0,1],
   [1,2,3,0],[1,3,2,0],[2,1,3,0],[3,1,2,0],[2,3,1,0],[3,2,1,0]]

private def codedHolePermFun (i : Fin 6) (h : Hole) : Hole :=
  holeOfNat ((holePermTable.getD i.val []).getD h.val 0)

private def codedBirdPermFun (i : Fin 24) (b : Bird) : Bird :=
  birdOfNat ((birdPermTable.getD i.val []).getD b.val 0)

private def codedHoleInvFun (i : Fin 6) (h : Hole) : Hole :=
  holeOfNat ((holeInvTable.getD i.val []).getD h.val 0)

private def codedBirdInvFun (i : Fin 24) (b : Bird) : Bird :=
  birdOfNat ((birdInvTable.getD i.val []).getD b.val 0)

private def codedHolePerm (i : Fin 6) : Equiv.Perm Hole :=
  Equiv.mk (codedHolePermFun i) (codedHoleInvFun i)
    (by intro h; fin_cases i <;> fin_cases h <;> decide)
    (by intro h; fin_cases i <;> fin_cases h <;> decide)

private def codedBirdPerm (i : Fin 24) : Equiv.Perm Bird :=
  Equiv.mk (codedBirdPermFun i) (codedBirdInvFun i)
    (by intro b; fin_cases i <;> fin_cases b <;> decide)
    (by intro b; fin_cases i <;> fin_cases b <;> decide)


end PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism
namespace PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism
open OrdinaryProfileChecker OrdinaryStockSearch CompactReplay

def holeMove (p : Nat) := codedHolePerm (Fin.ofNat 6 (p/24))
def birdMove (p : Nat) := codedBirdPerm (Fin.ofNat 24 p)
def movedBox (p : Nat) (a : Packed) := tab fun h =>
  maskOf fun b => (row a ((holeMove p).symm h)).getLsbD ((birdMove p).symm b).val

theorem moved_box (p : Nat) (a : Packed) :
    box (movedBox p a)=renamed (holeMove p) (birdMove p) (box a) := by
  funext h
  ext b
  rw [mem_renamed]
  change b∈colors (row (tab _) h) ↔ _
  rw [row_tab,maskOf_spec]
  exact (by simp [box,colors])

private def colorRows : Array Nat := #[0xfedcba9876543210,0xfedc7654ba983210,0xfebadc9876325410,0xfeba7632dc985410,0xfe76dc54ba329810,0xfe76ba32dc549810,0xfdecb9a875643120,0xfdec7564b9a83120,0xfdb9eca875316420,0xfdb97531eca86420,0xfd75ec64b931a820,0xfd75b931ec64a820,0xfbead9c873625140,0xfbea7362d9c85140,0xfbd9eac873516240,0xfbd97351eac86240,0xfb73ea62d951c840,0xfb73d951ea62c840,0xf7e6d5c4b3a29180,0xf7e6b3a2d5c49180,0xf7d5e6c4b391a280,0xf7d5b391e6c4a280,0xf7b3e6a2d591c480,0xf7b3d591e6a2c480]
private def permRow (p : Fin 24) (m : Mask) : Mask :=
  BitVec.ofNat 4 ((colorRows[p.val]?.getD 0) >>> (4*m.toNat))
set_option maxHeartbeats 1200000 in
private theorem permRow_spec : ∀ (p : Fin 24) (m : Mask), permRow p m=
    maskOf (fun b => m.getLsbD ((codedBirdPerm p).symm b).val) := by decide +kernel

def fastBox (p : Nat) (a : Packed) := tab fun h =>
  permRow (Fin.ofNat 24 p) (row a ((holeMove p).symm h))

private theorem fastBox_eq (p : Nat) (a : Packed) : fastBox p a=movedBox p a := by
  simp only [fastBox,movedBox,permRow_spec,birdMove]

def mapsInto (p : Nat) (r s : Stock) (bs cs : List Packed) : Bool :=
  queries.all (fun q => decide (r q≤s (queryEquiv (holeMove p) (birdMove p) q))) &&
  bs.all (fun b => cs.any (subset (fastBox p b)))

theorem maps_sound {n m : Nat} {r s : Stock} {bs cs : List Packed} {p : Nat}
    (fuel : n≤m) (ok : mapsInto p r s bs cs=true) (win : fast n r bs=true) : fast m s cs=true := by
  simp only [mapsInto,fastBox_eq,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  apply fast_renamed (holeMove p) (birdMove p) fuel (fun q => ok.1 q (all_queries q)) _ win
  intro b bm
  obtain ⟨c,cm,sub⟩ := ok.2 b bm
  exact ⟨c,cm,moved_box p b ▸ (subset_iff _ _).mp sub⟩

def orbitChildOK (xs : Nat → Entry) (i : Nat) (e : Edge) : Bool :=
  let a := xs i
  let k := e.child/144
  let child := xs k
  let mv := move e
  decide (k < i) && decide (a.fuel≤child.fuel+1) &&
    mapsInto (e.child%144) (spend (stock a) mv.1) (stock child)
      (sortPool (add mv.2 (pool a))) (pool child)

def orbitOK (xs : Nat → Entry) (hs : Nat → List Nat) (i : Nat) : Bool :=
  let a := xs i
  let hints (q : Query) := decodeHints 12 ((hs i).getD (4*q.2.val+q.1.val) 0)
  if a.fuel=0 then decide (top∉pool a)
  else quickCover (stock a) (pool a) hints (a.edges.map move) && a.edges.all (orbitChildOK xs i)

theorem from_orbit_table {xs : Nat → Entry} {hs : Nat → List Nat} (i : Nat)
    (all : ∀ j ≤ i, orbitOK xs hs j=true) : fast (xs i).fuel (stock (xs i)) (pool (xs i))=false := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let a := xs i
    change fast a.fuel (stock a) (pool a)=false
    have checked := all i le_rfl
    unfold orbitOK at checked
    dsimp only at checked
    cases size : a.fuel with
    | zero =>
      change (xs i).fuel=0 at size
      simp only [size,ite_true,decide_eq_true_eq] at checked
      simp [fast,a,checked]
    | succ n =>
      have actual : (xs i).fuel=n+1 := size
      simp only [actual,Nat.succ_ne_zero,ite_false,Bool.and_eq_true,List.all_eq_true] at checked
      apply replay_cover n checked.1
      intro mv mm
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp mm
      have cert := checked.2 e em
      simp only [orbitChildOK,Bool.and_eq_true,decide_eq_true_eq] at cert
      obtain ⟨⟨lt,next⟩,map⟩ := cert
      apply Bool.eq_false_iff.mpr
      intro win
      have len : n≤(xs (e.child/144)).fuel := by
        rw [actual] at next
        omega
      have yes := maps_sound len map win
      have no := ih _ lt (fun j hj => all j (hj.trans (Nat.le_of_lt lt)))
      exact Bool.false_ne_true (no ▸ yes)

#print axioms from_orbit_table
end PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism
