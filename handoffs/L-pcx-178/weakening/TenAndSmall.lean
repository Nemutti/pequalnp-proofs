import OrbitCore
-- acc6851d5e4e1002344b1387101bcf3651f5c3fcadabb1f75b617efcf2d2d695
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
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

theorem pair_gate {gs vs} (S : Solves rect gs vs) (target : LittleCell)
    (d e : LittlePoint) (nd : vs.Nodup) (hm : target ∈ vs)
    (same : ∀ q ∈ vs, q ≠ target → (asks q d ↔ asks q e))
    (noCommon : ∀ A ∈ gs, ¬(A d ∧ A e)) :
    ∃ (G : LittlePoint → Prop), G d ∧ G e := by
  induction S with
  | done mem full => exact False.elim (noCommon _ mem ⟨full d, full e⟩)
  | @use gs vs A C G v left right shape yes no later ih =>
    rcases List.mem_cons.mp hm with eq | hm
    · subst target
      have sameTail : ∀ q ∈ vs, asks q e ↔ asks q d := by
        intro q hq
        have hqne : q ≠ v := by
          intro heq
          subst q
          exact (List.nodup_cons.mp nd).1 hq
        exact (same q (List.mem_cons_of_mem _ hq) hqne).symm
      obtain ⟨D,hdmem,hcover⟩ := fiber_in_pool later d
      have dD : D d := hcover d (by intro q hq; rfl)
      have eD : D e := hcover e sameTail
      rcases List.mem_cons.mp hdmem with heq | old
      · have hDG : D = G := heq
        subst D
        exact ⟨G,dD,eD⟩
      · exact False.elim (noCommon D old ⟨dD,eD⟩)
    · have hv : v ≠ target := by
        intro h; subst target
        exact (List.nodup_cons.mp nd).1 hm
      have hmTail : target ∈ vs := hm
      have noCommon' : ∀ B ∈ G::gs, ¬(B d ∧ B e) := by
          intro B hb hboth
          rcases List.mem_cons.mp hb with eq | old
          · subst B
            have sameHead : asks v d ↔ asks v e := same v (by simp) hv
            by_cases bit : asks v d
            · exact noCommon A left ⟨yes d hboth.1 bit,yes e hboth.2 (sameHead.mp bit)⟩
            · exact noCommon C right ⟨no d hboth.1 bit,no e hboth.2 (fun b => bit (sameHead.mpr b))⟩
          · exact noCommon B old hboth
      obtain ⟨H,hd,he⟩ := ih (List.nodup_cons.mp nd).2 hmTail (by intro q hq hne; exact same q (List.mem_cons_of_mem _ hq) hne) noCommon'
      exact ⟨H,hd,he⟩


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

theorem nine_queries {vs : List LittleCell}
    (S : Solves rect (List.ofFn (fun i : Fin 4 => (absent i : LittlePoint→Prop))) vs) :
    9 ≤ vs.length := by
  have s := Finset.sum_le_sum (s:=Finset.univ)
    (f:=fun _ : Fin 3 => (3:Nat)) (g:=askedAt vs) (fun h _ => each_hole_three_queries S h)
  rw [sum_askedAt] at s
  have count : (∑ _ : Fin 3, (3:Nat))=9 := by decide
  rw [count] at s
  exact s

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

private theorem footprint : ∀v : Cell, (∑ c : Cell, if survives c v then 1 else 0 : Nat)=12 := by decide

theorem sum_of_restrictions (vs : List Cell) : (∑ c : Cell, kept vs c)=12*vs.length := by
  induction vs with
  | nil => simp [kept]
  | cons v vs ih =>
    have split (c : Cell) : kept (v::vs) c=kept vs c+(if survives c v then 1 else 0) := by
      cases h : survives c v <;> simp [kept,h]
    simp only [split,Finset.sum_add_distrib,ih,footprint,List.length_cons,Nat.mul_succ]

theorem twenty_queries (vs : List Cell) (lower : ∀ c, 12≤kept vs c) : 20≤vs.length := by
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset Cell))
    (f:=fun _ => (12:Nat)) (g:=kept vs) (fun c _ => lower c)
  rw [sum_of_restrictions] at total
  have count : (∑ _ : Cell, (12 : Nat))=240 := by decide
  rw [count] at total
  omega

theorem tight_twenty (vs : List Cell) (len : vs.length=20) (lower : ∀ c,12≤kept vs c) :
    ∀ c, kept vs c=12 := by
  intro c
  by_contra ne
  have more : 12<kept vs c := by have h := lower c; omega
  have strict := Finset.sum_lt_sum (s:=(Finset.univ : Finset Cell))
    (f:=fun _ => (12:Nat)) (g:=kept vs) (fun k _ => lower k) ⟨c,Finset.mem_univ _,more⟩
  rw [sum_of_restrictions,len] at strict
  have count : (∑ _ : Cell, (12 : Nat))=240 := by decide
  rw [count] at strict
  omega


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


theorem project_count (vs : List Cell) (m r : Nat) (lower : ∀ c, m≤kept vs c)
    (rounds : ∀ k : Nat, 5*m≤4*k → r≤k) : 4*r≤3*vs.length := by
  have row (h : Fin 4) : r≤outsideHole vs h := by
    have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5)))
      (f:=fun _ => m) (g:=fun b => kept vs (b,h)) (fun b _ => lower (b,h))
    rw [bird_sum] at s
    apply rounds
    simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using s
  have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4)))
    (f:=fun _ => r) (g:=outsideHole vs) (fun h _ => row h)
  rw [hole_sum] at s
  simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using s

theorem sixteen_queries (vs : List Cell) (lower : ∀ c, 9≤kept vs c) : 16≤vs.length := by
  have h := project_count vs 9 12 lower (by omega)
  omega

theorem nineteen_queries (vs : List Cell) (lower : ∀ c, 11≤kept vs c) : 19≤vs.length := by
  have h := project_count vs 11 14 lower (by omega)
  omega

end PEqualNP.Outside.RestrictionBudgets
/-!
Orbit normal form for the nine multiplicity matrices used by the 10-query
three-hole backward search.  This is intended to be inserted after
OrdinaryProfileChecker.lean (the concrete semantic trace is handled elsewhere).
-/

namespace PEqualNP.Outside.Ordinary10ProfileNormalization

abbrev Bird := Fin 4
abbrev Hole := Fin 3
abbrev Query := Bird × Hole
abbrev Profile := Hole → Bird → Nat
abbrev BoundedRow := Bird → Fin 5

def boundedTotal (r : BoundedRow) : Nat := ∑ b : Bird, (r b).val
def boundedSupport (r : BoundedRow) : Nat :=
  (Finset.univ.filter fun b : Bird => 0 < (r b).val).card

set_option maxRecDepth 10000 in
theorem row3_shape : ∀ r : BoundedRow, boundedTotal r = 3 →
    3 ≤ boundedSupport r →
      ∃ m : Bird, (r m).val = 0 ∧ ∀ b, b ≠ m → (r b).val = 1 := by
  decide

set_option maxRecDepth 10000 in
theorem row4_shape : ∀ r : BoundedRow, boundedTotal r = 4 →
    3 ≤ boundedSupport r →
      (∀ b, (r b).val = 1) ∨
      ∃ m d : Bird, m ≠ d ∧ (r m).val = 0 ∧ (r d).val = 2 ∧
        ∀ b, b ≠ m → b ≠ d → (r b).val = 1 := by
  decide

def row (a b c d : Nat) : Bird → Nat := fun x =>
  if x.val = 0 then a else if x.val = 1 then b else if x.val = 2 then c else d

def fromRows (r s t : Bird → Nat) : Profile := fun h =>
  if h.val = 0 then r else if h.val = 1 then s else t

def missingRow (m : Bird) : Bird → Nat := fun b => if b = m then 0 else 1
def heavyRow (double missing : Bird) : Bird → Nat := fun b =>
  if b = double then 2 else if b = missing then 0 else 1
def uniformRow : Bird → Nat := fun _ => 1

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

def heavyShapeCode (s : Fin 13) : Bird → Nat :=
  if s.val = 0 then uniformRow else
    let c := s.val - 1
    let m := birdOfNat (c / 3)
    let k := c % 3
    let d := birdOfNat (if k < m.val then k else k + 1)
    heavyRow d m

def candidate (H : Hole) (m₁ m₂ : Bird) (s : Fin 13) : Profile := fun h =>
  if h = H then heavyShapeCode s
  else if h = H.succAbove 0 then missingRow m₁ else missingRow m₂

def canonical (i : Fin 9) : Profile :=
  if i.val = 0 then fromRows (missingRow 0) (missingRow 0) uniformRow else
  if i.val = 1 then fromRows (missingRow 0) (missingRow 1) uniformRow else
  if i.val = 2 then fromRows (missingRow 1) (missingRow 1) (heavyRow 0 1) else
  if i.val = 3 then fromRows (missingRow 0) (missingRow 0) (heavyRow 0 1) else
  if i.val = 4 then fromRows (missingRow 2) (missingRow 2) (heavyRow 0 1) else
  if i.val = 5 then fromRows (missingRow 0) (missingRow 1) (heavyRow 0 1) else
  if i.val = 6 then fromRows (missingRow 1) (missingRow 2) (heavyRow 0 1) else
  if i.val = 7 then fromRows (missingRow 0) (missingRow 2) (heavyRow 0 1) else
  fromRows (missingRow 2) (missingRow 3) (heavyRow 0 1)

def logProfile (i : Fin 9) : Profile :=
  if i.val = 0 then fromRows (row 0 1 1 1) (row 0 1 1 1) (row 0 1 1 2) else
  if i.val = 1 then fromRows (row 0 1 1 1) (row 0 1 1 1) (row 1 0 1 2) else
  if i.val = 2 then fromRows (row 0 1 1 1) (row 0 1 1 1) (row 1 1 1 1) else
  if i.val = 3 then fromRows (row 0 1 1 1) (row 0 1 1 1) (row 2 0 1 1) else
  if i.val = 4 then fromRows (row 0 1 1 1) (row 0 1 1 2) (row 1 0 1 1) else
  if i.val = 5 then fromRows (row 0 1 1 1) (row 0 1 1 2) (row 1 1 1 0) else
  if i.val = 6 then fromRows (row 0 1 1 1) (row 1 0 1 1) (row 1 1 0 2) else
  if i.val = 7 then fromRows (row 0 1 1 1) (row 1 0 1 1) (row 1 1 1 1) else
  fromRows (row 0 1 1 1) (row 1 0 1 1) (row 1 2 0 1)

def rename (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (M : Profile) : Profile :=
  fun h b => M (hp.symm h) (bp.symm b)

def SameOrbit (M N : Profile) : Prop :=
  ∃ hp : Equiv.Perm Hole, ∃ bp : Equiv.Perm Bird, rename hp bp M = N

private def hp12 : Equiv.Perm Hole := Equiv.swap 1 2
private def hp01 : Equiv.Perm Hole := Equiv.swap 0 1
private def hp021 : Equiv.Perm Hole := Equiv.mk
  (fun h : Hole => if h=0 then 2 else if h=1 then 0 else 1)
  (fun h : Hole => if h=0 then 1 else if h=1 then 2 else 0)
  (by intro h; fin_cases h <;> decide) (by intro h; fin_cases h <;> decide)
private def p3012 : Equiv.Perm Bird := Equiv.mk
  (fun b : Bird => if b=0 then 3 else if b=1 then 0 else if b=2 then 1 else 2)
  (fun b : Bird => if b=0 then 1 else if b=1 then 2 else if b=2 then 3 else 0)
  (by intro b; fin_cases b <;> decide) (by intro b; fin_cases b <;> decide)
private def p3102 : Equiv.Perm Bird := Equiv.mk
  (fun b : Bird => if b=0 then 3 else if b=1 then 1 else if b=2 then 0 else 2)
  (fun b : Bird => if b=0 then 2 else if b=1 then 1 else if b=2 then 3 else 0)
  (by intro b; fin_cases b <;> decide) (by intro b; fin_cases b <;> decide)
private def p1203 : Equiv.Perm Bird := Equiv.mk
  (fun b : Bird => if b=0 then 1 else if b=1 then 2 else if b=2 then 0 else 3)
  (fun b : Bird => if b=0 then 2 else if b=1 then 0 else if b=2 then 1 else 3)
  (by intro b; fin_cases b <;> decide) (by intro b; fin_cases b <;> decide)
private def p3201 : Equiv.Perm Bird := Equiv.mk
  (fun b : Bird => if b=0 then 3 else if b=1 then 2 else if b=2 then 0 else 1)
  (fun b : Bird => if b=0 then 2 else if b=1 then 3 else if b=2 then 1 else 0)
  (by intro b; fin_cases b <;> decide) (by intro b; fin_cases b <;> decide)

theorem log_profiles_are_exactly_the_nine_orbits :
    ∀ i : Fin 9, ∃ j : Fin 9, SameOrbit (canonical i) (logProfile j) := by
  intro i
  fin_cases i
  · exact ⟨2,Equiv.refl _,Equiv.refl _,by decide⟩
  · exact ⟨7,Equiv.refl _,Equiv.refl _,by decide⟩
  · exact ⟨0,Equiv.refl _,p3012,by decide⟩
  · exact ⟨3,Equiv.refl _,Equiv.refl _,by decide⟩
  · exact ⟨1,Equiv.refl _,p3102,by decide⟩
  · exact ⟨5,hp021,p3012,by decide⟩
  · exact ⟨4,hp12,p3012,by decide⟩
  · exact ⟨8,hp01,p1203,by decide⟩
  · exact ⟨6,Equiv.refl _,p3201,by decide⟩

private def candidateWitnessTable : List Nat := [
  384,100,97,96,528,241,240,530,244,242,531,245,243,1104,772,625,
624,810,655,654,1278,1248,960,1279,1249,961,1106,628,769,626,1280,1250,
962,812,658,656,1282,964,1252,1107,629,627,768,1281,963,1251,1283,965,
1253,813,659,657,1110,796,649,648,786,631,630,1254,1272,966,1255,1273,
967,390,534,247,246,114,103,102,258,540,252,259,541,253,1116,1286,
1260,972,642,775,636,668,802,662,978,1292,1266,1117,1287,973,1261,643,
637,774,979,1293,1267,669,803,663,1112,652,793,650,1256,1274,968,788,
634,632,1258,970,1276,1118,1262,1284,974,666,799,660,644,778,638,980,
1268,1290,392,250,536,248,260,542,254,116,106,104,262,256,544,1120,
976,1289,1264,982,1295,1270,646,640,776,671,665,801,1113,653,651,792,
1257,969,1275,1259,971,1277,789,635,633,1119,1263,975,1285,667,661,798,
981,1269,1291,645,779,639,1121,977,1265,1288,983,1271,1294,670,664,800,
647,641,777,393,251,249,537,261,255,543,263,257,545,117,107,105,
312,28,25,24,456,169,168,458,172,170,459,173,171,1032,724,577,
576,858,703,702,1230,1176,888,1231,1177,889,1034,580,721,578,1232,1178,
890,860,706,704,1234,892,1180,1035,581,579,720,1233,891,1179,1235,893,
1181,861,707,705,1038,844,697,696,738,583,582,1182,1224,894,1183,1225,
895,318,462,175,174,42,31,30,186,468,180,187,469,181,1044,1238,
1188,900,594,727,588,716,850,710,906,1244,1194,1045,1239,901,1189,595,
589,726,907,1245,1195,717,851,711,1040,700,841,698,1184,1226,896,740,
586,584,1186,898,1228,1046,1190,1236,902,714,847,708,596,730,590,908,
1196,1242,320,178,464,176,188,470,182,44,34,32,190,184,472,1048,
904,1241,1192,910,1247,1198,598,592,728,719,713,849,1041,701,699,840,
1185,897,1227,1187,899,1229,741,587,585,1047,1191,903,1237,715,709,846,
909,1197,1243,597,731,591,1049,905,1193,1240,911,1199,1246,718,712,848,
599,593,729,321,179,177,465,189,183,471,191,185,473,45,35,33,
288,4,1,0,432,145,144,434,148,146,435,149,147,1008,748,601,
600,834,679,678,1206,1152,864,1207,1153,865,1010,604,745,602,1208,1154,
866,836,682,680,1210,868,1156,1011,605,603,744,1209,867,1155,1211,869,
1157,837,683,681,1014,820,673,672,762,607,606,1158,1200,870,1159,1201,
871,294,438,151,150,18,7,6,162,444,156,163,445,157,1020,1214,
1164,876,618,751,612,692,826,686,882,1220,1170,1021,1215,877,1165,619,
613,750,883,1221,1171,693,827,687,1016,676,817,674,1160,1202,872,764,
610,608,1162,874,1204,1022,1166,1212,878,690,823,684,620,754,614,884,
1172,1218,296,154,440,152,164,446,158,20,10,8,166,160,448,1024,
880,1217,1168,886,1223,1174,622,616,752,695,689,825,1017,677,675,816,
1161,873,1203,1163,875,1205,765,611,609,1023,1167,879,1213,691,685,822,
885,1173,1219,621,755,615,1025,881,1169,1216,887,1175,1222,694,688,824,
623,617,753,297,155,153,441,165,159,447,167,161,449,21,11,9
]

private def candidateKey (H : Hole) (m₁ m₂ : Bird) (s : Fin 13) : Nat :=
  ((H.val * 4 + m₁.val) * 4 + m₂.val) * 13 + s.val

private def candidateWitness (H : Hole) (m₁ m₂ : Bird) (s : Fin 13) : Nat :=
  candidateWitnessTable.getD (candidateKey H m₁ m₂ s) 0

private def witnessLog (n : Nat) : Fin 9 := ⟨n / 144 % 9, Nat.mod_lt _ (by decide)⟩
private def witnessHole (n : Nat) : Fin 6 := ⟨n / 24 % 6, Nat.mod_lt _ (by decide)⟩
private def witnessBird (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
theorem candidate_profiles_normalize :
    ∀ H : Hole, ∀ m₁ m₂ : Bird, ∀ s : Fin 13,
      ∃ i : Fin 9, ∃ hp : Fin 6, ∃ bp : Fin 24,
        rename (codedHolePerm hp) (codedBirdPerm bp)
          (candidate H m₁ m₂ s) = logProfile i := by
  intro H m₁ m₂ s
  let n := candidateWitness H m₁ m₂ s
  refine ⟨witnessLog n, witnessHole n, witnessBird n, ?_⟩
  fin_cases H <;> fin_cases m₁ <;> fin_cases m₂ <;> fin_cases s <;> decide

def rowTotal (M : Profile) (h : Hole) : Nat := ∑ b : Bird, M h b
def rowSupport (M : Profile) (h : Hole) : Nat :=
  (Finset.univ.filter fun b : Bird => 0 < M h b).card

def profileOf (qs : List Query) : Profile := fun h b => qs.count (b,h)
def askedBirds (qs : List Query) (h : Hole) : Finset Bird :=
  ((qs.filter fun q => q.2 = h).map Prod.fst).toFinset

theorem profile_rowTotal_eq_filter_length (qs : List Query) (h : Hole) :
    rowTotal (profileOf qs) h = (qs.filter fun q => q.2 = h).length := by
  induction qs with
  | nil => simp [rowTotal,profileOf]
  | cons q qs ih =>
    rcases q with ⟨b₀,h₀⟩
    have hsum : rowTotal (profileOf ((b₀,h₀)::qs)) h =
        rowTotal (profileOf qs) h + if h₀ = h then 1 else 0 := by
      by_cases hh : h₀ = h
      · subst h₀
        have delta : ∑ b : Bird, (if b₀ = b then 1 else 0) = 1 := by simp
        simp only [rowTotal,profileOf,List.count_cons]
        simp only [beq_iff_eq,Prod.mk.injEq,and_true,ite_true]
        rw [Finset.sum_add_distrib,delta]
      · simp [rowTotal,profileOf,List.count_cons,Prod.mk.injEq,hh]
    rw [hsum, ih]
    by_cases hh : h₀ = h <;> simp [hh]

private theorem hole_filter_lengths_sum (qs : List Query) :
    (qs.filter fun q => q.2 = 0).length +
      (qs.filter fun q => q.2 = 1).length +
      (qs.filter fun q => q.2 = 2).length = qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
      rcases q with ⟨b,h⟩
      fin_cases h <;> simp [List.filter_cons,ih] <;> omega

theorem profileOf_total_eq_length (qs : List Query) :
    rowTotal (profileOf qs) 0 + rowTotal (profileOf qs) 1 +
      rowTotal (profileOf qs) 2 = qs.length := by
  rw [profile_rowTotal_eq_filter_length,profile_rowTotal_eq_filter_length,
    profile_rowTotal_eq_filter_length]
  exact hole_filter_lengths_sum qs

theorem profile_rowSupport_eq_askedBirds (qs : List Query) (h : Hole) :
    rowSupport (profileOf qs) h = (askedBirds qs h).card := by
  have sets : Finset.univ.filter (fun b : Bird => 0 < profileOf qs h b) =
      askedBirds qs h := by
    ext b
    simp [profileOf,askedBirds,List.length_pos_iff]
  rw [rowSupport,sets]

theorem profile_support_le_total (M : Profile) (h : Hole) :
    rowSupport M h ≤ rowTotal M h := by
  unfold rowSupport rowTotal
  calc
    (Finset.univ.filter fun b : Bird => 0 < M h b).card =
        ∑ b : Bird, if 0 < M h b then 1 else 0 := by simp
    _ ≤ ∑ b : Bird, M h b := Finset.sum_le_sum fun b _ => by
      split_ifs with hb <;> omega

private theorem profile_entry_le_four (M : Profile) (h : Hole)
    (bound : rowTotal M h ≤ 4) (b : Bird) : M h b ≤ 4 := by
  have one := Finset.single_le_sum
    (fun x hx => Nat.zero_le (M h x)) (Finset.mem_univ b)
  unfold rowTotal at bound
  omega

theorem profile_row3_shape (M : Profile) (h : Hole)
    (total : rowTotal M h = 3) (support : 3 ≤ rowSupport M h) :
    ∃ m : Bird, M h m = 0 ∧ ∀ b, b ≠ m → M h b = 1 := by
  let r : BoundedRow := fun b => ⟨M h b,
    Nat.lt_succ_of_le (profile_entry_le_four M h (by omega) b)⟩
  have rt : boundedTotal r = 3 := by simpa [r,boundedTotal,rowTotal] using total
  have rs : boundedSupport r = rowSupport M h := by
    simp [r,boundedSupport,rowSupport]
  obtain ⟨m,hm,hrest⟩ := row3_shape r rt (by simpa [rs] using support)
  refine ⟨m,?_,?_⟩
  · simpa [r] using hm
  · intro b hb
    simpa [r] using hrest b hb

theorem profile_row4_shape (M : Profile) (h : Hole)
    (total : rowTotal M h = 4) (support : 3 ≤ rowSupport M h) :
    (∀ b, M h b = 1) ∨
    ∃ m d : Bird, m ≠ d ∧ M h m = 0 ∧ M h d = 2 ∧
      ∀ b, b ≠ m → b ≠ d → M h b = 1 := by
  let r : BoundedRow := fun b => ⟨M h b,
    Nat.lt_succ_of_le (profile_entry_le_four M h (by omega) b)⟩
  have rt : boundedTotal r = 4 := by simpa [r,boundedTotal,rowTotal] using total
  have rs : boundedSupport r = rowSupport M h := by
    simp [r,boundedSupport,rowSupport]
  rcases row4_shape r rt (by simpa [rs] using support) with uniform|⟨m,d,hmd,hm,hd,hrest⟩
  · left
    intro b
    simpa [r] using uniform b
  · right
    refine ⟨m,d,hmd,?_,?_,?_⟩
    · simpa [r] using hm
    · simpa [r] using hd
    · intro b hb hd'
      simpa [r] using hrest b hb hd'

set_option maxRecDepth 10000 in
private theorem heavy_code_for_pair (m d : Bird) (different : m ≠ d) :
    ∃ s : Fin 13, heavyShapeCode s = heavyRow d m := by
  fin_cases m <;> fin_cases d <;> first
    | exact (different rfl).elim
    | decide

private theorem profile_eq_candidate_of_rows (M : Profile) (H : Hole)
    (m₁ m₂ : Bird) (s : Fin 13)
    (heavyEq : M H = heavyShapeCode s)
    (row₁ : M (H.succAbove 0) = missingRow m₁)
    (row₂ : M (H.succAbove 1) = missingRow m₂) :
    M = candidate H m₁ m₂ s := by
  funext h b
  by_cases hH : h = H
  · subst h
    simp [candidate,heavyEq]
  · by_cases h₁ : h = H.succAbove 0
    · subst h
      simp [candidate,hH,row₁]
    · have h₂ : h = H.succAbove 1 := by
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hH
        fin_cases j
        · exact (h₁ rfl).elim
        · rfl
      subst h
      simp [candidate,hH,h₁,row₂]

private theorem three_row_totals_have_443_shape_aux (a b c : Nat)
    (sum : a + b + c = 10) (lowerA : 3 ≤ a) (lowerB : 3 ≤ b) (lowerC : 3 ≤ c) :
    (a = 4 ∧ b = 3 ∧ c = 3) ∨
    (a = 3 ∧ b = 4 ∧ c = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 4) := by omega

private theorem three_hole_weight_profile_aux (w : Hole → Nat)
    (sum : w 0 + w 1 + w 2 = 10) (lower : ∀ h, 3 ≤ w h) :
    ∃ heavy : Hole, w heavy = 4 ∧ ∀ h, h ≠ heavy → w h = 3 := by
  rcases three_row_totals_have_443_shape_aux (w 0) (w 1) (w 2) sum
      (lower 0) (lower 1) (lower 2) with h0 | h1 | h2
  · refine ⟨0,h0.1,?_⟩
    intro h hh
    fin_cases h <;> simp_all
  · refine ⟨1,h1.2.1,?_⟩
    intro h hh
    fin_cases h <;> simp_all
  · refine ⟨2,h2.2.2,?_⟩
    intro h hh
    fin_cases h <;> simp_all

theorem admissible_profile_normalizes (M : Profile)
    (total : rowTotal M 0 + rowTotal M 1 + rowTotal M 2 = 10)
    (support : ∀ h, 3 ≤ rowSupport M h) :
    ∃ i : Fin 9, ∃ hp : Equiv.Perm Hole, ∃ bp : Equiv.Perm Bird,
      rename hp bp M = logProfile i := by
  have lowerTotal : ∀ h, 3 ≤ rowTotal M h := by
    intro h
    exact le_trans (support h) (profile_support_le_total M h)
  have weightProfile := three_hole_weight_profile_aux (fun h => rowTotal M h) (by
    simpa using total) lowerTotal
  obtain ⟨H,hheavy,hother⟩ := weightProfile
  have hn0 : H.succAbove 0 ≠ H := Fin.succAbove_ne H 0
  have hn1 : H.succAbove 1 ≠ H := Fin.succAbove_ne H 1
  have row₁total : rowTotal M (H.succAbove 0) = 3 := hother _ hn0
  have row₂total : rowTotal M (H.succAbove 1) = 3 := hother _ hn1
  obtain ⟨m₁,hm₁,hm₁rest⟩ := profile_row3_shape M (H.succAbove 0)
    row₁total (support _)
  obtain ⟨m₂,hm₂,hm₂rest⟩ := profile_row3_shape M (H.succAbove 1)
    row₂total (support _)
  have light₁ : M (H.succAbove 0) = missingRow m₁ := by
    funext b
    by_cases hb : b = m₁
    · subst b
      simp [missingRow,hm₁]
    · simp [missingRow,hb,hm₁rest b hb]
  have light₂ : M (H.succAbove 1) = missingRow m₂ := by
    funext b
    by_cases hb : b = m₂
    · subst b
      simp [missingRow,hm₂]
    · simp [missingRow,hb,hm₂rest b hb]
  rcases profile_row4_shape M H hheavy (support H) with uniform|⟨m,d,hmd,hm,hd,rest⟩
  · let s : Fin 13 := 0
    have heavyEq : M H = heavyShapeCode s := by
      funext b
      simpa [s,heavyShapeCode,uniformRow] using uniform b
    have profEq := profile_eq_candidate_of_rows M H m₁ m₂ s heavyEq light₁ light₂
    obtain ⟨i,hp,bp,orbit⟩ := candidate_profiles_normalize H m₁ m₂ s
    refine ⟨i,codedHolePerm hp,codedBirdPerm bp,?_⟩
    rw [profEq]
    exact orbit
  · obtain ⟨s,heavyEq⟩ := heavy_code_for_pair m d hmd
    have rowHeavy : M H = heavyRow d m := by
      funext b
      by_cases bd : b=d
      · subst b
        simp [heavyRow,hd]
      · by_cases bm : b=m
        · subst b
          simp [heavyRow,bd,hm]
        · simp [heavyRow,bd,bm,rest b bm bd]
    have heavyEq' : M H = heavyShapeCode s := by
      rw [rowHeavy]
      exact heavyEq.symm
    have profEq := profile_eq_candidate_of_rows M H m₁ m₂ s heavyEq' light₁ light₂
    obtain ⟨i,hp,bp,orbit⟩ := candidate_profiles_normalize H m₁ m₂ s
    refine ⟨i,codedHolePerm hp,codedBirdPerm bp,?_⟩
    rw [profEq]
    exact orbit

theorem profileOf_admissible_normalizes (qs : List Query)
    (length : qs.length = 10)
    (support : ∀ h, 3 ≤ (askedBirds qs h).card) :
    ∃ i : Fin 9, ∃ hp : Equiv.Perm Hole, ∃ bp : Equiv.Perm Bird,
      rename hp bp (profileOf qs) = logProfile i := by
  have total : rowTotal (profileOf qs) 0 + rowTotal (profileOf qs) 1 +
      rowTotal (profileOf qs) 2 = 10 := by
    rw [profileOf_total_eq_length]
    exact length
  have rowSupportLower : ∀ h, 3 ≤ rowSupport (profileOf qs) h := by
    intro h
    rw [profile_rowSupport_eq_askedBirds]
    exact support h
  exact admissible_profile_normalizes (profileOf qs) total rowSupportLower
theorem three_row_totals_have_443_shape (a b c : Nat)
    (sum : a + b + c = 10) (lowerA : 3 ≤ a) (lowerB : 3 ≤ b) (lowerC : 3 ≤ c) :
    (a = 4 ∧ b = 3 ∧ c = 3) ∨
    (a = 3 ∧ b = 4 ∧ c = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 4) :=
  three_row_totals_have_443_shape_aux a b c sum lowerA lowerB lowerC

theorem three_hole_weight_profile (w : Hole → Nat)
    (sum : w 0 + w 1 + w 2 = 10) (lower : ∀ h, 3 ≤ w h) :
    ∃ heavy : Hole, w heavy = 4 ∧ ∀ h, h ≠ heavy → w h = 3 :=
  three_hole_weight_profile_aux w sum lower

theorem canonical_rows_have_ten_queries :
    ∀ i : Fin 9, rowTotal (canonical i) 0 + rowTotal (canonical i) 1 +
      rowTotal (canonical i) 2 = 10 := by decide

abbrev Point := PEqualNP.Outside.RectangleSearch.OrdinaryPoint

def renamePoint (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (d : Point) : Point :=
  fun h => bp (d (hp.symm h))

def unrenamePoint (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (d : Point) : Point :=
  fun h => bp.symm (d (hp h))

def renameQuery (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) (q : Query) : Query :=
  (bp q.1,hp q.2)

def pullback (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (G : Point → Prop) : Point → Prop := fun d => G (unrenamePoint hp bp d)

def initialLeaves : List (Point → Prop) :=
  List.ofFn fun i : Bird => PEqualNP.Outside.RectangleSearch.absent i

theorem ask_rename_iff (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (q : Query) (d : Point) :
    PEqualNP.Outside.RectangleSearch.asks (renameQuery hp bp q) (renamePoint hp bp d) ↔
      PEqualNP.Outside.RectangleSearch.asks q d := by
  simp [PEqualNP.Outside.RectangleSearch.asks,renameQuery,renamePoint]

private theorem ask_unrename_iff (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (q : Query) (d : Point) :
    PEqualNP.Outside.RectangleSearch.asks (renameQuery hp bp q) d ↔
      PEqualNP.Outside.RectangleSearch.asks q (unrenamePoint hp bp d) := by
  change d (hp q.2) = bp q.1 ↔ bp.symm (d (hp q.2)) = q.1
  constructor
  · intro eq
    have := congrArg bp.symm eq
    simpa using this
  · intro eq
    have := congrArg bp eq
    simpa using this

private theorem unrename_update (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (a b : Point) (h : Hole) :
    unrenamePoint hp bp (Function.update a h (b h)) =
      Function.update (unrenamePoint hp bp a) (hp.symm h) (bp.symm (b h)) := by
  funext k
  by_cases hk : k = hp.symm h
  · subst k
    simp [unrenamePoint]
  · have hk' : hp k ≠ h := by
      intro eq
      apply hk
      exact hp.injective (by simpa using eq)
    simp [unrenamePoint,Function.update_of_ne hk,hk']

private theorem pullback_rect (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    {G : Point → Prop}
    (shape : PEqualNP.Outside.RectangleSearch.rect G) :
    PEqualNP.Outside.RectangleSearch.rect (pullback hp bp G) := by
  intro a b ha hb h
  change G (unrenamePoint hp bp (Function.update a h (b h)))
  rw [unrename_update]
  simpa [unrenamePoint] using shape _ _ ha hb (hp.symm h)

theorem solves_rename {gs : List (Point → Prop)} {qs : List Query}
    (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird)
    (proof : PEqualNP.Outside.RectangleSearch.Solves
      PEqualNP.Outside.RectangleSearch.rect
      PEqualNP.Outside.RectangleSearch.asks gs qs) :
    PEqualNP.Outside.RectangleSearch.Solves
      PEqualNP.Outside.RectangleSearch.rect
      PEqualNP.Outside.RectangleSearch.asks
      (gs.map (pullback hp bp)) (qs.map (renameQuery hp bp)) := by
  induction proof with
  | done mem full =>
      exact .done (List.mem_map.mpr ⟨_,mem,rfl⟩)
        (fun d => full (unrenamePoint hp bp d))
  | @use gs qs A C G q left right shape yes no later ih =>
      refine .use (renameQuery hp bp q)
        (List.mem_map.mpr ⟨A,left,rfl⟩)
        (List.mem_map.mpr ⟨C,right,rfl⟩)
        (pullback_rect hp bp shape) ?_ ?_ ih
      · intro d gd bit
        exact yes (unrenamePoint hp bp d) gd ((ask_unrename_iff hp bp q d).mp bit)
      · intro d gd bit
        exact no (unrenamePoint hp bp d) gd (fun yesBit => bit ((ask_unrename_iff hp bp q d).mpr yesBit))

private theorem pullback_leaves_covered (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) :
    ∀ G ∈ initialLeaves.map (pullback hp bp),
      ∃ H ∈ initialLeaves, ∀ d, G d → H d := by
  intro G hG
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
  obtain ⟨i,hi,rfl⟩ := List.mem_ofFn.mp hF
  refine ⟨PEqualNP.Outside.RectangleSearch.absent (bp i),
    List.mem_ofFn.mpr ⟨bp i,rfl⟩,?_⟩
  intro d old h
  have noti : bp.symm (d h) ≠ i := by
    have := old (hp.symm h)
    simpa [PEqualNP.Outside.RectangleSearch.absent,unrenamePoint] using this
  intro eq
  apply noti
  rw [eq]
  simp

theorem profileOf_map_rename (qs : List Query)
    (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) :
    profileOf (qs.map (renameQuery hp bp)) = rename hp bp (profileOf qs) := by
  funext h b
  induction qs with
  | nil => simp [profileOf,rename]
  | cons q qs ih =>
      have eqQuery : renameQuery hp bp q = (b,h) ↔
          q = (bp.symm b,hp.symm h) := by
        constructor
        · intro eq
          have := congrArg (fun x : Query => (bp.symm x.1,hp.symm x.2)) eq
          simpa [renameQuery] using this
        · intro eq
          have := congrArg (renameQuery hp bp) eq
          simpa [renameQuery] using this
      have eqBeq : (renameQuery hp bp q == (b,h)) =
          (q == (bp.symm b,hp.symm h)) := by
        cases hleft : (renameQuery hp bp q == (b,h)) <;>
          cases hright : (q == (bp.symm b,hp.symm h)) <;>
          simp_all [beq_iff_eq,eqQuery]
      have ih' : List.count (b,h) (List.map (renameQuery hp bp) qs) =
          List.count (bp.symm b,hp.symm h) qs := by
        simpa only [profileOf,rename] using ih
      change List.count (b,h) (renameQuery hp bp q :: List.map (renameQuery hp bp) qs) =
        List.count (bp.symm b,hp.symm h) (q::qs)
      simp only [List.count_cons,eqBeq,ih']

theorem normalize_trace_to_log_profile {qs : List Query}
    (proof : PEqualNP.Outside.RectangleSearch.Solves
      PEqualNP.Outside.RectangleSearch.rect
      PEqualNP.Outside.RectangleSearch.asks initialLeaves qs)
    (length : qs.length = 10)
    (orbit : ∃ i : Fin 9, ∃ hp : Equiv.Perm Hole, ∃ bp : Equiv.Perm Bird,
      rename hp bp (profileOf qs) = logProfile i) :
    ∃ i : Fin 9, ∃ qs' : List Query,
      qs'.length = 10 ∧
      PEqualNP.Outside.RectangleSearch.Solves
        PEqualNP.Outside.RectangleSearch.rect
        PEqualNP.Outside.RectangleSearch.asks initialLeaves qs' ∧
      PEqualNP.Outside.OrdinaryStockSearch.supplies
        (fun q => logProfile i q.2 q.1) qs' := by
  obtain ⟨i,hp,bp,orbitEq⟩ := orbit
  let qs' := qs.map (renameQuery hp bp)
  have renamed := solves_rename hp bp proof
  have solved := PEqualNP.Outside.RectangleSearch.enlarge_pool renamed
      initialLeaves (pullback_leaves_covered hp bp)
  have profileEq : profileOf qs' = logProfile i := by
    dsimp [qs']
    rw [profileOf_map_rename,orbitEq]
  refine ⟨i,qs',by simp [qs',length],solved,?_⟩
  intro q
  have eq := congrFun (congrFun profileEq q.2) q.1
  exact Nat.le_of_eq (by simpa [profileOf,qs'] using eq)

theorem normalize_trace_to_log_profile_of_support {qs : List Query}
    (proof : PEqualNP.Outside.RectangleSearch.Solves
      PEqualNP.Outside.RectangleSearch.rect
      PEqualNP.Outside.RectangleSearch.asks initialLeaves qs)
    (length : qs.length = 10)
    (support : ∀ h, 3 ≤ (askedBirds qs h).card) :
    ∃ i : Fin 9, ∃ qs' : List Query,
      qs'.length = 10 ∧
      PEqualNP.Outside.RectangleSearch.Solves
        PEqualNP.Outside.RectangleSearch.rect
        PEqualNP.Outside.RectangleSearch.asks initialLeaves qs' ∧
      PEqualNP.Outside.OrdinaryStockSearch.supplies
        (fun q => logProfile i q.2 q.1) qs' := by
  apply normalize_trace_to_log_profile proof length
  exact profileOf_admissible_normalizes qs length support


end PEqualNP.Outside.Ordinary10ProfileNormalization
namespace PEqualNP.Outside.Ordinary10ProfileNormalization
open RectangleSearch

def RejectsTenProfiles : Prop := ∀ i : Fin 9, ∀ qs : List Query,
    RectangleSearch.Solves rect asks initialLeaves qs →
    OrdinaryStockSearch.supplies (fun q : Query => logProfile i q.2 q.1) qs →
    qs.length=10 → False

theorem eleven_of_profiles (reject : RejectsTenProfiles) {qs : List Query}
    (s : RectangleSearch.Solves rect asks initialLeaves qs) : 11 ≤ qs.length := by
  have lower := SmallRigid.ten_questions qs s
  by_contra! short
  have len : qs.length=10 := by omega
  have transfer {gs : List (OrdinaryPoint → Prop)} {vs : List Query}
      (p : RectangleSearch.Solves rect asks gs vs) : Small10.Solves Small10.rect gs vs := by
    induction p with
    | done m full => exact .done m full
    | use v l r shape y n tail ih => exact .use v l r shape y n ih
  have support := Small10.each_hole_three_distinct (transfer s)
  obtain ⟨i,qs',size,proof,cap⟩ := normalize_trace_to_log_profile_of_support s len support
  exact reject i qs' proof cap size

theorem nineteen_of_profiles (reject : RejectsTenProfiles) {qs : List BigCell}
    (s : RectangleSearch.Solves rect asks
      (List.ofFn (fun i : Fin 5 => (absent i : BigPoint → Prop))) qs) : 19 ≤ qs.length := by
  apply RestrictionBudgets.nineteen_queries
  intro c
  have m := eleven_of_profiles reject (restrict_missing c qs s)
  rw [project_length] at m
  exact m
end PEqualNP.Outside.Ordinary10ProfileNormalization
#print axioms PEqualNP.Outside.Ordinary10ProfileNormalization.nineteen_of_profiles
