import ThreeByTwo
-- 241241772012a80706e9a660b80ddd8eed6a05d003217ed1813087a0a13c83dc
namespace PEqualNP.Outside.Astra178.Missing.ThreeByTwo
open PEqualNP.ProofComplexity

abbrev Face := X→Y→Input
def flat (face : Face) (f : Finset Var) := (∀ x y,test f (face x y)) ∨ (∀ x y,¬test f (face x y))

private theorem head_or_reg {C G : Guard} {gs : List Guard} (h : Reg (G::gs) C) : C=G ∨ Reg gs C := by
  rcases h with raw|mem
  · exact Or.inr (Or.inl raw)
  · rcases List.mem_cons.mp mem with eq|old
    · exact Or.inl eq
    · exact Or.inr (Or.inr old)

theorem drop_flat (face : Face) (pre : List (Finset Var)) {tail : List (Finset Var)} {regs : List Guard}
    (pg : ProgramOn (pre++tail) regs) (off : ∀ f∈pre,flat face f) :
    ∃ rs,ProgramOn tail rs ∧ ∀ C,Reg regs C → ∃ A,Reg rs A ∧ ∀ x y,bad C (face x y) → bad A (face x y) := by
  induction pre generalizing regs with
  | nil => exact ⟨regs,pg,fun C cm => ⟨C,cm,fun _ _ h => h⟩⟩
  | cons f rest ih =>
    cases pg with
    | @query fs gs A B G f prev left right one zero =>
      obtain ⟨rs,rem,reduce⟩ := ih prev (fun g gm => off g (List.mem_cons_of_mem _ gm))
      refine ⟨rs,rem,?_⟩
      intro C cm
      rcases head_or_reg cm with rfl|old
      · rcases off f (by simp) with yes|no
        · obtain ⟨Z,zm,sub⟩ := reduce A left
          exact ⟨Z,zm,fun x y badG => sub x y (one _ badG (yes x y))⟩
        · obtain ⟨Z,zm,sub⟩ := reduce B right
          exact ⟨Z,zm,fun x y badG => sub x y (zero _ badG (no x y))⟩
      · exact reduce C old

private theorem children {fs : List (Finset Var)} {gs : List Guard} {f : Finset Var}
    (pg : ProgramOn (f::fs) gs) : ∃ A B G rs,gs=G::rs ∧ ProgramOn fs rs ∧ Reg rs A ∧ Reg rs B ∧
      (∀ d,bad G d → test f d → bad A d) ∧ (∀ d,bad G d → ¬test f d → bad B d) := by
  cases pg with
  | query _ prev left right one zero => exact ⟨_,_,_,_,rfl,prev,left,right,one,zero⟩

theorem program_cut (face : Face)
    (leaf : ∀ C∈rows,∃ i : X,∀ x y,bad C (face x y) → misses i x y)
    (pre mid post : List (Finset Var)) (f g : Finset Var) {gs : List Guard}
    (pg : ProgramOn (pre++(f::(mid++(g::post)))) gs)
    (off₀ : ∀ q∈pre,flat face q) (off₁ : ∀ q∈mid,flat face q) (off₂ : ∀ q∈post,flat face q)
    (top : ∃ C,Reg gs C ∧ ∀ x y,bad C (face x y))
    (A : X→Bool) (B : Y→Bool) (split : ∀ x y,test f (face x y) ↔ xor (A x) (B y)=true) :
    A 0=A 1 ∧ A 0≠A 2 ∧ B 0=B 1 := by
  classical
  obtain ⟨C,cm,whole⟩ := top
  obtain ⟨front,pgf,reduce₀⟩ := drop_flat face pre pg off₀
  obtain ⟨Z,zm,zAll⟩ := reduce₀ C cm
  obtain ⟨L,R,H,S,rfl,pgm,lreg,rreg,pos,neg⟩ := children pgf
  obtain ⟨back,pgg,reduce₁⟩ := drop_flat face mid pgm off₁
  obtain ⟨U,V,J,T,rfl,pgt,ureg,vreg,up,dn⟩ := children pgg
  obtain ⟨nilregs,pgn,reduce₂⟩ := drop_flat (tail:=[]) face post (by simpa using pgt) off₂
  have nilEq : nilregs=[] := by cases pgn; rfl
  subst nilregs
  have lastLeaf (N) (nm : Reg T N) : ∃ i,∀ x y,bad N (face x y) → misses i x y := by
    obtain ⟨Q,qm,sub⟩ := reduce₂ N nm
    obtain ⟨i,ok⟩ := leaf Q (qm.resolve_right (by simp))
    exact ⟨i,fun x y h => ok x y (sub x y h)⟩
  obtain ⟨u,uo⟩ := lastLeaf U ureg
  obtain ⟨v,vo⟩ := lastLeaf V vreg
  have near (N) (nm : Reg (J::T) N) : ∃ c : Fin 4,∀ x y,bad N (face x y) → eligible c u v x y := by
    rcases head_or_reg nm with rfl|old
    · refine ⟨3,?_⟩; intro x y badJ
      change misses u x y ∨ misses v x y
      by_cases b : test g (face x y)
      · exact Or.inl (uo _ _ (up _ badJ b))
      · exact Or.inr (vo _ _ (dn _ badJ b))
    · obtain ⟨i,ok⟩ := lastLeaf N old
      exact ⟨i.castSucc,fun x y h => by simpa [eligible,i.isLt] using ok x y h⟩
  have tag (N) (nm : Reg S N) : ∃ c : Fin 4,∀ x y,bad N (face x y) → eligible c u v x y := by
    obtain ⟨Q,qm,sub⟩ := reduce₁ N nm
    obtain ⟨c,ok⟩ := near Q qm
    exact ⟨c,fun x y h => ok _ _ (sub _ _ h)⟩
  obtain ⟨l,lo⟩ := tag L lreg
  obtain ⟨r,ro⟩ := tag R rreg
  obtain ⟨l',r',good⟩ : ∃ l' r',∀ x y,eligible (choose (A x) (B y) l' r') u v x y := by
    rcases head_or_reg zm with eq|old
    · subst Z; refine ⟨l,r,?_⟩; intro x y
      have badH := zAll x y (whole x y)
      by_cases one : xor (A x) (B y)=true
      · simpa [choose,one] using lo x y (pos _ badH ((split x y).mpr one))
      · simpa [choose,one] using ro x y (neg _ badH (fun t => one ((split x y).mp t)))
    · obtain ⟨c,ok⟩ := tag Z old
      exact ⟨c,c,fun x y => by simpa [choose] using ok x y (zAll x y (whole x y))⟩
  have cut := forced_cut A B l' r' u v good
  exact ⟨cut.1,cut.2.1,cut.2.2.1⟩

#print axioms program_cut
end PEqualNP.Outside.Astra178.Missing.ThreeByTwo
