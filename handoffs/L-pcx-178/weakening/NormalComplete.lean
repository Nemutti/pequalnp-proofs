import NormalRows01
import NormalRows05
import NormalRows09
import NormalRows13
import NormalRows17
import NormalRows21
import NormalRows25
import NormalRows29
import NormalRows33
import NormalRows37
-- e8d3781b18fc6e49e3add1953db956a5adfead708b3c2a24c134c8150ff75bd0,d2b95c1b97343b1f79db7ea23eca59f9709393d3edf4619ce5c241060573fbc9,3015511a9e2a1bea9473c5e8c22df2cb139546865d6362ca2bdca11cc51da777,a6e5a2afcaab1cdb561722190131b798d06bc9895cab0b014734e88911cb4a6f,55174086bd71c58065e4895317afb305ec084dabb8d7bc7afdfdf9acc730ffc3,ac26e4bee62977468313e277b9f92075923aa84fcc0252810936246edba06657,9c176b1361272ecedc552db60a3df04de64c7a6636edf56abb005d26db7fef1c,f65bf42fe787df3071158d075dbf2cbf3f519caccab43e36eba7e77f73c01727,50f3a9f6fec10be22d3b1ede86eff5efeceb1abdf44a28549ede9c9fdd054f70,94cd48614bc7c70a95bcafbf20efcad52f71bb0af90881a463acfe7299d896d2
namespace PEqualNP.Outside.Ordinary11Orbit
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem candidate_table_valid :
    ∀ i : Fin 3372,
      rename (codedHolePerm (witnessHole (candidateWitness i)))
        (codedBirdPerm (witnessBird (candidateWitness i))) (candidateProfile11 i) =
          logProfile (witnessLog (candidateWitness i)) := by
  intro i
  let block := i.val / 93
  let pos := i.val % 93
  have hpAll : pos < 93 := by
    dsimp [pos]
    exact Nat.mod_lt _ (by decide)
  have hdiv : pos + 93 * block = i.val := by
    dsimp [pos,block]
    exact Nat.mod_add_div _ _
  have hb : block < 37 := by
    have hi := i.isLt
    omega
  have codeEq : candidateWitness i = candidateWitnessBlock block pos := rfl
  rw [codeEq]
  interval_cases block
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_00 ⟨pos,hp⟩
    have idx : i.val = 0 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨0 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_01 ⟨pos,hp⟩
    have idx : i.val = 93 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨93 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_02 ⟨pos,hp⟩
    have idx : i.val = 186 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨186 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_03 ⟨pos,hp⟩
    have idx : i.val = 279 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨279 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_04 ⟨pos,hp⟩
    have idx : i.val = 372 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨372 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_05 ⟨pos,hp⟩
    have idx : i.val = 465 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨465 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_06 ⟨pos,hp⟩
    have idx : i.val = 558 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨558 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_07 ⟨pos,hp⟩
    have idx : i.val = 651 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨651 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_08 ⟨pos,hp⟩
    have idx : i.val = 744 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨744 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_09 ⟨pos,hp⟩
    have idx : i.val = 837 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨837 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_10 ⟨pos,hp⟩
    have idx : i.val = 930 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨930 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_11 ⟨pos,hp⟩
    have idx : i.val = 1023 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1023 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_12 ⟨pos,hp⟩
    have idx : i.val = 1116 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1116 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_13 ⟨pos,hp⟩
    have idx : i.val = 1209 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1209 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_14 ⟨pos,hp⟩
    have idx : i.val = 1302 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1302 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_15 ⟨pos,hp⟩
    have idx : i.val = 1395 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1395 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_16 ⟨pos,hp⟩
    have idx : i.val = 1488 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1488 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_17 ⟨pos,hp⟩
    have idx : i.val = 1581 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1581 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_18 ⟨pos,hp⟩
    have idx : i.val = 1674 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1674 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_19 ⟨pos,hp⟩
    have idx : i.val = 1767 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1767 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_20 ⟨pos,hp⟩
    have idx : i.val = 1860 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1860 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_21 ⟨pos,hp⟩
    have idx : i.val = 1953 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨1953 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_22 ⟨pos,hp⟩
    have idx : i.val = 2046 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2046 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_23 ⟨pos,hp⟩
    have idx : i.val = 2139 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2139 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_24 ⟨pos,hp⟩
    have idx : i.val = 2232 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2232 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_25 ⟨pos,hp⟩
    have idx : i.val = 2325 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2325 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_26 ⟨pos,hp⟩
    have idx : i.val = 2418 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2418 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_27 ⟨pos,hp⟩
    have idx : i.val = 2511 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2511 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_28 ⟨pos,hp⟩
    have idx : i.val = 2604 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2604 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_29 ⟨pos,hp⟩
    have idx : i.val = 2697 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2697 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_30 ⟨pos,hp⟩
    have idx : i.val = 2790 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2790 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_31 ⟨pos,hp⟩
    have idx : i.val = 2883 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2883 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_32 ⟨pos,hp⟩
    have idx : i.val = 2976 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨2976 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_33 ⟨pos,hp⟩
    have idx : i.val = 3069 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨3069 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_34 ⟨pos,hp⟩
    have idx : i.val = 3162 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨3162 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 93 := hpAll
    have h := candidate_table_block_35 ⟨pos,hp⟩
    have idx : i.val = 3255 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨3255 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h
  · have hp : pos < 24 := by dsimp [pos]; omega
    have h := candidate_table_block_36 ⟨pos,hp⟩
    have idx : i.val = 3348 + pos := by dsimp [pos,block] at *; omega
    have iEq : i = ⟨3348 + pos, by omega⟩ := Fin.ext idx
    rw [iEq]
    simpa using h

private theorem profile_entry_le_total (M : Profile) (h : Hole) (b : Bird) :
    M h b ≤ rowTotal M h := by
  have hs := Finset.single_le_sum (fun x hx => Nat.zero_le (M h x))
    (Finset.mem_univ b)
  unfold rowTotal at *
  omega

private def boundedProfileRow (M : Profile) (h : Hole)
    (bound : rowTotal M h ≤ 5) : BoundedRow := fun b =>
  ⟨M h b, Nat.lt_succ_of_le (by
    have := profile_entry_le_total M h b
    omega)⟩

private theorem boundedProfileRow_total (M : Profile) (h : Hole)
    (bound : rowTotal M h ≤ 5) :
    boundedTotal (boundedProfileRow M h bound) = rowTotal M h := by
  simp [boundedTotal,boundedProfileRow,rowTotal]

private theorem boundedProfileRow_support (M : Profile) (h : Hole)
    (bound : rowTotal M h ≤ 5) :
    boundedSupport (boundedProfileRow M h bound) = rowSupport M h := by
  rfl

private theorem profile_row3_code (M : Profile) (h : Hole)
    (total : rowTotal M h = 3) (support : 3 ≤ rowSupport M h) :
    ∃ m : Bird, M h = row3Code m := by
  let r := boundedProfileRow M h (by omega)
  have rt : boundedTotal r = 3 := by
    simpa only [r] using (boundedProfileRow_total M h (by omega)).trans total
  have rs : boundedSupport r = rowSupport M h := by
    simpa [r] using boundedProfileRow_support M h (by omega)
  obtain ⟨m,hm⟩ := row3_code_complete r rt (by simpa [rs] using support)
  refine ⟨m,?_⟩
  funext b
  simpa [r,boundedProfileRow] using hm b

private theorem profile_row4_code (M : Profile) (h : Hole)
    (total : rowTotal M h = 4) (support : 3 ≤ rowSupport M h) :
    ∃ s : Fin 13, M h = row4Code s := by
  let r := boundedProfileRow M h (by omega)
  have rt : boundedTotal r = 4 := by
    simpa only [r] using (boundedProfileRow_total M h (by omega)).trans total
  have rs : boundedSupport r = rowSupport M h := by
    simpa [r] using boundedProfileRow_support M h (by omega)
  obtain ⟨s,hs⟩ := row4_code_complete r rt (by simpa [rs] using support)
  refine ⟨s,?_⟩
  funext b
  simpa [r,boundedProfileRow] using hs b

private theorem profile_row5_code (M : Profile) (h : Hole)
    (total : rowTotal M h = 5) (support : 3 ≤ rowSupport M h) :
    ∃ s : Fin 28, M h = row5Code s := by
  let r := boundedProfileRow M h (by omega)
  have rt : boundedTotal r = 5 := by
    simpa only [r] using (boundedProfileRow_total M h (by omega)).trans total
  have rs : boundedSupport r = rowSupport M h := by
    simpa [r] using boundedProfileRow_support M h (by omega)
  obtain ⟨s,hs⟩ := row5_code_complete r rt (by simpa [rs] using support)
  refine ⟨s,?_⟩
  funext b
  simpa [r,boundedProfileRow] using hs b

private theorem profile_eq_rows (M : Profile) (H : Hole)
    (rH r0 r1 : Bird → Nat)
    (hH : M H = rH) (h0 : M (H.succAbove 0) = r0)
    (h1 : M (H.succAbove 1) = r1) :
    M = fun h => if h = H then rH else
      if h = H.succAbove 0 then r0 else r1 := by
  funext h b
  by_cases hH' : h = H
  · subst h
    simp [hH]
  · by_cases h0' : h = H.succAbove 0
    · subst h
      simp [hH',h0]
    · have h1' : h = H.succAbove 1 := by
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hH'
        fin_cases j
        · exact (h0' rfl).elim
        · rfl
      subst h
      simp [hH',h0',h1]

private def index533 (H : Hole) (s : Fin 28) (m₁ m₂ : Bird) : Fin 3372 :=
  ⟨H.val * 448 + s.val * 16 + m₁.val * 4 + m₂.val, by
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    omega⟩

private def index443 (H : Hole) (s₁ s₂ : Fin 13) (m : Bird) : Fin 3372 :=
  ⟨1344 + H.val * 676 + s₁.val * 52 + s₂.val * 4 + m.val, by
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    omega⟩

private theorem index533_correct (H : Hole) (s : Fin 28) (m₁ m₂ : Bird) :
    candidateProfile11 (index533 H s m₁ m₂) = candidate533 H s m₁ m₂ := by
  have hlt : (index533 H s m₁ m₂).val < 1344 := by
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    simp [index533]
    omega
  have hH' : holeOfNat ((index533 H s m₁ m₂).val / 448) = H := by
    apply Fin.ext
    simp [holeOfNat,index533]
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    omega
  have hs' : ((⟨(index533 H s m₁ m₂).val / 16 % 28,
      Nat.mod_lt _ (by decide)⟩ : Fin 28)) = s := by
    apply Fin.ext
    simp [index533]
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    omega
  have hm₁' : birdOfNat ((index533 H s m₁ m₂).val / 4 % 4) = m₁ := by
    apply Fin.ext
    simp [birdOfNat,index533]
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    omega
  have hm₂' : birdOfNat ((index533 H s m₁ m₂).val % 4) = m₂ := by
    apply Fin.ext
    simp [birdOfNat,index533]
    have hH := H.isLt
    have hs := s.isLt
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    omega
  funext h b
  simp [candidateProfile11,hlt,hH',hs',hm₁',hm₂',candidate533]

set_option maxRecDepth 100000 in
private theorem index443_correct (H : Hole) (s₁ s₂ : Fin 13) (m : Bird) :
    candidateProfile11 (index443 H s₁ s₂ m) = candidate443 H s₁ s₂ m := by
  have hlt : ¬ (index443 H s₁ s₂ m).val < 1344 := by
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    simp [index443]
    omega
  have hH' : holeOfNat (((index443 H s₁ s₂ m).val - 1344) / 676) = H := by
    apply Fin.ext
    simp [holeOfNat,index443]
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    omega
  have hs₁' : ((⟨((index443 H s₁ s₂ m).val - 1344) / 52 % 13,
      Nat.mod_lt _ (by decide)⟩ : Fin 13)) = s₁ := by
    apply Fin.ext
    simp [index443]
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    omega
  have hs₂' : ((⟨((index443 H s₁ s₂ m).val - 1344) / 4 % 13,
      Nat.mod_lt _ (by decide)⟩ : Fin 13)) = s₂ := by
    apply Fin.ext
    simp [index443]
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    omega
  have hm' : birdOfNat (((index443 H s₁ s₂ m).val - 1344) % 4) = m := by
    apply Fin.ext
    simp [birdOfNat,index443]
    have hH := H.isLt
    have hs₁ := s₁.isLt
    have hs₂ := s₂.isLt
    have hm := m.isLt
    omega
  funext h b
  simp [candidateProfile11,hlt,hH',hs₁',hs₂',hm',candidate443]

private theorem profile_533_candidate (M : Profile) (H : Hole)
    (h5 : rowTotal M H = 5)
    (h0 : rowTotal M (H.succAbove 0) = 3)
    (h1 : rowTotal M (H.succAbove 1) = 3)
    (support : ∀ h, 3 ≤ rowSupport M h) :
    ∃ i : Fin 3372, M = candidateProfile11 i := by
  obtain ⟨s,heavyEq⟩ := profile_row5_code M H h5 (support H)
  obtain ⟨m₁,row₁⟩ := profile_row3_code M (H.succAbove 0) h0 (support _)
  obtain ⟨m₂,row₂⟩ := profile_row3_code M (H.succAbove 1) h1 (support _)
  have rows := profile_eq_rows M H (row5Code s) (row3Code m₁) (row3Code m₂)
    heavyEq row₁ row₂
  refine ⟨index533 H s m₁ m₂,?_⟩
  rw [index533_correct]
  exact rows

private theorem profile_443_candidate (M : Profile) (H : Hole)
    (h3 : rowTotal M H = 3)
    (h0 : rowTotal M (H.succAbove 0) = 4)
    (h1 : rowTotal M (H.succAbove 1) = 4)
    (support : ∀ h, 3 ≤ rowSupport M h) :
    ∃ i : Fin 3372, M = candidateProfile11 i := by
  obtain ⟨m,rowH⟩ := profile_row3_code M H h3 (support H)
  obtain ⟨s₁,row₁⟩ := profile_row4_code M (H.succAbove 0) h0 (support _)
  obtain ⟨s₂,row₂⟩ := profile_row4_code M (H.succAbove 1) h1 (support _)
  have rows := profile_eq_rows M H (row3Code m) (row4Code s₁) (row4Code s₂)
    rowH row₁ row₂
  refine ⟨index443 H s₁ s₂ m,?_⟩
  rw [index443_correct]
  exact rows

theorem profile_has_candidate (M : Profile)
    (total : rowTotal M 0 + rowTotal M 1 + rowTotal M 2 = 11)
    (support : ∀ h, 3 ≤ rowSupport M h) :
    ∃ i : Fin 3372, M = candidateProfile11 i := by
  have lower : ∀ h, 3 ≤ rowTotal M h := by
    intro h
    exact le_trans (support h) (profile_support_le_total M h)
  rcases row_totals_11 (rowTotal M 0) (rowTotal M 1) (rowTotal M 2)
      total (lower 0) (lower 1) (lower 2) with
    h0 | h1 | h2 | h3 | h4 | h5
  · exact profile_533_candidate M 0 h0.1 (by simpa using h0.2.1)
      (by simpa using h0.2.2) support
  · have r := profile_533_candidate M 1 h1.2.1 (by simpa using h1.1)
      (by simpa using h1.2.2) support
    simpa using r
  · have r := profile_533_candidate M 2 h2.2.2 (by simpa using h2.1)
      (by rw [show Fin.succAbove (2 : Hole) (1 : Fin 2) = 1 by decide]; exact h2.2.1) support
    simpa using r
  · have r := profile_443_candidate M 2 h3.2.2 h3.1 h3.2.1 support
    simpa using r
  · have r := profile_443_candidate M 1 h4.2.1 h4.1 h4.2.2 support
    simpa using r
  · exact profile_443_candidate M 0 h5.1 h5.2.1 h5.2.2 support

theorem normalize_eleven_of_support (M : Profile)
    (total : rowTotal M 0 + rowTotal M 1 + rowTotal M 2 = 11)
    (support : ∀ h, 3 ≤ rowSupport M h) :
    ∃ j : Fin 39, ∃ hp : Equiv.Perm Hole, ∃ bp : Equiv.Perm Bird,
      rename hp bp M = logProfile j := by
  obtain ⟨i,hM⟩ := profile_has_candidate M total support
  have hlog := candidate_table_valid i
  refine ⟨witnessLog (candidateWitness i),
    codedHolePerm (witnessHole (candidateWitness i)),
    codedBirdPerm (witnessBird (candidateWitness i)),?_⟩
  rw [hM]
  exact hlog

abbrev TracePoint := PEqualNP.Outside.RectangleSearch.OrdinaryPoint
abbrev TraceQuery := Bird × Hole

private theorem pullback_leaves_covered (hp : Equiv.Perm Hole) (bp : Equiv.Perm Bird) :
    ∀ G ∈ PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves.map
        (PEqualNP.Outside.Ordinary10ProfileNormalization.pullback hp bp),
      ∃ H ∈ PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves,
        ∀ d, G d → H d := by
  intro G hG
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
  obtain ⟨i,hi,rfl⟩ := List.mem_ofFn.mp hF
  refine ⟨PEqualNP.Outside.RectangleSearch.absent (bp i),
    List.mem_ofFn.mpr ⟨bp i,rfl⟩,?_⟩
  intro d old h hd
  have noti : bp.symm (d h) ≠ i := by
    have := old (hp.symm h)
    simpa [PEqualNP.Outside.RectangleSearch.absent,
      PEqualNP.Outside.Ordinary10ProfileNormalization.unrenamePoint] using this
  apply noti
  simpa [hd]

theorem normalize_eleven_trace {qs : List TraceQuery}
    (proof : PEqualNP.Outside.RectangleSearch.Solves
      PEqualNP.Outside.RectangleSearch.rect
      PEqualNP.Outside.RectangleSearch.asks
      PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves qs)
    (length : qs.length = 11)
    (support : ∀ h, 3 ≤
      (PEqualNP.Outside.Ordinary10ProfileNormalization.askedBirds qs h).card) :
    ∃ i : Fin 39, ∃ qs' : List TraceQuery,
      qs'.length = 11 ∧
      PEqualNP.Outside.RectangleSearch.Solves
        PEqualNP.Outside.RectangleSearch.rect
        PEqualNP.Outside.RectangleSearch.asks
        PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves qs' ∧
      PEqualNP.Outside.OrdinaryStockSearch.supplies
        (fun q : TraceQuery => logProfile i q.2 q.1) qs' := by
  have total : rowTotal (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 0 +
      rowTotal (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 1 +
      rowTotal (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 2 = 11 := by
    change PEqualNP.Outside.Ordinary10ProfileNormalization.rowTotal
      (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 0 +
      PEqualNP.Outside.Ordinary10ProfileNormalization.rowTotal
        (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 1 +
      PEqualNP.Outside.Ordinary10ProfileNormalization.rowTotal
        (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) 2 = 11
    rw [PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf_total_eq_length]
    exact length
  have support' : ∀ h, 3 ≤ rowSupport
      (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) h := by
    intro h
    change 3 ≤ PEqualNP.Outside.Ordinary10ProfileNormalization.rowSupport
      (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) h
    rw [PEqualNP.Outside.Ordinary10ProfileNormalization.profile_rowSupport_eq_askedBirds]
    exact support h
  obtain ⟨i,hp,bp,orbit⟩ := normalize_eleven_of_support
    (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) total support'
  let qs' := qs.map (PEqualNP.Outside.Ordinary10ProfileNormalization.renameQuery hp bp)
  have renamed := PEqualNP.Outside.Ordinary10ProfileNormalization.solves_rename hp bp proof
  have solved := PEqualNP.Outside.RectangleSearch.enlarge_pool renamed
      PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves
      (pullback_leaves_covered hp bp)
  have profileEq : PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs' = logProfile i := by
    dsimp [qs']
    rw [PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf_map_rename]
    change PEqualNP.Outside.Ordinary10ProfileNormalization.rename hp bp
      (PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf qs) = logProfile i
    exact orbit
  refine ⟨i,qs',by simp [qs',length],solved,?_⟩
  intro q
  have eq := congrFun (congrFun profileEq q.2) q.1
  exact Nat.le_of_eq (by simpa [PEqualNP.Outside.Ordinary10ProfileNormalization.profileOf,qs'] using eq)

end PEqualNP.Outside.Ordinary11Orbit


#print axioms PEqualNP.Outside.Ordinary11Orbit.normalize_eleven_trace
