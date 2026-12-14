import JSP773.DShortReplay
import JSP773.Cert.DRank43S27_18_2_3
import JSP773.Cert.DRank43S28_18_2_3
import JSP773.Cert.DRank43S29_18_3_5
import JSP773.Cert.DRank43S30_18_3_5
import JSP773.Cert.DRank43S30_18_4_7
import JSP773.Cert.DRank43S31_18_3_5
import JSP773.Cert.DRank43S31_18_4_7
import JSP773.Cert.DRank43S32_18_4_7
import JSP773.Cert.DRank43S35_18_1_2
import JSP773.Cert.DRank43S36_18_1_2
import JSP773.Cert.DRank43S37_18_1_2

namespace JSP773.DFiniteSlope

theorem cell_27_18 : ShortNeed 27 18 := by
  refine replayCell (by decide) [(2,3), (7,11), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_18_2_3.witness
  · exact removeCount (A := 26) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_18 : ShortNeed 28 18 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_18_2_3.witness
  · exact removeCount (A := 27) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_18 : ShortNeed 29 18 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_18_3_5.witness
  · exact removeCount (A := 28) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_18 : ShortNeed 30 18 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_18_3_5.witness
  · exact removeRank R43.S30_18_4_7.witness
  · exact removeCount (A := 29) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_18 : ShortNeed 31 18 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_18_3_5.witness
  · exact removeRank R43.S31_18_4_7.witness
  · exact removeCount (A := 30) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_18 : ShortNeed 32 18 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_18_4_7.witness
  · exact removeCount (A := 31) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_18 : ShortNeed 33 18 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 32) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_18 : ShortNeed 34 18 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_18 : ShortNeed 35 18 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S35_18_1_2.witness

theorem cell_36_18 : ShortNeed 36 18 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S36_18_1_2.witness

theorem cell_37_18 : ShortNeed 37 18 := by
  refine replayCell (by decide) [(1,2), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_18_1_2.witness
  · exact removeCount (A := 36) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_18 : ShortNeed 38 18 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
