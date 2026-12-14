import JSP773.DShortReplay
import JSP773.Cert.DRank43S25_16_2_3
import JSP773.Cert.DRank43S26_16_3_5
import JSP773.Cert.DRank43S27_16_3_5
import JSP773.Cert.DRank43S27_16_4_7
import JSP773.Cert.DRank43S28_16_4_7
import JSP773.Cert.DRank43S29_16_4_7
import JSP773.Cert.DRank43S31_16_1_2
import JSP773.Cert.DRank43S32_16_1_2
import JSP773.Cert.DRank43S33_16_1_2

namespace JSP773.DFiniteSlope

theorem cell_25_16 : ShortNeed 25 16 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11), (8,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_16_2_3.witness
  · exact removeCount (A := 24) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_16 : ShortNeed 26 16 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_16_3_5.witness
  · exact removeCount (A := 25) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_16 : ShortNeed 27 16 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_16_3_5.witness
  · exact removeRank R43.S27_16_4_7.witness
  · exact removeCount (A := 26) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_16 : ShortNeed 28 16 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_16_4_7.witness
  · exact removeCount (A := 27) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_16 : ShortNeed 29 16 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_16_4_7.witness
  · exact removeCount (A := 28) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_16 : ShortNeed 30 16 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 29) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_16 : ShortNeed 31 16 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S31_16_1_2.witness

theorem cell_32_16 : ShortNeed 32 16 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S32_16_1_2.witness

theorem cell_33_16 : ShortNeed 33 16 := by
  refine replayCell (by decide) [(1,2), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_16_1_2.witness
  · exact removeCount (A := 32) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_16 : ShortNeed 34 16 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_16 : ShortNeed 35 16 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
