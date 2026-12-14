import JSP773.DShortReplay
import JSP773.Cert.DRank43S24_14_3_5
import JSP773.Cert.DRank43S24_14_4_7
import JSP773.Cert.DRank43S25_14_4_7
import JSP773.Cert.DRank43S27_14_1_2
import JSP773.Cert.DRank43S28_14_1_2
import JSP773.Cert.DRank43S29_14_1_2
import JSP773.Cert.DRank43S31_14_3_7
import JSP773.Cert.DRank43S32_14_3_7
import JSP773.Cert.DRank43S33_14_2_5
import JSP773.Cert.DRank43S33_14_3_7

namespace JSP773.DFiniteSlope

theorem cell_24_14 : ShortNeed 24 14 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_14_3_5.witness
  · exact removeRank R43.S24_14_4_7.witness
  · exact removeCount (A := 23) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_14 : ShortNeed 25 14 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_14_4_7.witness
  · exact removeCount (A := 24) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_14 : ShortNeed 26 14 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 25) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_14 : ShortNeed 27 14 := by
  refine replayCell (by decide) [(1,2), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_14_1_2.witness
  · exact removeCount (A := 26) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_14 : ShortNeed 28 14 := by
  refine replayCell (by decide) [(1,2), (7,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_14_1_2.witness
  · exact removeCount (A := 27) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_14 : ShortNeed 29 14 := by
  refine replayCell (by decide) [(1,2), (5,11), (6,13), (7,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_14_1_2.witness
  · exact removeCount (A := 28) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_14 : ShortNeed 30 14 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 29) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_14 : ShortNeed 31 14 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_14_3_7.witness
  · exact removeCount (A := 30) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_14 : ShortNeed 32 14 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_14_3_7.witness
  · exact removeCount (A := 31) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_14 : ShortNeed 33 14 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_14_2_5.witness
  · exact removeRank R43.S33_14_3_7.witness
  · exact removeCount (A := 32) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
