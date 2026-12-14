import JSP773.DShortReplay
import JSP773.Cert.DRank43S149_22_1_7
import JSP773.Cert.DRank43S150_22_1_7
import JSP773.Cert.DRank43S151_22_1_7
import JSP773.Cert.DRank43S152_22_1_7
import JSP773.Cert.DRank43S153_22_1_7
import JSP773.Cert.DRank43S154_22_1_7
import JSP773.Cert.DRank43S155_22_1_7
import JSP773.Cert.DRank43S27_23_5_6
import JSP773.Cert.DRank43S28_23_4_5
import JSP773.Cert.DRank43S28_23_5_6
import JSP773.Cert.DRank43S29_23_4_5
import JSP773.Cert.DRank43S30_23_3_4
import JSP773.Cert.DRank43S31_23_3_4

namespace JSP773.DFiniteSlope

theorem cell_149_22 : ShortNeed 149 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S149_22_1_7.witness

theorem cell_150_22 : ShortNeed 150 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S150_22_1_7.witness

theorem cell_151_22 : ShortNeed 151 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S151_22_1_7.witness

theorem cell_152_22 : ShortNeed 152 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S152_22_1_7.witness

theorem cell_153_22 : ShortNeed 153 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S153_22_1_7.witness

theorem cell_154_22 : ShortNeed 154 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S154_22_1_7.witness

theorem cell_155_22 : ShortNeed 155 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S155_22_1_7.witness

theorem cell_24_23 : ShortNeed 24 23 := by
  refine replayCell (by decide) [(12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 23) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_23 : ShortNeed 25 23 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 24) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_23 : ShortNeed 26 23 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_23 : ShortNeed 27 23 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_23_5_6.witness
  · exact removeCount (A := 26) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_23 : ShortNeed 28 23 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_23_4_5.witness
  · exact removeRank R43.S28_23_5_6.witness
  · exact removeCount (A := 27) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_23 : ShortNeed 29 23 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_23_4_5.witness
  · exact removeCount (A := 28) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_23 : ShortNeed 30 23 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_23_3_4.witness
  · exact removeCount (A := 29) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_23 : ShortNeed 31 23 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_23_3_4.witness
  · exact removeCount (A := 30) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
