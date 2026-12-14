import JSP773.DShortReplay
import JSP773.Cert.DRank43S176_26_1_7
import JSP773.Cert.DRank43S177_26_1_7
import JSP773.Cert.DRank43S182_26_1_7
import JSP773.Cert.DRank43S32_27_5_6
import JSP773.Cert.DRank43S33_27_4_5
import JSP773.Cert.DRank43S33_27_5_6
import JSP773.Cert.DRank43S34_27_4_5
import JSP773.Cert.DRank43S35_27_3_4
import JSP773.Cert.DRank43S36_27_3_4

namespace JSP773.DFiniteSlope

theorem cell_167_26 : ShortNeed 167 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 166) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_168_26 : ShortNeed 168 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 167) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_169_26 : ShortNeed 169 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 168) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_170_26 : ShortNeed 170 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 169) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_176_26 : ShortNeed 176 26 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S176_26_1_7.witness

theorem cell_177_26 : ShortNeed 177 26 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S177_26_1_7.witness

theorem cell_182_26 : ShortNeed 182 26 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S182_26_1_7.witness

theorem cell_29_27 : ShortNeed 29 27 := by
  refine replayCell (by decide) [(9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 28) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_27 : ShortNeed 30 27 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 29) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_27 : ShortNeed 31 27 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 30) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_27 : ShortNeed 32 27 := by
  refine replayCell (by decide) [(5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_27_5_6.witness
  · exact removeCount (A := 31) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_27 : ShortNeed 33 27 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_27_4_5.witness
  · exact removeRank R43.S33_27_5_6.witness
  · exact removeCount (A := 32) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_27 : ShortNeed 34 27 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_27_4_5.witness
  · exact removeCount (A := 33) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_27 : ShortNeed 35 27 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_27_3_4.witness
  · exact removeCount (A := 34) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_27 : ShortNeed 36 27 := by
  refine replayCell (by decide) [(3,4), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_27_3_4.witness
  · exact removeCount (A := 35) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
