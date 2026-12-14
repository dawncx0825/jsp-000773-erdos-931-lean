import JSP773.DShortReplay
import JSP773.Cert.DRank43S121_18_1_7
import JSP773.Cert.DRank43S122_18_1_7
import JSP773.Cert.DRank43S123_18_1_7
import JSP773.Cert.DRank43S124_18_1_7
import JSP773.Cert.DRank43S125_18_1_7
import JSP773.Cert.DRank43S126_18_1_7
import JSP773.Cert.DRank43S127_18_1_7
import JSP773.Cert.DRank43S22_19_5_6
import JSP773.Cert.DRank43S22_19_6_7
import JSP773.Cert.DRank43S23_19_4_5
import JSP773.Cert.DRank43S23_19_5_6
import JSP773.Cert.DRank43S24_19_4_5
import JSP773.Cert.DRank43S25_19_3_4

namespace JSP773.DFiniteSlope

theorem cell_121_18 : ShortNeed 121 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_18_1_7.witness

theorem cell_122_18 : ShortNeed 122 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S122_18_1_7.witness

theorem cell_123_18 : ShortNeed 123 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S123_18_1_7.witness

theorem cell_124_18 : ShortNeed 124 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S124_18_1_7.witness

theorem cell_125_18 : ShortNeed 125 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S125_18_1_7.witness

theorem cell_126_18 : ShortNeed 126 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S126_18_1_7.witness

theorem cell_127_18 : ShortNeed 127 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S127_18_1_7.witness

theorem cell_20_19 : ShortNeed 20 19 := by
  refine replayCell (by decide) [(10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 19) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_19 : ShortNeed 21 19 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 20) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_19 : ShortNeed 22 19 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_19_5_6.witness
  · exact removeRank R43.S22_19_6_7.witness
  · exact removeCount (A := 21) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_19 : ShortNeed 23 19 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_19_4_5.witness
  · exact removeRank R43.S23_19_5_6.witness
  · exact removeCount (A := 22) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_19 : ShortNeed 24 19 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_19_4_5.witness
  · exact removeCount (A := 23) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_19 : ShortNeed 25 19 := by
  refine replayCell (by decide) [(3,4), (7,9), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_19_3_4.witness
  · exact removeCount (A := 24) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
