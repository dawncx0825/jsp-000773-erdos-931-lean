import JSP773.DShortReplay
import JSP773.Cert.DRank43S43_25_4_7
import JSP773.Cert.DRank43S49_25_1_2
import JSP773.Cert.DRank43S50_25_1_2
import JSP773.Cert.DRank43S51_25_1_2
import JSP773.Cert.DRank43S57_25_3_7
import JSP773.Cert.DRank43S61_25_2_5
import JSP773.Cert.DRank43S62_25_2_5
import JSP773.Cert.DRank43S63_25_2_5

namespace JSP773.DFiniteSlope

theorem cell_43_25 : ShortNeed 43 25 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_25_4_7.witness
  · exact removeCount (A := 42) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_25 : ShortNeed 44 25 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 24) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_25 : ShortNeed 45 25 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_25 : ShortNeed 46 25 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_25 : ShortNeed 49 25 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S49_25_1_2.witness

theorem cell_50_25 : ShortNeed 50 25 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S50_25_1_2.witness

theorem cell_51_25 : ShortNeed 51 25 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_25_1_2.witness

theorem cell_53_25 : ShortNeed 53 25 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_25 : ShortNeed 54 25 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_25 : ShortNeed 55 25 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_25 : ShortNeed 56 25 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_25 : ShortNeed 57 25 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_25_3_7.witness
  · exact removeCount (A := 56) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_25 : ShortNeed 58 25 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 24) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_25 : ShortNeed 59 25 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_25 : ShortNeed 60 25 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_25 : ShortNeed 61 25 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_25_2_5.witness
  · exact removeCount (A := 60) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_25 : ShortNeed 62 25 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_25_2_5.witness

theorem cell_63_25 : ShortNeed 63 25 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_25_2_5.witness
  · exact removeCount (A := 62) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_25 : ShortNeed 65 25 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_25 : ShortNeed 66 25 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_25 : ShortNeed 67 25 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 66) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_25 : ShortNeed 68 25 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
