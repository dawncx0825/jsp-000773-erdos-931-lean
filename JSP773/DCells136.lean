import JSP773.DShortReplay
import JSP773.Cert.DRank43S50_30_3_5
import JSP773.Cert.DRank43S51_30_3_5
import JSP773.Cert.DRank43S73_30_2_5

namespace JSP773.DFiniteSlope

theorem cell_50_30 : ShortNeed 50 30 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_30_3_5.witness
  · exact removeCount (A := 49) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_30 : ShortNeed 51 30 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_30_3_5.witness
  · exact removeCount (A := 50) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_30 : ShortNeed 52 30 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_30 : ShortNeed 53 30 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_30 : ShortNeed 54 30 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_30 : ShortNeed 55 30 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_30 : ShortNeed 56 30 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_30 : ShortNeed 63 30 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_30 : ShortNeed 64 30 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_30 : ShortNeed 65 30 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_30 : ShortNeed 66 30 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 65) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_30 : ShortNeed 67 30 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 66) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_30 : ShortNeed 68 30 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_30 : ShortNeed 69 30 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_30 : ShortNeed 70 30 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 69) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_30 : ShortNeed 71 30 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 70) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_30 : ShortNeed 72 30 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_30 : ShortNeed 73 30 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_30_2_5.witness
  · exact removeCount (A := 72) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_30 : ShortNeed 78 30 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
