import JSP773.DShortReplay
import JSP773.Cert.DRank43S39_33_5_6
import JSP773.Cert.DRank43S40_33_5_6
import JSP773.Cert.DRank43S41_33_4_5

namespace JSP773.DFiniteSlope

theorem cell_56_32 : ShortNeed 56 32 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_32 : ShortNeed 57 32 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_32 : ShortNeed 58 32 := by
  refine replayCell (by decide) [(5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_32 : ShortNeed 73 32 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_32 : ShortNeed 74 32 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_32 : ShortNeed 75 32 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_32 : ShortNeed 83 32 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_32 : ShortNeed 84 32 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_32 : ShortNeed 85 32 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_32 : ShortNeed 86 32 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_32 : ShortNeed 109 32 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_110_32 : ShortNeed 110 32 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 109) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_111_32 : ShortNeed 111 32 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_112_32 : ShortNeed 112 32 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 111) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_32 : ShortNeed 113 32 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 112) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_33 : ShortNeed 35 33 := by
  refine replayCell (by decide) [(11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_33 : ShortNeed 36 33 := by
  refine replayCell (by decide) [(9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_33 : ShortNeed 37 33 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_33 : ShortNeed 38 33 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_33 : ShortNeed 39 33 := by
  refine replayCell (by decide) [(5,6), (6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_33_5_6.witness
  · exact removeCount (A := 38) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_33 : ShortNeed 40 33 := by
  refine replayCell (by decide) [(5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_33_5_6.witness
  · exact removeCount (A := 39) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_33 : ShortNeed 41 33 := by
  refine replayCell (by decide) [(4,5), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_33_4_5.witness
  · exact removeCount (A := 40) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
