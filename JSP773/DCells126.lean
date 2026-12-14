import JSP773.DShortReplay
import JSP773.Cert.DRank43S66_27_2_5
import JSP773.Cert.DRank43S67_27_2_5
import JSP773.Cert.DRank43S68_27_2_5
import JSP773.Cert.DRank43S79_27_1_3
import JSP773.Cert.DRank43S80_27_1_3
import JSP773.Cert.DRank43S81_27_1_3
import JSP773.Cert.DRank43S82_27_1_3

namespace JSP773.DFiniteSlope

theorem cell_59_27 : ShortNeed 59 27 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_27 : ShortNeed 60 27 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 59) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_27 : ShortNeed 61 27 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_27 : ShortNeed 62 27 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_27 : ShortNeed 63 27 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 62) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_27 : ShortNeed 64 27 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_27 : ShortNeed 65 27 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_27 : ShortNeed 66 27 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_27_2_5.witness

theorem cell_67_27 : ShortNeed 67 27 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_27_2_5.witness

theorem cell_68_27 : ShortNeed 68 27 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_27_2_5.witness

theorem cell_70_27 : ShortNeed 70 27 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_27 : ShortNeed 71 27 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_27 : ShortNeed 72 27 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 71) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_27 : ShortNeed 73 27 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 72) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_27 : ShortNeed 74 27 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_27 : ShortNeed 75 27 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_27 : ShortNeed 79 27 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_27_1_3.witness

theorem cell_80_27 : ShortNeed 80 27 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_27_1_3.witness

theorem cell_81_27 : ShortNeed 81 27 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_27_1_3.witness

theorem cell_82_27 : ShortNeed 82 27 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_27_1_3.witness

theorem cell_87_27 : ShortNeed 87 27 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_27 : ShortNeed 88 27 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_27 : ShortNeed 89 27 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_27 : ShortNeed 90 27 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_27 : ShortNeed 91 27 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_92_27 : ShortNeed 92 27 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_27 : ShortNeed 93 27 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_27 : ShortNeed 94 27 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
