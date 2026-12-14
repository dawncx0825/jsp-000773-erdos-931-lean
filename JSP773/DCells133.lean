import JSP773.DShortReplay
import JSP773.Cert.DRank43S71_29_2_5
import JSP773.Cert.DRank43S73_29_2_5

namespace JSP773.DFiniteSlope

theorem cell_53_29 : ShortNeed 53 29 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_29 : ShortNeed 54 29 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_29 : ShortNeed 62 29 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_29 : ShortNeed 63 29 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_29 : ShortNeed 64 29 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_29 : ShortNeed 65 29 := by
  refine replayCell (by decide) [(4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_29 : ShortNeed 66 29 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 65) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_29 : ShortNeed 67 29 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_29 : ShortNeed 68 29 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_29 : ShortNeed 69 29 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_29 : ShortNeed 70 29 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_29 : ShortNeed 71 29 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_29_2_5.witness

theorem cell_73_29 : ShortNeed 73 29 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_29_2_5.witness

theorem cell_75_29 : ShortNeed 75 29 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_29 : ShortNeed 76 29 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_29 : ShortNeed 77 29 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_29 : ShortNeed 78 29 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 77) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_29 : ShortNeed 79 29 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_29 : ShortNeed 80 29 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_29 : ShortNeed 94 29 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_29 : ShortNeed 95 29 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_96_29 : ShortNeed 96 29 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_29 : ShortNeed 97 29 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 96) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_29 : ShortNeed 99 29 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_29 : ShortNeed 100 29 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_29 : ShortNeed 101 29 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_29 : ShortNeed 102 29 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_29 : ShortNeed 103 29 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_29 : ShortNeed 104 29 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_29 : ShortNeed 105 29 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
