import JSP773.DShortReplay
import JSP773.Cert.DRank43S68_28_2_5
import JSP773.Cert.DRank43S69_28_2_5
import JSP773.Cert.DRank43S70_28_2_5
import JSP773.Cert.DRank43S71_28_2_5

namespace JSP773.DFiniteSlope

theorem cell_68_28 : ShortNeed 68 28 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_28_2_5.witness
  · exact removeCount (A := 67) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_28 : ShortNeed 69 28 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_28_2_5.witness

theorem cell_70_28 : ShortNeed 70 28 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_28_2_5.witness

theorem cell_71_28 : ShortNeed 71 28 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_28_2_5.witness
  · exact removeCount (A := 70) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_28 : ShortNeed 72 28 := by
  refine replayCell (by decide) [(5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_28 : ShortNeed 73 28 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_28 : ShortNeed 74 28 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_28 : ShortNeed 75 28 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 74) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_28 : ShortNeed 76 28 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_28 : ShortNeed 77 28 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_28 : ShortNeed 78 28 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_28 : ShortNeed 88 28 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_28 : ShortNeed 89 28 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_28 : ShortNeed 90 28 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_28 : ShortNeed 91 28 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 90) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_92_28 : ShortNeed 92 28 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_28 : ShortNeed 93 28 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_28 : ShortNeed 94 28 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_28 : ShortNeed 95 28 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 27) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_96_28 : ShortNeed 96 28 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 27) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_97_28 : ShortNeed 97 28 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 96) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_98_28 : ShortNeed 98 28 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 97) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_28 : ShortNeed 99 28 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_28 : ShortNeed 100 28 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_28 : ShortNeed 101 28 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_28 : ShortNeed 102 28 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_28 : ShortNeed 103 28 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_118_28 : ShortNeed 118 28 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 117) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_119_28 : ShortNeed 119 28 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 118) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_120_28 : ShortNeed 120 28 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 119) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_121_28 : ShortNeed 121 28 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 120) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
