import JSP773.DShortReplay
import JSP773.Cert.DRank43S93_24_1_4
import JSP773.Cert.DRank43S94_24_1_4
import JSP773.Cert.DRank43S95_24_1_4
import JSP773.Cert.DRank43S96_24_1_4
import JSP773.Cert.DRank43S97_24_1_4
import JSP773.Cert.DRank43S116_24_1_5
import JSP773.Cert.DRank43S117_24_1_5
import JSP773.Cert.DRank43S118_24_1_5
import JSP773.Cert.DRank43S119_24_1_5
import JSP773.Cert.DRank43S120_24_1_5
import JSP773.Cert.DRank43S121_24_1_5

namespace JSP773.DFiniteSlope

theorem cell_85_24 : ShortNeed 85 24 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 23) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 84) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_24 : ShortNeed 86 24 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_24 : ShortNeed 87 24 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_24 : ShortNeed 88 24 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_24 : ShortNeed 89 24 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_24 : ShortNeed 93 24 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S93_24_1_4.witness

theorem cell_94_24 : ShortNeed 94 24 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S94_24_1_4.witness

theorem cell_95_24 : ShortNeed 95 24 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S95_24_1_4.witness

theorem cell_96_24 : ShortNeed 96 24 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S96_24_1_4.witness

theorem cell_97_24 : ShortNeed 97 24 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_24_1_4.witness

theorem cell_100_24 : ShortNeed 100 24 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_24 : ShortNeed 101 24 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_24 : ShortNeed 102 24 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_24 : ShortNeed 103 24 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_24 : ShortNeed 104 24 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 103) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_24 : ShortNeed 105 24 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 104) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_24 : ShortNeed 106 24 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 105) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_107_24 : ShortNeed 107 24 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 106) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_108_24 : ShortNeed 108 24 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 107) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_24 : ShortNeed 109 24 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_116_24 : ShortNeed 116 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S116_24_1_5.witness

theorem cell_117_24 : ShortNeed 117 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S117_24_1_5.witness

theorem cell_118_24 : ShortNeed 118 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S118_24_1_5.witness

theorem cell_119_24 : ShortNeed 119 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S119_24_1_5.witness

theorem cell_120_24 : ShortNeed 120 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S120_24_1_5.witness

theorem cell_121_24 : ShortNeed 121 24 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_24_1_5.witness

theorem cell_127_24 : ShortNeed 127 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 126) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_128_24 : ShortNeed 128 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 127) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_129_24 : ShortNeed 129 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 128) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_130_24 : ShortNeed 130 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 129) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_131_24 : ShortNeed 131 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 130) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_132_24 : ShortNeed 132 24 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 131) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
