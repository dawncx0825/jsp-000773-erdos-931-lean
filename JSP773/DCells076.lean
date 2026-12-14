import JSP773.DShortReplay
import JSP773.Cert.DRank43S79_16_1_5
import JSP773.Cert.DRank43S80_16_1_5
import JSP773.Cert.DRank43S81_16_1_5
import JSP773.Cert.DRank43S91_16_1_6
import JSP773.Cert.DRank43S92_16_1_6
import JSP773.Cert.DRank43S93_16_1_6
import JSP773.Cert.DRank43S94_16_1_6
import JSP773.Cert.DRank43S95_16_1_6
import JSP773.Cert.DRank43S96_16_1_6
import JSP773.Cert.DRank43S97_16_1_6
import JSP773.Cert.DRank43S106_16_1_7
import JSP773.Cert.DRank43S107_16_1_7
import JSP773.Cert.DRank43S108_16_1_7
import JSP773.Cert.DRank43S109_16_1_7
import JSP773.Cert.DRank43S110_16_1_7
import JSP773.Cert.DRank43S111_16_1_7
import JSP773.Cert.DRank43S112_16_1_7
import JSP773.Cert.DRank43S113_16_1_7
import JSP773.Cert.DRank43S121_16_1_8

namespace JSP773.DFiniteSlope

theorem cell_79_16 : ShortNeed 79 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_16_1_5.witness

theorem cell_80_16 : ShortNeed 80 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_16_1_5.witness

theorem cell_81_16 : ShortNeed 81 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_16_1_5.witness

theorem cell_83_16 : ShortNeed 83 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_16 : ShortNeed 84 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_16 : ShortNeed 85 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_16 : ShortNeed 86 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_16 : ShortNeed 87 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_16 : ShortNeed 88 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_16 : ShortNeed 89 16 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_16 : ShortNeed 91 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_16_1_6.witness

theorem cell_92_16 : ShortNeed 92 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S92_16_1_6.witness

theorem cell_93_16 : ShortNeed 93 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S93_16_1_6.witness

theorem cell_94_16 : ShortNeed 94 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S94_16_1_6.witness

theorem cell_95_16 : ShortNeed 95 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S95_16_1_6.witness

theorem cell_96_16 : ShortNeed 96 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S96_16_1_6.witness

theorem cell_97_16 : ShortNeed 97 16 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_16_1_6.witness

theorem cell_98_16 : ShortNeed 98 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 97) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_16 : ShortNeed 99 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_16 : ShortNeed 100 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_16 : ShortNeed 101 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_16 : ShortNeed 102 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_16 : ShortNeed 103 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_16 : ShortNeed 104 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_16 : ShortNeed 105 16 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_16 : ShortNeed 106 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S106_16_1_7.witness

theorem cell_107_16 : ShortNeed 107 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S107_16_1_7.witness

theorem cell_108_16 : ShortNeed 108 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S108_16_1_7.witness

theorem cell_109_16 : ShortNeed 109 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S109_16_1_7.witness

theorem cell_110_16 : ShortNeed 110 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S110_16_1_7.witness

theorem cell_111_16 : ShortNeed 111 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S111_16_1_7.witness

theorem cell_112_16 : ShortNeed 112 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S112_16_1_7.witness

theorem cell_113_16 : ShortNeed 113 16 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S113_16_1_7.witness

theorem cell_121_16 : ShortNeed 121 16 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_16_1_8.witness

theorem cell_122_16 : ShortNeed 122 16 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 121) (B := 15) 3 1 1 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
