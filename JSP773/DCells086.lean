import JSP773.DShortReplay
import JSP773.Cert.DRank43S86_18_1_5
import JSP773.Cert.DRank43S87_18_1_5
import JSP773.Cert.DRank43S88_18_1_5
import JSP773.Cert.DRank43S89_18_1_5
import JSP773.Cert.DRank43S90_18_1_5
import JSP773.Cert.DRank43S91_18_1_5
import JSP773.Cert.DRank43S103_18_1_6
import JSP773.Cert.DRank43S104_18_1_6
import JSP773.Cert.DRank43S105_18_1_6
import JSP773.Cert.DRank43S106_18_1_6
import JSP773.Cert.DRank43S107_18_1_6
import JSP773.Cert.DRank43S108_18_1_6
import JSP773.Cert.DRank43S109_18_1_6
import JSP773.Cert.DRank43S120_18_1_7

namespace JSP773.DFiniteSlope

theorem cell_80_18 : ShortNeed 80 18 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 79) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_18 : ShortNeed 81 18 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_18 : ShortNeed 82 18 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 81) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_18 : ShortNeed 86 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_18_1_5.witness

theorem cell_87_18 : ShortNeed 87 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S87_18_1_5.witness

theorem cell_88_18 : ShortNeed 88 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S88_18_1_5.witness

theorem cell_89_18 : ShortNeed 89 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_18_1_5.witness

theorem cell_90_18 : ShortNeed 90 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S90_18_1_5.witness

theorem cell_91_18 : ShortNeed 91 18 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_18_1_5.witness

theorem cell_94_18 : ShortNeed 94 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_18 : ShortNeed 95 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_96_18 : ShortNeed 96 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_18 : ShortNeed 97 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 96) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_98_18 : ShortNeed 98 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 97) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_18 : ShortNeed 99 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_18 : ShortNeed 100 18 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_18 : ShortNeed 103 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S103_18_1_6.witness

theorem cell_104_18 : ShortNeed 104 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S104_18_1_6.witness

theorem cell_105_18 : ShortNeed 105 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S105_18_1_6.witness

theorem cell_106_18 : ShortNeed 106 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S106_18_1_6.witness

theorem cell_107_18 : ShortNeed 107 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S107_18_1_6.witness

theorem cell_108_18 : ShortNeed 108 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S108_18_1_6.witness

theorem cell_109_18 : ShortNeed 109 18 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S109_18_1_6.witness

theorem cell_111_18 : ShortNeed 111 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_112_18 : ShortNeed 112 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 111) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_18 : ShortNeed 113 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 112) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_114_18 : ShortNeed 114 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 113) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_115_18 : ShortNeed 115 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 114) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_116_18 : ShortNeed 116 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 115) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_117_18 : ShortNeed 117 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 116) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_118_18 : ShortNeed 118 18 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 117) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_120_18 : ShortNeed 120 18 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S120_18_1_7.witness


end JSP773.DFiniteSlope
