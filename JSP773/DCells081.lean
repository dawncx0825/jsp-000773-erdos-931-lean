import JSP773.DShortReplay
import JSP773.Cert.DRank43S99_17_1_6
import JSP773.Cert.DRank43S100_17_1_6
import JSP773.Cert.DRank43S101_17_1_6
import JSP773.Cert.DRank43S102_17_1_6
import JSP773.Cert.DRank43S103_17_1_6
import JSP773.Cert.DRank43S113_17_1_7
import JSP773.Cert.DRank43S114_17_1_7
import JSP773.Cert.DRank43S115_17_1_7
import JSP773.Cert.DRank43S116_17_1_7
import JSP773.Cert.DRank43S117_17_1_7
import JSP773.Cert.DRank43S118_17_1_7
import JSP773.Cert.DRank43S119_17_1_7
import JSP773.Cert.DRank43S120_17_1_7

namespace JSP773.DFiniteSlope

theorem cell_99_17 : ShortNeed 99 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S99_17_1_6.witness

theorem cell_100_17 : ShortNeed 100 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S100_17_1_6.witness

theorem cell_101_17 : ShortNeed 101 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_17_1_6.witness

theorem cell_102_17 : ShortNeed 102 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S102_17_1_6.witness

theorem cell_103_17 : ShortNeed 103 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S103_17_1_6.witness

theorem cell_105_17 : ShortNeed 105 17 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_17 : ShortNeed 106 17 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 105) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_107_17 : ShortNeed 107 17 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 106) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_108_17 : ShortNeed 108 17 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 107) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_17 : ShortNeed 109 17 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_17 : ShortNeed 113 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S113_17_1_7.witness

theorem cell_114_17 : ShortNeed 114 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S114_17_1_7.witness

theorem cell_115_17 : ShortNeed 115 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S115_17_1_7.witness

theorem cell_116_17 : ShortNeed 116 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S116_17_1_7.witness

theorem cell_117_17 : ShortNeed 117 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S117_17_1_7.witness

theorem cell_118_17 : ShortNeed 118 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S118_17_1_7.witness

theorem cell_119_17 : ShortNeed 119 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S119_17_1_7.witness

theorem cell_120_17 : ShortNeed 120 17 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S120_17_1_7.witness

theorem cell_129_17 : ShortNeed 129 17 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 128) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_130_17 : ShortNeed 130 17 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 129) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_18 : ShortNeed 19 18 := by
  refine replayCell (by decide) [(9,10), (10,11), (11,12), (12,13), (13,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 18) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_18 : ShortNeed 20 18 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 19) (B := 17) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
