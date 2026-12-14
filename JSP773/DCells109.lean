import JSP773.DShortReplay
import JSP773.Cert.DRank43S80_23_2_7
import JSP773.Cert.DRank43S89_23_1_4
import JSP773.Cert.DRank43S90_23_1_4
import JSP773.Cert.DRank43S91_23_1_4
import JSP773.Cert.DRank43S92_23_1_4
import JSP773.Cert.DRank43S93_23_1_4
import JSP773.Cert.DRank43S111_23_1_5
import JSP773.Cert.DRank43S112_23_1_5
import JSP773.Cert.DRank43S113_23_1_5
import JSP773.Cert.DRank43S114_23_1_5
import JSP773.Cert.DRank43S115_23_1_5
import JSP773.Cert.DRank43S116_23_1_5
import JSP773.Cert.DRank43S133_23_1_6
import JSP773.Cert.DRank43S134_23_1_6
import JSP773.Cert.DRank43S135_23_1_6
import JSP773.Cert.DRank43S136_23_1_6
import JSP773.Cert.DRank43S137_23_1_6

namespace JSP773.DFiniteSlope

theorem cell_80_23 : ShortNeed 80 23 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_23_2_7.witness

theorem cell_81_23 : ShortNeed 81 23 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_23 : ShortNeed 82 23 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_23 : ShortNeed 83 23 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_23 : ShortNeed 84 23 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_23 : ShortNeed 85 23 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_23 : ShortNeed 89 23 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_23_1_4.witness

theorem cell_90_23 : ShortNeed 90 23 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S90_23_1_4.witness

theorem cell_91_23 : ShortNeed 91 23 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_23_1_4.witness

theorem cell_92_23 : ShortNeed 92 23 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S92_23_1_4.witness

theorem cell_93_23 : ShortNeed 93 23 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S93_23_1_4.witness

theorem cell_96_23 : ShortNeed 96 23 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_23 : ShortNeed 100 23 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_23 : ShortNeed 101 23 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_23 : ShortNeed 102 23 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_23 : ShortNeed 103 23 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_23 : ShortNeed 104 23 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_111_23 : ShortNeed 111 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S111_23_1_5.witness

theorem cell_112_23 : ShortNeed 112 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S112_23_1_5.witness

theorem cell_113_23 : ShortNeed 113 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S113_23_1_5.witness

theorem cell_114_23 : ShortNeed 114 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S114_23_1_5.witness

theorem cell_115_23 : ShortNeed 115 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S115_23_1_5.witness

theorem cell_116_23 : ShortNeed 116 23 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S116_23_1_5.witness

theorem cell_122_23 : ShortNeed 122 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 121) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_123_23 : ShortNeed 123 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 122) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_124_23 : ShortNeed 124 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 123) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_125_23 : ShortNeed 125 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 124) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_126_23 : ShortNeed 126 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 125) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_127_23 : ShortNeed 127 23 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 126) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_133_23 : ShortNeed 133 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S133_23_1_6.witness

theorem cell_134_23 : ShortNeed 134 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S134_23_1_6.witness

theorem cell_135_23 : ShortNeed 135 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S135_23_1_6.witness

theorem cell_136_23 : ShortNeed 136 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S136_23_1_6.witness

theorem cell_137_23 : ShortNeed 137 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S137_23_1_6.witness


end JSP773.DFiniteSlope
