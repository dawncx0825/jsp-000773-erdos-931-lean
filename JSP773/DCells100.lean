import JSP773.DShortReplay
import JSP773.Cert.DRank43S81_21_1_4
import JSP773.Cert.DRank43S82_21_1_4
import JSP773.Cert.DRank43S83_21_1_4
import JSP773.Cert.DRank43S84_21_1_4
import JSP773.Cert.DRank43S85_21_1_4
import JSP773.Cert.DRank43S101_21_1_5
import JSP773.Cert.DRank43S102_21_1_5
import JSP773.Cert.DRank43S103_21_1_5
import JSP773.Cert.DRank43S104_21_1_5
import JSP773.Cert.DRank43S105_21_1_5
import JSP773.Cert.DRank43S106_21_1_5
import JSP773.Cert.DRank43S121_21_1_6
import JSP773.Cert.DRank43S122_21_1_6
import JSP773.Cert.DRank43S123_21_1_6
import JSP773.Cert.DRank43S124_21_1_6
import JSP773.Cert.DRank43S125_21_1_6
import JSP773.Cert.DRank43S126_21_1_6
import JSP773.Cert.DRank43S127_21_1_6

namespace JSP773.DFiniteSlope

theorem cell_81_21 : ShortNeed 81 21 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_21_1_4.witness

theorem cell_82_21 : ShortNeed 82 21 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_21_1_4.witness

theorem cell_83_21 : ShortNeed 83 21 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_21_1_4.witness

theorem cell_84_21 : ShortNeed 84 21 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S84_21_1_4.witness

theorem cell_85_21 : ShortNeed 85 21 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_21_1_4.witness

theorem cell_87_21 : ShortNeed 87 21 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_21 : ShortNeed 88 21 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_21 : ShortNeed 89 21 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_21 : ShortNeed 91 21 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_92_21 : ShortNeed 92 21 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_21 : ShortNeed 93 21 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_21 : ShortNeed 94 21 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_21 : ShortNeed 95 21 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_21 : ShortNeed 101 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_21_1_5.witness

theorem cell_102_21 : ShortNeed 102 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S102_21_1_5.witness

theorem cell_103_21 : ShortNeed 103 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S103_21_1_5.witness

theorem cell_104_21 : ShortNeed 104 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S104_21_1_5.witness

theorem cell_105_21 : ShortNeed 105 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S105_21_1_5.witness

theorem cell_106_21 : ShortNeed 106 21 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S106_21_1_5.witness

theorem cell_111_21 : ShortNeed 111 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_112_21 : ShortNeed 112 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 111) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_21 : ShortNeed 113 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 112) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_114_21 : ShortNeed 114 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 113) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_115_21 : ShortNeed 115 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 114) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_116_21 : ShortNeed 116 21 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 115) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_121_21 : ShortNeed 121 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_21_1_6.witness

theorem cell_122_21 : ShortNeed 122 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S122_21_1_6.witness

theorem cell_123_21 : ShortNeed 123 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S123_21_1_6.witness

theorem cell_124_21 : ShortNeed 124 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S124_21_1_6.witness

theorem cell_125_21 : ShortNeed 125 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S125_21_1_6.witness

theorem cell_126_21 : ShortNeed 126 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S126_21_1_6.witness

theorem cell_127_21 : ShortNeed 127 21 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S127_21_1_6.witness

theorem cell_131_21 : ShortNeed 131 21 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 130) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_132_21 : ShortNeed 132 21 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 131) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_133_21 : ShortNeed 133 21 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 132) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
