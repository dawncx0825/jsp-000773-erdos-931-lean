import JSP773.DShortReplay
import JSP773.Cert.DRank43S98_20_1_5
import JSP773.Cert.DRank43S99_20_1_5
import JSP773.Cert.DRank43S100_20_1_5
import JSP773.Cert.DRank43S101_20_1_5
import JSP773.Cert.DRank43S115_20_1_6
import JSP773.Cert.DRank43S116_20_1_6
import JSP773.Cert.DRank43S117_20_1_6
import JSP773.Cert.DRank43S118_20_1_6
import JSP773.Cert.DRank43S119_20_1_6
import JSP773.Cert.DRank43S120_20_1_6
import JSP773.Cert.DRank43S121_20_1_6
import JSP773.Cert.DRank43S134_20_1_7
import JSP773.Cert.DRank43S135_20_1_7
import JSP773.Cert.DRank43S136_20_1_7
import JSP773.Cert.DRank43S137_20_1_7
import JSP773.Cert.DRank43S138_20_1_7
import JSP773.Cert.DRank43S139_20_1_7
import JSP773.Cert.DRank43S140_20_1_7
import JSP773.Cert.DRank43S141_20_1_7

namespace JSP773.DFiniteSlope

theorem cell_98_20 : ShortNeed 98 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S98_20_1_5.witness

theorem cell_99_20 : ShortNeed 99 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S99_20_1_5.witness

theorem cell_100_20 : ShortNeed 100 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S100_20_1_5.witness

theorem cell_101_20 : ShortNeed 101 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_20_1_5.witness

theorem cell_105_20 : ShortNeed 105 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_20 : ShortNeed 106 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 105) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_107_20 : ShortNeed 107 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 106) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_108_20 : ShortNeed 108 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 107) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_20 : ShortNeed 109 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_110_20 : ShortNeed 110 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 109) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_111_20 : ShortNeed 111 20 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_115_20 : ShortNeed 115 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S115_20_1_6.witness

theorem cell_116_20 : ShortNeed 116 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S116_20_1_6.witness

theorem cell_117_20 : ShortNeed 117 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S117_20_1_6.witness

theorem cell_118_20 : ShortNeed 118 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S118_20_1_6.witness

theorem cell_119_20 : ShortNeed 119 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S119_20_1_6.witness

theorem cell_120_20 : ShortNeed 120 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S120_20_1_6.witness

theorem cell_121_20 : ShortNeed 121 20 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_20_1_6.witness

theorem cell_124_20 : ShortNeed 124 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 123) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_125_20 : ShortNeed 125 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 124) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_126_20 : ShortNeed 126 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 125) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_127_20 : ShortNeed 127 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 126) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_128_20 : ShortNeed 128 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 127) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_129_20 : ShortNeed 129 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 128) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_130_20 : ShortNeed 130 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 129) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_131_20 : ShortNeed 131 20 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 130) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_134_20 : ShortNeed 134 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S134_20_1_7.witness

theorem cell_135_20 : ShortNeed 135 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S135_20_1_7.witness

theorem cell_136_20 : ShortNeed 136 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S136_20_1_7.witness

theorem cell_137_20 : ShortNeed 137 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S137_20_1_7.witness

theorem cell_138_20 : ShortNeed 138 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S138_20_1_7.witness

theorem cell_139_20 : ShortNeed 139 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S139_20_1_7.witness

theorem cell_140_20 : ShortNeed 140 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S140_20_1_7.witness

theorem cell_141_20 : ShortNeed 141 20 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S141_20_1_7.witness


end JSP773.DFiniteSlope
