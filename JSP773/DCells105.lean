import JSP773.DShortReplay
import JSP773.Cert.DRank43S106_22_1_5
import JSP773.Cert.DRank43S107_22_1_5
import JSP773.Cert.DRank43S108_22_1_5
import JSP773.Cert.DRank43S109_22_1_5
import JSP773.Cert.DRank43S110_22_1_5
import JSP773.Cert.DRank43S111_22_1_5
import JSP773.Cert.DRank43S127_22_1_6
import JSP773.Cert.DRank43S128_22_1_6
import JSP773.Cert.DRank43S129_22_1_6
import JSP773.Cert.DRank43S130_22_1_6
import JSP773.Cert.DRank43S131_22_1_6
import JSP773.Cert.DRank43S132_22_1_6
import JSP773.Cert.DRank43S133_22_1_6
import JSP773.Cert.DRank43S148_22_1_7

namespace JSP773.DFiniteSlope

theorem cell_96_22 : ShortNeed 96 22 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 95) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_22 : ShortNeed 97 22 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 96) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_98_22 : ShortNeed 98 22 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 97) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_22 : ShortNeed 99 22 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_22 : ShortNeed 100 22 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_22 : ShortNeed 106 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S106_22_1_5.witness

theorem cell_107_22 : ShortNeed 107 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S107_22_1_5.witness

theorem cell_108_22 : ShortNeed 108 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S108_22_1_5.witness

theorem cell_109_22 : ShortNeed 109 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S109_22_1_5.witness

theorem cell_110_22 : ShortNeed 110 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S110_22_1_5.witness

theorem cell_111_22 : ShortNeed 111 22 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S111_22_1_5.witness

theorem cell_116_22 : ShortNeed 116 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 115) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_117_22 : ShortNeed 117 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 116) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_118_22 : ShortNeed 118 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 117) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_119_22 : ShortNeed 119 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 118) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_120_22 : ShortNeed 120 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 119) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_121_22 : ShortNeed 121 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 120) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_122_22 : ShortNeed 122 22 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 121) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_127_22 : ShortNeed 127 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S127_22_1_6.witness

theorem cell_128_22 : ShortNeed 128 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S128_22_1_6.witness

theorem cell_129_22 : ShortNeed 129 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S129_22_1_6.witness

theorem cell_130_22 : ShortNeed 130 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S130_22_1_6.witness

theorem cell_131_22 : ShortNeed 131 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S131_22_1_6.witness

theorem cell_132_22 : ShortNeed 132 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S132_22_1_6.witness

theorem cell_133_22 : ShortNeed 133 22 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S133_22_1_6.witness

theorem cell_137_22 : ShortNeed 137 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 136) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_138_22 : ShortNeed 138 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 137) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_139_22 : ShortNeed 139 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 138) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_140_22 : ShortNeed 140 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 139) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_141_22 : ShortNeed 141 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 140) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_142_22 : ShortNeed 142 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 141) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_143_22 : ShortNeed 143 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 142) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_144_22 : ShortNeed 144 22 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 143) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_148_22 : ShortNeed 148 22 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S148_22_1_7.witness


end JSP773.DFiniteSlope
