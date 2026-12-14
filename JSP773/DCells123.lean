import JSP773.DShortReplay
import JSP773.Cert.DRank43S104_26_1_4
import JSP773.Cert.DRank43S105_26_1_4
import JSP773.Cert.DRank43S126_26_1_5
import JSP773.Cert.DRank43S127_26_1_5
import JSP773.Cert.DRank43S128_26_1_5
import JSP773.Cert.DRank43S129_26_1_5
import JSP773.Cert.DRank43S130_26_1_5
import JSP773.Cert.DRank43S131_26_1_5
import JSP773.Cert.DRank43S151_26_1_6
import JSP773.Cert.DRank43S152_26_1_6
import JSP773.Cert.DRank43S155_26_1_6
import JSP773.Cert.DRank43S156_26_1_6
import JSP773.Cert.DRank43S157_26_1_6

namespace JSP773.DFiniteSlope

theorem cell_104_26 : ShortNeed 104 26 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S104_26_1_4.witness

theorem cell_105_26 : ShortNeed 105 26 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S105_26_1_4.witness

theorem cell_109_26 : ShortNeed 109 26 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_110_26 : ShortNeed 110 26 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 109) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_111_26 : ShortNeed 111 26 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_112_26 : ShortNeed 112 26 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 111) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_26 : ShortNeed 113 26 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 112) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 112) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_114_26 : ShortNeed 114 26 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 113) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_115_26 : ShortNeed 115 26 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 114) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_116_26 : ShortNeed 116 26 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 115) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_117_26 : ShortNeed 117 26 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 116) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_118_26 : ShortNeed 118 26 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 117) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_126_26 : ShortNeed 126 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S126_26_1_5.witness

theorem cell_127_26 : ShortNeed 127 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S127_26_1_5.witness

theorem cell_128_26 : ShortNeed 128 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S128_26_1_5.witness

theorem cell_129_26 : ShortNeed 129 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S129_26_1_5.witness

theorem cell_130_26 : ShortNeed 130 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S130_26_1_5.witness

theorem cell_131_26 : ShortNeed 131 26 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S131_26_1_5.witness

theorem cell_138_26 : ShortNeed 138 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 137) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_139_26 : ShortNeed 139 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 138) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_140_26 : ShortNeed 140 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 139) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_141_26 : ShortNeed 141 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 140) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_142_26 : ShortNeed 142 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 141) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_143_26 : ShortNeed 143 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 142) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_144_26 : ShortNeed 144 26 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 143) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_151_26 : ShortNeed 151 26 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S151_26_1_6.witness

theorem cell_152_26 : ShortNeed 152 26 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S152_26_1_6.witness

theorem cell_155_26 : ShortNeed 155 26 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S155_26_1_6.witness

theorem cell_156_26 : ShortNeed 156 26 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S156_26_1_6.witness

theorem cell_157_26 : ShortNeed 157 26 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S157_26_1_6.witness

theorem cell_163_26 : ShortNeed 163 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 162) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_164_26 : ShortNeed 164 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 163) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_165_26 : ShortNeed 165 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 164) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_166_26 : ShortNeed 166 26 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 165) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
