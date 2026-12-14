import JSP773.DShortReplay
import JSP773.Cert.DRank43S138_23_1_6
import JSP773.Cert.DRank43S139_23_1_6
import JSP773.Cert.DRank43S155_23_1_7
import JSP773.Cert.DRank43S156_23_1_7
import JSP773.Cert.DRank43S157_23_1_7
import JSP773.Cert.DRank43S158_23_1_7
import JSP773.Cert.DRank43S159_23_1_7
import JSP773.Cert.DRank43S160_23_1_7
import JSP773.Cert.DRank43S161_23_1_7
import JSP773.Cert.DRank43S162_23_1_7
import JSP773.Cert.DRank43S28_24_5_6
import JSP773.Cert.DRank43S29_24_4_5
import JSP773.Cert.DRank43S29_24_5_6

namespace JSP773.DFiniteSlope

theorem cell_138_23 : ShortNeed 138 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S138_23_1_6.witness

theorem cell_139_23 : ShortNeed 139 23 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S139_23_1_6.witness

theorem cell_144_23 : ShortNeed 144 23 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 143) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_145_23 : ShortNeed 145 23 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 144) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_155_23 : ShortNeed 155 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S155_23_1_7.witness

theorem cell_156_23 : ShortNeed 156 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S156_23_1_7.witness

theorem cell_157_23 : ShortNeed 157 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S157_23_1_7.witness

theorem cell_158_23 : ShortNeed 158 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S158_23_1_7.witness

theorem cell_159_23 : ShortNeed 159 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S159_23_1_7.witness

theorem cell_160_23 : ShortNeed 160 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S160_23_1_7.witness

theorem cell_161_23 : ShortNeed 161 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S161_23_1_7.witness

theorem cell_162_23 : ShortNeed 162 23 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S162_23_1_7.witness

theorem cell_25_24 : ShortNeed 25 24 := by
  refine replayCell (by decide) [(12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 24) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_24 : ShortNeed 26 24 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 25) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_24 : ShortNeed 27 24 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_24 : ShortNeed 28 24 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_24_5_6.witness
  · exact removeCount (A := 27) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_24 : ShortNeed 29 24 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_24_4_5.witness
  · exact removeRank R43.S29_24_5_6.witness
  · exact removeCount (A := 28) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
