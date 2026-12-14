import JSP773.DShortReplay
import JSP773.Cert.DRank43S141_21_1_7
import JSP773.Cert.DRank43S142_21_1_7
import JSP773.Cert.DRank43S143_21_1_7
import JSP773.Cert.DRank43S144_21_1_7
import JSP773.Cert.DRank43S145_21_1_7
import JSP773.Cert.DRank43S146_21_1_7
import JSP773.Cert.DRank43S147_21_1_7
import JSP773.Cert.DRank43S148_21_1_7
import JSP773.Cert.DRank43S26_22_5_6
import JSP773.Cert.DRank43S27_22_4_5
import JSP773.Cert.DRank43S27_22_5_6
import JSP773.Cert.DRank43S28_22_4_5

namespace JSP773.DFiniteSlope

theorem cell_141_21 : ShortNeed 141 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S141_21_1_7.witness

theorem cell_142_21 : ShortNeed 142 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S142_21_1_7.witness

theorem cell_143_21 : ShortNeed 143 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S143_21_1_7.witness

theorem cell_144_21 : ShortNeed 144 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S144_21_1_7.witness

theorem cell_145_21 : ShortNeed 145 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S145_21_1_7.witness

theorem cell_146_21 : ShortNeed 146 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S146_21_1_7.witness

theorem cell_147_21 : ShortNeed 147 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S147_21_1_7.witness

theorem cell_148_21 : ShortNeed 148 21 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S148_21_1_7.witness

theorem cell_23_22 : ShortNeed 23 22 := by
  refine replayCell (by decide) [(11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 22) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_22 : ShortNeed 24 22 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 23) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_22 : ShortNeed 25 22 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_22 : ShortNeed 26 22 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_22_5_6.witness
  · exact removeCount (A := 25) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_22 : ShortNeed 27 22 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_22_4_5.witness
  · exact removeRank R43.S27_22_5_6.witness
  · exact removeCount (A := 26) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_22 : ShortNeed 28 22 := by
  refine replayCell (by decide) [(4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_22_4_5.witness
  · exact removeCount (A := 27) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
