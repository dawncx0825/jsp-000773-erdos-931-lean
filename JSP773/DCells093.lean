import JSP773.DShortReplay
import JSP773.Cert.DRank43S32_20_3_5
import JSP773.Cert.DRank43S33_20_3_5
import JSP773.Cert.DRank43S34_20_3_5
import JSP773.Cert.DRank43S34_20_4_7
import JSP773.Cert.DRank43S35_20_4_7
import JSP773.Cert.DRank43S36_20_4_7
import JSP773.Cert.DRank43S39_20_1_2
import JSP773.Cert.DRank43S40_20_1_2
import JSP773.Cert.DRank43S41_20_1_2

namespace JSP773.DFiniteSlope

theorem cell_32_20 : ShortNeed 32 20 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_20_3_5.witness
  · exact removeCount (A := 31) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_20 : ShortNeed 33 20 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_20_3_5.witness
  · exact removeCount (A := 32) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_20 : ShortNeed 34 20 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_20_3_5.witness
  · exact removeRank R43.S34_20_4_7.witness
  · exact removeCount (A := 33) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_20 : ShortNeed 35 20 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_20_4_7.witness
  · exact removeCount (A := 34) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_20 : ShortNeed 36 20 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_20_4_7.witness
  · exact removeCount (A := 35) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_20 : ShortNeed 37 20 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_20 : ShortNeed 38 20 := by
  refine replayCell (by decide) [(7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_20 : ShortNeed 39 20 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S39_20_1_2.witness

theorem cell_40_20 : ShortNeed 40 20 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S40_20_1_2.witness

theorem cell_41_20 : ShortNeed 41 20 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S41_20_1_2.witness

theorem cell_42_20 : ShortNeed 42 20 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_20 : ShortNeed 43 20 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_20 : ShortNeed 44 20 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
