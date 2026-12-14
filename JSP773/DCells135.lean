import JSP773.DShortReplay
import JSP773.Cert.DRank43S36_30_5_6
import JSP773.Cert.DRank43S37_30_4_5
import JSP773.Cert.DRank43S37_30_5_6
import JSP773.Cert.DRank43S38_30_4_5
import JSP773.Cert.DRank43S39_30_3_4
import JSP773.Cert.DRank43S40_30_3_4
import JSP773.Cert.DRank43S41_30_3_4
import JSP773.Cert.DRank43S44_30_2_3
import JSP773.Cert.DRank43S45_30_2_3
import JSP773.Cert.DRank43S46_30_2_3
import JSP773.Cert.DRank43S49_30_3_5

namespace JSP773.DFiniteSlope

theorem cell_36_30 : ShortNeed 36 30 := by
  refine replayCell (by decide) [(5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_30_5_6.witness
  · exact removeCount (A := 35) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_30 : ShortNeed 37 30 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_30_4_5.witness
  · exact removeRank R43.S37_30_5_6.witness
  · exact removeCount (A := 36) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_30 : ShortNeed 38 30 := by
  refine replayCell (by decide) [(4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_30_4_5.witness
  · exact removeCount (A := 37) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_30 : ShortNeed 39 30 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_30_3_4.witness
  · exact removeCount (A := 38) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_30 : ShortNeed 40 30 := by
  refine replayCell (by decide) [(3,4), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_30_3_4.witness
  · exact removeCount (A := 39) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_30 : ShortNeed 41 30 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_30_3_4.witness
  · exact removeCount (A := 40) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_30 : ShortNeed 42 30 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_30 : ShortNeed 43 30 := by
  refine replayCell (by decide) [(5,7), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_30 : ShortNeed 44 30 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S44_30_2_3.witness

theorem cell_45_30 : ShortNeed 45 30 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S45_30_2_3.witness

theorem cell_46_30 : ShortNeed 46 30 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_30_2_3.witness
  · exact removeCount (A := 45) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_30 : ShortNeed 47 30 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_30 : ShortNeed 48 30 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_30 : ShortNeed 49 30 := by
  refine replayCell (by decide) [(3,5), (5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_30_3_5.witness
  · exact removeCount (A := 48) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
