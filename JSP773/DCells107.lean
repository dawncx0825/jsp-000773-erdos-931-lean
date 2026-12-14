import JSP773.DShortReplay
import JSP773.Cert.DRank43S34_23_2_3
import JSP773.Cert.DRank43S35_23_2_3
import JSP773.Cert.DRank43S37_23_3_5
import JSP773.Cert.DRank43S38_23_3_5
import JSP773.Cert.DRank43S39_23_3_5
import JSP773.Cert.DRank43S45_23_1_2
import JSP773.Cert.DRank43S46_23_1_2
import JSP773.Cert.DRank43S47_23_1_2

namespace JSP773.DFiniteSlope

theorem cell_32_23 : ShortNeed 32 23 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 31) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_23 : ShortNeed 33 23 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 32) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_23 : ShortNeed 34 23 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S34_23_2_3.witness

theorem cell_35_23 : ShortNeed 35 23 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_23_2_3.witness
  · exact removeCount (A := 34) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_23 : ShortNeed 36 23 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_23 : ShortNeed 37 23 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_23_3_5.witness
  · exact removeCount (A := 36) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_23 : ShortNeed 38 23 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_23_3_5.witness
  · exact removeCount (A := 37) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_23 : ShortNeed 39 23 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_23_3_5.witness
  · exact removeCount (A := 38) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_23 : ShortNeed 40 23 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_23 : ShortNeed 41 23 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_23 : ShortNeed 42 23 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_23 : ShortNeed 43 23 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_23 : ShortNeed 45 23 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S45_23_1_2.witness

theorem cell_46_23 : ShortNeed 46 23 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S46_23_1_2.witness

theorem cell_47_23 : ShortNeed 47 23 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S47_23_1_2.witness

theorem cell_48_23 : ShortNeed 48 23 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_23 : ShortNeed 49 23 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
