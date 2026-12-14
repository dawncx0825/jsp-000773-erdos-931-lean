import JSP773.DShortReplay
import JSP773.Cert.DRank43S37_27_3_4
import JSP773.Cert.DRank43S40_27_2_3
import JSP773.Cert.DRank43S41_27_2_3
import JSP773.Cert.DRank43S44_27_3_5
import JSP773.Cert.DRank43S45_27_3_5
import JSP773.Cert.DRank43S46_27_3_5
import JSP773.Cert.DRank43S53_27_1_2
import JSP773.Cert.DRank43S54_27_1_2
import JSP773.Cert.DRank43S55_27_1_2

namespace JSP773.DFiniteSlope

theorem cell_37_27 : ShortNeed 37 27 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_27_3_4.witness
  · exact removeCount (A := 36) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_27 : ShortNeed 38 27 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_27 : ShortNeed 39 27 := by
  refine replayCell (by decide) [(7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_27 : ShortNeed 40 27 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S40_27_2_3.witness

theorem cell_41_27 : ShortNeed 41 27 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_27_2_3.witness
  · exact removeCount (A := 40) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_27 : ShortNeed 42 27 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_27 : ShortNeed 43 27 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_27 : ShortNeed 44 27 := by
  refine replayCell (by decide) [(3,5), (5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_27_3_5.witness
  · exact removeCount (A := 43) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_27 : ShortNeed 45 27 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_27_3_5.witness
  · exact removeCount (A := 44) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_27 : ShortNeed 46 27 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_27_3_5.witness
  · exact removeCount (A := 45) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_27 : ShortNeed 47 27 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_27 : ShortNeed 48 27 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_27 : ShortNeed 49 27 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_27 : ShortNeed 50 27 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_27 : ShortNeed 53 27 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S53_27_1_2.witness

theorem cell_54_27 : ShortNeed 54 27 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S54_27_1_2.witness

theorem cell_55_27 : ShortNeed 55 27 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_27_1_2.witness

theorem cell_58_27 : ShortNeed 58 27 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 26) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
