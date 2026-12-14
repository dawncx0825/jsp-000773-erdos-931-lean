import JSP773.DShortReplay
import JSP773.Cert.DRank43S25_17_2_3
import JSP773.Cert.DRank43S26_17_2_3
import JSP773.Cert.DRank43S27_17_3_5
import JSP773.Cert.DRank43S28_17_3_5
import JSP773.Cert.DRank43S29_17_3_5
import JSP773.Cert.DRank43S29_17_4_7
import JSP773.Cert.DRank43S30_17_4_7
import JSP773.Cert.DRank43S33_17_1_2
import JSP773.Cert.DRank43S34_17_1_2
import JSP773.Cert.DRank43S35_17_1_2

namespace JSP773.DFiniteSlope

theorem cell_25_17 : ShortNeed 25 17 := by
  refine replayCell (by decide) [(2,3), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_17_2_3.witness
  · exact removeCount (A := 24) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_17 : ShortNeed 26 17 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_17_2_3.witness
  · exact removeCount (A := 25) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_17 : ShortNeed 27 17 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_17_3_5.witness
  · exact removeCount (A := 26) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_17 : ShortNeed 28 17 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_17_3_5.witness
  · exact removeCount (A := 27) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_17 : ShortNeed 29 17 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_17_3_5.witness
  · exact removeRank R43.S29_17_4_7.witness
  · exact removeCount (A := 28) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_17 : ShortNeed 30 17 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_17_4_7.witness
  · exact removeCount (A := 29) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_17 : ShortNeed 31 17 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 30) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_17 : ShortNeed 32 17 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 31) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_17 : ShortNeed 33 17 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S33_17_1_2.witness

theorem cell_34_17 : ShortNeed 34 17 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S34_17_1_2.witness

theorem cell_35_17 : ShortNeed 35 17 := by
  refine replayCell (by decide) [(1,2), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_17_1_2.witness
  · exact removeCount (A := 34) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_17 : ShortNeed 36 17 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_17 : ShortNeed 37 17 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
