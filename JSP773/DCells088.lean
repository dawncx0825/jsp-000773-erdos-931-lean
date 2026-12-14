import JSP773.DShortReplay
import JSP773.Cert.DRank43S26_19_3_4
import JSP773.Cert.DRank43S26_19_5_7
import JSP773.Cert.DRank43S27_19_5_7
import JSP773.Cert.DRank43S28_19_2_3
import JSP773.Cert.DRank43S29_19_2_3
import JSP773.Cert.DRank43S31_19_3_5
import JSP773.Cert.DRank43S32_19_3_5
import JSP773.Cert.DRank43S32_19_4_7
import JSP773.Cert.DRank43S33_19_4_7
import JSP773.Cert.DRank43S37_19_1_2
import JSP773.Cert.DRank43S38_19_1_2
import JSP773.Cert.DRank43S39_19_1_2

namespace JSP773.DFiniteSlope

theorem cell_26_19 : ShortNeed 26 19 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_19_3_4.witness
  · exact removeRank R43.S26_19_5_7.witness
  · exact removeCount (A := 25) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_19 : ShortNeed 27 19 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_19_5_7.witness
  · exact removeCount (A := 26) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_19 : ShortNeed 28 19 := by
  refine replayCell (by decide) [(2,3), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_19_2_3.witness
  · exact removeCount (A := 27) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_19 : ShortNeed 29 19 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_19_2_3.witness
  · exact removeCount (A := 28) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_19 : ShortNeed 30 19 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 29) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_19 : ShortNeed 31 19 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_19_3_5.witness
  · exact removeCount (A := 30) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_19 : ShortNeed 32 19 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_19_3_5.witness
  · exact removeRank R43.S32_19_4_7.witness
  · exact removeCount (A := 31) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_19 : ShortNeed 33 19 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_19_4_7.witness
  · exact removeCount (A := 32) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_19 : ShortNeed 34 19 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 18) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_19 : ShortNeed 35 19 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_19 : ShortNeed 37 19 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S37_19_1_2.witness

theorem cell_38_19 : ShortNeed 38 19 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S38_19_1_2.witness

theorem cell_39_19 : ShortNeed 39 19 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S39_19_1_2.witness


end JSP773.DFiniteSlope
