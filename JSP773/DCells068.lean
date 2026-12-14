import JSP773.DShortReplay
import JSP773.Cert.DRank43S26_15_3_5
import JSP773.Cert.DRank43S26_15_4_7
import JSP773.Cert.DRank43S27_15_4_7
import JSP773.Cert.DRank43S29_15_1_2
import JSP773.Cert.DRank43S30_15_1_2
import JSP773.Cert.DRank43S31_15_1_2
import JSP773.Cert.DRank43S33_15_3_7
import JSP773.Cert.DRank43S34_15_3_7
import JSP773.Cert.DRank43S35_15_3_7
import JSP773.Cert.DRank43S36_15_2_5
import JSP773.Cert.DRank43S36_15_3_7

namespace JSP773.DFiniteSlope

theorem cell_26_15 : ShortNeed 26 15 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_15_3_5.witness
  · exact removeRank R43.S26_15_4_7.witness
  · exact removeCount (A := 25) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_15 : ShortNeed 27 15 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_15_4_7.witness
  · exact removeCount (A := 26) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_15 : ShortNeed 28 15 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 27) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_15 : ShortNeed 29 15 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S29_15_1_2.witness

theorem cell_30_15 : ShortNeed 30 15 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S30_15_1_2.witness

theorem cell_31_15 : ShortNeed 31 15 := by
  refine replayCell (by decide) [(1,2), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_15_1_2.witness
  · exact removeCount (A := 30) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_15 : ShortNeed 32 15 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 31) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_15 : ShortNeed 33 15 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_15_3_7.witness
  · exact removeCount (A := 32) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_15 : ShortNeed 34 15 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_15_3_7.witness
  · exact removeCount (A := 33) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_15 : ShortNeed 35 15 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_15_3_7.witness
  · exact removeCount (A := 34) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_15 : ShortNeed 36 15 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_15_2_5.witness
  · exact removeRank R43.S36_15_3_7.witness
  · exact removeCount (A := 35) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
