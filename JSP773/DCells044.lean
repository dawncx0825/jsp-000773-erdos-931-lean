import JSP773.DShortReplay
import JSP773.Cert.DRank43S23_11_1_2
import JSP773.Cert.DRank43S23_11_5_11
import JSP773.Cert.DRank43S24_11_3_7
import JSP773.Cert.DRank43S24_11_5_11
import JSP773.Cert.DRank43S25_11_3_7
import JSP773.Cert.DRank43S26_11_2_5
import JSP773.Cert.DRank43S26_11_3_7
import JSP773.Cert.DRank43S27_11_2_5
import JSP773.Cert.DRank43S27_11_3_8
import JSP773.Cert.DRank43S28_11_2_5
import JSP773.Cert.DRank43S28_11_3_8
import JSP773.Cert.DRank43S29_11_3_8
import JSP773.Cert.DRank43S30_11_3_8
import JSP773.Cert.DRank43S31_11_1_3
import JSP773.Cert.DRank43S32_11_1_3
import JSP773.Cert.DRank43S33_11_1_3

namespace JSP773.DFiniteSlope

theorem cell_23_11 : ShortNeed 23 11 := by
  refine replayCell (by decide) [(1,2), (4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_11_1_2.witness
  · exact removeCount (A := 22) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S23_11_5_11.witness
  · exact removeCount (A := 22) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_11 : ShortNeed 24 11 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_11_3_7.witness
  · exact removeCount (A := 23) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S24_11_5_11.witness
  · exact removeCount (A := 23) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_11 : ShortNeed 25 11 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_11_3_7.witness
  · exact removeCount (A := 24) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_11 : ShortNeed 26 11 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_11_2_5.witness
  · exact removeRank R43.S26_11_3_7.witness
  · exact removeCount (A := 25) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_11 : ShortNeed 27 11 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_11_2_5.witness
  · exact removeRank R43.S27_11_3_8.witness
  · exact removeCount (A := 26) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_11 : ShortNeed 28 11 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_11_2_5.witness
  · exact removeRank R43.S28_11_3_8.witness
  · exact removeCount (A := 27) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_11 : ShortNeed 29 11 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_11_3_8.witness
  · exact removeCount (A := 28) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_11 : ShortNeed 30 11 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_11_3_8.witness
  · exact removeCount (A := 29) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_11 : ShortNeed 31 11 := by
  refine replayCell (by decide) [(1,3), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_11_1_3.witness
  · exact removeCount (A := 30) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_11 : ShortNeed 32 11 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S32_11_1_3.witness

theorem cell_33_11 : ShortNeed 33 11 := by
  refine replayCell (by decide) [(1,3), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_11_1_3.witness
  · exact removeCount (A := 32) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
