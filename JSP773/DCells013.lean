import JSP773.DShortReplay
import JSP773.Cert.DRank43S26_7_1_4
import JSP773.Cert.DRank43S26_7_3_11
import JSP773.Cert.DRank43S27_7_1_4
import JSP773.Cert.DRank43S27_7_3_13
import JSP773.Cert.DRank43S28_7_1_4
import JSP773.Cert.DRank43S28_7_2_9
import JSP773.Cert.DRank43S28_7_3_13
import JSP773.Cert.DRank43S29_7_1_4
import JSP773.Cert.DRank43S29_7_2_9
import JSP773.Cert.DRank43S29_7_3_13
import JSP773.Cert.DRank43S29_7_3_14
import JSP773.Cert.DRank43S30_7_2_9
import JSP773.Cert.DRank43S30_7_3_14
import JSP773.Cert.DRank43S31_7_1_5
import JSP773.Cert.DRank43S31_7_2_9
import JSP773.Cert.DRank43S32_7_1_5
import JSP773.Cert.DRank43S32_7_2_9
import JSP773.Cert.DRank43S33_7_1_5
import JSP773.Cert.DRank43S34_7_1_5
import JSP773.Cert.DRank43S34_7_2_11
import JSP773.Cert.DRank43S35_7_1_5
import JSP773.Cert.DRank43S35_7_2_11

namespace JSP773.DFiniteSlope

theorem cell_26_7 : ShortNeed 26 7 := by
  refine replayCell (by decide) [(1,4), (3,11), (4,15), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_7_1_4.witness
  · exact removeRank R43.S26_7_3_11.witness
  · exact removeCount (A := 25) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_7 : ShortNeed 27 7 := by
  refine replayCell (by decide) [(1,4), (3,13), (4,15), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_7_1_4.witness
  · exact removeRank R43.S27_7_3_13.witness
  · exact removeCount (A := 26) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_7 : ShortNeed 28 7 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_7_1_4.witness
  · exact removeRank R43.S28_7_2_9.witness
  · exact removeRank R43.S28_7_3_13.witness

theorem cell_29_7 : ShortNeed 29 7 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_7_1_4.witness
  · exact removeRank R43.S29_7_2_9.witness
  · exact removeRank R43.S29_7_3_13.witness
  · exact removeRank R43.S29_7_3_14.witness

theorem cell_30_7 : ShortNeed 30 7 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_7_2_9.witness
  · exact removeCount (A := 29) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S30_7_3_14.witness

theorem cell_31_7 : ShortNeed 31 7 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_7_1_5.witness
  · exact removeRank R43.S31_7_2_9.witness
  · exact removeCount (A := 30) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_7 : ShortNeed 32 7 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_7_1_5.witness
  · exact removeRank R43.S32_7_2_9.witness
  · exact removeCount (A := 31) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_7 : ShortNeed 33 7 := by
  refine replayCell (by decide) [(1,5), (3,14), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_7_1_5.witness
  · exact removeCount (A := 32) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_7 : ShortNeed 34 7 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_7_1_5.witness
  · exact removeRank R43.S34_7_2_11.witness
  · exact removeCount (A := 33) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_7 : ShortNeed 35 7 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_7_1_5.witness
  · exact removeRank R43.S35_7_2_11.witness
  · exact removeCount (A := 34) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
