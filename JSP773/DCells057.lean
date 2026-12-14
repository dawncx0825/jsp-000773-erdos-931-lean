import JSP773.DShortReplay
import JSP773.Cert.DRank43S30_13_3_7
import JSP773.Cert.DRank43S31_13_2_5
import JSP773.Cert.DRank43S31_13_3_7
import JSP773.Cert.DRank43S32_13_2_5
import JSP773.Cert.DRank43S33_13_2_5
import JSP773.Cert.DRank43S33_13_3_8
import JSP773.Cert.DRank43S34_13_3_8
import JSP773.Cert.DRank43S35_13_3_8
import JSP773.Cert.DRank43S37_13_1_3
import JSP773.Cert.DRank43S38_13_1_3
import JSP773.Cert.DRank43S39_13_1_3
import JSP773.Cert.DRank43S40_13_1_3
import JSP773.Cert.DRank43S43_13_2_7
import JSP773.Cert.DRank43S44_13_2_7
import JSP773.Cert.DRank43S45_13_2_7

namespace JSP773.DFiniteSlope

theorem cell_30_13 : ShortNeed 30 13 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_13_3_7.witness
  · exact removeCount (A := 29) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_13 : ShortNeed 31 13 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_13_2_5.witness
  · exact removeRank R43.S31_13_3_7.witness
  · exact removeCount (A := 30) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_13 : ShortNeed 32 13 := by
  refine replayCell (by decide) [(2,5), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_13_2_5.witness
  · exact removeCount (A := 31) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_13 : ShortNeed 33 13 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_13_2_5.witness
  · exact removeRank R43.S33_13_3_8.witness
  · exact removeCount (A := 32) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_13 : ShortNeed 34 13 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_13_3_8.witness
  · exact removeCount (A := 33) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_13 : ShortNeed 35 13 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_13_3_8.witness
  · exact removeCount (A := 34) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_13 : ShortNeed 36 13 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_13 : ShortNeed 37 13 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S37_13_1_3.witness

theorem cell_38_13 : ShortNeed 38 13 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S38_13_1_3.witness

theorem cell_39_13 : ShortNeed 39 13 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S39_13_1_3.witness

theorem cell_40_13 : ShortNeed 40 13 := by
  refine replayCell (by decide) [(1,3), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_13_1_3.witness
  · exact removeCount (A := 39) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_13 : ShortNeed 41 13 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_13 : ShortNeed 42 13 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_13 : ShortNeed 43 13 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_13_2_7.witness
  · exact removeCount (A := 42) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_13 : ShortNeed 44 13 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_13_2_7.witness
  · exact removeCount (A := 43) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_13 : ShortNeed 45 13 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_13_2_7.witness
  · exact removeCount (A := 44) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
