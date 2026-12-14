import JSP773.DShortReplay
import JSP773.Cert.DRank43S29_12_2_5
import JSP773.Cert.DRank43S29_12_3_7
import JSP773.Cert.DRank43S30_12_2_5
import JSP773.Cert.DRank43S30_12_3_8
import JSP773.Cert.DRank43S31_12_2_5
import JSP773.Cert.DRank43S31_12_3_8
import JSP773.Cert.DRank43S32_12_3_8
import JSP773.Cert.DRank43S33_12_3_8
import JSP773.Cert.DRank43S34_12_1_3
import JSP773.Cert.DRank43S35_12_1_3
import JSP773.Cert.DRank43S36_12_1_3
import JSP773.Cert.DRank43S37_12_1_3
import JSP773.Cert.DRank43S39_12_2_7

namespace JSP773.DFiniteSlope

theorem cell_29_12 : ShortNeed 29 12 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_12_2_5.witness
  · exact removeRank R43.S29_12_3_7.witness
  · exact removeCount (A := 28) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_12 : ShortNeed 30 12 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_12_2_5.witness
  · exact removeRank R43.S30_12_3_8.witness
  · exact removeCount (A := 29) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_12 : ShortNeed 31 12 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_12_2_5.witness
  · exact removeRank R43.S31_12_3_8.witness
  · exact removeCount (A := 30) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_12 : ShortNeed 32 12 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_12_3_8.witness
  · exact removeCount (A := 31) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_12 : ShortNeed 33 12 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_12_3_8.witness
  · exact removeCount (A := 32) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_12 : ShortNeed 34 12 := by
  refine replayCell (by decide) [(1,3), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_12_1_3.witness
  · exact removeCount (A := 33) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_12 : ShortNeed 35 12 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S35_12_1_3.witness

theorem cell_36_12 : ShortNeed 36 12 := by
  refine replayCell (by decide) [(1,3), (4,13), (5,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_12_1_3.witness
  · exact removeCount (A := 35) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_12 : ShortNeed 37 12 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_12_1_3.witness
  · exact removeCount (A := 36) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_12 : ShortNeed 38 12 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_12 : ShortNeed 39 12 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_12_2_7.witness
  · exact removeCount (A := 38) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
