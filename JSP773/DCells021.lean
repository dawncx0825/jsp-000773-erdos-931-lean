import JSP773.DShortReplay
import JSP773.Cert.DRank43S30_8_1_4
import JSP773.Cert.DRank43S31_8_1_4
import JSP773.Cert.DRank43S32_8_1_4
import JSP773.Cert.DRank43S32_8_2_9
import JSP773.Cert.DRank43S33_8_1_4
import JSP773.Cert.DRank43S33_8_2_9
import JSP773.Cert.DRank43S34_8_2_9
import JSP773.Cert.DRank43S35_8_2_9
import JSP773.Cert.DRank43S36_8_1_5
import JSP773.Cert.DRank43S36_8_2_9

namespace JSP773.DFiniteSlope

theorem cell_30_8 : ShortNeed 30 8 := by
  refine replayCell (by decide) [(1,4), (3,11), (4,15), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_8_1_4.witness
  · exact removeCount (A := 29) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_8 : ShortNeed 31 8 := by
  refine replayCell (by decide) [(1,4), (3,13), (4,15), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_8_1_4.witness
  · exact removeCount (A := 30) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_8 : ShortNeed 32 8 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_8_1_4.witness
  · exact removeRank R43.S32_8_2_9.witness
  · exact removeCount (A := 31) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_8 : ShortNeed 33 8 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13), (3,14), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_8_1_4.witness
  · exact removeRank R43.S33_8_2_9.witness
  · exact removeCount (A := 32) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_8 : ShortNeed 34 8 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14), (4,17), (4,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_8_2_9.witness
  · exact removeCount (A := 33) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_8 : ShortNeed 35 8 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14), (4,17), (4,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_8_2_9.witness
  · exact removeCount (A := 34) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_8 : ShortNeed 36 8 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,14), (4,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_8_1_5.witness
  · exact removeRank R43.S36_8_2_9.witness
  · exact removeCount (A := 35) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
