import JSP773.DShortReplay
import JSP773.Cert.DRank43S29_22_3_4
import JSP773.Cert.DRank43S30_22_3_4
import JSP773.Cert.DRank43S32_22_2_3
import JSP773.Cert.DRank43S33_22_2_3
import JSP773.Cert.DRank43S34_22_2_3
import JSP773.Cert.DRank43S36_22_3_5
import JSP773.Cert.DRank43S37_22_3_5

namespace JSP773.DFiniteSlope

theorem cell_29_22 : ShortNeed 29 22 := by
  refine replayCell (by decide) [(3,4), (7,9), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_22_3_4.witness
  · exact removeCount (A := 28) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_22 : ShortNeed 30 22 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_22_3_4.witness
  · exact removeCount (A := 29) (B := 21) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_22 : ShortNeed 31 22 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 30) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_22 : ShortNeed 32 22 := by
  refine replayCell (by decide) [(2,3), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_22_2_3.witness
  · exact removeCount (A := 31) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_22 : ShortNeed 33 22 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S33_22_2_3.witness

theorem cell_34_22 : ShortNeed 34 22 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_22_2_3.witness
  · exact removeCount (A := 33) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_22 : ShortNeed 35 22 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_22 : ShortNeed 36 22 := by
  refine replayCell (by decide) [(3,5), (5,8), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_22_3_5.witness
  · exact removeCount (A := 35) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_22 : ShortNeed 37 22 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_22_3_5.witness
  · exact removeCount (A := 36) (B := 21) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_22 : ShortNeed 38 22 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 21) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_22 : ShortNeed 39 22 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 21) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
