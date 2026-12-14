import JSP773.DShortReplay
import JSP773.Cert.DRank43S30_24_4_5
import JSP773.Cert.DRank43S31_24_3_4
import JSP773.Cert.DRank43S31_24_4_5
import JSP773.Cert.DRank43S32_24_3_4
import JSP773.Cert.DRank43S33_24_3_4
import JSP773.Cert.DRank43S35_24_2_3
import JSP773.Cert.DRank43S36_24_2_3
import JSP773.Cert.DRank43S37_24_2_3
import JSP773.Cert.DRank43S39_24_3_5
import JSP773.Cert.DRank43S40_24_3_5

namespace JSP773.DFiniteSlope

theorem cell_30_24 : ShortNeed 30 24 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_24_4_5.witness
  · exact removeCount (A := 29) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_24 : ShortNeed 31 24 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_24_3_4.witness
  · exact removeRank R43.S31_24_4_5.witness
  · exact removeCount (A := 30) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_24 : ShortNeed 32 24 := by
  refine replayCell (by decide) [(3,4), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_24_3_4.witness
  · exact removeCount (A := 31) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_24 : ShortNeed 33 24 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_24_3_4.witness
  · exact removeCount (A := 32) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_24 : ShortNeed 34 24 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_24 : ShortNeed 35 24 := by
  refine replayCell (by decide) [(2,3), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_24_2_3.witness
  · exact removeCount (A := 34) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_24 : ShortNeed 36 24 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S36_24_2_3.witness

theorem cell_37_24 : ShortNeed 37 24 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_24_2_3.witness
  · exact removeCount (A := 36) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_24 : ShortNeed 38 24 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_24 : ShortNeed 39 24 := by
  refine replayCell (by decide) [(3,5), (5,8), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_24_3_5.witness
  · exact removeCount (A := 38) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_24 : ShortNeed 40 24 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_24_3_5.witness
  · exact removeCount (A := 39) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
