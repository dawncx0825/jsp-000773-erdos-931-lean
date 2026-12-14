import JSP773.DShortReplay
import JSP773.Cert.DRank43S29_25_5_6
import JSP773.Cert.DRank43S30_25_5_6
import JSP773.Cert.DRank43S31_25_4_5
import JSP773.Cert.DRank43S31_25_5_6
import JSP773.Cert.DRank43S32_25_4_5
import JSP773.Cert.DRank43S33_25_3_4
import JSP773.Cert.DRank43S34_25_3_4
import JSP773.Cert.DRank43S37_25_2_3
import JSP773.Cert.DRank43S38_25_2_3
import JSP773.Cert.DRank43S41_25_3_5
import JSP773.Cert.DRank43S42_25_3_5

namespace JSP773.DFiniteSlope

theorem cell_29_25 : ShortNeed 29 25 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_25_5_6.witness
  · exact removeCount (A := 28) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_25 : ShortNeed 30 25 := by
  refine replayCell (by decide) [(5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_25_5_6.witness
  · exact removeCount (A := 29) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_25 : ShortNeed 31 25 := by
  refine replayCell (by decide) [(4,5), (5,6), (7,9), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_25_4_5.witness
  · exact removeRank R43.S31_25_5_6.witness
  · exact removeCount (A := 30) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_25 : ShortNeed 32 25 := by
  refine replayCell (by decide) [(4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_25_4_5.witness
  · exact removeCount (A := 31) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_25 : ShortNeed 33 25 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_25_3_4.witness
  · exact removeCount (A := 32) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_25 : ShortNeed 34 25 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_25_3_4.witness
  · exact removeCount (A := 33) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_25 : ShortNeed 35 25 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_25 : ShortNeed 36 25 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_25 : ShortNeed 37 25 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S37_25_2_3.witness

theorem cell_38_25 : ShortNeed 38 25 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_25_2_3.witness
  · exact removeCount (A := 37) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_25 : ShortNeed 39 25 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_25 : ShortNeed 40 25 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_25 : ShortNeed 41 25 := by
  refine replayCell (by decide) [(3,5), (5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_25_3_5.witness
  · exact removeCount (A := 40) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_25 : ShortNeed 42 25 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_25_3_5.witness
  · exact removeCount (A := 41) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
