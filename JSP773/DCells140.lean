import JSP773.DShortReplay
import JSP773.Cert.DRank43S38_32_5_6
import JSP773.Cert.DRank43S39_32_4_5
import JSP773.Cert.DRank43S39_32_5_6
import JSP773.Cert.DRank43S40_32_4_5
import JSP773.Cert.DRank43S41_32_4_5
import JSP773.Cert.DRank43S42_32_3_4
import JSP773.Cert.DRank43S43_32_3_4
import JSP773.Cert.DRank43S49_32_2_3
import JSP773.Cert.DRank43S52_32_3_5

namespace JSP773.DFiniteSlope

theorem cell_37_32 : ShortNeed 37 32 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_32 : ShortNeed 38 32 := by
  refine replayCell (by decide) [(5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_32_5_6.witness
  · exact removeCount (A := 37) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_32 : ShortNeed 39 32 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_32_4_5.witness
  · exact removeRank R43.S39_32_5_6.witness
  · exact removeCount (A := 38) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_32 : ShortNeed 40 32 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_32_4_5.witness
  · exact removeCount (A := 39) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_32 : ShortNeed 41 32 := by
  refine replayCell (by decide) [(4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_32_4_5.witness
  · exact removeCount (A := 40) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_32 : ShortNeed 42 32 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_32_3_4.witness
  · exact removeCount (A := 41) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_32 : ShortNeed 43 32 := by
  refine replayCell (by decide) [(3,4), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_32_3_4.witness
  · exact removeCount (A := 42) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_32 : ShortNeed 44 32 := by
  refine replayCell (by decide) [(5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_32 : ShortNeed 45 32 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_32 : ShortNeed 46 32 := by
  refine replayCell (by decide) [(7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_32 : ShortNeed 49 32 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_32_2_3.witness
  · exact removeCount (A := 48) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_32 : ShortNeed 50 32 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_32 : ShortNeed 51 32 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_32 : ShortNeed 52 32 := by
  refine replayCell (by decide) [(3,5), (5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_32_3_5.witness
  · exact removeCount (A := 51) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_32 : ShortNeed 55 32 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
