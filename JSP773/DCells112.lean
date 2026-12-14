import JSP773.DShortReplay
import JSP773.Cert.DRank43S41_24_3_5
import JSP773.Cert.DRank43S42_24_4_7
import JSP773.Cert.DRank43S43_24_4_7
import JSP773.Cert.DRank43S47_24_1_2
import JSP773.Cert.DRank43S48_24_1_2
import JSP773.Cert.DRank43S49_24_1_2
import JSP773.Cert.DRank43S54_24_3_7
import JSP773.Cert.DRank43S55_24_3_7

namespace JSP773.DFiniteSlope

theorem cell_41_24 : ShortNeed 41 24 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_24_3_5.witness
  · exact removeCount (A := 40) (B := 23) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_24 : ShortNeed 42 24 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_24_4_7.witness
  · exact removeCount (A := 41) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_24 : ShortNeed 43 24 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_24_4_7.witness
  · exact removeCount (A := 42) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_24 : ShortNeed 44 24 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_24 : ShortNeed 45 24 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_24 : ShortNeed 47 24 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S47_24_1_2.witness

theorem cell_48_24 : ShortNeed 48 24 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S48_24_1_2.witness

theorem cell_49_24 : ShortNeed 49 24 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S49_24_1_2.witness

theorem cell_50_24 : ShortNeed 50 24 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_24 : ShortNeed 51 24 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_24 : ShortNeed 52 24 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_24 : ShortNeed 53 24 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_24 : ShortNeed 54 24 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_24_3_7.witness
  · exact removeCount (A := 53) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_24 : ShortNeed 55 24 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_24_3_7.witness
  · exact removeCount (A := 54) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_24 : ShortNeed 56 24 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 23) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_24 : ShortNeed 57 24 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
