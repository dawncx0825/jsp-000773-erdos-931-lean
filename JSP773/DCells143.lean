import JSP773.DShortReplay
import JSP773.Cert.DRank43S41_35_5_6
import JSP773.Cert.DRank43S43_36_5_6
import JSP773.Cert.DRank43S44_37_5_6

namespace JSP773.DFiniteSlope

theorem cell_53_34 : ShortNeed 53 34 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_34 : ShortNeed 54 34 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_34 : ShortNeed 55 34 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_34 : ShortNeed 58 34 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_34 : ShortNeed 59 34 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_34 : ShortNeed 60 34 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_35 : ShortNeed 39 35 := by
  refine replayCell (by decide) [(7,8), (8,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_35 : ShortNeed 40 35 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_35 : ShortNeed 41 35 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_35_5_6.witness
  · exact removeCount (A := 40) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_35 : ShortNeed 48 35 := by
  refine replayCell (by decide) [(5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_35 : ShortNeed 49 35 := by
  refine replayCell (by decide) [(5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_35 : ShortNeed 50 35 := by
  refine replayCell (by decide) [(5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 34) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_36 : ShortNeed 41 36 := by
  refine replayCell (by decide) [(6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 35) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_36 : ShortNeed 42 36 := by
  refine replayCell (by decide) [(6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 35) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_36 : ShortNeed 43 36 := by
  refine replayCell (by decide) [(5,6), (6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_36_5_6.witness
  · exact removeCount (A := 42) (B := 35) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_37 : ShortNeed 43 37 := by
  refine replayCell (by decide) [(6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 36) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_37 : ShortNeed 44 37 := by
  refine replayCell (by decide) [(5,6), (6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_37_5_6.witness
  · exact removeCount (A := 43) (B := 36) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
