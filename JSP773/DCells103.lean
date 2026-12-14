import JSP773.DShortReplay
import JSP773.Cert.DRank43S43_22_1_2
import JSP773.Cert.DRank43S44_22_1_2
import JSP773.Cert.DRank43S45_22_1_2
import JSP773.Cert.DRank43S50_22_3_7
import JSP773.Cert.DRank43S51_22_3_7
import JSP773.Cert.DRank43S52_22_3_7
import JSP773.Cert.DRank43S53_22_2_5
import JSP773.Cert.DRank43S54_22_2_5
import JSP773.Cert.DRank43S55_22_2_5
import JSP773.Cert.DRank43S56_22_2_5

namespace JSP773.DFiniteSlope

theorem cell_40_22 : ShortNeed 40 22 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_22 : ShortNeed 41 22 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_22 : ShortNeed 43 22 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S43_22_1_2.witness

theorem cell_44_22 : ShortNeed 44 22 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S44_22_1_2.witness

theorem cell_45_22 : ShortNeed 45 22 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S45_22_1_2.witness

theorem cell_46_22 : ShortNeed 46 22 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_22 : ShortNeed 47 22 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_22 : ShortNeed 48 22 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_22 : ShortNeed 49 22 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_22 : ShortNeed 50 22 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_22_3_7.witness
  · exact removeCount (A := 49) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_22 : ShortNeed 51 22 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_22_3_7.witness
  · exact removeCount (A := 50) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_22 : ShortNeed 52 22 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_22_3_7.witness
  · exact removeCount (A := 51) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_22 : ShortNeed 53 22 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_22_2_5.witness
  · exact removeCount (A := 52) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_22 : ShortNeed 54 22 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S54_22_2_5.witness

theorem cell_55_22 : ShortNeed 55 22 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_22_2_5.witness
  · exact removeCount (A := 54) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_22 : ShortNeed 56 22 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_22_2_5.witness
  · exact removeCount (A := 55) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_22 : ShortNeed 57 22 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_22 : ShortNeed 58 22 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
