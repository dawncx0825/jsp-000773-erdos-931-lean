import JSP773.DShortReplay
import JSP773.Cert.DRank43S46_8_1_6
import JSP773.Cert.DRank43S47_8_1_6
import JSP773.Cert.DRank43S48_8_1_6
import JSP773.Cert.DRank43S49_8_1_6
import JSP773.Cert.DRank43S50_8_1_7
import JSP773.Cert.DRank43S51_8_1_7
import JSP773.Cert.DRank43S52_8_1_7
import JSP773.Cert.DRank43S53_8_1_7
import JSP773.Cert.DRank43S54_8_1_7
import JSP773.Cert.DRank43S55_8_1_7
import JSP773.Cert.DRank43S56_8_1_7
import JSP773.Cert.DRank43S57_8_1_7
import JSP773.Cert.DRank43S57_8_1_8

namespace JSP773.DFiniteSlope

theorem cell_46_8 : ShortNeed 46 8 := by
  refine replayCell (by decide) [(1,6), (2,13), (3,17), (3,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_8_1_6.witness
  · exact removeCount (A := 45) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_8 : ShortNeed 47 8 := by
  refine replayCell (by decide) [(1,6), (2,13), (3,19), (3,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_8_1_6.witness
  · exact removeCount (A := 46) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_8 : ShortNeed 48 8 := by
  refine replayCell (by decide) [(1,6), (2,13), (3,19), (3,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_8_1_6.witness
  · exact removeCount (A := 47) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_8 : ShortNeed 49 8 := by
  refine replayCell (by decide) [(1,6), (2,13), (3,19), (3,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_8_1_6.witness
  · exact removeCount (A := 48) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_8 : ShortNeed 50 8 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_8_1_7.witness
  · exact removeCount (A := 49) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_8 : ShortNeed 51 8 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_8_1_7.witness
  · exact removeCount (A := 50) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_8 : ShortNeed 52 8 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_8_1_7.witness
  · exact removeCount (A := 51) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_8 : ShortNeed 53 8 := by
  refine replayCell (by decide) [(1,7), (2,13), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_8_1_7.witness
  · exact removeCount (A := 52) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_8 : ShortNeed 54 8 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_8_1_7.witness
  · exact removeCount (A := 53) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_8 : ShortNeed 55 8 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_8_1_7.witness
  · exact removeCount (A := 54) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_8 : ShortNeed 56 8 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_8_1_7.witness
  · exact removeCount (A := 55) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_8 : ShortNeed 57 8 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_8_1_7.witness
  · exact removeRank R43.S57_8_1_8.witness
  · exact removeCount (A := 56) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
