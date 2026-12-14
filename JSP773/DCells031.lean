import JSP773.DShortReplay
import JSP773.Cert.DRank43S44_9_1_5
import JSP773.Cert.DRank43S45_9_1_5
import JSP773.Cert.DRank43S46_9_1_5
import JSP773.Cert.DRank43S49_9_1_6
import JSP773.Cert.DRank43S50_9_1_6
import JSP773.Cert.DRank43S51_9_1_6
import JSP773.Cert.DRank43S52_9_1_6
import JSP773.Cert.DRank43S53_9_1_6
import JSP773.Cert.DRank43S54_9_1_6
import JSP773.Cert.DRank43S55_9_1_6
import JSP773.Cert.DRank43S57_9_1_7
import JSP773.Cert.DRank43S58_9_1_7
import JSP773.Cert.DRank43S59_9_1_7
import JSP773.Cert.DRank43S60_9_1_7
import JSP773.Cert.DRank43S61_9_1_7
import JSP773.Cert.DRank43S62_9_1_7
import JSP773.Cert.DRank43S63_9_1_7
import JSP773.Cert.DRank43S64_9_1_7

namespace JSP773.DFiniteSlope

theorem cell_44_9 : ShortNeed 44 9 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S44_9_1_5.witness

theorem cell_45_9 : ShortNeed 45 9 := by
  refine replayCell (by decide) [(1,5), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_9_1_5.witness
  · exact removeCount (A := 44) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_9 : ShortNeed 46 9 := by
  refine replayCell (by decide) [(1,5), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_9_1_5.witness
  · exact removeCount (A := 45) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_9 : ShortNeed 47 9 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_9 : ShortNeed 48 9 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_9 : ShortNeed 49 9 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_9_1_6.witness
  · exact removeCount (A := 48) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_9 : ShortNeed 50 9 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_9_1_6.witness
  · exact removeCount (A := 49) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_9 : ShortNeed 51 9 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_9_1_6.witness

theorem cell_52_9 : ShortNeed 52 9 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_9_1_6.witness

theorem cell_53_9 : ShortNeed 53 9 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_9_1_6.witness
  · exact removeCount (A := 52) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_9 : ShortNeed 54 9 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_9_1_6.witness
  · exact removeCount (A := 53) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_9 : ShortNeed 55 9 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_9_1_6.witness
  · exact removeCount (A := 54) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_9 : ShortNeed 56 9 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_9 : ShortNeed 57 9 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_9_1_7.witness
  · exact removeCount (A := 56) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_9 : ShortNeed 58 9 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_9_1_7.witness
  · exact removeCount (A := 57) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_9 : ShortNeed 59 9 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_9_1_7.witness
  · exact removeCount (A := 58) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_9 : ShortNeed 60 9 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S60_9_1_7.witness

theorem cell_61_9 : ShortNeed 61 9 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_9_1_7.witness
  · exact removeCount (A := 60) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_9 : ShortNeed 62 9 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S62_9_1_7.witness
  · exact removeCount (A := 61) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_9 : ShortNeed 63 9 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_9_1_7.witness
  · exact removeCount (A := 62) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_9 : ShortNeed 64 9 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_9_1_7.witness
  · exact removeCount (A := 63) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
