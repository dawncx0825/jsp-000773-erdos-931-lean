import JSP773.DShortReplay
import JSP773.Cert.DRank43S58_8_1_8
import JSP773.Cert.DRank43S59_8_1_8
import JSP773.Cert.DRank43S60_8_1_8
import JSP773.Cert.DRank43S61_8_1_8
import JSP773.Cert.DRank43S62_8_1_8
import JSP773.Cert.DRank43S63_8_1_8
import JSP773.Cert.DRank43S64_8_1_8
import JSP773.Cert.DRank43S64_8_1_9
import JSP773.Cert.DRank43S65_8_1_8
import JSP773.Cert.DRank43S65_8_1_9
import JSP773.Cert.DRank43S66_8_1_9
import JSP773.Cert.DRank43S67_8_1_9
import JSP773.Cert.DRank43S68_8_1_9
import JSP773.Cert.DRank43S69_8_1_9
import JSP773.Cert.DRank43S70_8_1_9

namespace JSP773.DFiniteSlope

theorem cell_58_8 : ShortNeed 58 8 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_8_1_8.witness
  · exact removeCount (A := 57) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_8 : ShortNeed 59 8 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_8_1_8.witness
  · exact removeCount (A := 58) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_8 : ShortNeed 60 8 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_8_1_8.witness
  · exact removeCount (A := 59) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 59) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_8 : ShortNeed 61 8 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_8_1_8.witness
  · exact removeCount (A := 60) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_8 : ShortNeed 62 8 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S62_8_1_8.witness
  · exact removeCount (A := 61) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_8 : ShortNeed 63 8 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_8_1_8.witness
  · exact removeCount (A := 62) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_8 : ShortNeed 64 8 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_8_1_8.witness
  · exact removeRank R43.S64_8_1_9.witness
  · exact removeCount (A := 63) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_8 : ShortNeed 65 8 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S65_8_1_8.witness
  · exact removeRank R43.S65_8_1_9.witness
  · exact removeCount (A := 64) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_8 : ShortNeed 66 8 := by
  refine replayCell (by decide) [(1,9), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_8_1_9.witness
  · exact removeCount (A := 65) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_8 : ShortNeed 67 8 := by
  refine replayCell (by decide) [(1,9), (2,17), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_8_1_9.witness
  · exact removeCount (A := 66) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 66) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_8 : ShortNeed 68 8 := by
  refine replayCell (by decide) [(1,9), (2,17), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_8_1_9.witness
  · exact removeCount (A := 67) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_8 : ShortNeed 69 8 := by
  refine replayCell (by decide) [(1,9), (2,17), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S69_8_1_9.witness
  · exact removeCount (A := 68) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 68) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_8 : ShortNeed 70 8 := by
  refine replayCell (by decide) [(1,9), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_8_1_9.witness
  · exact removeCount (A := 69) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
