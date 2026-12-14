import JSP773.DShortReplay
import JSP773.Cert.DRank43S55_10_1_6
import JSP773.Cert.DRank43S56_10_1_6
import JSP773.Cert.DRank43S57_10_1_6
import JSP773.Cert.DRank43S58_10_1_6
import JSP773.Cert.DRank43S59_10_1_6
import JSP773.Cert.DRank43S60_10_1_6
import JSP773.Cert.DRank43S61_10_1_6
import JSP773.Cert.DRank43S64_10_1_7
import JSP773.Cert.DRank43S65_10_1_7
import JSP773.Cert.DRank43S66_10_1_7
import JSP773.Cert.DRank43S67_10_1_7
import JSP773.Cert.DRank43S68_10_1_7
import JSP773.Cert.DRank43S69_10_1_7
import JSP773.Cert.DRank43S70_10_1_7
import JSP773.Cert.DRank43S71_10_1_7
import JSP773.Cert.DRank43S73_10_1_8
import JSP773.Cert.DRank43S74_10_1_8

namespace JSP773.DFiniteSlope

theorem cell_55_10 : ShortNeed 55 10 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_10_1_6.witness
  · exact removeCount (A := 54) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_10 : ShortNeed 56 10 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_10_1_6.witness
  · exact removeCount (A := 55) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_10 : ShortNeed 57 10 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S57_10_1_6.witness

theorem cell_58_10 : ShortNeed 58 10 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_10_1_6.witness

theorem cell_59_10 : ShortNeed 59 10 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_10_1_6.witness
  · exact removeCount (A := 58) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_10 : ShortNeed 60 10 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_10_1_6.witness
  · exact removeCount (A := 59) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_10 : ShortNeed 61 10 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_10_1_6.witness
  · exact removeCount (A := 60) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_10 : ShortNeed 62 10 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_10 : ShortNeed 63 10 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_10 : ShortNeed 64 10 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_10_1_7.witness
  · exact removeCount (A := 63) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_10 : ShortNeed 65 10 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S65_10_1_7.witness
  · exact removeCount (A := 64) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_10 : ShortNeed 66 10 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_10_1_7.witness
  · exact removeCount (A := 65) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_10 : ShortNeed 67 10 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_10_1_7.witness

theorem cell_68_10 : ShortNeed 68 10 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_10_1_7.witness
  · exact removeCount (A := 67) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_10 : ShortNeed 69 10 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S69_10_1_7.witness
  · exact removeCount (A := 68) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_10 : ShortNeed 70 10 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_10_1_7.witness
  · exact removeCount (A := 69) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_10 : ShortNeed 71 10 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_10_1_7.witness
  · exact removeCount (A := 70) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_10 : ShortNeed 72 10 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_10 : ShortNeed 73 10 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_10_1_8.witness
  · exact removeCount (A := 72) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_10 : ShortNeed 74 10 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S74_10_1_8.witness
  · exact removeCount (A := 73) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
