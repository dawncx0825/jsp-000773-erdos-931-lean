import JSP773.DShortReplay
import JSP773.Cert.DRank43S56_12_1_5
import JSP773.Cert.DRank43S57_12_1_5
import JSP773.Cert.DRank43S58_12_1_5
import JSP773.Cert.DRank43S59_12_1_5
import JSP773.Cert.DRank43S60_12_1_5
import JSP773.Cert.DRank43S61_12_1_5
import JSP773.Cert.DRank43S67_12_1_6
import JSP773.Cert.DRank43S68_12_1_6
import JSP773.Cert.DRank43S69_12_1_6
import JSP773.Cert.DRank43S70_12_1_6
import JSP773.Cert.DRank43S71_12_1_6
import JSP773.Cert.DRank43S72_12_1_6
import JSP773.Cert.DRank43S73_12_1_6
import JSP773.Cert.DRank43S78_12_1_7

namespace JSP773.DFiniteSlope

theorem cell_55_12 : ShortNeed 55 12 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_12 : ShortNeed 56 12 := by
  refine replayCell (by decide) [(1,5), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_12_1_5.witness
  · exact removeCount (A := 55) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_12 : ShortNeed 57 12 := by
  refine replayCell (by decide) [(1,5), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_12_1_5.witness
  · exact removeCount (A := 56) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_12 : ShortNeed 58 12 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_12_1_5.witness

theorem cell_59_12 : ShortNeed 59 12 := by
  refine replayCell (by decide) [(1,5), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_12_1_5.witness
  · exact removeCount (A := 58) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_12 : ShortNeed 60 12 := by
  refine replayCell (by decide) [(1,5), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_12_1_5.witness
  · exact removeCount (A := 59) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_12 : ShortNeed 61 12 := by
  refine replayCell (by decide) [(1,5), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_12_1_5.witness
  · exact removeCount (A := 60) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_12 : ShortNeed 62 12 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_12 : ShortNeed 63 12 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_12 : ShortNeed 64 12 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_12 : ShortNeed 65 12 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_12 : ShortNeed 66 12 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_12 : ShortNeed 67 12 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_12_1_6.witness
  · exact removeCount (A := 66) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_12 : ShortNeed 68 12 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_12_1_6.witness

theorem cell_69_12 : ShortNeed 69 12 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_12_1_6.witness

theorem cell_70_12 : ShortNeed 70 12 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_12_1_6.witness

theorem cell_71_12 : ShortNeed 71 12 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_12_1_6.witness

theorem cell_72_12 : ShortNeed 72 12 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S72_12_1_6.witness
  · exact removeCount (A := 71) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_12 : ShortNeed 73 12 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_12_1_6.witness
  · exact removeCount (A := 72) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_12 : ShortNeed 74 12 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_12 : ShortNeed 75 12 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_12 : ShortNeed 76 12 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_12 : ShortNeed 77 12 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_12 : ShortNeed 78 12 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S78_12_1_7.witness
  · exact removeCount (A := 77) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
