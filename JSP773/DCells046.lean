import JSP773.DShortReplay
import JSP773.Cert.DRank43S51_11_1_5
import JSP773.Cert.DRank43S52_11_1_5
import JSP773.Cert.DRank43S53_11_1_5
import JSP773.Cert.DRank43S54_11_1_5
import JSP773.Cert.DRank43S55_11_1_5
import JSP773.Cert.DRank43S56_11_1_5
import JSP773.Cert.DRank43S61_11_1_6
import JSP773.Cert.DRank43S62_11_1_6
import JSP773.Cert.DRank43S63_11_1_6
import JSP773.Cert.DRank43S64_11_1_6
import JSP773.Cert.DRank43S65_11_1_6
import JSP773.Cert.DRank43S66_11_1_6
import JSP773.Cert.DRank43S67_11_1_6
import JSP773.Cert.DRank43S71_11_1_7
import JSP773.Cert.DRank43S72_11_1_7
import JSP773.Cert.DRank43S73_11_1_7
import JSP773.Cert.DRank43S74_11_1_7
import JSP773.Cert.DRank43S75_11_1_7
import JSP773.Cert.DRank43S76_11_1_7
import JSP773.Cert.DRank43S77_11_1_7

namespace JSP773.DFiniteSlope

theorem cell_50_11 : ShortNeed 50 11 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_11 : ShortNeed 51 11 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_11_1_5.witness

theorem cell_52_11 : ShortNeed 52 11 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_11_1_5.witness

theorem cell_53_11 : ShortNeed 53 11 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S53_11_1_5.witness

theorem cell_54_11 : ShortNeed 54 11 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S54_11_1_5.witness

theorem cell_55_11 : ShortNeed 55 11 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_11_1_5.witness

theorem cell_56_11 : ShortNeed 56 11 := by
  refine replayCell (by decide) [(1,5), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_11_1_5.witness
  · exact removeCount (A := 55) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_11 : ShortNeed 57 11 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_11 : ShortNeed 58 11 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_11 : ShortNeed 59 11 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_11 : ShortNeed 60 11 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_11 : ShortNeed 61 11 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_11_1_6.witness
  · exact removeCount (A := 60) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_11 : ShortNeed 62 11 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_11_1_6.witness

theorem cell_63_11 : ShortNeed 63 11 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S63_11_1_6.witness

theorem cell_64_11 : ShortNeed 64 11 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_11_1_6.witness

theorem cell_65_11 : ShortNeed 65 11 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_11_1_6.witness

theorem cell_66_11 : ShortNeed 66 11 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_11_1_6.witness
  · exact removeCount (A := 65) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_11 : ShortNeed 67 11 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_11_1_6.witness
  · exact removeCount (A := 66) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_11 : ShortNeed 68 11 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_11 : ShortNeed 69 11 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_11 : ShortNeed 70 11 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_11 : ShortNeed 71 11 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_11_1_7.witness
  · exact removeCount (A := 70) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_11 : ShortNeed 72 11 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S72_11_1_7.witness
  · exact removeCount (A := 71) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_11 : ShortNeed 73 11 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_11_1_7.witness

theorem cell_74_11 : ShortNeed 74 11 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_11_1_7.witness

theorem cell_75_11 : ShortNeed 75 11 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_11_1_7.witness

theorem cell_76_11 : ShortNeed 76 11 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_11_1_7.witness

theorem cell_77_11 : ShortNeed 77 11 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_11_1_7.witness


end JSP773.DFiniteSlope
