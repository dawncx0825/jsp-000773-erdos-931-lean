import JSP773.DShortReplay
import JSP773.Cert.DRank43S53_16_2_7
import JSP773.Cert.DRank43S54_16_2_7
import JSP773.Cert.DRank43S55_16_2_7
import JSP773.Cert.DRank43S56_16_2_7
import JSP773.Cert.DRank43S57_16_2_7
import JSP773.Cert.DRank43S61_16_1_4
import JSP773.Cert.DRank43S62_16_1_4
import JSP773.Cert.DRank43S63_16_1_4
import JSP773.Cert.DRank43S64_16_1_4
import JSP773.Cert.DRank43S65_16_1_4
import JSP773.Cert.DRank43S76_16_1_5
import JSP773.Cert.DRank43S77_16_1_5
import JSP773.Cert.DRank43S78_16_1_5

namespace JSP773.DFiniteSlope

theorem cell_53_16 : ShortNeed 53 16 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_16_2_7.witness
  · exact removeCount (A := 52) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_16 : ShortNeed 54 16 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_16_2_7.witness
  · exact removeCount (A := 53) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_16 : ShortNeed 55 16 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_16_2_7.witness

theorem cell_56_16 : ShortNeed 56 16 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_16_2_7.witness
  · exact removeCount (A := 55) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_16 : ShortNeed 57 16 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_16_2_7.witness
  · exact removeCount (A := 56) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_16 : ShortNeed 58 16 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_16 : ShortNeed 59 16 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_16 : ShortNeed 61 16 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S61_16_1_4.witness

theorem cell_62_16 : ShortNeed 62 16 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_16_1_4.witness

theorem cell_63_16 : ShortNeed 63 16 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S63_16_1_4.witness

theorem cell_64_16 : ShortNeed 64 16 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_16_1_4.witness

theorem cell_65_16 : ShortNeed 65 16 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_16_1_4.witness

theorem cell_66_16 : ShortNeed 66 16 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_16 : ShortNeed 67 16 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_16 : ShortNeed 68 16 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_16 : ShortNeed 69 16 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 68) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_16 : ShortNeed 70 16 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 69) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_16 : ShortNeed 71 16 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 70) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_16 : ShortNeed 72 16 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 71) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_16 : ShortNeed 73 16 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 72) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_16 : ShortNeed 74 16 := by
  refine replayCell (by decide) [(3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_16 : ShortNeed 76 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_16_1_5.witness

theorem cell_77_16 : ShortNeed 77 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_16_1_5.witness

theorem cell_78_16 : ShortNeed 78 16 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_16_1_5.witness


end JSP773.DFiniteSlope
