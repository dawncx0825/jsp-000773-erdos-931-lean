import JSP773.DShortReplay
import JSP773.Cert.DRank43S46_13_2_7
import JSP773.Cert.DRank43S49_13_1_4
import JSP773.Cert.DRank43S50_13_1_4
import JSP773.Cert.DRank43S51_13_1_4
import JSP773.Cert.DRank43S52_13_1_4
import JSP773.Cert.DRank43S53_13_1_4
import JSP773.Cert.DRank43S61_13_1_5
import JSP773.Cert.DRank43S62_13_1_5
import JSP773.Cert.DRank43S63_13_1_5
import JSP773.Cert.DRank43S64_13_1_5
import JSP773.Cert.DRank43S65_13_1_5
import JSP773.Cert.DRank43S66_13_1_5
import JSP773.Cert.DRank43S73_13_1_6
import JSP773.Cert.DRank43S74_13_1_6
import JSP773.Cert.DRank43S75_13_1_6

namespace JSP773.DFiniteSlope

theorem cell_46_13 : ShortNeed 46 13 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_13_2_7.witness
  · exact removeCount (A := 45) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_13 : ShortNeed 47 13 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_13 : ShortNeed 48 13 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_13 : ShortNeed 49 13 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S49_13_1_4.witness

theorem cell_50_13 : ShortNeed 50 13 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S50_13_1_4.witness

theorem cell_51_13 : ShortNeed 51 13 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_13_1_4.witness

theorem cell_52_13 : ShortNeed 52 13 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_13_1_4.witness

theorem cell_53_13 : ShortNeed 53 13 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_13_1_4.witness
  · exact removeCount (A := 52) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_13 : ShortNeed 54 13 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_13 : ShortNeed 55 13 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_13 : ShortNeed 56 13 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_13 : ShortNeed 57 13 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_13 : ShortNeed 58 13 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_13 : ShortNeed 59 13 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_13 : ShortNeed 61 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S61_13_1_5.witness

theorem cell_62_13 : ShortNeed 62 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_13_1_5.witness

theorem cell_63_13 : ShortNeed 63 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S63_13_1_5.witness

theorem cell_64_13 : ShortNeed 64 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_13_1_5.witness

theorem cell_65_13 : ShortNeed 65 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_13_1_5.witness

theorem cell_66_13 : ShortNeed 66 13 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_13_1_5.witness

theorem cell_67_13 : ShortNeed 67 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_13 : ShortNeed 68 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_13 : ShortNeed 69 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_13 : ShortNeed 70 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_13 : ShortNeed 71 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_13 : ShortNeed 72 13 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_13 : ShortNeed 73 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_13_1_6.witness

theorem cell_74_13 : ShortNeed 74 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_13_1_6.witness

theorem cell_75_13 : ShortNeed 75 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_13_1_6.witness


end JSP773.DFiniteSlope
