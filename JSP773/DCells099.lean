import JSP773.DShortReplay
import JSP773.Cert.DRank43S49_21_3_7
import JSP773.Cert.DRank43S50_21_3_7
import JSP773.Cert.DRank43S51_21_2_5
import JSP773.Cert.DRank43S52_21_2_5
import JSP773.Cert.DRank43S53_21_2_5
import JSP773.Cert.DRank43S61_21_1_3
import JSP773.Cert.DRank43S62_21_1_3
import JSP773.Cert.DRank43S63_21_1_3
import JSP773.Cert.DRank43S64_21_1_3
import JSP773.Cert.DRank43S71_21_2_7
import JSP773.Cert.DRank43S72_21_2_7
import JSP773.Cert.DRank43S73_21_2_7
import JSP773.Cert.DRank43S74_21_2_7

namespace JSP773.DFiniteSlope

theorem cell_49_21 : ShortNeed 49 21 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_21_3_7.witness
  · exact removeCount (A := 48) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_21 : ShortNeed 50 21 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_21_3_7.witness
  · exact removeCount (A := 49) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_21 : ShortNeed 51 21 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_21_2_5.witness
  · exact removeCount (A := 50) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_21 : ShortNeed 52 21 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_21_2_5.witness

theorem cell_53_21 : ShortNeed 53 21 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_21_2_5.witness
  · exact removeCount (A := 52) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_21 : ShortNeed 54 21 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_21 : ShortNeed 55 21 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_21 : ShortNeed 56 21 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_21 : ShortNeed 57 21 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_21 : ShortNeed 58 21 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_21 : ShortNeed 61 21 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S61_21_1_3.witness

theorem cell_62_21 : ShortNeed 62 21 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_21_1_3.witness

theorem cell_63_21 : ShortNeed 63 21 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S63_21_1_3.witness

theorem cell_64_21 : ShortNeed 64 21 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_21_1_3.witness

theorem cell_66_21 : ShortNeed 66 21 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_21 : ShortNeed 67 21 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_21 : ShortNeed 68 21 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_21 : ShortNeed 69 21 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_21 : ShortNeed 70 21 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_21 : ShortNeed 71 21 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_21_2_7.witness
  · exact removeCount (A := 70) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_21 : ShortNeed 72 21 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_21_2_7.witness

theorem cell_73_21 : ShortNeed 73 21 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_21_2_7.witness

theorem cell_74_21 : ShortNeed 74 21 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S74_21_2_7.witness
  · exact removeCount (A := 73) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_21 : ShortNeed 75 21 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_21 : ShortNeed 76 21 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_21 : ShortNeed 77 21 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_21 : ShortNeed 78 21 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
