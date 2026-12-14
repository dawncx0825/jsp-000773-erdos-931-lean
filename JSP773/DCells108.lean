import JSP773.DShortReplay
import JSP773.Cert.DRank43S52_23_3_7
import JSP773.Cert.DRank43S53_23_3_7
import JSP773.Cert.DRank43S54_23_3_7
import JSP773.Cert.DRank43S56_23_2_5
import JSP773.Cert.DRank43S57_23_2_5
import JSP773.Cert.DRank43S58_23_2_5
import JSP773.Cert.DRank43S67_23_1_3
import JSP773.Cert.DRank43S68_23_1_3
import JSP773.Cert.DRank43S69_23_1_3
import JSP773.Cert.DRank43S70_23_1_3
import JSP773.Cert.DRank43S78_23_2_7
import JSP773.Cert.DRank43S79_23_2_7

namespace JSP773.DFiniteSlope

theorem cell_50_23 : ShortNeed 50 23 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_23 : ShortNeed 51 23 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_23 : ShortNeed 52 23 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_23_3_7.witness
  · exact removeCount (A := 51) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_23 : ShortNeed 53 23 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_23_3_7.witness
  · exact removeCount (A := 52) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_23 : ShortNeed 54 23 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_23_3_7.witness
  · exact removeCount (A := 53) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_23 : ShortNeed 55 23 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_23 : ShortNeed 56 23 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_23_2_5.witness
  · exact removeCount (A := 55) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_23 : ShortNeed 57 23 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S57_23_2_5.witness

theorem cell_58_23 : ShortNeed 58 23 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_23_2_5.witness
  · exact removeCount (A := 57) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_23 : ShortNeed 59 23 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_23 : ShortNeed 60 23 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_23 : ShortNeed 61 23 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_23 : ShortNeed 62 23 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 61) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_23 : ShortNeed 63 23 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_23 : ShortNeed 64 23 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_23 : ShortNeed 67 23 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_23_1_3.witness

theorem cell_68_23 : ShortNeed 68 23 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_23_1_3.witness

theorem cell_69_23 : ShortNeed 69 23 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_23_1_3.witness

theorem cell_70_23 : ShortNeed 70 23 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_23_1_3.witness

theorem cell_72_23 : ShortNeed 72 23 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_23 : ShortNeed 74 23 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_23 : ShortNeed 75 23 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_23 : ShortNeed 76 23 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_23 : ShortNeed 77 23 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 22) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_23 : ShortNeed 78 23 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_23_2_7.witness

theorem cell_79_23 : ShortNeed 79 23 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_23_2_7.witness


end JSP773.DFiniteSlope
