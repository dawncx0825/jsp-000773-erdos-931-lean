import JSP773.DShortReplay
import JSP773.Cert.DRank43S55_18_1_3
import JSP773.Cert.DRank43S60_18_2_7
import JSP773.Cert.DRank43S61_18_2_7
import JSP773.Cert.DRank43S62_18_2_7
import JSP773.Cert.DRank43S63_18_2_7
import JSP773.Cert.DRank43S64_18_2_7
import JSP773.Cert.DRank43S69_18_1_4
import JSP773.Cert.DRank43S70_18_1_4
import JSP773.Cert.DRank43S71_18_1_4
import JSP773.Cert.DRank43S72_18_1_4
import JSP773.Cert.DRank43S73_18_1_4

namespace JSP773.DFiniteSlope

theorem cell_55_18 : ShortNeed 55 18 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_18_1_3.witness

theorem cell_56_18 : ShortNeed 56 18 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_18 : ShortNeed 57 18 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_18 : ShortNeed 58 18 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_18 : ShortNeed 59 18 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_18 : ShortNeed 60 18 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_18_2_7.witness
  · exact removeCount (A := 59) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_18 : ShortNeed 61 18 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_18_2_7.witness
  · exact removeCount (A := 60) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_18 : ShortNeed 62 18 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S62_18_2_7.witness

theorem cell_63_18 : ShortNeed 63 18 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_18_2_7.witness
  · exact removeCount (A := 62) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_18 : ShortNeed 64 18 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_18_2_7.witness
  · exact removeCount (A := 63) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_18 : ShortNeed 65 18 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_18 : ShortNeed 66 18 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_18 : ShortNeed 67 18 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_18 : ShortNeed 69 18 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_18_1_4.witness

theorem cell_70_18 : ShortNeed 70 18 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_18_1_4.witness

theorem cell_71_18 : ShortNeed 71 18 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_18_1_4.witness

theorem cell_72_18 : ShortNeed 72 18 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_18_1_4.witness

theorem cell_73_18 : ShortNeed 73 18 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_18_1_4.witness

theorem cell_74_18 : ShortNeed 74 18 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_18 : ShortNeed 75 18 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_18 : ShortNeed 76 18 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_18 : ShortNeed 77 18 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 76) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_18 : ShortNeed 78 18 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 77) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_18 : ShortNeed 79 18 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 78) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
