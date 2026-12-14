import JSP773.DShortReplay
import JSP773.Cert.DRank43S64_22_1_3
import JSP773.Cert.DRank43S65_22_1_3
import JSP773.Cert.DRank43S66_22_1_3
import JSP773.Cert.DRank43S67_22_1_3
import JSP773.Cert.DRank43S74_22_2_7
import JSP773.Cert.DRank43S75_22_2_7
import JSP773.Cert.DRank43S76_22_2_7
import JSP773.Cert.DRank43S77_22_2_7
import JSP773.Cert.DRank43S78_22_2_7
import JSP773.Cert.DRank43S85_22_1_4
import JSP773.Cert.DRank43S86_22_1_4
import JSP773.Cert.DRank43S87_22_1_4
import JSP773.Cert.DRank43S88_22_1_4
import JSP773.Cert.DRank43S89_22_1_4

namespace JSP773.DFiniteSlope

theorem cell_59_22 : ShortNeed 59 22 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_22 : ShortNeed 60 22 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_22 : ShortNeed 61 22 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_22 : ShortNeed 64 22 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_22_1_3.witness

theorem cell_65_22 : ShortNeed 65 22 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_22_1_3.witness

theorem cell_66_22 : ShortNeed 66 22 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_22_1_3.witness

theorem cell_67_22 : ShortNeed 67 22 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_22_1_3.witness

theorem cell_69_22 : ShortNeed 69 22 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_22 : ShortNeed 70 22 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_22 : ShortNeed 71 22 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 70) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_22 : ShortNeed 72 22 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 71) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_22 : ShortNeed 73 22 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_22 : ShortNeed 74 22 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S74_22_2_7.witness
  · exact removeCount (A := 73) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_22 : ShortNeed 75 22 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_22_2_7.witness

theorem cell_76_22 : ShortNeed 76 22 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_22_2_7.witness

theorem cell_77_22 : ShortNeed 77 22 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_22_2_7.witness

theorem cell_78_22 : ShortNeed 78 22 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S78_22_2_7.witness
  · exact removeCount (A := 77) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_22 : ShortNeed 79 22 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_22 : ShortNeed 80 22 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_22 : ShortNeed 81 22 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_22 : ShortNeed 85 22 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_22_1_4.witness

theorem cell_86_22 : ShortNeed 86 22 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_22_1_4.witness

theorem cell_87_22 : ShortNeed 87 22 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S87_22_1_4.witness

theorem cell_88_22 : ShortNeed 88 22 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S88_22_1_4.witness

theorem cell_89_22 : ShortNeed 89 22 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_22_1_4.witness

theorem cell_92_22 : ShortNeed 92 22 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_22 : ShortNeed 93 22 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_22 : ShortNeed 94 22 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_22 : ShortNeed 95 22 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 94) (B := 21) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
