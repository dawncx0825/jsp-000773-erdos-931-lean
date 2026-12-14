import JSP773.DShortReplay
import JSP773.Cert.DRank43S76_26_1_3
import JSP773.Cert.DRank43S77_26_1_3
import JSP773.Cert.DRank43S78_26_1_3
import JSP773.Cert.DRank43S79_26_1_3
import JSP773.Cert.DRank43S101_26_1_4
import JSP773.Cert.DRank43S102_26_1_4
import JSP773.Cert.DRank43S103_26_1_4

namespace JSP773.DFiniteSlope

theorem cell_67_26 : ShortNeed 67 26 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 66) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_26 : ShortNeed 68 26 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_26 : ShortNeed 69 26 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 68) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_26 : ShortNeed 70 26 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 69) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_26 : ShortNeed 71 26 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_26 : ShortNeed 72 26 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_26 : ShortNeed 76 26 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_26_1_3.witness

theorem cell_77_26 : ShortNeed 77 26 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_26_1_3.witness

theorem cell_78_26 : ShortNeed 78 26 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_26_1_3.witness

theorem cell_79_26 : ShortNeed 79 26 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_26_1_3.witness

theorem cell_82_26 : ShortNeed 82 26 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_26 : ShortNeed 83 26 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_26 : ShortNeed 84 26 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 83) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_26 : ShortNeed 85 26 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 84) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_26 : ShortNeed 86 26 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_26 : ShortNeed 87 26 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_26 : ShortNeed 88 26 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_89_26 : ShortNeed 89 26 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_90_26 : ShortNeed 90 26 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_91_26 : ShortNeed 91 26 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)

theorem cell_92_26 : ShortNeed 92 26 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 91) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_26 : ShortNeed 93 26 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_26 : ShortNeed 94 26 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_95_26 : ShortNeed 95 26 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 94) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_96_26 : ShortNeed 96 26 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 95) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_26 : ShortNeed 101 26 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_26_1_4.witness

theorem cell_102_26 : ShortNeed 102 26 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S102_26_1_4.witness

theorem cell_103_26 : ShortNeed 103 26 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S103_26_1_4.witness


end JSP773.DFiniteSlope
