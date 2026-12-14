import JSP773.DShortReplay

namespace JSP773.DFiniteSlope

theorem cell_79_30 : ShortNeed 79 30 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_30 : ShortNeed 80 30 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 79) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_30 : ShortNeed 81 30 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_30 : ShortNeed 82 30 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_30 : ShortNeed 83 30 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_30 : ShortNeed 97 30 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 96) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_98_30 : ShortNeed 98 30 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 97) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_99_30 : ShortNeed 99 30 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 98) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_100_30 : ShortNeed 100 30 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_30 : ShortNeed 101 30 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_30 : ShortNeed 102 30 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_30 : ShortNeed 103 30 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_30 : ShortNeed 104 30 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_30 : ShortNeed 105 30 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_30 : ShortNeed 106 30 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 105) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_131_30 : ShortNeed 131 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 130) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_132_30 : ShortNeed 132 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 131) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_133_30 : ShortNeed 133 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 132) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_134_30 : ShortNeed 134 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 133) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_135_30 : ShortNeed 135 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 134) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_136_30 : ShortNeed 136 30 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 135) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_204_30 : ShortNeed 204 30 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 203) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_205_30 : ShortNeed 205 30 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 204) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_206_30 : ShortNeed 206 30 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 205) (B := 29) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_31 : ShortNeed 33 31 := by
  refine replayCell (by decide) [(11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 32) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_31 : ShortNeed 34 31 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_31 : ShortNeed 35 31 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
