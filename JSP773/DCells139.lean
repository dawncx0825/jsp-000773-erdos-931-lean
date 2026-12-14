import JSP773.DShortReplay

namespace JSP773.DFiniteSlope

theorem cell_56_31 : ShortNeed 56 31 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_31 : ShortNeed 57 31 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_31 : ShortNeed 68 31 := by
  refine replayCell (by decide) [(4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_31 : ShortNeed 69 31 := by
  refine replayCell (by decide) [(4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_31 : ShortNeed 70 31 := by
  refine replayCell (by decide) [(4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_31 : ShortNeed 71 31 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_31 : ShortNeed 72 31 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_31 : ShortNeed 73 31 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_31 : ShortNeed 81 31 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_31 : ShortNeed 82 31 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_31 : ShortNeed 83 31 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_106_31 : ShortNeed 106 31 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 105) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_107_31 : ShortNeed 107 31 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 106) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_108_31 : ShortNeed 108 31 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 107) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_31 : ShortNeed 109 31 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_211_31 : ShortNeed 211 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 210) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_212_31 : ShortNeed 212 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 211) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_213_31 : ShortNeed 213 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 212) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_214_31 : ShortNeed 214 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 213) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_215_31 : ShortNeed 215 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 214) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_216_31 : ShortNeed 216 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 215) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_217_31 : ShortNeed 217 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 216) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_218_31 : ShortNeed 218 31 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 217) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_32 : ShortNeed 34 32 := by
  refine replayCell (by decide) [(11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 33) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_32 : ShortNeed 35 32 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_32 : ShortNeed 36 32 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 31) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
