import JSP773.DShortReplay
import JSP773.Cert.DRank43S46_28_3_5
import JSP773.Cert.DRank43S47_28_3_5
import JSP773.Cert.DRank43S55_28_1_2
import JSP773.Cert.DRank43S56_28_1_2
import JSP773.Cert.DRank43S57_28_1_2

namespace JSP773.DFiniteSlope

theorem cell_46_28 : ShortNeed 46 28 := by
  refine replayCell (by decide) [(3,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S46_28_3_5.witness

theorem cell_47_28 : ShortNeed 47 28 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_28_3_5.witness
  · exact removeCount (A := 46) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_28 : ShortNeed 48 28 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_28 : ShortNeed 49 28 := by
  refine replayCell (by decide) [(4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_28 : ShortNeed 50 28 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_28 : ShortNeed 51 28 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_28 : ShortNeed 52 28 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_28 : ShortNeed 55 28 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_28_1_2.witness

theorem cell_56_28 : ShortNeed 56 28 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S56_28_1_2.witness

theorem cell_57_28 : ShortNeed 57 28 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S57_28_1_2.witness

theorem cell_59_28 : ShortNeed 59 28 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_28 : ShortNeed 60 28 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 59) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_28 : ShortNeed 61 28 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_28 : ShortNeed 62 28 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 61) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_28 : ShortNeed 63 28 := by
  refine replayCell (by decide) [(4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_28 : ShortNeed 64 28 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_28 : ShortNeed 65 28 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 64) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_28 : ShortNeed 66 28 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 65) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_28 : ShortNeed 67 28 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
