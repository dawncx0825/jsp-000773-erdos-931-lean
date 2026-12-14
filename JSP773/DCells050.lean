import JSP773.DShortReplay
import JSP773.Cert.DRank43S22_12_4_7
import JSP773.Cert.DRank43S23_12_1_2
import JSP773.Cert.DRank43S24_12_1_2
import JSP773.Cert.DRank43S25_12_1_2
import JSP773.Cert.DRank43S26_12_3_7
import JSP773.Cert.DRank43S27_12_3_7
import JSP773.Cert.DRank43S28_12_2_5
import JSP773.Cert.DRank43S28_12_3_7

namespace JSP773.DFiniteSlope

theorem cell_22_12 : ShortNeed 22 12 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_12_4_7.witness
  · exact removeCount (A := 21) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_12 : ShortNeed 23 12 := by
  refine replayCell (by decide) [(1,2), (6,11), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_12_1_2.witness
  · exact removeCount (A := 22) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_12 : ShortNeed 24 12 := by
  refine replayCell (by decide) [(1,2), (6,13), (7,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_12_1_2.witness
  · exact removeCount (A := 23) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_12 : ShortNeed 25 12 := by
  refine replayCell (by decide) [(1,2), (4,9), (5,11), (6,13), (7,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_12_1_2.witness
  · exact removeCount (A := 24) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_12 : ShortNeed 26 12 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (6,13), (7,15), (7,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_12_3_7.witness
  · exact removeCount (A := 25) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_12 : ShortNeed 27 12 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (5,12), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_12_3_7.witness
  · exact removeCount (A := 26) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_12 : ShortNeed 28 12 := by
  refine replayCell (by decide) [(2,5), (3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_12_2_5.witness
  · exact removeRank R43.S28_12_3_7.witness
  · exact removeCount (A := 27) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
