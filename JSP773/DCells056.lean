import JSP773.DShortReplay
import JSP773.Cert.DRank43S20_13_2_3
import JSP773.Cert.DRank43S21_13_3_5
import JSP773.Cert.DRank43S22_13_3_5
import JSP773.Cert.DRank43S22_13_4_7
import JSP773.Cert.DRank43S23_13_4_7
import JSP773.Cert.DRank43S25_13_1_2
import JSP773.Cert.DRank43S26_13_1_2
import JSP773.Cert.DRank43S27_13_1_2
import JSP773.Cert.DRank43S29_13_3_7

namespace JSP773.DFiniteSlope

theorem cell_20_13 : ShortNeed 20 13 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_13_2_3.witness
  · exact removeCount (A := 19) (B := 12) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_13 : ShortNeed 21 13 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_13_3_5.witness
  · exact removeCount (A := 20) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_13 : ShortNeed 22 13 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_13_3_5.witness
  · exact removeRank R43.S22_13_4_7.witness
  · exact removeCount (A := 21) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_13 : ShortNeed 23 13 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_13_4_7.witness
  · exact removeCount (A := 22) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_13 : ShortNeed 24 13 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 23) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_13 : ShortNeed 25 13 := by
  refine replayCell (by decide) [(1,2), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_13_1_2.witness
  · exact removeCount (A := 24) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_13 : ShortNeed 26 13 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S26_13_1_2.witness

theorem cell_27_13 : ShortNeed 27 13 := by
  refine replayCell (by decide) [(1,2), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_13_1_2.witness
  · exact removeCount (A := 26) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_13 : ShortNeed 28 13 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 27) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_13 : ShortNeed 29 13 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_13_3_7.witness
  · exact removeCount (A := 28) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
