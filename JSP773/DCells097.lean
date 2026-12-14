import JSP773.DShortReplay
import JSP773.Cert.DRank43S25_21_5_6
import JSP773.Cert.DRank43S26_21_4_5
import JSP773.Cert.DRank43S26_21_5_6
import JSP773.Cert.DRank43S27_21_3_4
import JSP773.Cert.DRank43S27_21_4_5
import JSP773.Cert.DRank43S28_21_3_4
import JSP773.Cert.DRank43S29_21_3_4
import JSP773.Cert.DRank43S29_21_5_7

namespace JSP773.DFiniteSlope

theorem cell_22_21 : ShortNeed 22 21 := by
  refine replayCell (by decide) [(11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 21) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_21 : ShortNeed 23 21 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 22) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_21 : ShortNeed 24 21 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_21 : ShortNeed 25 21 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_21_5_6.witness
  · exact removeCount (A := 24) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_21 : ShortNeed 26 21 := by
  refine replayCell (by decide) [(4,5), (5,6), (7,9), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_21_4_5.witness
  · exact removeRank R43.S26_21_5_6.witness
  · exact removeCount (A := 25) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_21 : ShortNeed 27 21 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_21_3_4.witness
  · exact removeRank R43.S27_21_4_5.witness
  · exact removeCount (A := 26) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_21 : ShortNeed 28 21 := by
  refine replayCell (by decide) [(3,4), (7,9), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_21_3_4.witness
  · exact removeCount (A := 27) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_21 : ShortNeed 29 21 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_21_3_4.witness
  · exact removeRank R43.S29_21_5_7.witness
  · exact removeCount (A := 28) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_21 : ShortNeed 30 21 := by
  refine replayCell (by decide) [(5,7), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 29) (B := 20) 3 1 1 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
