import JSP773.DShortReplay
import JSP773.Cert.DRank43S23_10_2_5
import JSP773.Cert.DRank43S23_10_3_7
import JSP773.Cert.DRank43S24_10_2_5
import JSP773.Cert.DRank43S24_10_3_7
import JSP773.Cert.DRank43S25_10_2_5
import JSP773.Cert.DRank43S25_10_3_8
import JSP773.Cert.DRank43S26_10_2_5
import JSP773.Cert.DRank43S26_10_3_8
import JSP773.Cert.DRank43S27_10_3_8
import JSP773.Cert.DRank43S28_10_1_3
import JSP773.Cert.DRank43S29_10_1_3
import JSP773.Cert.DRank43S30_10_1_3

namespace JSP773.DFiniteSlope

theorem cell_23_10 : ShortNeed 23 10 := by
  refine replayCell (by decide) [(2,5), (3,7), (4,9), (5,11), (5,12), (7,16), (7,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_10_2_5.witness
  · exact removeRank R43.S23_10_3_7.witness
  · exact removeCount (A := 22) (B := 9) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_10 : ShortNeed 24 10 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_10_2_5.witness
  · exact removeRank R43.S24_10_3_7.witness
  · exact removeCount (A := 23) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_10 : ShortNeed 25 10 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_10_2_5.witness
  · exact removeRank R43.S25_10_3_8.witness
  · exact removeCount (A := 24) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_10 : ShortNeed 26 10 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13), (5,14), (6,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_10_2_5.witness
  · exact removeRank R43.S26_10_3_8.witness
  · exact removeCount (A := 25) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_10 : ShortNeed 27 10 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_10_3_8.witness
  · exact removeCount (A := 26) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_10 : ShortNeed 28 10 := by
  refine replayCell (by decide) [(1,3), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_10_1_3.witness
  · exact removeCount (A := 27) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_10 : ShortNeed 29 10 := by
  refine replayCell (by decide) [(1,3), (5,14), (5,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_10_1_3.witness
  · exact removeCount (A := 28) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_10 : ShortNeed 30 10 := by
  refine replayCell (by decide) [(1,3), (4,13), (5,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_10_1_3.witness
  · exact removeCount (A := 29) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
