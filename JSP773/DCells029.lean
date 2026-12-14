import JSP773.DShortReplay
import JSP773.Cert.DRank43S22_9_2_5
import JSP773.Cert.DRank43S22_9_3_7
import JSP773.Cert.DRank43S22_9_3_8
import JSP773.Cert.DRank43S23_9_2_5
import JSP773.Cert.DRank43S23_9_3_8
import JSP773.Cert.DRank43S23_9_4_11
import JSP773.Cert.DRank43S24_9_3_8
import JSP773.Cert.DRank43S24_9_4_11
import JSP773.Cert.DRank43S25_9_1_3
import JSP773.Cert.DRank43S25_9_3_8
import JSP773.Cert.DRank43S26_9_1_3
import JSP773.Cert.DRank43S27_9_1_3
import JSP773.Cert.DRank43S28_9_1_3
import JSP773.Cert.DRank43S28_9_3_10
import JSP773.Cert.DRank43S29_9_2_7
import JSP773.Cert.DRank43S30_9_2_7

namespace JSP773.DFiniteSlope

theorem cell_22_9 : ShortNeed 22 9 := by
  refine replayCell (by decide) [(2,5), (3,7), (3,8), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_9_2_5.witness
  · exact removeRank R43.S22_9_3_7.witness
  · exact removeRank R43.S22_9_3_8.witness
  · exact removeCount (A := 21) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_9 : ShortNeed 23 9 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_9_2_5.witness
  · exact removeRank R43.S23_9_3_8.witness
  · exact removeRank R43.S23_9_4_11.witness
  · exact removeCount (A := 22) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_9 : ShortNeed 24 9 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_9_3_8.witness
  · exact removeRank R43.S24_9_4_11.witness
  · exact removeCount (A := 23) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_9 : ShortNeed 25 9 := by
  refine replayCell (by decide) [(1,3), (3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_9_1_3.witness
  · exact removeRank R43.S25_9_3_8.witness
  · exact removeCount (A := 24) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_9 : ShortNeed 26 9 := by
  refine replayCell (by decide) [(1,3), (5,14), (5,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_9_1_3.witness
  · exact removeCount (A := 25) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_9 : ShortNeed 27 9 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_9_1_3.witness
  · exact removeCount (A := 26) (B := 8) 4 2 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_9 : ShortNeed 28 9 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_9_1_3.witness
  · exact removeRank R43.S28_9_3_10.witness
  · exact removeCount (A := 27) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_9 : ShortNeed 29 9 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_9_2_7.witness
  · exact removeCount (A := 28) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_9 : ShortNeed 30 9 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_9_2_7.witness
  · exact removeCount (A := 29) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
