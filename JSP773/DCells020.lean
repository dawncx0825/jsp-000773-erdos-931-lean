import JSP773.DShortReplay
import JSP773.Cert.DRank43S25_8_1_3
import JSP773.Cert.DRank43S25_8_2_7
import JSP773.Cert.DRank43S25_8_3_10
import JSP773.Cert.DRank43S26_8_2_7
import JSP773.Cert.DRank43S26_8_3_10
import JSP773.Cert.DRank43S27_8_2_7
import JSP773.Cert.DRank43S27_8_3_11
import JSP773.Cert.DRank43S28_8_2_7
import JSP773.Cert.DRank43S29_8_1_4
import JSP773.Cert.DRank43S29_8_2_7

namespace JSP773.DFiniteSlope

theorem cell_25_8 : ShortNeed 25 8 := by
  refine replayCell (by decide) [(1,3), (2,7), (3,10), (4,13), (5,16), (5,17), (6,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_8_1_3.witness
  · exact removeRank R43.S25_8_2_7.witness
  · exact removeRank R43.S25_8_3_10.witness
  · exact removeCount (A := 24) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_8 : ShortNeed 26 8 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,13), (5,16), (5,17), (5,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_8_2_7.witness
  · exact removeRank R43.S26_8_3_10.witness
  · exact removeCount (A := 25) (B := 7) 4 2 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 7) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_8 : ShortNeed 27 8 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,13), (4,15), (5,17), (5,18), (5,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_8_2_7.witness
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S27_8_3_11.witness
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_8 : ShortNeed 28 8 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15), (5,17), (5,18), (5,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_8_2_7.witness
  · exact removeCount (A := 27) (B := 7) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_8 : ShortNeed 29 8 := by
  refine replayCell (by decide) [(1,4), (2,7), (3,11), (4,15), (5,18), (5,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_8_1_4.witness
  · exact removeRank R43.S29_8_2_7.witness
  · exact removeCount (A := 28) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
