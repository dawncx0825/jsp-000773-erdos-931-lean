import JSP773.DShortReplay
import JSP773.Cert.DRank43S24_20_4_5
import JSP773.Cert.DRank43S24_20_5_6
import JSP773.Cert.DRank43S25_20_4_5
import JSP773.Cert.DRank43S25_20_5_6
import JSP773.Cert.DRank43S26_20_3_4
import JSP773.Cert.DRank43S26_20_4_5
import JSP773.Cert.DRank43S27_20_3_4
import JSP773.Cert.DRank43S27_20_5_7
import JSP773.Cert.DRank43S28_20_5_7
import JSP773.Cert.DRank43S29_20_2_3
import JSP773.Cert.DRank43S30_20_2_3
import JSP773.Cert.DRank43S31_20_2_3

namespace JSP773.DFiniteSlope

theorem cell_24_20 : ShortNeed 24 20 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_20_4_5.witness
  · exact removeRank R43.S24_20_5_6.witness
  · exact removeCount (A := 23) (B := 19) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_20 : ShortNeed 25 20 := by
  refine replayCell (by decide) [(4,5), (5,6), (7,9), (9,11), (10,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_20_4_5.witness
  · exact removeRank R43.S25_20_5_6.witness
  · exact removeCount (A := 24) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_20 : ShortNeed 26 20 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_20_3_4.witness
  · exact removeRank R43.S26_20_4_5.witness
  · exact removeCount (A := 25) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_27_20 : ShortNeed 27 20 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S27_20_3_4.witness
  · exact removeRank R43.S27_20_5_7.witness
  · exact removeCount (A := 26) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 26) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_28_20 : ShortNeed 28 20 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S28_20_5_7.witness
  · exact removeCount (A := 27) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 27) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_29_20 : ShortNeed 29 20 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S29_20_2_3.witness
  · exact removeCount (A := 28) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 28) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_30_20 : ShortNeed 30 20 := by
  refine replayCell (by decide) [(2,3), (7,11), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S30_20_2_3.witness
  · exact removeCount (A := 29) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 29) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_31_20 : ShortNeed 31 20 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_20_2_3.witness
  · exact removeCount (A := 30) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
