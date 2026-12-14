import JSP773.DShortReplay
import JSP773.Cert.DRank43S13_11_4_5
import JSP773.Cert.DRank43S13_11_5_6
import JSP773.Cert.DRank43S13_11_6_7
import JSP773.Cert.DRank43S14_11_3_4
import JSP773.Cert.DRank43S14_11_4_5
import JSP773.Cert.DRank43S14_11_5_6
import JSP773.Cert.DRank43S15_11_3_4
import JSP773.Cert.DRank43S15_11_5_7

namespace JSP773.DFiniteSlope

theorem cell_13_11 : ShortNeed 13 11 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (7,9), (8,9), (9,10), (9,11), (10,11), (11,12), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S13_11_4_5.witness
  · exact removeRank R43.S13_11_5_6.witness
  · exact removeRank R43.S13_11_6_7.witness
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_14_11 : ShortNeed 14 11 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,6), (7,9), (8,11), (9,11), (10,13), (11,13), (11,14), (11,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_11_3_4.witness
  · exact removeRank R43.S14_11_4_5.witness
  · exact removeRank R43.S14_11_5_6.witness
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_15_11 : ShortNeed 15 11 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,9), (7,10), (8,11), (9,13), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_11_3_4.witness
  · exact removeRank R43.S15_11_5_7.witness
  · exact removeCount (A := 14) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
