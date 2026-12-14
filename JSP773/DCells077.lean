import JSP773.DShortReplay
import JSP773.Cert.DRank43S19_17_6_7
import JSP773.Cert.DRank43S19_17_8_9
import JSP773.Cert.DRank43S20_17_5_6
import JSP773.Cert.DRank43S20_17_6_7
import JSP773.Cert.DRank43S20_17_8_9
import JSP773.Cert.DRank43S21_17_4_5
import JSP773.Cert.DRank43S21_17_5_6
import JSP773.Cert.DRank43S22_17_3_4
import JSP773.Cert.DRank43S22_17_4_5
import JSP773.Cert.DRank43S23_17_3_4
import JSP773.Cert.DRank43S23_17_5_7
import JSP773.Cert.DRank43S24_17_5_7

namespace JSP773.DFiniteSlope

theorem cell_123_16 : ShortNeed 123 16 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 122) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_17 : ShortNeed 18 17 := by
  refine replayCell (by decide) [(9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 17) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_17 : ShortNeed 19 17 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_17_6_7.witness
  · exact removeCount (A := 18) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S19_17_8_9.witness
  · exact removeCount (A := 18) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_17 : ShortNeed 20 17 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_17_5_6.witness
  · exact removeRank R43.S20_17_6_7.witness
  · exact removeCount (A := 19) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S20_17_8_9.witness
  · exact removeCount (A := 19) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_17 : ShortNeed 21 17 := by
  refine replayCell (by decide) [(4,5), (5,6), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_17_4_5.witness
  · exact removeRank R43.S21_17_5_6.witness
  · exact removeCount (A := 20) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_17 : ShortNeed 22 17 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_17_3_4.witness
  · exact removeRank R43.S22_17_4_5.witness
  · exact removeCount (A := 21) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_17 : ShortNeed 23 17 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_17_3_4.witness
  · exact removeRank R43.S23_17_5_7.witness
  · exact removeCount (A := 22) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_17 : ShortNeed 24 17 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_17_5_7.witness
  · exact removeCount (A := 23) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
