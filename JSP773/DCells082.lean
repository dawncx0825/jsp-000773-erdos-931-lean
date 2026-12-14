import JSP773.DShortReplay
import JSP773.Cert.DRank43S21_18_5_6
import JSP773.Cert.DRank43S21_18_6_7
import JSP773.Cert.DRank43S22_18_4_5
import JSP773.Cert.DRank43S22_18_5_6
import JSP773.Cert.DRank43S22_18_6_7
import JSP773.Cert.DRank43S23_18_3_4
import JSP773.Cert.DRank43S23_18_4_5
import JSP773.Cert.DRank43S24_18_3_4
import JSP773.Cert.DRank43S24_18_5_7
import JSP773.Cert.DRank43S25_18_3_4
import JSP773.Cert.DRank43S25_18_5_7
import JSP773.Cert.DRank43S26_18_2_3
import JSP773.Cert.DRank43S26_18_5_7

namespace JSP773.DFiniteSlope

theorem cell_21_18 : ShortNeed 21 18 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_18_5_6.witness
  · exact removeRank R43.S21_18_6_7.witness
  · exact removeCount (A := 20) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_18 : ShortNeed 22 18 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,9), (9,11), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_18_4_5.witness
  · exact removeRank R43.S22_18_5_6.witness
  · exact removeRank R43.S22_18_6_7.witness
  · exact removeCount (A := 21) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_18 : ShortNeed 23 18 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_18_3_4.witness
  · exact removeRank R43.S23_18_4_5.witness
  · exact removeCount (A := 22) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_18 : ShortNeed 24 18 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,9), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_18_3_4.witness
  · exact removeRank R43.S24_18_5_7.witness
  · exact removeCount (A := 23) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_18 : ShortNeed 25 18 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_18_3_4.witness
  · exact removeRank R43.S25_18_5_7.witness
  · exact removeCount (A := 24) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_26_18 : ShortNeed 26 18 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S26_18_2_3.witness
  · exact removeRank R43.S26_18_5_7.witness
  · exact removeCount (A := 25) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 25) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
