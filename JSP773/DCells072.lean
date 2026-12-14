import JSP773.DShortReplay
import JSP773.Cert.DRank43S19_16_4_5
import JSP773.Cert.DRank43S19_16_5_6
import JSP773.Cert.DRank43S19_16_6_7
import JSP773.Cert.DRank43S19_16_7_8
import JSP773.Cert.DRank43S19_16_8_9
import JSP773.Cert.DRank43S20_16_4_5
import JSP773.Cert.DRank43S20_16_5_6
import JSP773.Cert.DRank43S21_16_3_4
import JSP773.Cert.DRank43S21_16_4_5
import JSP773.Cert.DRank43S22_16_3_4
import JSP773.Cert.DRank43S22_16_5_7
import JSP773.Cert.DRank43S23_16_2_3
import JSP773.Cert.DRank43S23_16_5_7
import JSP773.Cert.DRank43S24_16_2_3

namespace JSP773.DFiniteSlope

theorem cell_19_16 : ShortNeed 19 16 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (8,9), (9,11), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_16_4_5.witness
  · exact removeRank R43.S19_16_5_6.witness
  · exact removeRank R43.S19_16_6_7.witness
  · exact removeRank R43.S19_16_7_8.witness
  · exact removeRank R43.S19_16_8_9.witness
  · exact removeCount (A := 18) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_16 : ShortNeed 20 16 := by
  refine replayCell (by decide) [(4,5), (5,6), (7,9), (9,11), (10,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_16_4_5.witness
  · exact removeRank R43.S20_16_5_6.witness
  · exact removeCount (A := 19) (B := 15) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_16 : ShortNeed 21 16 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_16_3_4.witness
  · exact removeRank R43.S21_16_4_5.witness
  · exact removeCount (A := 20) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_16 : ShortNeed 22 16 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_16_3_4.witness
  · exact removeRank R43.S22_16_5_7.witness
  · exact removeCount (A := 21) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_16 : ShortNeed 23 16 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_16_2_3.witness
  · exact removeRank R43.S23_16_5_7.witness
  · exact removeCount (A := 22) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_16 : ShortNeed 24 16 := by
  refine replayCell (by decide) [(2,3), (7,11), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_16_2_3.witness
  · exact removeCount (A := 23) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
