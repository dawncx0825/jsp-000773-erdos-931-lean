import JSP773.DShortReplay
import JSP773.Cert.DRank43S15_13_5_6
import JSP773.Cert.DRank43S15_13_6_7
import JSP773.Cert.DRank43S15_13_7_8
import JSP773.Cert.DRank43S16_13_4_5
import JSP773.Cert.DRank43S16_13_5_6
import JSP773.Cert.DRank43S16_13_6_7
import JSP773.Cert.DRank43S17_13_3_4
import JSP773.Cert.DRank43S17_13_4_5
import JSP773.Cert.DRank43S17_13_5_7
import JSP773.Cert.DRank43S18_13_3_4
import JSP773.Cert.DRank43S18_13_5_7
import JSP773.Cert.DRank43S19_13_2_3
import JSP773.Cert.DRank43S19_13_5_7

namespace JSP773.DFiniteSlope

theorem cell_15_13 : ShortNeed 15 13 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (9,11), (10,11), (11,12), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_13_5_6.witness
  · exact removeRank R43.S15_13_6_7.witness
  · exact removeRank R43.S15_13_7_8.witness
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_16_13 : ShortNeed 16 13 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,9), (9,11), (10,13), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_13_4_5.witness
  · exact removeRank R43.S16_13_5_6.witness
  · exact removeRank R43.S16_13_6_7.witness
  · exact removeCount (A := 15) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_13 : ShortNeed 17 13 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,7), (7,9), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_13_3_4.witness
  · exact removeRank R43.S17_13_4_5.witness
  · exact removeRank R43.S17_13_5_7.witness
  · exact removeCount (A := 16) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_13 : ShortNeed 18 13 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_13_3_4.witness
  · exact removeRank R43.S18_13_5_7.witness
  · exact removeCount (A := 17) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_13 : ShortNeed 19 13 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (7,11), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_13_2_3.witness
  · exact removeRank R43.S19_13_5_7.witness
  · exact removeCount (A := 18) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
