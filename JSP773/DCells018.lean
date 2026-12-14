import JSP773.DShortReplay
import JSP773.Cert.DRank43S17_8_1_2
import JSP773.Cert.DRank43S17_8_3_7
import JSP773.Cert.DRank43S17_8_4_9
import JSP773.Cert.DRank43S18_8_2_5
import JSP773.Cert.DRank43S18_8_3_7
import JSP773.Cert.DRank43S18_8_4_9
import JSP773.Cert.DRank43S19_8_2_5
import JSP773.Cert.DRank43S19_8_3_7
import JSP773.Cert.DRank43S19_8_3_8
import JSP773.Cert.DRank43S19_8_4_9

namespace JSP773.DFiniteSlope

theorem cell_17_8 : ShortNeed 17 8 := by
  refine replayCell (by decide) [(1,2), (3,7), (4,9), (5,11), (5,12), (6,13), (7,15), (7,16), (8,17), (8,19), (9,19), (9,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_8_1_2.witness
  · exact removeRank R43.S17_8_3_7.witness
  · exact removeRank R43.S17_8_4_9.witness
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_8 : ShortNeed 18 8 := by
  refine replayCell (by decide) [(2,5), (3,7), (4,9), (5,11), (5,12), (6,13), (7,15), (7,16), (7,17), (8,17), (8,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_8_2_5.witness
  · exact removeRank R43.S18_8_3_7.witness
  · exact removeRank R43.S18_8_4_9.witness
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_8 : ShortNeed 19 8 := by
  refine replayCell (by decide) [(2,5), (3,7), (3,8), (4,9), (5,12), (5,13), (7,16), (7,17), (7,18), (8,19), (8,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_8_2_5.witness
  · exact removeRank R43.S19_8_3_7.witness
  · exact removeRank R43.S19_8_3_8.witness
  · exact removeRank R43.S19_8_4_9.witness
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
