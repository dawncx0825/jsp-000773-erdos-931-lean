import JSP773.DShortReplay
import JSP773.Cert.DRank43S13_8_2_3
import JSP773.Cert.DRank43S13_8_3_5
import JSP773.Cert.DRank43S13_8_4_7
import JSP773.Cert.DRank43S13_8_5_8
import JSP773.Cert.DRank43S13_8_5_9
import JSP773.Cert.DRank43S13_8_7_12
import JSP773.Cert.DRank43S14_8_3_5
import JSP773.Cert.DRank43S14_8_4_7
import JSP773.Cert.DRank43S14_8_5_9
import JSP773.Cert.DRank43S14_8_7_13

namespace JSP773.DFiniteSlope

theorem cell_13_8 : ShortNeed 13 8 := by
  refine replayCell (by decide) [(2,3), (3,5), (4,7), (5,8), (5,9), (6,11), (7,11), (7,12), (8,13), (9,14), (9,16), (10,17), (11,17), (11,18), (11,19), (11,20), (12,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S13_8_2_3.witness
  · exact removeRank R43.S13_8_3_5.witness
  · exact removeRank R43.S13_8_4_7.witness
  · exact removeRank R43.S13_8_5_8.witness
  · exact removeRank R43.S13_8_5_9.witness
  · exact removeCount (A := 12) (B := 7) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S13_8_7_12.witness
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_14_8 : ShortNeed 14 8 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12), (7,13), (8,13), (8,15), (9,16), (9,17), (10,17), (10,19), (11,18), (11,19), (11,20), (11,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_8_3_5.witness
  · exact removeRank R43.S14_8_4_7.witness
  · exact removeRank R43.S14_8_5_9.witness
  · exact removeCount (A := 13) (B := 7) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S14_8_7_13.witness
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
