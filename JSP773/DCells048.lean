import JSP773.DShortReplay
import JSP773.Cert.DRank43S14_12_4_5
import JSP773.Cert.DRank43S14_12_5_6
import JSP773.Cert.DRank43S14_12_6_7
import JSP773.Cert.DRank43S15_12_3_4
import JSP773.Cert.DRank43S15_12_4_5
import JSP773.Cert.DRank43S15_12_5_6
import JSP773.Cert.DRank43S15_12_6_7
import JSP773.Cert.DRank43S16_12_3_4
import JSP773.Cert.DRank43S16_12_4_5
import JSP773.Cert.DRank43S16_12_5_7

namespace JSP773.DFiniteSlope

theorem cell_14_12 : ShortNeed 14 12 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (8,9), (9,10), (9,11), (10,11), (11,12), (11,13), (12,13), (13,15), (13,16), (14,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_12_4_5.witness
  · exact removeRank R43.S14_12_5_6.witness
  · exact removeRank R43.S14_12_6_7.witness
  · exact removeCount (A := 13) (B := 11) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_15_12 : ShortNeed 15 12 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,6), (6,7), (7,9), (9,11), (10,13), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_12_3_4.witness
  · exact removeRank R43.S15_12_4_5.witness
  · exact removeRank R43.S15_12_5_6.witness
  · exact removeRank R43.S15_12_6_7.witness
  · exact removeCount (A := 14) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_16_12 : ShortNeed 16 12 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,7), (7,9), (7,10), (8,11), (9,13), (10,13), (11,14), (11,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_12_3_4.witness
  · exact removeRank R43.S16_12_4_5.witness
  · exact removeRank R43.S16_12_5_7.witness
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
