import JSP773.DShortReplay
import JSP773.Cert.DRank43S11_9_3_4
import JSP773.Cert.DRank43S11_9_4_5
import JSP773.Cert.DRank43S11_9_5_6
import JSP773.Cert.DRank43S11_9_6_7
import JSP773.Cert.DRank43S11_9_7_8
import JSP773.Cert.DRank43S11_9_7_9
import JSP773.Cert.DRank43S11_9_8_9
import JSP773.Cert.DRank43S12_9_3_4
import JSP773.Cert.DRank43S12_9_4_5
import JSP773.Cert.DRank43S12_9_5_7
import JSP773.Cert.DRank43S12_9_7_9
import JSP773.Cert.DRank43S12_9_8_11

namespace JSP773.DFiniteSlope

theorem cell_11_9 : ShortNeed 11 9 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,6), (6,7), (7,8), (7,9), (8,9), (9,10), (9,11), (10,13), (11,13), (11,14), (11,15), (13,15), (13,16), (13,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S11_9_3_4.witness
  · exact removeRank R43.S11_9_4_5.witness
  · exact removeRank R43.S11_9_5_6.witness
  · exact removeRank R43.S11_9_6_7.witness
  · exact removeRank R43.S11_9_7_8.witness
  · exact removeRank R43.S11_9_7_9.witness
  · exact removeRank R43.S11_9_8_9.witness
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_12_9 : ShortNeed 12 9 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,7), (7,9), (7,10), (8,11), (9,11), (9,13), (10,13), (11,14), (11,15), (11,16), (12,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S12_9_3_4.witness
  · exact removeRank R43.S12_9_4_5.witness
  · exact removeRank R43.S12_9_5_7.witness
  · exact removeRank R43.S12_9_7_9.witness
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S12_9_8_11.witness
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
