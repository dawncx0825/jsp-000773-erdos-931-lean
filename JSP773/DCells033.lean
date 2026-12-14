import JSP773.DShortReplay
import JSP773.Cert.DRank43S11_10_5_6
import JSP773.Cert.DRank43S11_10_6_7
import JSP773.Cert.DRank43S11_10_7_8
import JSP773.Cert.DRank43S11_10_8_9
import JSP773.Cert.DRank43S11_10_9_10
import JSP773.Cert.DRank43S12_10_4_5
import JSP773.Cert.DRank43S12_10_5_6
import JSP773.Cert.DRank43S12_10_6_7
import JSP773.Cert.DRank43S12_10_7_8
import JSP773.Cert.DRank43S12_10_9_11

namespace JSP773.DFiniteSlope

theorem cell_11_10 : ShortNeed 11 10 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (11,13), (12,13), (13,14), (13,15), (14,15), (14,17), (15,16), (15,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S11_10_5_6.witness
  · exact removeRank R43.S11_10_6_7.witness
  · exact removeRank R43.S11_10_7_8.witness
  · exact removeRank R43.S11_10_8_9.witness
  · exact removeRank R43.S11_10_9_10.witness
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 10) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_12_10 : ShortNeed 12 10 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (7,9), (8,9), (9,10), (9,11), (10,11), (10,13), (11,13), (11,14), (13,15), (13,16), (13,17), (14,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S12_10_4_5.witness
  · exact removeRank R43.S12_10_5_6.witness
  · exact removeRank R43.S12_10_6_7.witness
  · exact removeRank R43.S12_10_7_8.witness
  · exact removeCount (A := 11) (B := 9) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S12_10_9_11.witness
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
