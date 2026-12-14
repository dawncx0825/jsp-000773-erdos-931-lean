import JSP773.DShortReplay
import JSP773.Cert.DRank43S13_10_3_4
import JSP773.Cert.DRank43S13_10_4_5
import JSP773.Cert.DRank43S13_10_5_6
import JSP773.Cert.DRank43S13_10_5_7
import JSP773.Cert.DRank43S14_10_2_3
import JSP773.Cert.DRank43S14_10_3_4
import JSP773.Cert.DRank43S14_10_5_7

namespace JSP773.DFiniteSlope

theorem cell_13_10 : ShortNeed 13 10 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,6), (5,7), (7,9), (7,10), (8,11), (9,11), (10,13), (11,14), (11,15), (12,17), (13,16), (13,17), (13,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S13_10_3_4.witness
  · exact removeRank R43.S13_10_4_5.witness
  · exact removeRank R43.S13_10_5_6.witness
  · exact removeRank R43.S13_10_5_7.witness
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_14_10 : ShortNeed 14 10 := by
  refine replayCell (by decide) [(2,3), (3,4), (5,7), (7,10), (8,11), (9,13), (10,13), (11,15), (11,16), (11,17), (12,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_10_2_3.witness
  · exact removeRank R43.S14_10_3_4.witness
  · exact removeRank R43.S14_10_5_7.witness
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
