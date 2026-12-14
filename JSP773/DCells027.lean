import JSP773.DShortReplay
import JSP773.Cert.DRank43S13_9_2_3
import JSP773.Cert.DRank43S13_9_3_4
import JSP773.Cert.DRank43S13_9_5_7
import JSP773.Cert.DRank43S13_9_5_8
import JSP773.Cert.DRank43S14_9_2_3
import JSP773.Cert.DRank43S14_9_3_5
import JSP773.Cert.DRank43S14_9_5_8
import JSP773.Cert.DRank43S15_9_3_5
import JSP773.Cert.DRank43S15_9_4_7
import JSP773.Cert.DRank43S15_9_5_8
import JSP773.Cert.DRank43S15_9_5_9

namespace JSP773.DFiniteSlope

theorem cell_13_9 : ShortNeed 13 9 := by
  refine replayCell (by decide) [(2,3), (3,4), (5,7), (5,8), (7,10), (7,11), (8,11), (9,13), (9,14), (11,15), (11,16), (11,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S13_9_2_3.witness
  · exact removeRank R43.S13_9_3_4.witness
  · exact removeRank R43.S13_9_5_7.witness
  · exact removeRank R43.S13_9_5_8.witness
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 12) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_14_9 : ShortNeed 14 9 := by
  refine replayCell (by decide) [(2,3), (3,5), (5,8), (7,11), (7,12), (8,13), (9,13), (9,14), (10,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_9_2_3.witness
  · exact removeRank R43.S14_9_3_5.witness
  · exact removeRank R43.S14_9_5_8.witness
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_15_9 : ShortNeed 15 9 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (5,9), (6,11), (7,11), (7,12), (7,13), (8,13), (9,14), (9,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_9_3_5.witness
  · exact removeRank R43.S15_9_4_7.witness
  · exact removeRank R43.S15_9_5_8.witness
  · exact removeRank R43.S15_9_5_9.witness
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
