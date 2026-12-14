import JSP773.DShortReplay
import JSP773.Cert.DRank43S15_10_2_3
import JSP773.Cert.DRank43S15_10_5_7
import JSP773.Cert.DRank43S15_10_5_8
import JSP773.Cert.DRank43S16_10_2_3
import JSP773.Cert.DRank43S16_10_3_5
import JSP773.Cert.DRank43S16_10_4_7
import JSP773.Cert.DRank43S16_10_5_8
import JSP773.Cert.DRank43S17_10_3_5
import JSP773.Cert.DRank43S17_10_4_7
import JSP773.Cert.DRank43S17_10_5_8
import JSP773.Cert.DRank43S17_10_5_9

namespace JSP773.DFiniteSlope

theorem cell_15_10 : ShortNeed 15 10 := by
  refine replayCell (by decide) [(2,3), (5,7), (5,8), (7,10), (7,11), (8,13), (9,13), (9,14), (11,16), (11,17), (11,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_10_2_3.witness
  · exact removeRank R43.S15_10_5_7.witness
  · exact removeRank R43.S15_10_5_8.witness
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_16_10 : ShortNeed 16 10 := by
  refine replayCell (by decide) [(2,3), (3,5), (4,7), (5,8), (7,11), (7,12), (8,13), (9,14), (10,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_10_2_3.witness
  · exact removeRank R43.S16_10_3_5.witness
  · exact removeRank R43.S16_10_4_7.witness
  · exact removeRank R43.S16_10_5_8.witness
  · exact removeCount (A := 15) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_10 : ShortNeed 17 10 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (5,9), (6,11), (7,12), (7,13), (8,13), (8,15), (9,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_10_3_5.witness
  · exact removeRank R43.S17_10_4_7.witness
  · exact removeRank R43.S17_10_5_8.witness
  · exact removeRank R43.S17_10_5_9.witness
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
