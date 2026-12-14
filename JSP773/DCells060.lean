import JSP773.DShortReplay
import JSP773.Cert.DRank43S16_14_5_6
import JSP773.Cert.DRank43S16_14_6_7
import JSP773.Cert.DRank43S16_14_7_8
import JSP773.Cert.DRank43S17_14_4_5
import JSP773.Cert.DRank43S17_14_5_6
import JSP773.Cert.DRank43S17_14_6_7
import JSP773.Cert.DRank43S17_14_7_8
import JSP773.Cert.DRank43S17_14_7_9
import JSP773.Cert.DRank43S18_14_3_4
import JSP773.Cert.DRank43S18_14_4_5
import JSP773.Cert.DRank43S18_14_7_9

namespace JSP773.DFiniteSlope

theorem cell_16_14 : ShortNeed 16 14 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (9,11), (10,11), (11,12), (11,13), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_14_5_6.witness
  · exact removeRank R43.S16_14_6_7.witness
  · exact removeRank R43.S16_14_7_8.witness
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_14 : ShortNeed 17 14 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (7,9), (9,11), (10,13), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_14_4_5.witness
  · exact removeRank R43.S17_14_5_6.witness
  · exact removeRank R43.S17_14_6_7.witness
  · exact removeRank R43.S17_14_7_8.witness
  · exact removeRank R43.S17_14_7_9.witness
  · exact removeCount (A := 16) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_14 : ShortNeed 18 14 := by
  refine replayCell (by decide) [(3,4), (4,5), (7,9), (8,11), (9,11), (10,13), (11,14), (11,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_14_3_4.witness
  · exact removeRank R43.S18_14_4_5.witness
  · exact removeRank R43.S18_14_7_9.witness
  · exact removeCount (A := 17) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
