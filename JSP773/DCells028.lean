import JSP773.DShortReplay
import JSP773.Cert.DRank43S16_9_3_5
import JSP773.Cert.DRank43S16_9_4_7
import JSP773.Cert.DRank43S16_9_5_9
import JSP773.Cert.DRank43S17_9_1_2
import JSP773.Cert.DRank43S17_9_5_9
import JSP773.Cert.DRank43S18_9_1_2
import JSP773.Cert.DRank43S19_9_1_2
import JSP773.Cert.DRank43S19_9_3_7
import JSP773.Cert.DRank43S19_9_4_9
import JSP773.Cert.DRank43S20_9_3_7
import JSP773.Cert.DRank43S20_9_4_9
import JSP773.Cert.DRank43S21_9_2_5
import JSP773.Cert.DRank43S21_9_3_7
import JSP773.Cert.DRank43S21_9_4_9

namespace JSP773.DFiniteSlope

theorem cell_16_9 : ShortNeed 16 9 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_9_3_5.witness
  · exact removeRank R43.S16_9_4_7.witness
  · exact removeRank R43.S16_9_5_9.witness
  · exact removeCount (A := 15) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_9 : ShortNeed 17 9 := by
  refine replayCell (by decide) [(1,2), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_9_1_2.witness
  · exact removeRank R43.S17_9_5_9.witness
  · exact removeCount (A := 16) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_9 : ShortNeed 18 9 := by
  refine replayCell (by decide) [(1,2), (5,11), (6,13), (7,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_9_1_2.witness
  · exact removeCount (A := 17) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_9 : ShortNeed 19 9 := by
  refine replayCell (by decide) [(1,2), (3,7), (4,9), (5,11), (6,13), (7,15), (7,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_9_1_2.witness
  · exact removeRank R43.S19_9_3_7.witness
  · exact removeRank R43.S19_9_4_9.witness
  · exact removeCount (A := 18) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_9 : ShortNeed 20 9 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (5,12), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_9_3_7.witness
  · exact removeRank R43.S20_9_4_9.witness
  · exact removeCount (A := 19) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_9 : ShortNeed 21 9 := by
  refine replayCell (by decide) [(2,5), (3,7), (4,9), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_9_2_5.witness
  · exact removeRank R43.S21_9_3_7.witness
  · exact removeRank R43.S21_9_4_9.witness
  · exact removeCount (A := 20) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
