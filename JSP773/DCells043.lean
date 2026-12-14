import JSP773.DShortReplay
import JSP773.Cert.DRank43S16_11_2_3
import JSP773.Cert.DRank43S16_11_5_7
import JSP773.Cert.DRank43S17_11_2_3
import JSP773.Cert.DRank43S17_11_3_5
import JSP773.Cert.DRank43S17_11_5_8
import JSP773.Cert.DRank43S18_11_3_5
import JSP773.Cert.DRank43S18_11_4_7
import JSP773.Cert.DRank43S18_11_5_8
import JSP773.Cert.DRank43S19_11_3_5
import JSP773.Cert.DRank43S19_11_4_7
import JSP773.Cert.DRank43S19_11_5_9
import JSP773.Cert.DRank43S20_11_4_7
import JSP773.Cert.DRank43S20_11_5_9
import JSP773.Cert.DRank43S21_11_1_2
import JSP773.Cert.DRank43S22_11_1_2

namespace JSP773.DFiniteSlope

theorem cell_16_11 : ShortNeed 16 11 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (7,11), (8,11), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_11_2_3.witness
  · exact removeRank R43.S16_11_5_7.witness
  · exact removeCount (A := 15) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_11 : ShortNeed 17 11 := by
  refine replayCell (by decide) [(2,3), (3,5), (5,8), (7,11), (8,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_11_2_3.witness
  · exact removeRank R43.S17_11_3_5.witness
  · exact removeRank R43.S17_11_5_8.witness
  · exact removeCount (A := 16) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_11 : ShortNeed 18 11 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (7,11), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_11_3_5.witness
  · exact removeRank R43.S18_11_4_7.witness
  · exact removeRank R43.S18_11_5_8.witness
  · exact removeCount (A := 17) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_11 : ShortNeed 19 11 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_11_3_5.witness
  · exact removeRank R43.S19_11_4_7.witness
  · exact removeRank R43.S19_11_5_9.witness
  · exact removeCount (A := 18) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_11 : ShortNeed 20 11 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_11_4_7.witness
  · exact removeRank R43.S20_11_5_9.witness
  · exact removeCount (A := 19) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_11 : ShortNeed 21 11 := by
  refine replayCell (by decide) [(1,2), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_11_1_2.witness
  · exact removeCount (A := 20) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_11 : ShortNeed 22 11 := by
  refine replayCell (by decide) [(1,2), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_11_1_2.witness
  · exact removeCount (A := 21) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
