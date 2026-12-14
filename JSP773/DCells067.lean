import JSP773.DShortReplay
import JSP773.Cert.DRank43S19_15_3_4
import JSP773.Cert.DRank43S19_15_4_5
import JSP773.Cert.DRank43S19_15_5_6
import JSP773.Cert.DRank43S19_15_7_9
import JSP773.Cert.DRank43S20_15_3_4
import JSP773.Cert.DRank43S20_15_5_7
import JSP773.Cert.DRank43S20_15_7_9
import JSP773.Cert.DRank43S21_15_3_4
import JSP773.Cert.DRank43S21_15_5_7
import JSP773.Cert.DRank43S21_15_7_10
import JSP773.Cert.DRank43S22_15_2_3
import JSP773.Cert.DRank43S22_15_5_7
import JSP773.Cert.DRank43S23_15_2_3
import JSP773.Cert.DRank43S24_15_3_5
import JSP773.Cert.DRank43S25_15_3_5
import JSP773.Cert.DRank43S25_15_4_7

namespace JSP773.DFiniteSlope

theorem cell_19_15 : ShortNeed 19 15 := by
  refine replayCell (by decide) [(3,4), (4,5), (5,6), (7,9), (9,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_15_3_4.witness
  · exact removeRank R43.S19_15_4_5.witness
  · exact removeRank R43.S19_15_5_6.witness
  · exact removeRank R43.S19_15_7_9.witness
  · exact removeCount (A := 18) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_15 : ShortNeed 20 15 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,9), (8,11), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_15_3_4.witness
  · exact removeRank R43.S20_15_5_7.witness
  · exact removeRank R43.S20_15_7_9.witness
  · exact removeCount (A := 19) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_15 : ShortNeed 21 15 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_15_3_4.witness
  · exact removeRank R43.S21_15_5_7.witness
  · exact removeRank R43.S21_15_7_10.witness
  · exact removeCount (A := 20) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_15 : ShortNeed 22 15 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_15_2_3.witness
  · exact removeRank R43.S22_15_5_7.witness
  · exact removeCount (A := 21) (B := 14) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_15 : ShortNeed 23 15 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_15_2_3.witness
  · exact removeCount (A := 22) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_15 : ShortNeed 24 15 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_15_3_5.witness
  · exact removeCount (A := 23) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_15 : ShortNeed 25 15 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_15_3_5.witness
  · exact removeRank R43.S25_15_4_7.witness
  · exact removeCount (A := 24) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 24) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
