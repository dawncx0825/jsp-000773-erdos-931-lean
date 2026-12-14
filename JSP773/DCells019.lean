import JSP773.DShortReplay
import JSP773.Cert.DRank43S20_8_2_5
import JSP773.Cert.DRank43S20_8_3_8
import JSP773.Cert.DRank43S20_8_4_11
import JSP773.Cert.DRank43S21_8_2_5
import JSP773.Cert.DRank43S21_8_3_8
import JSP773.Cert.DRank43S21_8_4_11
import JSP773.Cert.DRank43S22_8_1_3
import JSP773.Cert.DRank43S22_8_3_8
import JSP773.Cert.DRank43S22_8_4_11
import JSP773.Cert.DRank43S23_8_1_3
import JSP773.Cert.DRank43S23_8_4_11
import JSP773.Cert.DRank43S24_8_1_3
import JSP773.Cert.DRank43S24_8_3_10

namespace JSP773.DFiniteSlope

theorem cell_20_8 : ShortNeed 20 8 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,12), (5,13), (5,14), (6,17), (7,17), (7,18), (7,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_8_2_5.witness
  · exact removeRank R43.S20_8_3_8.witness
  · exact removeRank R43.S20_8_4_11.witness
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_8 : ShortNeed 21 8 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13), (5,14), (6,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_8_2_5.witness
  · exact removeRank R43.S21_8_3_8.witness
  · exact removeRank R43.S21_8_4_11.witness
  · exact removeCount (A := 20) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_8 : ShortNeed 22 8 := by
  refine replayCell (by decide) [(1,3), (3,8), (4,11), (5,14), (6,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_8_1_3.witness
  · exact removeRank R43.S22_8_3_8.witness
  · exact removeRank R43.S22_8_4_11.witness
  · exact removeCount (A := 21) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_8 : ShortNeed 23 8 := by
  refine replayCell (by decide) [(1,3), (4,11), (4,13), (5,14), (5,16), (6,17), (6,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_8_1_3.witness
  · exact removeRank R43.S23_8_4_11.witness
  · exact removeCount (A := 22) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_8 : ShortNeed 24 8 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13), (5,16), (5,17), (6,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_8_1_3.witness
  · exact removeRank R43.S24_8_3_10.witness
  · exact removeCount (A := 23) (B := 7) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 23) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
