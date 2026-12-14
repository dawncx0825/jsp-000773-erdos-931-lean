import JSP773.DShortReplay
import JSP773.Cert.DRank43S19_7_1_3
import JSP773.Cert.DRank43S19_7_3_8
import JSP773.Cert.DRank43S20_7_1_3
import JSP773.Cert.DRank43S21_7_1_3
import JSP773.Cert.DRank43S21_7_3_10
import JSP773.Cert.DRank43S22_7_1_3
import JSP773.Cert.DRank43S22_7_2_7
import JSP773.Cert.DRank43S22_7_3_10
import JSP773.Cert.DRank43S23_7_2_7
import JSP773.Cert.DRank43S23_7_3_10
import JSP773.Cert.DRank43S23_7_3_11
import JSP773.Cert.DRank43S24_7_2_7
import JSP773.Cert.DRank43S24_7_3_10
import JSP773.Cert.DRank43S24_7_3_11
import JSP773.Cert.DRank43S25_7_1_4
import JSP773.Cert.DRank43S25_7_2_7
import JSP773.Cert.DRank43S25_7_3_11

namespace JSP773.DFiniteSlope

theorem cell_19_7 : ShortNeed 19 7 := by
  refine replayCell (by decide) [(1,3), (3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_7_1_3.witness
  · exact removeRank R43.S19_7_3_8.witness
  · exact removeCount (A := 18) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_7 : ShortNeed 20 7 := by
  refine replayCell (by decide) [(1,3), (4,11), (4,13), (5,14), (5,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_7_1_3.witness
  · exact removeCount (A := 19) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_7 : ShortNeed 21 7 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13), (5,16), (5,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_7_1_3.witness
  · exact removeRank R43.S21_7_3_10.witness
  · exact removeCount (A := 20) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_7 : ShortNeed 22 7 := by
  refine replayCell (by decide) [(1,3), (2,7), (3,10), (4,13), (5,16), (5,17), (5,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_7_1_3.witness
  · exact removeRank R43.S22_7_2_7.witness
  · exact removeRank R43.S22_7_3_10.witness
  · exact removeCount (A := 21) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_7 : ShortNeed 23 7 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,13), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_7_2_7.witness
  · exact removeRank R43.S23_7_3_10.witness
  · exact removeRank R43.S23_7_3_11.witness
  · exact removeCount (A := 22) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_24_7 : ShortNeed 24 7 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S24_7_2_7.witness
  · exact removeRank R43.S24_7_3_10.witness
  · exact removeRank R43.S24_7_3_11.witness
  · exact removeCount (A := 23) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_25_7 : ShortNeed 25 7 := by
  refine replayCell (by decide) [(1,4), (2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S25_7_1_4.witness
  · exact removeRank R43.S25_7_2_7.witness
  · exact removeRank R43.S25_7_3_11.witness
  · exact removeCount (A := 24) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
