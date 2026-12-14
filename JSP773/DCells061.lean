import JSP773.DShortReplay
import JSP773.Cert.DRank43S19_14_3_4
import JSP773.Cert.DRank43S19_14_5_7
import JSP773.Cert.DRank43S19_14_7_9
import JSP773.Cert.DRank43S20_14_2_3
import JSP773.Cert.DRank43S20_14_5_7
import JSP773.Cert.DRank43S21_14_2_3
import JSP773.Cert.DRank43S22_14_2_3
import JSP773.Cert.DRank43S22_14_3_5
import JSP773.Cert.DRank43S23_14_3_5
import JSP773.Cert.DRank43S23_14_4_7

namespace JSP773.DFiniteSlope

theorem cell_19_14 : ShortNeed 19 14 := by
  refine replayCell (by decide) [(3,4), (5,7), (7,9), (7,10), (8,11), (9,13), (10,13), (11,15), (11,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_14_3_4.witness
  · exact removeRank R43.S19_14_5_7.witness
  · exact removeRank R43.S19_14_7_9.witness
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_14 : ShortNeed 20 14 := by
  refine replayCell (by decide) [(2,3), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_14_2_3.witness
  · exact removeRank R43.S20_14_5_7.witness
  · exact removeCount (A := 19) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_14 : ShortNeed 21 14 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,10), (7,11), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_14_2_3.witness
  · exact removeCount (A := 20) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_22_14 : ShortNeed 22 14 := by
  refine replayCell (by decide) [(2,3), (3,5), (5,8), (7,11), (8,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S22_14_2_3.witness
  · exact removeRank R43.S22_14_3_5.witness
  · exact removeCount (A := 21) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 21) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_23_14 : ShortNeed 23 14 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (7,11), (7,12), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S23_14_3_5.witness
  · exact removeRank R43.S23_14_4_7.witness
  · exact removeCount (A := 22) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 22) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
