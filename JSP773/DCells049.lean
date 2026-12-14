import JSP773.DShortReplay
import JSP773.Cert.DRank43S17_12_2_3
import JSP773.Cert.DRank43S17_12_3_4
import JSP773.Cert.DRank43S17_12_5_7
import JSP773.Cert.DRank43S18_12_2_3
import JSP773.Cert.DRank43S18_12_5_8
import JSP773.Cert.DRank43S19_12_2_3
import JSP773.Cert.DRank43S19_12_3_5
import JSP773.Cert.DRank43S19_12_5_8
import JSP773.Cert.DRank43S20_12_3_5
import JSP773.Cert.DRank43S20_12_4_7
import JSP773.Cert.DRank43S20_12_5_8
import JSP773.Cert.DRank43S20_12_5_9
import JSP773.Cert.DRank43S21_12_3_5
import JSP773.Cert.DRank43S21_12_4_7
import JSP773.Cert.DRank43S21_12_5_9

namespace JSP773.DFiniteSlope

theorem cell_17_12 : ShortNeed 17 12 := by
  refine replayCell (by decide) [(2,3), (3,4), (5,7), (7,10), (8,11), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_12_2_3.witness
  · exact removeRank R43.S17_12_3_4.witness
  · exact removeRank R43.S17_12_5_7.witness
  · exact removeCount (A := 16) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_12 : ShortNeed 18 12 := by
  refine replayCell (by decide) [(2,3), (5,8), (7,10), (7,11), (8,13), (9,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_12_2_3.witness
  · exact removeRank R43.S18_12_5_8.witness
  · exact removeCount (A := 17) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_19_12 : ShortNeed 19 12 := by
  refine replayCell (by decide) [(2,3), (3,5), (5,8), (7,11), (7,12), (8,13), (9,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S19_12_2_3.witness
  · exact removeRank R43.S19_12_3_5.witness
  · exact removeRank R43.S19_12_5_8.witness
  · exact removeCount (A := 18) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 18) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_20_12 : ShortNeed 20 12 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,8), (5,9), (7,12), (8,13), (9,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S20_12_3_5.witness
  · exact removeRank R43.S20_12_4_7.witness
  · exact removeRank R43.S20_12_5_8.witness
  · exact removeRank R43.S20_12_5_9.witness
  · exact removeCount (A := 19) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 19) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_21_12 : ShortNeed 21 12 := by
  refine replayCell (by decide) [(3,5), (4,7), (5,9), (6,11), (7,12), (7,13), (8,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S21_12_3_5.witness
  · exact removeRank R43.S21_12_4_7.witness
  · exact removeRank R43.S21_12_5_9.witness
  · exact removeCount (A := 20) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 20) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
