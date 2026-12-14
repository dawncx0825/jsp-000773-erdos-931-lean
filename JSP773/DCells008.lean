import JSP773.DShortReplay
import JSP773.Cert.DRank43S56_6_1_10
import JSP773.Cert.DRank43S56_6_1_11
import JSP773.Cert.DRank43S57_6_1_10
import JSP773.Cert.DRank43S57_6_1_11
import JSP773.Cert.DRank43S58_6_1_10
import JSP773.Cert.DRank43S58_6_1_11
import JSP773.Cert.DRank43S59_6_1_10
import JSP773.Cert.DRank43S59_6_1_11
import JSP773.Cert.DRank43S60_6_1_10
import JSP773.Cert.DRank43S60_6_1_11
import JSP773.Cert.DRank43S61_6_1_10
import JSP773.Cert.DRank43S61_6_1_11
import JSP773.Cert.DRank43S61_6_1_12
import JSP773.Cert.DRank43S62_6_1_11
import JSP773.Cert.DRank43S62_6_1_12
import JSP773.Cert.DRank43S63_6_1_11
import JSP773.Cert.DRank43S63_6_1_12

namespace JSP773.DFiniteSlope

theorem cell_56_6 : ShortNeed 56 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (2,19), (2,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_6_1_10.witness
  · exact removeRank R43.S56_6_1_11.witness
  · exact removeCount (A := 55) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_6 : ShortNeed 57 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (2,19), (2,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_6_1_10.witness
  · exact removeRank R43.S57_6_1_11.witness
  · exact removeCount (A := 56) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_6 : ShortNeed 58 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (2,19), (2,21), (2,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_6_1_10.witness
  · exact removeRank R43.S58_6_1_11.witness
  · exact removeCount (A := 57) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_6 : ShortNeed 59 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (2,21), (2,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_6_1_10.witness
  · exact removeRank R43.S59_6_1_11.witness
  · exact removeCount (A := 58) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_6 : ShortNeed 60 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (2,21), (2,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_6_1_10.witness
  · exact removeRank R43.S60_6_1_11.witness
  · exact removeCount (A := 59) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 59) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_6 : ShortNeed 61 6 := by
  refine replayCell (by decide) [(1,10), (1,11), (1,12), (2,21), (2,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_6_1_10.witness
  · exact removeRank R43.S61_6_1_11.witness
  · exact removeRank R43.S61_6_1_12.witness
  · exact removeCount (A := 60) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_6 : ShortNeed 62 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (2,21), (2,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S62_6_1_11.witness
  · exact removeRank R43.S62_6_1_12.witness
  · exact removeCount (A := 61) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 61) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_6 : ShortNeed 63 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (2,21), (2,23), (2,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_6_1_11.witness
  · exact removeRank R43.S63_6_1_12.witness
  · exact removeCount (A := 62) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 62) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 62) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
