import JSP773.DShortReplay
import JSP773.Cert.DRank43S31_10_1_3
import JSP773.Cert.DRank43S32_10_2_7
import JSP773.Cert.DRank43S33_10_2_7
import JSP773.Cert.DRank43S34_10_2_7
import JSP773.Cert.DRank43S35_10_2_7
import JSP773.Cert.DRank43S36_10_2_7
import JSP773.Cert.DRank43S37_10_1_4
import JSP773.Cert.DRank43S38_10_1_4
import JSP773.Cert.DRank43S39_10_1_4
import JSP773.Cert.DRank43S40_10_1_4

namespace JSP773.DFiniteSlope

theorem cell_31_10 : ShortNeed 31 10 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13), (5,16), (5,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_10_1_3.witness
  · exact removeCount (A := 30) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_10 : ShortNeed 32 10 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13), (5,16), (5,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_10_2_7.witness
  · exact removeCount (A := 31) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_10 : ShortNeed 33 10 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_10_2_7.witness
  · exact removeCount (A := 32) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_10 : ShortNeed 34 10 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_10_2_7.witness
  · exact removeCount (A := 33) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_10 : ShortNeed 35 10 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_10_2_7.witness
  · exact removeCount (A := 34) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_10 : ShortNeed 36 10 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_10_2_7.witness
  · exact removeCount (A := 35) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_10 : ShortNeed 37 10 := by
  refine replayCell (by decide) [(1,4), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_10_1_4.witness
  · exact removeCount (A := 36) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_10 : ShortNeed 38 10 := by
  refine replayCell (by decide) [(1,4), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_10_1_4.witness
  · exact removeCount (A := 37) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_10 : ShortNeed 39 10 := by
  refine replayCell (by decide) [(1,4), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_10_1_4.witness
  · exact removeCount (A := 38) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_10 : ShortNeed 40 10 := by
  refine replayCell (by decide) [(1,4), (3,13), (4,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_10_1_4.witness
  · exact removeCount (A := 39) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
