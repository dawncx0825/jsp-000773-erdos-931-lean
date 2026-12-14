import JSP773.DShortReplay
import JSP773.Cert.DRank43S31_9_2_7
import JSP773.Cert.DRank43S32_9_2_7
import JSP773.Cert.DRank43S33_9_1_4
import JSP773.Cert.DRank43S34_9_1_4
import JSP773.Cert.DRank43S35_9_1_4
import JSP773.Cert.DRank43S36_9_1_4
import JSP773.Cert.DRank43S37_9_1_4
import JSP773.Cert.DRank43S37_9_2_9
import JSP773.Cert.DRank43S38_9_2_9
import JSP773.Cert.DRank43S39_9_2_9
import JSP773.Cert.DRank43S40_9_2_9
import JSP773.Cert.DRank43S41_9_1_5
import JSP773.Cert.DRank43S41_9_2_9
import JSP773.Cert.DRank43S42_9_1_5
import JSP773.Cert.DRank43S43_9_1_5

namespace JSP773.DFiniteSlope

theorem cell_31_9 : ShortNeed 31 9 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_9_2_7.witness
  · exact removeCount (A := 30) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 30) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_9 : ShortNeed 32 9 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_9_2_7.witness
  · exact removeCount (A := 31) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 31) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_9 : ShortNeed 33 9 := by
  refine replayCell (by decide) [(1,4), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_9_1_4.witness
  · exact removeCount (A := 32) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_9 : ShortNeed 34 9 := by
  refine replayCell (by decide) [(1,4), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_9_1_4.witness
  · exact removeCount (A := 33) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_9 : ShortNeed 35 9 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_9_1_4.witness
  · exact removeCount (A := 34) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_9 : ShortNeed 36 9 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_9_1_4.witness
  · exact removeCount (A := 35) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_9 : ShortNeed 37 9 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_9_1_4.witness
  · exact removeRank R43.S37_9_2_9.witness
  · exact removeCount (A := 36) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_9 : ShortNeed 38 9 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_9_2_9.witness
  · exact removeCount (A := 37) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_9 : ShortNeed 39 9 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_9_2_9.witness
  · exact removeCount (A := 38) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_9 : ShortNeed 40 9 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_9_2_9.witness
  · exact removeCount (A := 39) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_9 : ShortNeed 41 9 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_9_1_5.witness
  · exact removeRank R43.S41_9_2_9.witness
  · exact removeCount (A := 40) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_9 : ShortNeed 42 9 := by
  refine replayCell (by decide) [(1,5), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_9_1_5.witness
  · exact removeCount (A := 41) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_9 : ShortNeed 43 9 := by
  refine replayCell (by decide) [(1,5), (3,14), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_9_1_5.witness
  · exact removeCount (A := 42) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 8) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
