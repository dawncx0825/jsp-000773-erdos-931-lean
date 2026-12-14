import JSP773.DShortReplay
import JSP773.Cert.DRank43S37_8_1_5
import JSP773.Cert.DRank43S37_8_2_9
import JSP773.Cert.DRank43S38_8_1_5
import JSP773.Cert.DRank43S39_8_1_5
import JSP773.Cert.DRank43S39_8_2_11
import JSP773.Cert.DRank43S40_8_1_5
import JSP773.Cert.DRank43S40_8_2_11
import JSP773.Cert.DRank43S41_8_1_5
import JSP773.Cert.DRank43S41_8_2_11
import JSP773.Cert.DRank43S43_8_1_6
import JSP773.Cert.DRank43S44_8_1_6
import JSP773.Cert.DRank43S45_8_1_6

namespace JSP773.DFiniteSlope

theorem cell_37_8 : ShortNeed 37 8 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,14), (4,19), (4,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_8_1_5.witness
  · exact removeRank R43.S37_8_2_9.witness
  · exact removeCount (A := 36) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_8 : ShortNeed 38 8 := by
  refine replayCell (by decide) [(1,5), (3,14), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_8_1_5.witness
  · exact removeCount (A := 37) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_8 : ShortNeed 39 8 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_8_1_5.witness
  · exact removeRank R43.S39_8_2_11.witness
  · exact removeCount (A := 38) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_8 : ShortNeed 40 8 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_8_1_5.witness
  · exact removeRank R43.S40_8_2_11.witness
  · exact removeCount (A := 39) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_8 : ShortNeed 41 8 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_8_1_5.witness
  · exact removeRank R43.S41_8_2_11.witness
  · exact removeCount (A := 40) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_8 : ShortNeed 42 8 := by
  refine replayCell (by decide) [(2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 7) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_8 : ShortNeed 43 8 := by
  refine replayCell (by decide) [(1,6), (2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_8_1_6.witness
  · exact removeCount (A := 42) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_8 : ShortNeed 44 8 := by
  refine replayCell (by decide) [(1,6), (2,11), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_8_1_6.witness
  · exact removeCount (A := 43) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_8 : ShortNeed 45 8 := by
  refine replayCell (by decide) [(1,6), (2,11), (3,17), (3,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_8_1_6.witness
  · exact removeCount (A := 44) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
