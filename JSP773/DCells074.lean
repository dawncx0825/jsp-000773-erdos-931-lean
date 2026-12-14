import JSP773.DShortReplay
import JSP773.Cert.DRank43S36_16_3_7
import JSP773.Cert.DRank43S37_16_3_7
import JSP773.Cert.DRank43S38_16_2_5
import JSP773.Cert.DRank43S38_16_3_7
import JSP773.Cert.DRank43S39_16_2_5
import JSP773.Cert.DRank43S40_16_2_5
import JSP773.Cert.DRank43S41_16_2_5
import JSP773.Cert.DRank43S46_16_1_3
import JSP773.Cert.DRank43S47_16_1_3
import JSP773.Cert.DRank43S48_16_1_3
import JSP773.Cert.DRank43S49_16_1_3

namespace JSP773.DFiniteSlope

theorem cell_36_16 : ShortNeed 36 16 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_16_3_7.witness
  · exact removeCount (A := 35) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_16 : ShortNeed 37 16 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_16_3_7.witness
  · exact removeCount (A := 36) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_16 : ShortNeed 38 16 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_16_2_5.witness
  · exact removeRank R43.S38_16_3_7.witness
  · exact removeCount (A := 37) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_16 : ShortNeed 39 16 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_16_2_5.witness
  · exact removeCount (A := 38) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_16 : ShortNeed 40 16 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_16_2_5.witness
  · exact removeCount (A := 39) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_16 : ShortNeed 41 16 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_16_2_5.witness
  · exact removeCount (A := 40) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_16 : ShortNeed 42 16 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_16 : ShortNeed 43 16 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_16 : ShortNeed 44 16 := by
  refine replayCell (by decide) [(4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_16 : ShortNeed 45 16 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_16 : ShortNeed 46 16 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S46_16_1_3.witness

theorem cell_47_16 : ShortNeed 47 16 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S47_16_1_3.witness

theorem cell_48_16 : ShortNeed 48 16 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S48_16_1_3.witness

theorem cell_49_16 : ShortNeed 49 16 := by
  refine replayCell (by decide) [(1,3), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_16_1_3.witness
  · exact removeCount (A := 48) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_16 : ShortNeed 50 16 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_16 : ShortNeed 51 16 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_16 : ShortNeed 52 16 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 15) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
