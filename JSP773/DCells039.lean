import JSP773.DShortReplay
import JSP773.Cert.DRank43S41_10_1_4
import JSP773.Cert.DRank43S41_10_2_9
import JSP773.Cert.DRank43S42_10_2_9
import JSP773.Cert.DRank43S43_10_2_9
import JSP773.Cert.DRank43S44_10_2_9
import JSP773.Cert.DRank43S45_10_2_9
import JSP773.Cert.DRank43S46_10_1_5
import JSP773.Cert.DRank43S47_10_1_5
import JSP773.Cert.DRank43S48_10_1_5
import JSP773.Cert.DRank43S49_10_1_5
import JSP773.Cert.DRank43S50_10_1_5
import JSP773.Cert.DRank43S51_10_1_5

namespace JSP773.DFiniteSlope

theorem cell_41_10 : ShortNeed 41 10 := by
  refine replayCell (by decide) [(1,4), (2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_10_1_4.witness
  · exact removeRank R43.S41_10_2_9.witness
  · exact removeCount (A := 40) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_10 : ShortNeed 42 10 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_10_2_9.witness
  · exact removeCount (A := 41) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_10 : ShortNeed 43 10 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_10_2_9.witness
  · exact removeCount (A := 42) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_10 : ShortNeed 44 10 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_10_2_9.witness
  · exact removeCount (A := 43) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_10 : ShortNeed 45 10 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_10_2_9.witness
  · exact removeCount (A := 44) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_10 : ShortNeed 46 10 := by
  refine replayCell (by decide) [(1,5), (2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_10_1_5.witness
  · exact removeCount (A := 45) (B := 9) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_10 : ShortNeed 47 10 := by
  refine replayCell (by decide) [(1,5), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_10_1_5.witness
  · exact removeCount (A := 46) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_10 : ShortNeed 48 10 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S48_10_1_5.witness

theorem cell_49_10 : ShortNeed 49 10 := by
  refine replayCell (by decide) [(1,5), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_10_1_5.witness
  · exact removeCount (A := 48) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_10 : ShortNeed 50 10 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_10_1_5.witness
  · exact removeCount (A := 49) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_10 : ShortNeed 51 10 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_10_1_5.witness
  · exact removeCount (A := 50) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_10 : ShortNeed 52 10 := by
  refine replayCell (by decide) [(2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_10 : ShortNeed 53 10 := by
  refine replayCell (by decide) [(2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_10 : ShortNeed 54 10 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
