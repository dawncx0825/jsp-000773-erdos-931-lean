import JSP773.DShortReplay
import JSP773.Cert.DRank43S38_17_3_7
import JSP773.Cert.DRank43S39_17_3_7
import JSP773.Cert.DRank43S40_17_3_7
import JSP773.Cert.DRank43S41_17_2_5
import JSP773.Cert.DRank43S42_17_2_5
import JSP773.Cert.DRank43S43_17_2_5
import JSP773.Cert.DRank43S49_17_1_3
import JSP773.Cert.DRank43S50_17_1_3
import JSP773.Cert.DRank43S51_17_1_3
import JSP773.Cert.DRank43S52_17_1_3
import JSP773.Cert.DRank43S57_17_2_7
import JSP773.Cert.DRank43S58_17_2_7

namespace JSP773.DFiniteSlope

theorem cell_38_17 : ShortNeed 38 17 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_17_3_7.witness
  · exact removeCount (A := 37) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_17 : ShortNeed 39 17 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_17_3_7.witness
  · exact removeCount (A := 38) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_17 : ShortNeed 40 17 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_17_3_7.witness
  · exact removeCount (A := 39) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_17 : ShortNeed 41 17 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_17_2_5.witness
  · exact removeCount (A := 40) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_17 : ShortNeed 42 17 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_17_2_5.witness
  · exact removeCount (A := 41) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_17 : ShortNeed 43 17 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_17_2_5.witness
  · exact removeCount (A := 42) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_17 : ShortNeed 44 17 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_17 : ShortNeed 45 17 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_17 : ShortNeed 46 17 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_17 : ShortNeed 47 17 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_17 : ShortNeed 49 17 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S49_17_1_3.witness

theorem cell_50_17 : ShortNeed 50 17 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S50_17_1_3.witness

theorem cell_51_17 : ShortNeed 51 17 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_17_1_3.witness

theorem cell_52_17 : ShortNeed 52 17 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_17_1_3.witness

theorem cell_53_17 : ShortNeed 53 17 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_17 : ShortNeed 54 17 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_17 : ShortNeed 55 17 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_17 : ShortNeed 56 17 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_17 : ShortNeed 57 17 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_17_2_7.witness
  · exact removeCount (A := 56) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_17 : ShortNeed 58 17 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_17_2_7.witness


end JSP773.DFiniteSlope
