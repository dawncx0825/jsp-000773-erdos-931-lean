import JSP773.DShortReplay
import JSP773.Cert.DRank43S37_15_2_5
import JSP773.Cert.DRank43S38_15_2_5
import JSP773.Cert.DRank43S43_15_1_3
import JSP773.Cert.DRank43S44_15_1_3
import JSP773.Cert.DRank43S45_15_1_3
import JSP773.Cert.DRank43S46_15_1_3
import JSP773.Cert.DRank43S50_15_2_7
import JSP773.Cert.DRank43S51_15_2_7
import JSP773.Cert.DRank43S52_15_2_7
import JSP773.Cert.DRank43S53_15_2_7

namespace JSP773.DFiniteSlope

theorem cell_37_15 : ShortNeed 37 15 := by
  refine replayCell (by decide) [(2,5), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_15_2_5.witness
  · exact removeCount (A := 36) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_15 : ShortNeed 38 15 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_15_2_5.witness
  · exact removeCount (A := 37) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_15 : ShortNeed 39 15 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_15 : ShortNeed 40 15 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_15 : ShortNeed 41 15 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_15 : ShortNeed 42 15 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_15 : ShortNeed 43 15 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S43_15_1_3.witness

theorem cell_44_15 : ShortNeed 44 15 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S44_15_1_3.witness

theorem cell_45_15 : ShortNeed 45 15 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S45_15_1_3.witness

theorem cell_46_15 : ShortNeed 46 15 := by
  refine replayCell (by decide) [(1,3), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_15_1_3.witness
  · exact removeCount (A := 45) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_15 : ShortNeed 47 15 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_15 : ShortNeed 48 15 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_15 : ShortNeed 49 15 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_15 : ShortNeed 50 15 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_15_2_7.witness
  · exact removeCount (A := 49) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_15 : ShortNeed 51 15 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_15_2_7.witness
  · exact removeCount (A := 50) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_15 : ShortNeed 52 15 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_15_2_7.witness
  · exact removeCount (A := 51) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_15 : ShortNeed 53 15 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_15_2_7.witness
  · exact removeCount (A := 52) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_15 : ShortNeed 54 15 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_15 : ShortNeed 55 15 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
