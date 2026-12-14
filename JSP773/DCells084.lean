import JSP773.DShortReplay
import JSP773.Cert.DRank43S40_18_3_7
import JSP773.Cert.DRank43S41_18_3_7
import JSP773.Cert.DRank43S42_18_3_7
import JSP773.Cert.DRank43S43_18_2_5
import JSP773.Cert.DRank43S43_18_3_7
import JSP773.Cert.DRank43S44_18_2_5
import JSP773.Cert.DRank43S45_18_2_5
import JSP773.Cert.DRank43S46_18_2_5
import JSP773.Cert.DRank43S52_18_1_3
import JSP773.Cert.DRank43S53_18_1_3
import JSP773.Cert.DRank43S54_18_1_3

namespace JSP773.DFiniteSlope

theorem cell_39_18 : ShortNeed 39 18 := by
  refine replayCell (by decide) [(4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_18 : ShortNeed 40 18 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_18_3_7.witness
  · exact removeCount (A := 39) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_18 : ShortNeed 41 18 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_18_3_7.witness
  · exact removeCount (A := 40) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_18 : ShortNeed 42 18 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_18_3_7.witness
  · exact removeCount (A := 41) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_18 : ShortNeed 43 18 := by
  refine replayCell (by decide) [(2,5), (3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_18_2_5.witness
  · exact removeRank R43.S43_18_3_7.witness
  · exact removeCount (A := 42) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_18 : ShortNeed 44 18 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_18_2_5.witness
  · exact removeCount (A := 43) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_18 : ShortNeed 45 18 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_18_2_5.witness
  · exact removeCount (A := 44) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_18 : ShortNeed 46 18 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_18_2_5.witness
  · exact removeCount (A := 45) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_18 : ShortNeed 47 18 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_18 : ShortNeed 48 18 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_18 : ShortNeed 49 18 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_18 : ShortNeed 50 18 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 17) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_18 : ShortNeed 52 18 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_18_1_3.witness

theorem cell_53_18 : ShortNeed 53 18 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S53_18_1_3.witness

theorem cell_54_18 : ShortNeed 54 18 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S54_18_1_3.witness


end JSP773.DFiniteSlope
