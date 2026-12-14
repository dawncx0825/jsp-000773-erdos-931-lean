import JSP773.DShortReplay
import JSP773.Cert.DRank43S44_26_3_5
import JSP773.Cert.DRank43S51_26_1_2
import JSP773.Cert.DRank43S52_26_1_2
import JSP773.Cert.DRank43S53_26_1_2
import JSP773.Cert.DRank43S63_26_2_5
import JSP773.Cert.DRank43S64_26_2_5
import JSP773.Cert.DRank43S65_26_2_5
import JSP773.Cert.DRank43S66_26_2_5

namespace JSP773.DFiniteSlope

theorem cell_44_26 : ShortNeed 44 26 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_26_3_5.witness
  · exact removeCount (A := 43) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_26 : ShortNeed 45 26 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 25) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_26 : ShortNeed 46 26 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_26 : ShortNeed 47 26 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_26 : ShortNeed 48 26 := by
  refine replayCell (by decide) [(6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_26 : ShortNeed 51 26 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_26_1_2.witness

theorem cell_52_26 : ShortNeed 52 26 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S52_26_1_2.witness

theorem cell_53_26 : ShortNeed 53 26 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S53_26_1_2.witness

theorem cell_55_26 : ShortNeed 55 26 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_26 : ShortNeed 56 26 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 55) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_26 : ShortNeed 57 26 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 56) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_26 : ShortNeed 58 26 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 57) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_26 : ShortNeed 59 26 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_26 : ShortNeed 60 26 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_26 : ShortNeed 61 26 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_26 : ShortNeed 62 26 := by
  refine replayCell (by decide) [(5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_26 : ShortNeed 63 26 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_26_2_5.witness
  · exact removeCount (A := 62) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_26 : ShortNeed 64 26 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S64_26_2_5.witness

theorem cell_65_26 : ShortNeed 65 26 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_26_2_5.witness

theorem cell_66_26 : ShortNeed 66 26 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_26_2_5.witness
  · exact removeCount (A := 65) (B := 25) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
