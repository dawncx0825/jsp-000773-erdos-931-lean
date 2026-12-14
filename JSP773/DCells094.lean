import JSP773.DShortReplay
import JSP773.Cert.DRank43S45_20_3_7
import JSP773.Cert.DRank43S46_20_3_7
import JSP773.Cert.DRank43S47_20_3_7
import JSP773.Cert.DRank43S48_20_2_5
import JSP773.Cert.DRank43S49_20_2_5
import JSP773.Cert.DRank43S50_20_2_5
import JSP773.Cert.DRank43S51_20_2_5
import JSP773.Cert.DRank43S58_20_1_3
import JSP773.Cert.DRank43S59_20_1_3
import JSP773.Cert.DRank43S60_20_1_3
import JSP773.Cert.DRank43S61_20_1_3

namespace JSP773.DFiniteSlope

theorem cell_45_20 : ShortNeed 45 20 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_20_3_7.witness
  · exact removeCount (A := 44) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_20 : ShortNeed 46 20 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_20_3_7.witness
  · exact removeCount (A := 45) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_20 : ShortNeed 47 20 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_20_3_7.witness
  · exact removeCount (A := 46) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_20 : ShortNeed 48 20 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_20_2_5.witness
  · exact removeCount (A := 47) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_20 : ShortNeed 49 20 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_20_2_5.witness
  · exact removeCount (A := 48) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_20 : ShortNeed 50 20 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_20_2_5.witness
  · exact removeCount (A := 49) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_20 : ShortNeed 51 20 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_20_2_5.witness
  · exact removeCount (A := 50) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_20 : ShortNeed 52 20 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_20 : ShortNeed 53 20 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_20 : ShortNeed 54 20 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_20 : ShortNeed 55 20 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_56_20 : ShortNeed 56 20 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_20 : ShortNeed 58 20 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_20_1_3.witness

theorem cell_59_20 : ShortNeed 59 20 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S59_20_1_3.witness

theorem cell_60_20 : ShortNeed 60 20 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S60_20_1_3.witness

theorem cell_61_20 : ShortNeed 61 20 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S61_20_1_3.witness

theorem cell_62_20 : ShortNeed 62 20 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_20 : ShortNeed 63 20 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_20 : ShortNeed 64 20 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
