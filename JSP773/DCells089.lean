import JSP773.DShortReplay
import JSP773.Cert.DRank43S43_19_3_7
import JSP773.Cert.DRank43S44_19_3_7
import JSP773.Cert.DRank43S45_19_3_7
import JSP773.Cert.DRank43S46_19_2_5
import JSP773.Cert.DRank43S47_19_2_5
import JSP773.Cert.DRank43S48_19_2_5
import JSP773.Cert.DRank43S55_19_1_3
import JSP773.Cert.DRank43S56_19_1_3
import JSP773.Cert.DRank43S57_19_1_3
import JSP773.Cert.DRank43S58_19_1_3

namespace JSP773.DFiniteSlope

theorem cell_40_19 : ShortNeed 40 19 := by
  refine replayCell (by decide) [(5,11), (6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_19 : ShortNeed 41 19 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_19 : ShortNeed 42 19 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_19 : ShortNeed 43 19 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_19_3_7.witness
  · exact removeCount (A := 42) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_19 : ShortNeed 44 19 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_19_3_7.witness
  · exact removeCount (A := 43) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_19 : ShortNeed 45 19 := by
  refine replayCell (by decide) [(3,7), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_19_3_7.witness
  · exact removeCount (A := 44) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_19 : ShortNeed 46 19 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_19_2_5.witness
  · exact removeCount (A := 45) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_19 : ShortNeed 47 19 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_19_2_5.witness
  · exact removeCount (A := 46) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_19 : ShortNeed 48 19 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_19_2_5.witness
  · exact removeCount (A := 47) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_19 : ShortNeed 49 19 := by
  refine replayCell (by decide) [(3,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_19 : ShortNeed 50 19 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_19 : ShortNeed 51 19 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_19 : ShortNeed 52 19 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_19 : ShortNeed 53 19 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_19 : ShortNeed 55 19 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_19_1_3.witness

theorem cell_56_19 : ShortNeed 56 19 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S56_19_1_3.witness

theorem cell_57_19 : ShortNeed 57 19 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S57_19_1_3.witness

theorem cell_58_19 : ShortNeed 58 19 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_19_1_3.witness

theorem cell_59_19 : ShortNeed 59 19 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_19 : ShortNeed 60 19 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_19 : ShortNeed 61 19 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_19 : ShortNeed 62 19 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_19 : ShortNeed 63 19 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
