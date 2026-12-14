import JSP773.DShortReplay
import JSP773.Cert.DRank43S34_29_5_6
import JSP773.Cert.DRank43S35_29_5_6
import JSP773.Cert.DRank43S36_29_4_5
import JSP773.Cert.DRank43S37_29_4_5
import JSP773.Cert.DRank43S38_29_3_4
import JSP773.Cert.DRank43S39_29_3_4
import JSP773.Cert.DRank43S43_29_2_3
import JSP773.Cert.DRank43S44_29_2_3
import JSP773.Cert.DRank43S47_29_3_5
import JSP773.Cert.DRank43S48_29_3_5
import JSP773.Cert.DRank43S49_29_3_5

namespace JSP773.DFiniteSlope

theorem cell_34_29 : ShortNeed 34 29 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_29_5_6.witness
  · exact removeCount (A := 33) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_29 : ShortNeed 35 29 := by
  refine replayCell (by decide) [(5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_29_5_6.witness
  · exact removeCount (A := 34) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_29 : ShortNeed 36 29 := by
  refine replayCell (by decide) [(4,5), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_29_4_5.witness
  · exact removeCount (A := 35) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_29 : ShortNeed 37 29 := by
  refine replayCell (by decide) [(4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_29_4_5.witness
  · exact removeCount (A := 36) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_29 : ShortNeed 38 29 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_29_3_4.witness
  · exact removeCount (A := 37) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_29 : ShortNeed 39 29 := by
  refine replayCell (by decide) [(3,4), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_29_3_4.witness
  · exact removeCount (A := 38) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_29 : ShortNeed 40 29 := by
  refine replayCell (by decide) [(5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_29 : ShortNeed 41 29 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 40) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_29 : ShortNeed 42 29 := by
  refine replayCell (by decide) [(7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 41) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_29 : ShortNeed 43 29 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S43_29_2_3.witness

theorem cell_44_29 : ShortNeed 44 29 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S44_29_2_3.witness

theorem cell_45_29 : ShortNeed 45 29 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_29 : ShortNeed 46 29 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_29 : ShortNeed 47 29 := by
  refine replayCell (by decide) [(3,5), (5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_29_3_5.witness
  · exact removeCount (A := 46) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_29 : ShortNeed 48 29 := by
  refine replayCell (by decide) [(3,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S48_29_3_5.witness

theorem cell_49_29 : ShortNeed 49 29 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_29_3_5.witness
  · exact removeCount (A := 48) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_29 : ShortNeed 50 29 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_29 : ShortNeed 51 29 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_29 : ShortNeed 52 29 := by
  refine replayCell (by decide) [(5,9), (6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 28) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
