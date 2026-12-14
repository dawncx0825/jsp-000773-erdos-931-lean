import JSP773.DShortReplay
import JSP773.Cert.DRank43S36_7_1_5
import JSP773.Cert.DRank43S36_7_2_11
import JSP773.Cert.DRank43S37_7_1_6
import JSP773.Cert.DRank43S37_7_2_11
import JSP773.Cert.DRank43S38_7_1_6
import JSP773.Cert.DRank43S39_7_1_6
import JSP773.Cert.DRank43S40_7_1_6
import JSP773.Cert.DRank43S41_7_1_6
import JSP773.Cert.DRank43S42_7_1_6
import JSP773.Cert.DRank43S43_7_1_6
import JSP773.Cert.DRank43S43_7_1_7
import JSP773.Cert.DRank43S44_7_1_7
import JSP773.Cert.DRank43S45_7_1_7
import JSP773.Cert.DRank43S46_7_1_7
import JSP773.Cert.DRank43S47_7_1_7
import JSP773.Cert.DRank43S48_7_1_7
import JSP773.Cert.DRank43S49_7_1_7
import JSP773.Cert.DRank43S49_7_1_8

namespace JSP773.DFiniteSlope

theorem cell_36_7 : ShortNeed 36 7 := by
  refine replayCell (by decide) [(1,5), (2,11), (3,16), (3,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_7_1_5.witness
  · exact removeRank R43.S36_7_2_11.witness
  · exact removeCount (A := 35) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_7 : ShortNeed 37 7 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_7_1_6.witness
  · exact removeRank R43.S37_7_2_11.witness

theorem cell_38_7 : ShortNeed 38 7 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_7_1_6.witness
  · exact removeCount (A := 37) (B := 6) 3 1 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_7 : ShortNeed 39 7 := by
  refine replayCell (by decide) [(1,6), (2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_7_1_6.witness
  · exact removeCount (A := 38) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_7 : ShortNeed 40 7 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_7_1_6.witness
  · exact removeCount (A := 39) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_7 : ShortNeed 41 7 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_7_1_6.witness
  · exact removeCount (A := 40) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_7 : ShortNeed 42 7 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_7_1_6.witness
  · exact removeCount (A := 41) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_7 : ShortNeed 43 7 := by
  refine replayCell (by decide) [(1,6), (1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_7_1_6.witness
  · exact removeRank R43.S43_7_1_7.witness
  · exact removeCount (A := 42) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_7 : ShortNeed 44 7 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_7_1_7.witness
  · exact removeCount (A := 43) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_7 : ShortNeed 45 7 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_7_1_7.witness
  · exact removeCount (A := 44) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_7 : ShortNeed 46 7 := by
  refine replayCell (by decide) [(1,7), (2,13), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_7_1_7.witness
  · exact removeCount (A := 45) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_7 : ShortNeed 47 7 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_7_1_7.witness
  · exact removeCount (A := 46) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_7 : ShortNeed 48 7 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_7_1_7.witness
  · exact removeCount (A := 47) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_7 : ShortNeed 49 7 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_7_1_7.witness
  · exact removeRank R43.S49_7_1_8.witness
  · exact removeCount (A := 48) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
