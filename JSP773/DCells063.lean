import JSP773.DShortReplay
import JSP773.Cert.DRank43S34_14_2_5
import JSP773.Cert.DRank43S35_14_2_5
import JSP773.Cert.DRank43S35_14_3_8
import JSP773.Cert.DRank43S36_14_2_5
import JSP773.Cert.DRank43S36_14_3_8
import JSP773.Cert.DRank43S40_14_1_3
import JSP773.Cert.DRank43S41_14_1_3
import JSP773.Cert.DRank43S42_14_1_3
import JSP773.Cert.DRank43S43_14_1_3
import JSP773.Cert.DRank43S46_14_2_7
import JSP773.Cert.DRank43S47_14_2_7

namespace JSP773.DFiniteSlope

theorem cell_34_14 : ShortNeed 34 14 := by
  refine replayCell (by decide) [(2,5), (5,12), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_14_2_5.witness
  · exact removeCount (A := 33) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_14 : ShortNeed 35 14 := by
  refine replayCell (by decide) [(2,5), (3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_14_2_5.witness
  · exact removeRank R43.S35_14_3_8.witness
  · exact removeCount (A := 34) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_14 : ShortNeed 36 14 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_14_2_5.witness
  · exact removeRank R43.S36_14_3_8.witness
  · exact removeCount (A := 35) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_14 : ShortNeed 37 14 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_14 : ShortNeed 38 14 := by
  refine replayCell (by decide) [(3,8), (4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_14 : ShortNeed 39 14 := by
  refine replayCell (by decide) [(4,11), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_14 : ShortNeed 40 14 := by
  refine replayCell (by decide) [(1,3), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_14_1_3.witness
  · exact removeCount (A := 39) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_14 : ShortNeed 41 14 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S41_14_1_3.witness

theorem cell_42_14 : ShortNeed 42 14 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S42_14_1_3.witness

theorem cell_43_14 : ShortNeed 43 14 := by
  refine replayCell (by decide) [(1,3), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_14_1_3.witness
  · exact removeCount (A := 42) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_14 : ShortNeed 44 14 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_14 : ShortNeed 45 14 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_14 : ShortNeed 46 14 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_14_2_7.witness
  · exact removeCount (A := 45) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_14 : ShortNeed 47 14 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_14_2_7.witness
  · exact removeCount (A := 46) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
